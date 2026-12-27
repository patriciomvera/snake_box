import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 92919941079177) (lf 783709903146827800) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911243935) (lf 1144008871808598060) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 878297595049787416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125901) (lf 94564442800156) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 7822320309438543102010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960233) (lf 9002749775282748817420) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422724115) (lf 107213926957100) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365801) (lf 6862972508620426952734) (lf 26941189365801) (lf 26941189365801)) (node (lf 680007) (lf 1004379691844468744) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 6936768486617095995412) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960982613777399822) (lf 927851487487967304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1384601) (lf 954855485616947240) (lf 1384601) (lf 1384601)) (node (lf 1810645) (lf 1004393987374891044) (lf 1810645) (lf 1810645)) (node (lf 3359007) (lf 6936741474914936373286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 15637749897) (lf 900803493190172696) (lf 15637749897) (lf 15637749897)) (node (lf 1441187619047702576) (lf 1144009971319963694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712016041) (lf 7674611221371986198536) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624500363) (lf 107213658325020) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 100062001020956) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 9372062984415078187066) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 6567833600744187363340) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 95668451147822) (lf 2080579607) (lf 2080579607)) (node (lf 32439284424723) (lf 86866519392286) (lf 32439284424723) (lf 32439284424723)) (node (lf 2023575) (lf 1004380791624548364) (lf 2023575) (lf 2023575)) (node (lf 137455329837244) (lf 801734202898137130) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 94905178124558541550665770) (lf 783720897457799212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 1044957720237375526) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 8707908129171172032550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 9150512885654113337368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 9371783759039157452854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239499) (lf 136350381572124) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 136347495432220) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 116554675683392) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114389) (lf 9002857861673805905932) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261056275853262856) (lf 1144021519950659638) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12013838485) (lf 1144001175227203614) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 1062972117002059788) (lf 16711885001) (lf 16711885001)) (node (lf 8120967233) (lf 1071960076145508412) (lf 8120967233) (lf 8120967233))) (node (node (lf 1368103) (lf 783709901133414424) (lf 1368103) (lf 1368103)) (node (lf 11658630518499585654812) (lf 837764093791649836) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852597349) (lf 950362887279837232) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 7231970450385677025328) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 783718697226534940) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485861384) (lf 7822347328837284118582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503584176538181550126) (lf 855771899526365196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574514024582) (lf 1144021518340046878) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 1144050653250650140) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728659) (lf 1144027563506122828) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 6936723447322287325198) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 109964249595968) (lf 3959676955) (lf 3959676955)) (node (lf 11437512780695877238806) (lf 9371729708147047514152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056415) (lf 122606285127700) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 7674638258362913259556) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707295297670) (lf 756688305382555672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356146207) (lf 900814489917128748) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547813) (lf 6124949611188743929864) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 8707800054874742849596) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 819738699360550936) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833775) (lf 819750796135940142) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282196222757368004648) (lf 8560027915313891016712) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 900812294652502148) (lf 107212584878104) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577741) (lf 837765192095219740) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291179273090748661770) (lf 954865381221695546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927409) (lf 7010510422517748121612) (lf 16040927409) (lf 16040927409))) (node (node (lf 46731190509587) (lf 954857689941966892) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 9150368773764572102686) (lf 3288719401) (lf 3288719401)) (node (lf 1777875) (lf 1004393985495842824) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 792723705108496420) (lf 2056379) (lf 2056379))) (node (node (lf 8191075032088930599054) (lf 113262784528460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 136351657033880) (lf 900812290893873192) (lf 136351657033880) (lf 136351657033880)) (node (lf 778271) (lf 950362886474530852) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 7010555472807673069606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 83569326686232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 1116988373153185838) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 7674638242969750470664) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020136461) (lf 107214597963804) (lf 3020136461) (lf 3020136461)) (node (lf 61026184060967) (lf 900822184887795740) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 109957605818432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 7674638245168773726220) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 1144009973803499566) (lf 3691241495) (lf 3691241495)) (node (lf 11289920813158002606098) (lf 1116979577060065310) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973385289) (lf 122606285062156) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 1062942981286101034) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 1117009268907638868) (lf 1466531) (lf 1466531)) (node (lf 105015911276715) (lf 7822203208151649861676) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876131) (lf 950362886877184042) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 8707655929791062081578) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1116976278525444120) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 954863182198341686) (lf 15503794375) (lf 15503794375)) (node (lf 13429720636300764741676) (lf 9002947931467330224136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5301854223) (lf 878296495940796446) (lf 5301854223) (lf 5301854223)) (node (lf 91277957943850287122169870) (lf 1117002666804314140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 139646433230912) (lf 5436465225) (lf 5436465225)) (node (lf 2007269) (lf 7674728317161321299980) (lf 2007269) (lf 2007269))) (node (node (lf 10268893321) (lf 102265520750650) (lf 10268893321) (lf 10268893321)) (node (lf 2007229) (lf 6862963506918730334248) (lf 2007229) (lf 2007229)) (node (lf 761931) (lf 122606285078542) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 6936723459416915230756) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 954846689523630104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 1062972119417978928) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8781496952580097933360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 92364077334556) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 9150539923744552026166) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 1062937482385784844) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 92369916002344) (lf 3288457225) (lf 3288457225)) (node (lf 131404458746027) (lf 756691605259616286) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632900) (lf 136347495694412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 6936741461720796839950) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 113262784528448) (lf 12550627475) (lf 12550627475)) (node (lf 12819292327) (lf 7600878305864728363048) (lf 12819292327) (lf 12819292327)) (node (lf 1728667) (lf 116009886548010) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 6936777502612443775012) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241189) (lf 9371702677753190219800) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 954857684640301100) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 7674476113383164837896) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 8781713131959281877052) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9371765728147973521432) (lf 11879653541) (lf 11879653541)) (node (lf 1144019321196298414) (lf 9150422825756193669166) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13282196222757233557544) (lf 6936723444023752441864) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5033287691) (lf 89620398997528) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 95663954444316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 7822347331036307374138) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906513073) (lf 6494019602851450667020) (lf 15906513073) (lf 15906513073))) (node (node (lf 10182981044251920580612) (lf 1116987276527599660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362477613) (lf 819742000042917918) (lf 4362477613) (lf 4362477613)) (node (lf 1777815) (lf 950362884595482632) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 936838893184614436) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140077751713934) (lf 13087014988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 67624193466427) (lf 1144006672785178664) (lf 67624193466427) (lf 67624193466427)) (node (lf 12986944728738600517712) (lf 1062965521542905892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 7231970444888118886438) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 900803494800850968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 55531042086981) (lf 1116988373153349678) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 7231970428395444469768) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 109962102112284) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637770743847) (lf 102261024309276) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 116553870311488) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724918087124272316500) (lf 9002803818478277361676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282175639) (lf 927848737836482614) (lf 12282175639) (lf 12282175639)) (node (lf 12550824083) (lf 954849988058906654) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 950356287794053132) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443678942) (lf 855780696961564720) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773096719422698307588) (lf 1144030866671910996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150619963546) (lf 819749694476828716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 950367284923760682) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 7674692304856976687146) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3260783) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 774706000279355420) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120453701) (lf 7822320307239519846454) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 720657313635139596) (lf 1941733) (lf 1941733))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 136347495530524) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 1144024264971223112) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394313) (lf 954870335869190202) (lf 119307817394313) (lf 119307817394313)) (node (lf 12684927125) (lf 7600833269868454576168) (lf 12684927125) (lf 12684927125)) (node (lf 614427) (lf 1004399483456716814) (lf 614427) (lf 614427)) (node (lf 3318163) (lf 6567806592340562624548) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 6346391613663047041048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 927836086473326636) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1062965523153518652) (lf 15906709733) (lf 15906709733)) (node (lf 3178813) (lf 8560145037491505184828) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 1144006672784883740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668971721) (lf 9372062982216054931510) (lf 128107668971721) (lf 128107668971721)) (node (lf 17114718383) (lf 6493992581253686394892) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435924489) (lf 1116985077504344104) (lf 5435924489) (lf 5435924489)) (node (lf 131403384938639) (lf 6862963501421172195358) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 9371900865823608832078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114409) (lf 7674692289463813898254) (lf 16712114409) (lf 16712114409))) (node (node (lf 10478164980977407000588) (lf 13087014976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802505322663) (lf 837761894768394280) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 122608164274236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 8560136017098110894116) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 774702703086764056) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705567) (lf 7822347323339725979692) (lf 69823216705567) (lf 69823216705567)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 7600896311467144855576) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 927837185984954414) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712016101) (lf 8707610875103090622472) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 1144003925751349272) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 100059853537308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 9150539925943575281722) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469257216176) (lf 7674611223571009454092) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14295408787) (lf 878304193596047406) (lf 14295408787) (lf 14295408787)) (node (lf 11879702697) (lf 837756398552432670) (lf 11879702697) (lf 11879702697)) (node (lf 1827015) (lf 950373879711924232) (lf 1827015) (lf 1827015)) (node (lf 16443613373) (lf 1098968479770247204) (lf 16443613373) (lf 16443613373))) (node (node (lf 1319064) (lf 139651063988300) (lf 1319064) (lf 1319064)) (node (lf 33539064422427) (lf 1116985074618466344) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 1004396186532397094) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 8781496947082539794470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 83569326784536) (lf 102816082649227) (lf 102816082649227)) (node (lf 1026937276696404162) (lf 7379535399074901999670) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 8781496930589865377800) (lf 15906726059) (lf 15906726059))) (node (node (lf 11543879818) (lf 116559171977244) (lf 11543879818) (lf 11543879818)) (node (lf 61027123585067) (lf 5100797980) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297806) (lf 954876376337989696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114419) (lf 7674692288364302270476) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 107214598307894) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 954849988864278558) (lf 1548467) (lf 1548467)) (node (lf 8120901657) (lf 950363984375562252) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 882808891795603516) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923200854310916) (lf 139651063988320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738222026797) (lf 9150404810258172526636) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 1062972119015325738) (lf 1597603) (lf 1597603)) (node (lf 3211569) (lf 8560145027595900534826) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 86867861291036) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874249) (lf 954863182198439990) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 765699906978791436) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394254614662) (lf 107212987695134) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403519221927) (lf 116554675683356) (lf 131403519221927) (lf 131403519221927)) (node (lf 696403) (lf 1117002666804510792) (lf 696403) (lf 696403)) (node (lf 16712130791) (lf 1071944681774759950) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080612379) (lf 1116999922454822970) (lf 2080612379) (lf 2080612379)) (node (lf 34638307680295) (lf 9371720700947792756776) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810643) (lf 1044957718626762766) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 8560054952304818077732) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 9371657641756916432920) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 1144008871808335916) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443613413) (lf 1044957721847988286) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 8560172059089269456956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 107212584484888) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 900814488306286620) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769540) (lf 954865381221597242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 7674584201973245181964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226124) (lf 878304193461829676) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8781505959783715651726) (lf 774706003769131038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002017000365523092) (lf 1117009263874277460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 765699907515662356) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038557708) (lf 136352529055808) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2039991) (lf 9371783751342576058408) (lf 2039991) (lf 2039991)) (node (lf 6510321693) (lf 127558315409512) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 8707718976887310499876) (lf 3391773) (lf 3391773))) (node (node (lf 10920688686960707141640) (lf 774702705234247704) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823216607263) (lf 954857685445673004) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911015) (lf 792721504474628104) (lf 16040911015) (lf 16040911015)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 783709904489005080) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866543) (lf 9372062976718496792620) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500754985) (lf 6493992579054663139336) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900803497552822404) (lf 878301993096364056) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1116987273641295900) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443753096) (lf 900822186498523194) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960209) (lf 6272640659568023879692) (lf 16040960209) (lf 16040960209))) (node (node (lf 3422773267) (lf 900814494413422636) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622125) (lf 783713200876404766) (lf 35737416622125) (lf 35737416622125)) (node (lf 581655) (lf 1004380791356112904) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 8560136008302017871892) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777367054) (lf 109964249792584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2039977) (lf 92365419708456) (lf 2039977) (lf 2039977)) (node (lf 794719) (lf 950352990869733412) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 8560054953404329705510) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 83567984508952) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 8560054936911655288840) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 94568939094044) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 1116992771199516700) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 109956263641152) (lf 61028197556239) (lf 61028197556239)) (node (lf 7852679219) (lf 6936768482219049484300) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 107214061436974) (lf 3691192343) (lf 3691192343)) (node (lf 63225878470707) (lf 927828389891932190) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002143725928598) (lf 1004384090159480844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 137454792966332) (lf 846770199171924010) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 1351843) (lf 1144027568137027662) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550600218) (lf 7379481350381815316524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 950356289807319082) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 6936768498711723900970) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 954846690329395224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 900819985864589366) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 136352529055772) (lf 5301723147) (lf 5301723147)) (node (lf 61027123585039) (lf 139646432968732) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412365) (lf 1117009263874179136) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 7674701295563557027852) (lf 2040053) (lf 2040053))) (node (node (lf 1261056275853246472) (lf 102265520652346) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16443138213) (lf 9372062969021915398174) (lf 16443138213) (lf 16443138213)) (node (lf 14564270233) (lf 1071979316256817164) (lf 14564270233) (lf 14564270233)) (node (lf 3162371) (lf 1098981673909780540) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 837753097467166744) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423172670715281452) (lf 7600896322462261133356) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7047258181) (lf 1004406082808283184) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 7674692308155511570480) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 837761893560287260) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 9150512902146787754038) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718443) (lf 882793497290637324) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739465) (lf 774711505823563816) (lf 1006739465) (lf 1006739465)) (node (lf 96218744414351) (lf 6346436652957855711262) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 116554675683404) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 7674593210272011567118) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 10939367488) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503480342) (lf 819747495453573160) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826971) (lf 950352989795991572) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 8560081973902582349860) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 7600815246673852039192) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 9150485875051465343020) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369543845) (lf 6493884492663606050824) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 8781587031169715273788) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 819738700165857304) (lf 11342766217) (lf 11342766217)) (node (lf 140200551833759) (lf 9150404811357684154414) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282128667113555558440) (lf 8707601867903835865096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 927848735823216664) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 95661806960668) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772278987) (lf 102261024456762) (lf 15772278987) (lf 15772278987)) (node (lf 16040730801) (lf 7674593209172499939340) (lf 16040730801) (lf 16040730801))) (node (node (lf 46731190542357) (lf 954870334929666092) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477615) (lf 9371729702649489375262) (lf 4362477615) (lf 4362477615)) (node (lf 1827033) (lf 950352988990685192) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 846766900637040676) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104918) (lf 116559171977292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 7674638259462424887334) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 1116976278525181976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663171) (lf 954858784957300782) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8560081958509419560968) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167620109) (lf 107214866432028) (lf 5167620109) (lf 5167620109)) (node (lf 34637904994319) (lf 102259682131996) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 1117002666804314176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 8560081960708442816524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175943) (lf 1144021519413788718) (lf 3691175943) (lf 3691175943)) (node (lf 11289920815357025861650) (lf 1144001175226941470) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 1004392886252634124) (lf 8120901717) (lf 8120901717)) (node (lf 8523735103) (lf 1071950180540858410) (lf 8523735103) (lf 8523735103))) (node (node (lf 1351717) (lf 1144030862041055267) (lf 1351717) (lf 1351717)) (node (lf 7010609527555859234970) (lf 783720899605282860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 1004406082405629994) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 6936777505910978658346) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 1143997876692320280) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512007) (lf 100062001102902) (lf 13490512007) (lf 13490512007)) (node (lf 1639370194458083372) (lf 8707908112678497615880) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 5301985295) (lf 878297595452440606) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 1144024264971190300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 1144050653250650176) (lf 6510223439) (lf 6510223439)) (node (lf 2007253) (lf 8560226075896518934540) (lf 2007253) (lf 2007253))) (node (node (lf 88520954912905) (lf 107214866579514) (lf 88520954912905) (lf 88520954912905)) (node (lf 1351829) (lf 774711499179786280) (lf 1351829) (lf 1351829)) (node (lf 761883) (lf 1004392886386851854) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 7674593222366639472676) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952419553314) (lf 83569326391320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548475) (lf 9371783753541599313964) (lf 1548475) (lf 1548475)) (node (lf 7852564549) (lf 1071979318672736304) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 9002857881465015205936) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 927833887449874460) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 9371900852629469298742) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 1098966279404814348) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 107213658521640) (lf 5435940873) (lf 5435940873)) (node (lf 131403384971407) (lf 9371702681051725103134) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 139646433230924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131113) (lf 6936768483318561112078) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550627467) (lf 116559171977280) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 819747497601056808) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 122606956314666) (lf 2056395) (lf 2056395)) (node (lf 3293461) (lf 7010609514903689986084) (lf 3293461) (lf 3293461))) (node (node (lf 26940786663433) (lf 6420241640352802766872) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705591) (lf 94564443062316) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274535) (lf 8559919828922833928200) (lf 7047274535) (lf 7047274535)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 837753097870065688) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019321196298398) (lf 9371783754641110941742) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16712016103) (lf 7010510420318724866056) (lf 16712016103) (lf 16712016103))) (node (node (lf 80396297311661228071944203) (lf 107212585041944) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488486564) (lf 1116988373152940060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 927843784262795322) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638077617) (lf 6567806579146423091212) (lf 15638077617) (lf 15638077617))) (node (node (lf 10182981046450943836164) (lf 1116999921515298860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477609) (lf 9150404802561591132190) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 1004406080123928584) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 1044925284241702948) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805821592) (lf 136350381572172) (lf 10805821592) (lf 10805821592)) (node (lf 33539064487979) (lf 927833888658145320) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 7674692302657953431590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3260771) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681079912863791333380) (lf 1144009971320225838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 7674692286165279014920) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 109964249595932) (lf 94567463469188) (lf 94567463469188)) (node (lf 25841409253391) (lf 1116994970222805020) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 6443073600) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675403390463279188) (lf 6936777489418304241676) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671546515) (lf 954863187500105782) (lf 10671546515) (lf 10671546515)) (node (lf 16308986035) (lf 86867861667870) (lf 16308986035) (lf 16308986035)) (node (lf 6510288921) (lf 1004399483322499084) (lf 6510288921) (lf 6510288921)) (node (lf 1148555360443547838) (lf 1062946279820984368) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348923201055662114) (lf 136350381572192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224218816401005428890) (lf 7379517379178834346028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925315) (lf 950373881993625642) (lf 1925315) (lf 1925315)) (node (lf 3440943) (lf 8560136020396645777450) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 86865713807388) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 900819987475267638) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941677) (lf 6493920523659648335884) (lf 1941677) (lf 1941677))) (node (node (lf 113810124955783) (lf 107212987531294) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221931) (lf 139646433067036) (lf 131403519221931) (lf 131403519221931)) (node (lf 6510223433) (lf 954873078608461896) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 738678309348737038) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 102265520914490) (lf 14563942553) (lf 14563942553)) (node (lf 16443220133) (lf 7822194198753371848744) (lf 16443220133) (lf 16443220133)) (node (lf 1007643) (lf 1004400582968360974) (lf 1007643) (lf 1007643)) (node (lf 3326211) (lf 6936741473815424745508) (lf 3326211) (lf 3326211))) (node (node (lf 127005875314855) (lf 711652308303462424) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 954857684640202796) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443580645) (lf 1062972120223285308) (lf 16443580645) (lf 16443580645)) (node (lf 3244349) (lf 8707718990081450033212) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2751668233) (lf 3359103) (lf 2751668233) (lf 2751668233)) (node (lf 97318390292645) (lf 783720896249823260) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 900822184887844922) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040714415) (lf 6567779557548658819084) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219405) (lf 783720904101576748) (lf 5436219405) (lf 5436219405)) (node (lf 131404458745999) (lf 774706001621647390) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117540287063797563540) (lf 1117005965339394126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114393) (lf 8560136005003482988558) (lf 16712114393) (lf 16712114393))) (node (node (lf 10478164998020038606868) (lf 136347495432227) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076653868811560468630) (lf 7600896320263237877800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 122608298491966) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 8707709969688055742500) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128485) (lf 7379472332187444281368) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638307647519) (lf 927836087681400876) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 11879653513) (lf 837753100017549336) (lf 11879653513) (lf 11879653513)) (node (lf 4362592317) (lf 954858784151830574) (lf 4362592317) (lf 4362592317)) (node (lf 15638241481) (lf 6494019600652427411464) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 1144021517937393688) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 900819985864507420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9371900854828492554298) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723101360) (lf 8560054939110678544396) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14295441557) (lf 95661806960675) (lf 14295441557) (lf 14295441557)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 2023647) (lf 936823495659749384) (lf 2023647) (lf 2023647)) (node (lf 15906611389) (lf 792724804620124198) (lf 15906611389) (lf 15906611389))) (node (node (lf 303139) (lf 954876383787122766) (lf 303139) (lf 303139)) (node (lf 67624059232299) (lf 1144006672785342504) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 1004399485067329574) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 8560145025396877279270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 1116976278525280280) (lf 129205167055019) (lf 129205167055019)) (node (lf 954873085387358340) (lf 837769591349788726) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943787) (lf 7674701293364533772296) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 116561319460892) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026049810447) (lf 113254932676636) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 113256140750912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 8560136003903971360780) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261021641035644936) (lf 1116992774085738550) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466533) (lf 9150539910550412492830) (lf 1466533) (lf 1466533)) (node (lf 14564368585) (lf 1004407179904008204) (lf 14564368585) (lf 14564368585)) (node (lf 8523817057) (lf 936852087324147772) (lf 8523817057) (lf 8523817057))) (node (node (lf 11611218085) (lf 1144050657881211000) (lf 11611218085) (lf 11611218085)) (node (lf 35738222026781) (lf 9371765739143089799212) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1071972721200316458) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 8707718980185845383210) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 1116979577059786780) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 100062001201206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503584176538450182190) (lf 792721504743063564) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 927837190347636870) (lf 1116982328389730334) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015240155279) (lf 1117009263874179100) (lf 105015240155279) (lf 105015240155279)) (node (lf 1745107) (lf 1144024264971386952) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 6125057700878335901710) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 1144016570873266234) (lf 1946378259) (lf 1946378259)) (node (lf 11437260579116744491030) (lf 783718698434543656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 1062972117136277518) (lf 1810635) (lf 1810635)) (node (lf 3358987) (lf 8707628904894762926116) (lf 3358987) (lf 3358987))) (node (node (lf 8486322024707362447522) (lf 6346436649659320827928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211759) (lf 900814488574951468) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676933) (lf 1062972120357503038) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 8707746011679214305340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187370117) (lf 878288798956634136) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 94563100622876) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 102261024358458) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023082331226120) (lf 94562295316515) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 8781505959783715618958) (lf 9150359766565317345310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 729159) (lf 1144030862041153620) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 846764700808478740) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302559) (lf 139648916504640) (lf 1302559) (lf 1302559)) (node (lf 12282306713) (lf 900812289283194920) (lf 12282306713) (lf 12282306713)) (node (lf 6241820749) (lf 129757338665068) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8560226089090658467876) (lf 3440925) (lf 3440925))) (node (node (lf 10920940892388331929608) (lf 9150359763266782461976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 105015911309487) (lf 9150539918246993887276) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577781927) (lf 846764700003172360) (lf 16577781927) (lf 16577781927)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 9150368770466037219352) (lf 11879653543) (lf 11879653543)) (node (lf 140200551866527) (lf 6863008546213539004462) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500509225) (lf 6936714436824497684488) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900812293645844612) (lf 89620398735384) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390243469) (lf 1144008871808172060) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 6494001588452941152268) (lf 16040960177) (lf 16040960177))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 7379481342685233922078) (lf 3288719405) (lf 3288719405)) (node (lf 974871) (lf 122606285029384) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 8560145015501272629268) (lf 2056435) (lf 2056435))) (node (node (lf 88521357582479) (lf 1117002671837872200) (lf 88521357582479) (lf 88521357582479)) (node (lf 2039961) (lf 1116985074618204200) (lf 2039961) (lf 2039961)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 8707628905994274553894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 927825091357048856) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 954858784151928878) (lf 614467) (lf 614467)) (node (lf 9150634525732254580904) (lf 8707628889501600137224) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1946263563) (lf 107213926793244) (lf 1946263563) (lf 1946263563)) (node (lf 34637904994343) (lf 1144014369366392860) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 927851479636181056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 7010555458514021908492) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 1116988376039227438) (lf 2080563219) (lf 2080563219)) (node (lf 11289668611578869858322) (lf 954849988058808350) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777753) (lf 87970326142988) (lf 1777753) (lf 1777753)) (node (lf 1126034063100707004) (lf 882798996190953514) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1368227) (lf 116559172075604) (lf 1368227) (lf 1368227)) (node (lf 105016045559979) (lf 783720898263105580) (lf 105016045559979) (lf 105016045559979)) (node (lf 1990885) (lf 1004399485335765034) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 7674638261661448142890) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 9150539907251877609496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302181895) (lf 100060658925622) (lf 5302181895) (lf 5302181895)) (node (lf 1639370194860933164) (lf 8707800026287440527368) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3154239495) (lf 139651063988252) (lf 3154239495) (lf 3154239495)) (node (lf 91276186993368266130636814) (lf 927851479636181020) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465229) (lf 1144030862041055296) (lf 5436465229) (lf 5436465229)) (node (lf 16712114389) (lf 8560145011103226118156) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 107214866481210) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548453) (lf 6420241649148895789096) (lf 1548453) (lf 1548453)) (node (lf 16711884953) (lf 1099000914021089292) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 1071971071261786192) (lf 3187075) (lf 3187075))) (node (node (lf 30239321546759) (lf 83567178907672) (lf 30239321546759) (lf 30239321546759)) (node (lf 1423171021246398492) (lf 7822257251347178405932) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 7047258149) (lf 1004407182319927344) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 8560136023695180660784) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 92363272028188) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035271) (lf 9371873831031705026614) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943823) (lf 936836692819181580) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288457229) (lf 878296496611885096) (lf 3288457229) (lf 3288457229)) (node (lf 131403384971431) (lf 6862945487022662680606) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 1117009263874179148) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 8707610878401625505806) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 13086851136) (lf 10671579275) (lf 10671579275)) (node (lf 12819292339) (lf 7379517376979811090472) (lf 12819292339) (lf 12819292339)) (node (lf 1728715) (lf 122606553661476) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 8707655926492527198244) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663461) (lf 756688306724732952) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956063) (lf 9371846803936382615596) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074085041038983332) (lf 6936606350433440595976) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 8707908141265799938108) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 819738701508034584) (lf 15637749927) (lf 15637749927)) (node (lf 140200551768223) (lf 837765192497971246) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 954852741401444376) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 900815587817930780) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1116994970222952506) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709713) (lf 8560036924712169029644) (lf 15906709713) (lf 15906709713))) (node (node (lf 46731190509573) (lf 94568939520044) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416605737) (lf 6863008537417445982238) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777863) (lf 1004396184519131144) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 855774099891798052) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104910) (lf 116561319460940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638710399027) (lf 92365419806760) (lf 34638710399027) (lf 34638710399027)) (node (lf 2089183) (lf 1004407181514620964) (lf 2089183) (lf 2089183)) (node (lf 3178789) (lf 8560081975002093977638) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1143997876692058136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613893) (lf 9150539919346505515054) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 7674647250169005228040) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167751181) (lf 10939269148) (lf 5167751181) (lf 5167751181)) (node (lf 61027123601455) (lf 927843783054671900) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 1144024264971190336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 100066497396790) (lf 10268893331) (lf 10268893331)) (node (lf 12550856883) (lf 9150485867354883948574) (lf 12550856883) (lf 12550856883)) (node (lf 5973385241) (lf 950352989259120652) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 1098971778305130538) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 24741763391493) (lf 1144030864524427348) (lf 24741763391493) (lf 24741763391493)) (node (lf 9224227824150620029098) (lf 9150368781461153497132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 950363986388828202) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 7010609518202224869418) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9372062965723380514840) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 1116992771199598646) (lf 15503843527) (lf 15503843527)) (node (lf 1941739) (lf 720654015100207116) (lf 1941739) (lf 1941739))) (node (node (lf 43433863667727) (lf 878304192522305566) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 116553870311452) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 954873077803089992) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 927848738104918074) (lf 10805780629) (lf 10805780629)) (node (lf 2007205) (lf 7379472340983537303592) (lf 2007205) (lf 2007205)) (node (lf 1007699) (lf 1004393985898496014) (lf 1007699) (lf 1007699)) (node (lf 3285391) (lf 8560036937906308562980) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 1116976278524887064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685107373) (lf 900814488306450476) (lf 12685107373) (lf 12685107373)) (node (lf 7852564517) (lf 1004407183125233724) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 8781587024572645507120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 92365419511836) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1116992771199860790) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219407) (lf 92369916264488) (lf 5436219407) (lf 5436219407)) (node (lf 105015105872015) (lf 6420241643651337650206) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 1144050653250650188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 7010609502809062080526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537050976269) (lf 116561319460928) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577388711) (lf 837761893963087912) (lf 16577388711) (lf 16577388711)) (node (lf 1663131) (lf 122607358967856) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 7231970443788607258660) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128487) (lf 6715389545532692463640) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576082975) (lf 1116987273641558060) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927751) (lf 8781280757807751200776) (lf 7449927751) (lf 7449927751)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 11342749833) (lf 7379535382582227583000) (lf 11342749833) (lf 11342749833)) (node (lf 1144019321196232862) (lf 900815587818078254) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257865) (lf 7674593206973476683784) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 1116982327987077144) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1144009971319816220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9150512904345811009594) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723298000) (lf 6936741460621285212172) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981046451145187332) (lf 1144008874291871788) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11215908654132681343016) (lf 9371765731446508404766) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2023635) (lf 1004407179635572744) (lf 2023635) (lf 2023635)) (node (lf 16846266557) (lf 1062939682751217700) (lf 16846266557) (lf 16846266557))) (node (node (lf 1319070) (lf 136352529055820) (lf 1319070) (lf 1319070)) (node (lf 33539064487963) (lf 954855486422417448) (lf 33539064487963) (lf 33539064487963)) (node (lf 876645) (lf 1071979317867429924) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 8560136018197622521894) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 9371846792941266337816) (lf 129204361732267) (lf 129204361732267)) (node (lf 97926681115941660810297348) (lf 9372062977818008420398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 8560136001704948105224) (lf 16846266603) (lf 16846266603))) (node (node (lf 9463480452) (lf 13086851100) (lf 9463480452) (lf 9463480452)) (node (lf 61026049810471) (lf 1144016568389681180) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 136347495530560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675405039932047444) (lf 7010609501709550452748) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10671546503) (lf 954870335600754742) (lf 10671546503) (lf 10671546503)) (node (lf 133603213631667) (lf 1116979577060163614) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901705) (lf 950362884863918092) (lf 8120901705) (lf 8120901705)) (node (lf 1148555359906676926) (lf 846774597218435122) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274378863047984037892) (lf 136352529055840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 7822239236948668891180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1044951123436044330) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 8707709972986590625834) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 900806791724777500) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 738678309214519308) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198828687) (lf 954870333990141982) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155303) (lf 113256140750876) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448521) (lf 9150539933640156676168) (lf 14027448521) (lf 14027448521)) (node (lf 16712130803) (lf 846764700405825550) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969714099905612644488) (lf 107214866743354) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098981675118133396) (lf 774711501327269928) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608356753915930) (lf 1004406080526581774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 711652310450946072) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244527) (lf 94564442964012) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241477) (lf 1071979319478042684) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 8781505966376422457404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899151881) (lf 3383707) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 819749693805658140) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 102259682181178) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485263) (lf 6936714439023520940044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219401) (lf 878297596391964716) (lf 5436219401) (lf 5436219401)) (node (lf 8781505959783715651750) (lf 7379472335485979164702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 1144027563506270286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712016089) (lf 8707709957593427836942) (lf 16712016089) (lf 16712016089))) (node (node (lf 10478164998020038606860) (lf 136350381572160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499305) (lf 837761896110571560) (lf 1499305) (lf 1499305)) (node (lf 6510321749) (lf 122608701145156) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 8781496945983028166692) (lf 3522841) (lf 3522841))) (node (node (lf 57727112224777) (lf 7600833261072361553944) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672815) (lf 9150512896649229615148) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577798375) (lf 738678308946083848) (lf 16577798375) (lf 16577798375)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9150422813661565763608) (lf 15637815465) (lf 15637815465)) (node (lf 4362592305) (lf 95663954591790) (lf 4362592305) (lf 4362592305)) (node (lf 15638241449) (lf 6936741458422261956616) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 100060658843676) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1116994970223116346) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857454665904) (lf 8707628891700623392780) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 954846693886673028) (lf 95668450885678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318457409704) (lf 9371783745845017919518) (lf 97318457409704) (lf 97318457409704)) (node (lf 1826967) (lf 1004417075240370184) (lf 1826967) (lf 1826967)) (node (lf 137455329968348) (lf 846768000148668454) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 319523) (lf 113262784675918) (lf 319523) (lf 319523)) (node (lf 34638576115755) (lf 9372062974519473537064) (lf 34638576115755) (lf 34638576115755)) (node (lf 942187) (lf 1004406082137194534) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 8707718977986822127654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1143997876692156440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026930679425286276) (lf 837769592691966006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 8560145008904202862600) (lf 16846250155) (lf 16846250155))) (node (node (lf 11543879812) (lf 10939531292) (lf 11543879812) (lf 11543879812)) (node (lf 34637770711055) (lf 116553870213148) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 1117005965339246656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007283) (lf 8707709956493916209164) (lf 2007283) (lf 2007283))) (node (node (lf 10330573011789929414664) (lf 1116999922186387510) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466517) (lf 9371900839435329765406) (lf 1466517) (lf 1466517)) (node (lf 16711885013) (lf 1004410478438940684) (lf 16711885013) (lf 16711885013)) (node (lf 8523817025) (lf 1044938478381236284) (lf 8523817025) (lf 8523817025))) (node (node (lf 11611185285) (lf 756688302966538264) (lf 11611185285) (lf 11611185285)) (node (lf 33539064438813) (lf 837764092986343468) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1071979318270083114) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 8707908131370195288106) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 1144001175226662940) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135164195684672269221896) (lf 1116992771199696950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13503516619794991923246) (lf 801728703997820940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837191354310794) (lf 1116999920575774750) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458762415) (lf 136347495694364) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 6936714440123032567822) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946378251) (lf 1144021520219095098) (lf 1946378251) (lf 1946378251)) (node (lf 11437512784544503578662) (lf 783718700582027304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 1071979316391034894) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 8781415881189735350308) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 756688304577249304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211743) (lf 7600959372857044434988) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 720652915320127496) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 8781532987974186729532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261111941) (lf 774708756306296856) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125925) (lf 927836086473162780) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 1116994970222854202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773255855) (lf 8707601870102859120652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1225023082331209736) (lf 94568939257900) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 974937) (lf 9372062998708729348180) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 1098966279941685268) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960965571011592206) (lf 139651063988288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711606441) (lf 92364077531176) (lf 16711606441) (lf 16711606441)) (node (lf 6241820701) (lf 130856850292846) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 8707908128071660404772) (lf 3473693) (lf 3473693))) (node (node (lf 97318121824421) (lf 9371720692151699734552) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 9371900847131911159852) (lf 105015911309471) (lf 105015911309471)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 6863008534118911098904) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015642808479) (lf 819750793988456494) (lf 105015642808479) (lf 105015642808479)) (node (lf 13282196222757368004680) (lf 7674584199774221926408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900812294652502150) (lf 107212584779800) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577765) (lf 819750793317302300) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 927843783054819386) (lf 5302231115) (lf 5302231115)) (node (lf 16040927441) (lf 6936723446222775697420) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 107213927055404) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 783713203023888414) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038938879508502) (lf 1004392885984198664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 765702107344224292) (lf 2056427) (lf 2056427))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711491737) (lf 1144006672785080360) (lf 16711491737) (lf 16711491737)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 6936768496512700645414) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 954846689523925016) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 95663954690094) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 6936768480020026228744) (lf 1925227) (lf 1925227))) (node (node (lf 1946263557) (lf 100066497314844) (lf 1946263557) (lf 1946263557)) (node (lf 26941189316623) (lf 102258876825628) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 954873077803057216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 7231916387398939181068) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 1116999921649516590) (lf 2080563207) (lf 2080563207)) (node (lf 11289920815357227327522) (lf 86867861569566) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288981) (lf 116009215295500) (lf 6510288981) (lf 6510288981)) (node (lf 134156258083004) (lf 1044928582776586282) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1400995) (lf 116561319559252) (lf 1400995) (lf 1400995)) (node (lf 103916399648939) (lf 7600842279266732589100) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 950357389318963242) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 8560081977201117233194) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 927841584031465526) (lf 13893181639) (lf 13893181639)) (node (lf 13429720636300764741676) (lf 8781587002582412951560) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3154370575) (lf 774708756708950046) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 109957605818396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 136347495694400) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547861) (lf 8707718963693170966540) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780631) (lf 900822190994817082) (lf 10805780631) (lf 10805780631)) (node (lf 1548437) (lf 6715389554328785485864) (lf 1548437) (lf 1548437)) (node (lf 1117012018828214424) (lf 1004384090293698574) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847))) (node (node (lf 30239724199943) (lf 900803493189877784) (lf 30239724199943) (lf 30239724199943)) (node (lf 1423172670715166748) (lf 837764095133827116) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 7315693637) (lf 1044957720908464176) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 8707709976285125509168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 900812289282998300) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 954863183003811894) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 1044923083876270092) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435940877) (lf 92363272028195) (lf 5435940877) (lf 5435940877)) (node (lf 105015105904783) (lf 756691603112132638) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135043605) (lf 1144030862041055308) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968363702) (lf 8781397854696597929998) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12550660251) (lf 113254932676643) (lf 12550660251) (lf 12550660251)) (node (lf 12282388647) (lf 819747496258879528) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 122606687879206) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 9002803831672416895012) (lf 3178773) (lf 3178773))) (node (node (lf 22542605918217) (lf 9150341748868272947224) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 927836086473424940) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7010393326728413020168) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 8781695117560772362300) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 9150404799263056248856) (lf 128104447402121) (lf 128104447402121)) (node (lf 860289795624386718) (lf 837765194645454894) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13282196222757367775272) (lf 6494001586253917896712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2885804043) (lf 954870333587488792) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 95662612267036) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1144016568389828666) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709681) (lf 8781397853597086302220) (lf 15906709681) (lf 15906709681))) (node (node (lf 10182728842672787832836) (lf 107213927219244) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288703017) (lf 819741997895434270) (lf 3288703017) (lf 3288703017)) (node (lf 2023641) (lf 1004399483054063624) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 882795697656070180) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 6443073571) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638710399019) (lf 1116985074618302504) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 7010609516003201613862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 7822320290746845429784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734412161093) (lf 9371900848231422787630) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 7010609499510527197192) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217805837) (lf 13086752796) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 954865381221548060) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967751) (lf 113254932774976) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675405039932162148) (lf 8781442889593360089100) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671562903) (lf 107214598045750) (lf 10671562903) (lf 10671562903)) (node (lf 16308953267) (lf 9371846796239801221150) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 1004396184787566604) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 846773497706807344) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 55528357437477) (lf 1144030862041055299) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224227824150620029082) (lf 9371729710346070769708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1004407181917274154) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 7231970447087142141994) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 756691601501437980) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1144014369366474806) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 6936615359831718608908) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911371) (lf 107212987432990) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 6443073564) (lf 105015240155307) (lf 105015240155307)) (node (lf 5436448841) (lf 109957605851208) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 9002947933666353479692) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780617) (lf 954865386523361338) (lf 10805780617) (lf 10805780617)) (node (lf 2007189) (lf 774711499985092648) (lf 2007189) (lf 2007189)) (node (lf 1007691) (lf 950352989393338382) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 6494019616045590200356) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 1143997876691763224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548461) (lf 94563100786732) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 1044957721713770556) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 7674701321951836094524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 1116985074618007580) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 1144014369366736950) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718415) (lf 6272631652368769122316) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288440841) (lf 107213658783784) (lf 3288440841) (lf 3288440841)) (node (lf 131404458746023) (lf 6715389548831227346974) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470204565) (lf 9150539936938691559502) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130793) (lf 7231970431693979353102) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478020865789331144716) (lf 10939531328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642742935) (lf 7379535391378320605224) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056347) (lf 122607493185586) (lf 2056347) (lf 2056347)) (node (lf 3408153) (lf 7674692301558441803812) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 6862963498122637312024) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705583) (lf 1144008871808434220) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449927719) (lf 6936615357632695353352) (lf 7449927719) (lf 7449927719)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 837753098675372056) (lf 15637749925) (lf 15637749925)) (node (lf 1144019320927797406) (lf 95662612414510) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638257833) (lf 8560036922513145774088) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 1116999920173121560) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 837769590141796380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 954865382027067450) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723297968) (lf 7010528436916257636364) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10268876947) (lf 1144021519279570988) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 837756396404949022) (lf 11879702701) (lf 11879702701)) (node (lf 1728663) (lf 936823494854443016) (lf 1728663) (lf 1728663)) (node (lf 16443613405) (lf 1071946882005975076) (lf 16443613405) (lf 16443613405))) (node (node (lf 10805821592) (lf 139648916504652) (lf 10805821592) (lf 10805821592)) (node (lf 67624059232307) (lf 9371900844932887904296) (lf 67624059232307) (lf 67624059232307)) (node (lf 942181) (lf 950352991003951142) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 8707709970787567370278) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 954846689524023320) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115943859833552900) (lf 837769590544482358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 8707709954294892953608) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 113262784528412) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637770743823) (lf 109955995140124) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 139646433067072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 7231970430594467725324) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282224791) (lf 100066497658934) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 9150512888952648220702) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 1004406080392364044) (lf 5973286937) (lf 5973286937)) (node (lf 1148553160883421374) (lf 855787294031331388) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10773348921001831055364) (lf 139648916504672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1548349) (lf 819749696624312364) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1062965521945559082) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 8781496949281563050026) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898317) (lf 954849988058529820) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 747685508469276684) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 89620801650718) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 1117005965339246620) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027440328) (lf 9371900862525073948744) (lf 14027440328) (lf 14027440328)) (node (lf 17114800375) (lf 936836692953399310) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1116994973108994106) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 9150359772062875484200) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1004407180038225934) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 7674611236765148987428) (lf 3514795) (lf 3514795))) (node (node (lf 127005875298439) (lf 9150296712871999160344) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244511) (lf 1116987273641459756) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241445) (lf 1004417078864248894) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 7674728343549600366652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899282953) (lf 3473791) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577771) (lf 94562295316508) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 927843783054721082) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773485231) (lf 7010501415318493364236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080049508360) (lf 837764099630121004) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8781442908838841073806) (lf 7822194193255813709854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 9372062995410194464846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 8781496933888400261134) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127663780156267462668) (lf 136347495456832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1499289) (lf 9150422822457658785832) (lf 1499289) (lf 1499289)) (node (lf 6510321741) (lf 122609506451536) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 9002857874867945439268) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128457) (lf 7822194189957278826520) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672799) (lf 9371873825534146887724) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257831) (lf 765699906710355976) (lf 15638257831) (lf 15638257831)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 9371783742546483036184) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362575921) (lf 1116988373153087534) (lf 4362575921) (lf 4362575921)) (node (lf 16712016073) (lf 7010528434717234380808) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476885643) (lf 92369915805724) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 927841584031383580) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 1144016568389992506) (lf 1695823) (lf 1695823)) (node (lf 129757943038128) (lf 8781415867995595816972) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1237015) (lf 107214061174830) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 900806791725056030) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 1044957718224109576) (lf 2023623) (lf 2023623)) (node (lf 137455329968316) (lf 792727003643379754) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 352291) (lf 1117005968225271886) (lf 352291) (lf 352291)) (node (lf 94902964506261946789871642) (lf 6862972516317008347180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 1004407181648838694) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 8560226090190170095654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810658) (lf 927825092565123096) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670170696942895236) (lf 9150422830154240180278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 8707718961494147710984) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 13087014940) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 6442975260) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 1144027563506122816) (lf 1712209) (lf 1712209)) (node (lf 16712114405) (lf 8781496932788888633356) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261056275853262868) (lf 1144014371850010678) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 2007219) (lf 1116979577060327454) (lf 2007219) (lf 2007219)) (node (lf 14564368537) (lf 1044957718492545036) (lf 14564368537) (lf 14564368537)) (node (lf 8523620417) (lf 1062952876890751036) (lf 8523620417) (lf 8523620417))) (node (node (lf 8412490009117514285188) (lf 774702701744455704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221912093) (lf 7379535393577343860780) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 1098994318964588586) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 7010609521500759752752) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 774711497837576220) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 1144014369366573110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503584176538449985582) (lf 846764700271607820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837191354310790) (lf 1144003926154002462) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221903) (lf 139646433230876) (lf 131403519221903) (lf 131403519221903)) (node (lf 1990867) (lf 954876376337989708) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 6494001589552452780046) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 109962102112320) (lf 3959660571) (lf 3959660571)) (node (lf 11437512784544503578646) (lf 9150368779262130241576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 1099000914155307022) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 6936768495413189017636) (lf 3375377) (lf 3375377))) (node (node (lf 8486322021408760414342) (lf 7379454317788934766616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 6051162634893771505672) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 8560226102284798001212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884139) (lf 954857684640038940) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 1144016568389730362) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9372022478413690945710) (lf 8781388846397831544844) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 94562496806956) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 6715398556030482104350) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 1144050653250650208) (lf 729111) (lf 729111)) (node (lf 8255332411) (lf 6494001592850987663380) (lf 8255332411) (lf 8255332411))) (node (node (lf 10551960982613777399830) (lf 109964249628744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711606425) (lf 927833887450071080) (lf 16711606425) (lf 16711606425)) (node (lf 6241755165) (lf 134155385176180) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 6494019617145101828134) (lf 3490077) (lf 3490077))) (node (node (lf 11342766245) (lf 783709902341521432) (lf 11342766245) (lf 11342766245)) (node (lf 140200551866551) (lf 1116987273641721900) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p29070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38840cf81e31c5a41443d387a90e8e1d2c3cd87c1039607348108359001237c471d80590b3a18bc1958e4707160e4c1798e3305162e7a02cce2d20ca41443d4874b0f82002c01e8e0900b209e45cf40599c2a16f40f1800b1c42067c01e8e09042e390c2f590510f4e1d1c3cd81cb06b238ec8108df1039a0164426834105e6391c32e849f078a0362828ce150b7a085c72185eb001600f47048e2120b2078c828819f045608a42ce8007001a0734141832a8783067c3cc87a5039a001c11643418682022c005803d1c1238840cf905907821e6c3a387a7045241461c990508783022c82f83c1001600f47048e151c42067c82c85bd03c6072c810835706b237c471d80cf05e6391c317822d0f4e1ea43a3874b109a1f0432d8729082609e61c58278a0bf385482f85bca0cb06ec2de43c18b7a06ec1e050638e120eca145c5bd042e00f4145869ea0c318bc72343c19c2a16f41e0905f8bd6085c72143c18116002c710819f20b200f4704905f071608a43d387470f3638542de81e3204237c404a834b1be641446f4800b1c42067c01e83c11c51417e005803d1c122e7a3a1c74300212e7e0058e21007a38a41a2833b1c662e7c716505b85c601a412085ab03c137f615683148d3305a41d7400b8d3218ec00546998b7a085c01e800b0c721a62005c3451c66002c19d8e2d071a38ec2de81bb071600f471481a3047e090c173883381321d366f880e51bd1002e00583408e8b38cc325c41907850f160c38dfc8017002c13cc5bd03fe38540ce834d069639246f986a302020caa005c5bd03c607fc70a82171c8617ac3df87470f3641743de8745108620e482c803d1c52068c00582a7055237c4723809d0c76090413e827b1c8a37a42df860b089e192c249876b1c81002e82d85bd03fe38543df87470f3606740f182171c8617ac0e6805d1be20274005905d0f861d3441987bd0e8a210c3e8905903461704351859f0c4e090413c827d04f638cc7228de9078a02ac325505d833a0a740e581cd06b2017471d82e71be1416e1a68e48a0b3091c1a28e33007a38a41258e2104c637a404c871b809e02ea04bc71b0e2a025a82bc4e309ce412c72044378846172c2738436a0ab14ec27a5051868a38ca2dec3451c660d3472485bd0062013c6f480571c82014c8288df2a0a721b43de505189ce172c0b69051209e04041a050518d460d023acc7590ee916f61a2834d0b7a1c7a827c6b3022640f63a8885e8b7b0d2c6f983451c660d3472481a30bba06fc13e833b1c4240f4716819f07261a8c080832b0b7a1f0443087a8a09b18a42f486450b3e210c436882c8e4f0bbc71d471f8e3e1574393504b884e1102824c7e7208f214c42e50458c8a0c548208844a08701a40ee504190de1ee281fc1d903b600742d58244a07b388401e8e291c120a8481e80691be10f0620f83c0a07b388401e8e2903460a7470482a303ba17e472347558eaa212281dc86d0f3140e63cc87451086191281bc1cd00ba37c2815c74b0f3940a68158e208c6f18ac11546358c6a18dc2b845bd848e00f42de8e28a047107c18a45bd83fa08ac6f4862b051a39120fec08d049a08a201ec03d0b7906f60fe81a3059a408c0df85a10b4606f2811c013002a07742d582408fcb040419242bd8562388414e82bf057a40a21e0c16d011a095c1e082290eba1f423b5c42700ae178c21e47518ea21daa3aec86d0f490a0e3cd886f0f7d06f60ee80b1803a090201ec03d1c82178c1438e45050638cc1428de904e638840de862b048e0d2c6f980b106830cec71640b1807205b4213808d033e0e4c080822f0f4a1d143b3811309c6110201ec2851bd209cc710808d050e3914315819f050638cc12385c7092600f47168393204608ba01ec03d08460d041a18df31c9205b427380b1086e1d7443087e48b7b08440d190351c8216f400a8031009e014c6f48df306760d341a28e2d1c9238cc0d081010d46139c0b681130ece1d143de832b07160e4c1c68e211c760b3c11e45bd842240d472081a3037e0d2c19d834d068a168c2de8df31c5a3924719810109ce068435186b310b21d143de832b07160e4c1c68e211c760b3c11f50358346015c2f181bea067211c818c8610f2140be2e4803f037140b631f80a1048540ae1d38e32a05337c47239027813a409631d8240a047191c3d2886d108540860cf805d0566073206fc8750f01037606e801d01bd407e02d85eb0399407633585ba973f092c1c98b9e8fe3215c3f84e099c2a38a414f8e209a7307b40f28e0888db162c806446388da118c29147139a7234ec29147118e261c442dd44838bd6073a23ec4830a1a11f280dc42709de177c220460d8b821bac306501990421846438880a8c1f18442c9860ea02f15f42758171202b2034433877aa02715e40b8859120231de44388820900f121c24b47578eae201a807c70904660f341d8500d888e12ea805c70f0e6940262c686e30e1e1ce417583b0a00f389c70882a51c5d401631d8244a0071e0443a876c875b1b8c20a43ab875a15bc1d550018c5619127ffc5e90c5e19727fec2f103c13fee7fd8ab107722a027fdc3bb077e2f1a7fcc58902b23fca327c64f0caa16ea7fbc16703153fd603f847e9fe70f747f8c12902fd3fbe2bb84d1092d025e04b809b0ae13fb60cf82b9071e08aa7f5c19b0369) (q (ReplayFast.packedGroup 6 0xac41c7822b0452166400381d0802f009400b80b4803f0f140058e0703360cfc72485cd067a37cc01f81b90f222184423878d10da1e9419c8e3300be37a407f801f1c2a073c0f4828a888317d42dd401f80be06a41b38337003e076416c82d5059a391c71d864b1c41073e6f480ff067a37cc19c83c50016381c0cd833f1c92173401f81b90f222184423878d10da1e6402f84410b4a073c2f5828b8516390a0e7c1a90016381c0cd85ad048a009404e83371be20d5c02e81ce8b5b002c703819b053a0b4481b45a59bd21e940058e070336388404685a5045a18ac3178e450d0a391a2d2ce2100160a7415a8e47063a1a1414c44419bd203fc19e8df3067238cc0b683c50016381c0cd833f1c92173401f81b90f26214c3b4879110c2211c3c6886d0f4a1e6402f862708821694710822d053a0ad4723863305320c722d2c6270016381c2e686390c8a3912220c5b30b46002c703803f0352066c003800d011a044c71084e309ce18ec7208e47088217bc00b81cf06ae0cda07fc33d1be60ce4719816d078a002c703819b067e39242e6803f03721e4c429876900be06a40f1821d040a0dd47218e15066e005c01680ff0226139c72084e30bd6002c703819b0b9a00fc0dc878f10de20ec21d844f0c19139613a8242878b017c19e8df3067e39241e2800b1c0e066c2e6803f03721e44430884705161bac72143c58d42002c703819b0b9a00fc0dc879310a62174357428b8016381c2e686890d1e414202fc1a90016381c0cd8d191a3a38a402f81e303ca07cc70a8e4306ce17dc0ef801d003e01bc036828b066e0cf419f85a50b621aa46f98e490e96148c01f85cd03721bd43ca8625103a113c23187e91c820aae21184e708690a2e714800b1c0e017c0f28e1503c60d9c0d481f31c8617dc0ef80691be2008c0ed829d03360e2c199833d06720cfc6f98e331c9200fc2e6828b04ba38840dc823b0f1a1e442dd886d10c217443d287d30e8a3912145c19b0492023c114808b8f5221843c881b880bf38a402f808b07160f1414e84e51c420a2c393800b1c0e17e42fb8e471c86171415544e59c52017c04583c5053a002c70382e1074e16b471d43c587160d9c0d4800b1c0e0a2c0ec81e1041a17e47218e470b8a0aac71083a7075238cc71d825d055a1392155c00b1c0e066c12482a30c5e08ac3d488610f2206ca145c38b0016381c009801d00d237c419c8e3305161e343c8886d10c21e943e982ab1c420a8404785bc8557002c703825d075238ec15587451c8a03946f482810165022e02f83671c5206a40058e0703360f1404586310e8e1d2c3e386a71c92173419c81b31c661e3c43787b920451f1e04581a906ce1d1c1228e210e960f1419b8339003e38cc0f0828b0bce17e43c68e4710da18bc42584e50cb638ec39484108e8f06a42d585b103c2007c19b46319c52017c0458367078a06a43188747003e01a419b8df1067216c4719874b05161e3443687a50f8e388417084e51c7518c6714805f01160d9c1e281a90016381c0cd85ab0bee1d2c72186310672171471081b31c6613943c68e3b10da0bb43d28df10f8f023c1e347479c52017c1b383c50c623884393c39b0016381c124836703520a2c3c6886d0f4a0f1c0478df11ffa0bb47238e3b0c9718bc7f646319c52017c1b383c50016381c1708e3b067216b6719825d09cb0a2c20c874681170d9c1e281a9003a00940458337067216b471981e105161e3443687a5078e38841718832878f002c703825d033608b42de862f071e1c9c72343c583520a741e2801d004a07842d68336878b0a740d483c503c2007c03483371be216c415083c6878b0a742d585f9048a391c1518e2080bf38a40d48e1500be0a741538e0905520a946f88e471c76027431d83a90489017e714805f10da1e34145839b867238ca145c00b1c0e0974145833f1c910e662ec800b1c0e00c4021803f1c8237cc21384ef08810a2e0cd85cd0365017e70a8e29063e06a40058e0703361e643d2833d06720cfc6f98e331c9200fc12e81b10f222184423864b078a388441e839b071e0e64145800b1c0e066c01f81b10f26214c42e85cd1a36345c82b822d0b32167431881cb039a1abc359805f0da213941af85550f8e21c440c50578016381c2e6819b000e02340e68de90b3617ac3598e4309ce1744720805120ad0a2e0058e070b9a38a412e828a878b002c703819b1c5238cc12e803f03621e4443088470b9a0f1431d863920a10f160058e07033638a4719825d007e06c43c888610fa641646f480e51be202741218245078a0a6a82cc00b1c0e066c714825d007e06c43c9885310ba1e4443088470b9a02641218245050241441758df100ba07342cd86b309ce02d40288e40a0a339147238b9f8c521912325c00b1c0e066c714825d1be600fc0d8879110c21f4c70a838b107a192c710483d8f4a1e6411582290b32001c0e6464b87160ea43258e3a8e8b0e2c0058e07033618dc71083a9074e1d1471d474b8016381c1238249048638823a3c78f10de1ee418a465d8f2221843e983c28b7b066c1248228878f091471043c585ce090c1408e3b048e09fc6f48e3302da10641e343418d1e390a145d0011c8909e603781de801716f40ff800a80b3218441e403d82d605a4017400b867638542de82171c8617ac005803d1c12) (ReplayFast.packedGroup 6 0x381c0028e3b053a066c16882cd05a637c470a8e4706b201742f783270506074204bc00b1c0e03fc04b85c90b8a06b61a08e4481ff001471d829d002e38b40058e070336166405e8e1506b206bc72382d305be06b47108df11c8a0e7402e81d10f3621bc3d3822901fd06be00b8e2d000a38ec3148e45035e0e3407f41af853a002c703819b017a38542cc80171c5a001471d83590c5e38841688df100ba07443cd886f0f7e167419340bd859a0b648308e20812f001471d829d002e38b40058e070336025c05e83591c2a0b3416c82d71c42391c6f8839d0bd2023c72182310f521a3c4308e450f22095414740bd817a391c16c8e150bd61a2472140bd8b36001471d829d002e38b40058e07033617bc70a82cd05ae38846f8839d011e08c43d488610f820c9a04bc0971c8a06b405e8e46835b001471d829d002e38b40058e0703360b4c16c82df1c4238546f881af06b201743d4902b03a102f604b8e45000a38ec14e80171c5a002c703819b035a21bc3d381af1c420b441668df11c2a01741ac80bd03a106be0cd839d04aa18da0d6c0051c760a74426801e812f0e643478e43012e03fe38c8e32817b1e743958861109e196a04bc0051c76005c716800b1c0e066c04b82511c420b441668df11c2a01741ac81e909060f140db4097802e38b40058e07000a38ec1c6829d033606e43c6886d0f321e9411585b31c423854168835901fe37c202fc1d1000e08c2002c29d0016381c0cd83c1012e38840028247049209541288253035e38a47228e331bd20b5416d82dd1c2a37c4723808f0c5e17bc05e82310f5221844188349002e38b40058e070336392402f86a30b3d02f60058e07012e388400282551c8a092471483c105aa385416e8e470bde18bc16d8df1011e01741298de904a238cc0d781ad048e0a7400b8e2d03361c6472486a300be167c41b87d50f421d4c0e883210021017e68c8d1d08463904028805e812f0f040058e07059e0b8471481e51c2900161e0800b1c0e066c00288610f5202f471481e51c2a0bbc17685b0800b005c716800b1c0e066c3c888310d52025c16a82dd1c2a391c31785ef000a392414787271c8900160cd86a3000a06e2147c00b1c0e066c14740978d521f043c883c10016381c0cd8e2903ca385417782ed1c8e37c42d687ad0faa212404b9050851f0d3c8178df2812f005c716800b1c0e066c68c8d1d0e8a392435181b9000600fc01d832b1be637a41c98e33051e025a3a2c00b1c0e066c393c39903711aa63e080171c5a002c703819b0b2e173472486a91be604041958393069238ca354c00b1c0e17341a78e488783002c703819b0782385416a82e105de0bb47148e211c8e37c412485ad0f5221843c886a08783002c70386a91c421c9c722825507811c9e3a287271c651d163548e210016381c12883c08e4f1c9c1e0c6a91c42002c70386a109ca1e346f8886d05e60f0472347278d52388400b8e2d0016381c0cd82491c520b6c16e8df11c8e18bc2f790210f321e6c436886f0f1a20bc38c8e490b9a1a8c0db8005800a167a354c0171c5a002c70381a7059e0ba47148e470bde41743cc886d0f1a1a8412f825d04c237a47198e45074a192a350c00b1c0e066c0d881b30062010c01f85cd1c8237cc80d8e488c9718e404c828104851926820878e8c63027c2b8462b859e18e411f40bd85ba41840058e0703360a7416d822d011e37c205cc0b9002a02f22d9c29d059a08a471040b18bf218ec05881e0878318bc1e045b19c8e37c42d6c62f0576023c11645a585ae17dc104904289cb0174159819b0b5a07342c98599036613942d245ad83361e643cd886d10de1e343d381b30b2a169604782b304590f0615a85ef0781022e04e808a8753160439042298016381c128819b0c9608a4723808f05be37c21d3c6290c9100962cc81d0802f00941968016812f013402fc0970175009600b800b1c0e0094722805f04d60954814405f8016381c1d3803f00bd0e9e0058e07067e39242e680170716066c0dc879110c21f4c2d28e21074e0ea47198e3b08360f0a2d2c79110c2211c0128e450016381c19f8e490b9a4002272c75d0f190e6e00980d6811b20743f4408b85a2090202fc33d1be5009600b838b00be009413b8e21051237a4046800b1c0e00ec123808a804b005c02f81a90016381c68e8025074e0ea431c8e331c760e6c1208099013a37a46f882690d0a391c80582c30e562eba1cdc017074e38cc1d4805f059a0b4c1cd8e14878b40ec3c6439b9c8e38ec0058e071a3a1a3c18c8e43201607a420d822f8e562e1a012c00b1c0e388401282510735009611780310026388400b838b00be06a40058e0703361a3c3428e431c8e0f14317878d10da1e94115829d056a0092117c339045d0f160058e07066f171415ec19b037108be02f80171c420e2c05e8de9011a002c703803b1c660944045c19b0d0a391c15e862f011608ba15ec00b1c0e17141a0428b889212020e7c1e91c29009670a820503b1007e395865a802f017c0d4800b1c0e0ce4719801704d209441358de91c42391404c863909c9005e0058e07067e39242e6833d1be600fc19c8e3300be06a40cd81b90f1a21b43cc87a5078a007c00b833706ae0d941b38e3b1c2a009471082750132139411e82bd0c760b447238df10bde03fe02e81d0804b))) (q (q (ReplayFast.packedGroup 6 0x20ce43a87c48cef19dc418481390ea204c28348318dba1b842dd482f8fc61f82402c8571009203603a814087531b2c1d44711821604fa1e1c58f080a3fda08dc11b09e90cd638883fb075e0ec419a83c28fd31934383871c8fcb14bc2698590836b136c0da47d38b0213d23c5c7e30f151f462b787208f8f1e141af87c390ce1f223e0c8230f7f219c3b847bd8db21eae36a85ba84532d2c1148b590e7e2d523d3c66f096908a61148b4a8b2b160c0b08591103e21d409083ed0b291e962c885978b2e1e023cec70d0e1616ea3a5c4df0e161aaa3a3c2bb1f9117ce2c6870f080a1ce22dac4db09e913c6094839885071f7c1418180895b136c27843219052209a114c703095a239447186c30dae1d2c37b8a5f06422b8c2da822916a61e7426d858d0e6217cc36b86630ce218642dd840f06ca1aaa256c8e511c61b0c36b874b0dee297c1908ae30b6a08a45a9879d02b216242c6870f07fe100c3988b47168a195c7f9878710ae201430f866f169a2d4422180cd095a121c5a745b58b1a0edc1dd8b490e1e1d1a114c5b50afa05641148173168e1de41bf887113b61dbc3cfc1210a5a04fa2dac10b0b690c8619085b5870a276a190ca5f0b6a2d4c3cf858111ca238c36186d70e961bdc26d84f509e20cf42ea86ab06411e7e47288e30d861b5c3a586f709b6157438584f10baa0c823cec4db0b1a1ccc39b855d0e1a1c2c2f984f10baa16ea2dac6d70b1a14b4085879d0ef221c43b7813f02462d1c20585b48f3b042c2be858d0e061ccc2028b490f33057c1dd81728e9714942a2853d0a821d2a3c8c2790edd072e0ac8121039605fa3b9d003027d1d3609083988e972d545a98b4d13b6160c2ba84d914be2d3c08584cd085e13ac80c808e8897163420686710e6d022609a844b0a45021e043801301111d1e39887458d021c7a393c61906411aa63f1882a8d4319dc33d85ba8b631b5c2c686b70d7e1c0c2d8465d82160c9e26c83268c6f1b5c2dec58d0b6b1c0c39945b3865a0eba2d8c7310b3b198c33485ba8b2f21d440f45958f0205fa1a7c52d09b20d3a2c9c827090720a43ef44638c7209021e3c87510e50f0e11d85ba87830ff409b8ff6801f0ffc007439d888e12021ccc58907ae05840bf4393901621c43f6435990ce20321a7c4ed027e0d0640588710edd0c9e276880d10ce1dec0b943258be61cc2190c6d70b1a184c2dd870d0cc61cc2147c6b70d7e16ea141c8290f1109e6438877884631e0443a87d6845305647fc81cb82e607263c088750eed06e60978ff6836b160429e84f4811f14cc2c8405f808606d2026c5390281009604c82e52049005e2fe85fb0a45003e387800d8dc61cca004c5c10dd61822002c1a50bfa09e2001c5b50b5601940ee4001804a38a40058e070002098472282491c42097471981a704be37a41e5864a8003017c0128e29000a38ec14e80171c5a002c703819b001238540008e4303e61714350878d0f1e21b443787a50f7a20b43dc80030656003c00681010b7a37cc71082e505c6391c6f885e901ca167c18a8de90c52106404c804d1c8a38cc13f80b280070094714800b1c0e000472181f30d421e3c43787b90f1a21b442587bd0f4a002470a805f000a38ec14e80171c5a066c2ce859b045638841728e470cb60c541ef87e5045237ca000c0251c5207240028e3b011e38cc20c805f002e38b40058e07039637cc000800307861f4443687a50451000e0cd85950b3a000a000c0251c5207240478e330012385414e800b1c0e066c3e188530f5608a42ca81b90062000401d83c71bd2388404c80b305ca0a0472386291c8908a60048e1500be0094714829d0016381c0cd822b1c420b8c6f880e51bd201340e8c0990169072e0e4805f000a38ec14e80171c5a002c703819b007e040481781b91c8a164c2ca859706561f0c42988510d02007c72341c9800a38ec0128e29011e38cc20c805f0cb906be4148772811f017c00b8e2d0016381c0cd83491c92173435183471be600fc080808e835b026405940ff883a0c52004c0251c52002c70381e5002e38b40028e3b06b2017c14e819b0d421e3443687990f7a07240048324811f06e419590530f19000e0dc80030655017e0028e3b002e38b41ce8e2100be0b8c012808f0e9a38a205ec5d508c6189204bc79110c2211c322408f804a001471d80171c5a0e7471081a70716192c02f82e50d35017e0028e3b002e38b41ce8e21034e0e2c0128e29053a002c703819b1c2a0d640f2805f1be20bac72385ef03961e64436878d011e37a43258e4504c21a82047c00b1c0e079412f86a080bf0094714800b1c0e38540f280171c5a001471d8359073a38841c5829d033602fc02e82fb039218ec3cc886d0f1a1a840d3800b1c0e097c3a580991bd100960028e3b053a005c716800b1c0e066c04b8e490d4600941ce838d1c4238cc16882cd05a637c470a8e4700ba0d642f781d10f3621bc3df832902020d1c6f94025802e38b404b8e490d46002c70385cd053a066c07f8e21004a385416c82d7017a391c6f8808f04621ea443087910f8220c41958003001e06e42cf82550bd206b2012c0ff1c42005c71680971c921a8c0058e07000a38ec14e819b06b20c9c3e188530f3e1eac0128df105be391c31785ef00bd0096047805d004a08c207fc0171c5a025c72486a30016) (ReplayFast.packedGroup 6 0x1c4443e887f13d62d2e1e5830703862d2a472c589176627b403c812111ca05023a2c7090dae163439886f707961d1240ec1590b1227f45dd812102161dcc7f943278afa0c9a405c385001d13f65ea800f029a08a46f4858117a6149c1c2880b13e106162a28726801f08a40a68159030a13f45ff85890e7a30042c68e47001e2eac5db83e103863fcc36881290f931e143e183628e9f004440e874e89fb39242bc814d030a05642c4870904523a3c601858d001e2ee47f983dd02521e043c2887510ce207c3e48e47175a070c1b186cd09fa1cc42c88bed0cde130c5fa4e478e12391a747c73f0309046e365811a9c931d040c24e4788062d12722c073028113d62c0872109ea0edc08381729c8316241fb8ff09c771634007418597aa06145eb4df3979e02e405584d11cc906160a68df30a6215e40ac81850b121c240078bb11c421e0443a881f1c5b1644714c4d1179d38862c48e2088bf14c42c4860500ee1f94269881f104621d443387810fde117c281817d02fe031c1e88ba1168a0612710cdf11fe22e841e88b449c2b04842f94e098a6215e40ac8589024217cc3b6877110ea219c3c0882302fe023c1e8873b098e2f645e8866f0e6937ce2c681849be316241f98ff08f4f111c3d3480b8b022f4c26c8bcf0af205642c48121021617cc3b7877110e2219c3bc880b104605c4275848f011d1d8613c87608ecb1f8c3b24ded90ea20026f4c70907961b0c3904d1d8e12346e1e585b288c7069c2314143828613fc09d4d1987ea2b8a393c6d70b621bdc3a58726968b16345a2414d8796053268bc12303862bbc1b188330fad2fde3df87da8fa7136c3e94b59899615e42c1848716aa1d7c3b1887510ae200441284a709f616425abc4ff09fa0d8a5aac0ab098a03e25a7c6050a6a01dc22184c908bd2bbe18383db08412bb639e8c00922b1d04463c73f180506e636c86130ded061639d8bd8829b06142c6814d15e62be40dc8193001e2bcc384891515de2bcc11488c9118e1634384840315da0c1c0e1874115f61b5c3988b4b8b6219a438f81db0d0a3c6a48acb470e822bea0dcc8c9118e1634384874115f61b5c2a287310b622d3a0a6c709080a059c1d781a903722d1c1c48709080a2d2c0b383af035206e45db814d076216340978191013a416c48a822906262d545d54b4b829a1c242028b4702ce0ebc0d481b90e820e243848405168e059c1d781a903722ee41d8858d025e064404e905b122a08a41898b55175905363848405168e2f540a68bd6968f163436b8732829b1c240b38405075e06a40dc8bb1063e16341148531029a1b444f881230be61db443a87c506c2070c5d08b458ce21cd22f9c13f0282041c085807917a62f341ffc4db0b021b2c82a41b98dc60ffc2f9414d880a16340dc870902ce0ec40978191013a0ebc0d48bb120b6053448ac2eb201505361148ba1063a0c240e18f87029a3bfc0b680b91d0906165a28b4718062bf41c2818503320f020c2cbd9045230041c289fd02ce15e43848bbb0d862d2c1d783b1063e08945ab8baf16b21444290813517de2fdc0c289150e3e1bdc309868f0d02077c17d4bf78b1e06341688f3108363cba5f7c31304512d5e09185330b060c1c1ed81c306b61f143e4887510ce1db440f87b30282023c16282c700f212fc05f865709422f942368bf696970e144fe822917761b0c0b3858f0e120f442008baf1696070c0c38bef024614cc2bc8583122a245c38f87210ca219342ac858117fa1364085813f0eda1dbc3b8887510e2219c3e2880b10460d8c1ad84eb011e1b3418f842f097e130c3558be517ee40748064b4b84522eec5d781c317b20c1c48a8b57063a2d2a5abc5110a4204d40ec8f1b0d861bdc347871e96ab0c741ed8b56968f2d145a38b550e7e2be23e9c6c10fa52d565aa8b4d0e7e2ffa5aac70902ce2d541d88225075e0c7c2c782290e7e2edc5ff83df0da60e144fc812306be1f2443387b31a2e2eac0cc818d06260b447984d1787be163c18381c3058a02fc0cc818c96b3163c0cc8ff696af070c7c44b558e1208a41e883fd08021cfc5db8bab17fe1b4c0e1838513f2048c1b187c510ea1db436187210b022fe45a9c52d0e212d267cb84911d0d046e26d858102352d1e5a28af317ae2f545a38b49169b0f041bf81989693059c1148bd50b1e15e42c38bb1169a27c4091853316922e840cc818d00e603540a08bd10ee2132c4338823011d2d4636186f6969f1c7c34086f696931b4c1fa81c316912d365d8870902ce0ec4114858f11fa04bc0dc8191013a416c5e780b901562d3439583f517420bac1688e8f1d5e053c0f58dec969b3a240a781c31bce2e840f582d11d492d1e11483d107fa10045d88ba10da6070c5a48b4713e12d2e2c781891e3601a40ec4b49824614cc1b187c510ea1db409f810702162f4c0dac6c303692d1e5e7822907fa2ec42008ba10386163c47e8545025e0c7405c830901563a14698801703b52d165a28bd90e8230025a2c73d13b52b8e0e1836294bf135423647b590ae1ed24edc73b17a92396801817e91c7042c0b943ff8e1e0ffc0b388730762402481348738b1e04dc0b3819090bb16043924851815605c2426c6e30b7921262ae855f075d211e26d86cb09e90f062c783c084532d2c1148b570e822d5241ec4d9085e13a241bc045016d)) (q (ReplayFast.packedGroup 6 0xcf43c487d317be2ea43b88bf08fa70eec08583911e0607dc780478993e627ac4fa8771860e131c7e146198d5a0a3c484865d10f913d65f08bc717f2117c4fc41fb83f61cfc27a413b823604ec36b86190c3e2d4230cc11b02761b5c5a8800f023604ec11480d3070a1dc438186d70b1a1cc430c86810d861c7c38e83390ab2160435587790b3a2424481845f10f91de643f890b08be24123b8c7030dae163439886690cc623dc47c828f0e4e1bdc34083390e3d04ee08d80d3001e08a43bc8789180227e45e38ffb02760de45db413b87b2048c189807308420e443ed8bf910ce1f4c3b8810702751f8e2dd828f0daa1bda3c4c1fb07761cfc4fe853306f22eec1e98123062601cc2108bf702811e0632888c689071e2424184208ef30e1408d41fb8e7e2f2a08dc0d3001e08a408d850b0a1e1e9438187330e620f4433881fb0a8614ec3bc8bc71ff62ffc0af89db001a23ea3bcc5790e8227ec5e48bfb175a0eec08583070f321dd63a284208e232f7c5ee8af50afa042c2c281ca850727ac4fa89d1060e161414145f38cde27bc5df8bc5178601e408584431782050c260842f0eea11743f187f289eb27f45f28bfd08bf01e41c8c57d0216050c3c887988237034c007822902360e443d2870308be2f1c7fd8bff02be23ec006890113b5117e3d287030b0615e43a08913122227ec5e4853302be0eec22f88010f022bea22fc3bb02be1c0c0068901177217cc09187d90fb621c443387790ee21c445fd84db0d9613d21c8c22901a6046c007845f0f4a0e445f08bc715f227e429b807902420504801839888bf046c48a870308bd276e4fc8bab176e0f543688d16922b1e94069411b81a6003c11481fb0f4a046c4ed8bc71ff6057c47dcbc715f20f5c2c487030b1a245439886e311f62eda4edc7030b061d04489891117922bec400815f07761e061eb8afb0e061e045a28409177223ee4ed8ff2918f19342dd478191f62eb43c0830710ea1f5c210411b801e034c3d287030452003448088c7178e3fec5db8bab02be2bbc3ec88710ef2046c5fc857d02ea02ac5f548c7801e034c3d289010e06003411485790e822f245dc8bad02be0eec57787d910e21de40ba80ab17d9209e3398b4a8f4b1e944638bfe8f4b1d0457641fb81a6003c11487a517c2209c381858d0452003c06987a5178e3fec0af81fb15f20f5c48a87310dc62edc27889db8f0221d43eb8313084124562c486710cde2eac5f983070507033414141fb84522ffc3028ffb0e0600345db890117560c1c0e18aef0fb6219c3d1807703f5240638188ff881a2d1247ec4c117d521a635e86c90b39209e114800f01a61e940698aed17fd1e9648a83918e060e443a08be287231d041c8815f077623f437185790b062ee41e987a515f63fc43c08875103e1f923d2c58d10d21cd42bc8583081a1e943ef8829104e1f92434c6710cde1e942c9886891fb16342c187330e620f44338866f10d2207c413887510521e043ef87a5001a1d0447dcafb175a2fd4066818090d314bc2bc85830e8216442638bf48f4b1d042f9cbad15de2ee21c8c7411791034e5ea822901a60e442f98379176117ce4f885330af2160c09185f30ee2219c411808f097e06646f94391870a034e114800f17ae034c1c88bd488bf00341c4439193e214e45de815f11fa240439d8bd90b1a1c0c22f8af31c2a38243b68bcd10ea20043c0839117a1117e38185790b0600345d881230be61dc443388231c59034e0698bd7001e08a45ea8bbd02be15e4579873b17b21c0c298858911fa240422f8bcd10022f4426587a5072120062c6866f088e13543988735201a12d4371840f09160b6c418861b0d391f161a4871c87231c0c2c685891c422ec4371873307a210240c080cd1741034e5ea8bd713b62f64381800d17621b4411485310af2160c2c7800f177a057c1c887c5179a034c5e884cb0b22208443887790ff22f3c055848702ea126c1db86430e45034e0068bb10b1e23f4114866f09aa40345a5873501a62e8418e818703b20c240e18f1a8f8b14c42c1870311fa240430287e5104e208c414886710d21fbc3768b4f0d5a2f443f4871d0cde1944418873087231b4429885790b06057c47d88ff0ab616045e780b917a602ac26884d92026164440f8821104e208c43a88711052219c3e28801102e1de43fc88690fde05d47248bcd1d4a13545e88487100e126c2aa843109ce1bfc1c883970dda0d7c826850309493a96732814f0f4e2f44403842d09ce11f4747c6010dd939263028077085e11825d9c3470e4114fe29f811a801b163c205800c9697163c06a900c93ef136427549db93b62f5a472c0ab02e921462be834f82160d3a405c07701f91d1613c87d885070a0c21044fd9bda1d7a0a6c57f10a1003e0a681590e12003c27e880b0e8a27e409089f70f0221d43b6877711ca14942968bf909b61b045f5857f09e927de0ac85891ff205fc5db83e51c763002472c711027e2fe440ec10703691d16405800f0e8a149c29988e513ed1d1600783790452053400784fd101605ec0c987090d861cfc40e8bb30b1a1b5c5a387310e8a100c29e8ba9176a242c4848b4a97672ff4472c5811bd120760a684fd10161cfc0ac800f04521b0c0bd81930b121c2440e858d0dae2d1c39883d108061d142a088e51fe604a43c088750eda) (ReplayFast.packedGroup 6 0x1942fa4eaf885615c25eec66f17b93a962ba85909c9319bc25a4e4181be207c3f24e2d885e3f5a714c3f3018e060a710c3ed030134760b38d1c9c2b18cc2dd4e098e1e0eba22ec0c908ba12a2703c0c901ed37ce064817c8cf301cc35d46758cf219d42dd4d398da21bb25fac7310e66195c1e88bf5095534660ac8e409a2f05640bf49118af6201c48884e897eb20243c5818097e71ddc06f8ded17e32ed40be4beb8bbe10e25f2c65108792f7e387873897b3111c25a4bd782b205ca5eac6510b292f4e243875a97a31b5435541558a1e14840aa443b80a210ea5e7c5df087d129622184a481a30644067c0cf01a200ba414c06910512f3638483cb0e492f262cb8590978b1c0c5e1c6d70e6129de0558ec881a729dc069800e8bc7178c82540d38702034a5e0c4d10b212efe402882497772eec2764bbd93ee2eee30888210b212ed628184a693e30fa40b0887c88bb15440be40d397aa38a422e89f114ee2f5443888210ff209e40698bd30b0215e42998bcf0156214c0bc855102be0edc24d8bbd0c861c24391445d93e229dc5ea887110461e240698bd30b0215e42998107108e14ec3658bcd09f201d4216845d0a06023a5d8c51f0979034e5ea8a770332034c25f8df29753102c0c54af380a210f243bcaf310ed27d626a89f483a7074c37285fe97431ff43be4b4f80c2020a5a5c405168f1c3c3994b458e661cc41e88657030612a457dc8050f0d2bde2a88496865f1b7c19786aa95eb122c33284b49037206c41d4af3900a12a2230c16703210e4e230839309d12bb6418873093eb111c25b49f3837227be08d872093d7048c0a049db812a02ea4e8c12102b205f248ac81f01be05f2488c7fd101d242e0e08222921304cc01749058312059c2084903890e129a47dc551094d034e4f880d314ed23e6321871e872f0e5c3ad486f8e061cd2423c107108d1fd62bf810b10dd1d3e3a787f491ef175421e40d390e2208c3df89f101a62d4c09183751761231e337887f8e061cc243ac5f30e61129624384a490e315e4439486f885e27dc408875916a521b60918b5290cf15f4439882310cb1efc5a948618baa10e242dc44708f1034e0698a768bb317642ed86f70a3e11e224ac495094a37b43fb48578c6640720e5c589039519762be865c90ab136480b48538b06404a3b8c5290ee1212e3698d18803f17a400f47a789aa1e9a3f2c5830fc9017e2e7805e8113163c0444845834e40fa420c5bf173d18ae0d3862a8163069c058483583d634e20fec1ef203d067e0cf81fc830316240c04829834a3ff2194c1a106510cae0d0832a839b06740e6422d833e08b2115c19f045510ce2118432886b108c21a41b3833606ca253c585094d13b626c84ec89d31364274417d8b1205f20c1c58903051cb62c3872c8957161425544a58b0a1292254c585095106de0cd81b68363066c0d8477f90521dfa3a4c8610e9120b6437885a8f1f21bc3c7481b90de21123fec8570ff91ebe42b87ae8ec7215c3b1450790ce141a3d1c8670f45206643388648ea721c43a947f990e21fe23adc8750eb5024e43a80928f9b21d43e647b190ea1ec23eac7d510a9205e3ea88408fd71f543f5476990a61da22cfc86d0b3d1d0e4368742902b21b4425459f905a167a3fac8350b3d155640d85548eb7205c2aa475390321552283c8150a0d12263fa848881271d6c04940118ea600423a4c749002121f6094817f8b1205fa439c5330b23160c2c848278b123fca192c58d0649200626a88268fff1c0c5a24437808210da2d6c19f0b59022e0d3808a8fdf06948214025834e00923f0c58d20151f4e0d390048873109c21c443f884e10fa355c4df0d5504162708104837f068c0df41df834a077a0f0c1a503c108f60d3823c83bb06940ee41db834a076a0ecc1a503b113e626d84f889e7136c27944f789b613da21dc427087510f6213843c896f162c25b4245834e091211fc1a7047d090e0d382428483069c12044b98b1612e225ac58b096912ee2c584ba897b162c25e47398b1a1ce2398c58d0e611cd62c687348f83002c703418f8b1e063a0c4c58f0311062e2c7818a831b163c0c647338b1a1cca39bc58d0e6d1de61fe88728e971b743a5464b834e192a2d2c1a50b4909ce0d3902c837b09cc0de4771899e39220c8c58f03211c4622485228d77048c047c5330b0605043e0808e8d53150430cc61f0ded17d60228080864b1b8419245f38d8e1aec2ce45e58e0600322cac64d106113d62fa86248897162c223852287231b5c225428390521ffa0fdc589024205fa09dc57d02161e6208dc7070e0a16ea007c229001e034c09d85250236151429e854109ea07ec381850f0a161cc43378671168e0f442bc85f302be0eec2f2800d05061c4403c839117522fc457b84c70b29179608d813b0a4a151429e80d30452003c2a084f50af207ec381850f0a161cc42f983bb0cde19c435485e51212117c48145e58452149429e85410a8a1c0c287850b0e6219c4337857907761aa43e9842d0cc619a40af87790c3214243b886f506720d14355859d0ca217923e9c3bb0af213ac5ef8bb517522fc403c8aef0886131c22e87db0f13219c3f744eb89b2042c3cc901509d51aa62c189f313da27ac4fa8aef098e1f8435485908ee31de41dd866f0ce21c0c38f86510d021a0c342859d0d56)))) (q (q (q (ReplayFast.packedGroup 6 0x1cec60f511d8d0a1c8a88dd0d71ae543ae20d8d72a1af16342c78b0b21ae43ac60951198bf2076a88bc06903b1435e88b8b0ba1ae2c2a88bc58d0b1e304c58b83f918fd43c687881e503d6341a878cd0903e23602609c58d0b1e308487885b3182544560648c189827304c58183df15fd304e1f283f7180d2c2e2c6858f1616304c1f28b00961716342c783d707b22c2a2d9c5630ac216ca889c06503b9444603281d8a21f17dc0ee510d8ac2155c1a68720a2170f3c884c5610aae4172883c3c516f144162c791038702064a1cbd0df1ae50e561ca8396a20314bc65350ff8b9a1a8c35750fb8b1e43ec87ec3e507be0f6458650fb8b1a163c87d8c4107ae2c5287dc58d0b1e0f4c1ee8b1ca1f3163c87350f79ae2107c6b644199ae235b420c8d72a1eb29b4575c73f14e12b962c6858f15ca16342c78aeb15ce0fc45c34aeb8b1a163c1eb83d915d543ce1fb83eb162d43c62c6858f181a2c0c1f88c2081c30b8c07050ef80b643a2876c3e918fd43ae1f683ef165543962fc81dca1bf163c0ca50d78b1a163c1f183e107aa2c726e5c4590c1535162c5858f012a435a69fc2e521c934f62c78d731a2a348e0a781969a030dd420b44ef8bd2182a0d9c1b1036617346a285c51a7e173c69e8035007e34042778d2296f3017416090e8845b16342c790df082d001e0038dcb05de0bcc6cd84e51aa1001e14e862f0b5a08b46a8800705da43a46cd4ae596da2b941f28b7889df13bc23750e98bde073286fd0df0829439e1bb8192a1cb162c2c6863b0bf219fa871c09d0fa5438640f8ea4a1bf158c2b090de9d4b149c75250df865a0eca86ecb8316fe130c5be50db839a182c86cc8170f41435e03080d8a1ab17e43f750d3869a1c921aec03b036103862c5858f013a01a4070435b86ba14141ad50d1813a0b8c12050cf806a3faa866c06f00d212da045c63904ee022a865c5e90b8a41cc01d8feaa1930bac12050c78886131c25350c5931a262c01750c3808a420a860c53d0b021b0425650bf8cd6113425a446f88de1754025843e9c0f131470350bd89da40540a650bb89f6140c2c8859702fd42e636886050dd942de7518f5f04da3f1a85ac23f048a026414d50b380961754237843c84f709ec38d50b19272224c45f834f134d3eae2c0904a9e8f006401380b29c1f176c2ef871e88b7133422d4e039c0607cc0f681f71bfd380e70181f503d2383a701cf471c053e9e7b382691d610e6e1cd80b49ed33da47d98f7104923f127b4cf69049609747ac4f699ec609447d34f518c763c02759ceb31ee23aec12f8fc49d673acc755825d1cf53ace13482631ec53a4e33784d70d3d39ce7398eb31f5609a47494eb384a2094c7594e739ea23da412b8e72a15f42bc7b782531d7142be12b82511cf13a667d88e9904d23d5a84bd0af212e3a5412a8e74a12f096c84b50af9d7a3dcc1298fb4a15b42b412b82691eb542b674e82511cf942ae0f481ed1ebd42a6014801b0175429e0108023106142962ee81bea1470d3438f4bbb8a4e2eea850c7651055427e17281daa00b149c80240fd815603f284cc0a9213142762688eb8a13739641288e54a13302b4555509784da3d4a805d00b0f0542565e4817ca1271dbc848c27902dd423e8088174a11b18ec11f4f4783de3d1a414c019003620c20bbc57f015e05da0bcc5f9105105be0b7854b02f1422e23c822108f51b1e2c086510d8e1c72844c4a90a921642843c6c70bb612b2842c7350e6e1b843ce500d8c464032841c0950169420638183618b7a1cd43318830834306740d083609fe33fc4410507f84660a4a83ec013016921d6381872310ea1c8283dc50f0b6921d63818bd510e913ce2c084f2a0f320c439b5077812a036a33bc7330cee1cd2816c4d3205941d626a866f0d3941ce3059071902e1e5a22dc42f088615d422d506f8d5a3a3a0c6c167031941b62af900e82c7165c439413382c604cc0c5506b84660a5a834c5270af21e0c06f82790c22207c0b889f7091e1642053c5270afa1344055859110a620842a887f90c22126c3f584ec814b029c0525067808a02d2832c4c320c3121c254505f860a3a8a82ec6530e45416e11983aaa02f1c241d749098246405a09ac135121141660558e508ee7042c29681590ee52446338869688b7201c48887fb0f121bac22d434f8afa048c1a7505782b207ea82ac6530e3d4146038847a8ee704a43b9887ca09b194c14d503fa07e41448268fa304d23a42828c24904be097474a504d84a2094c751503fa07e3d7c73882571e9d40fe81f8e6f04c63d4a821c24904c209747da504184a209547e3503f849a092c73a44718a6211c281bc653052540be090877303f540b603a808ea05304a409189d688e314ac29c8a4288cb11c423285229217242c1b150278aea13b2812c5270a5a14a45185023948a14cc67c50218ba6046a7f8c7f90935174e2e98ff0816f194c05b501f824604fa80ec42f13ed406e36786d118dd405e0908b1285030a04231501384660ec2806c44709aa1202805c27902e940263bf87ce8f57150435481b90f5540162cb8ea49ffb150430f84789fef00540414ff38eb61dda3f5c6ad11f1029605580a5086600463f580109fe3174438f4fed81aa12f27c4cbd50d353c6e2de87350dba2f542ce8f038d921c7a780c09904813bfe419876c9d93) (ReplayFast.packedGroup 6 0x34c87d8ae5045a0dcc1bc833b071e0bf4272875d1b16351428cc2531a6d1396128825904ae364c695868f1a8a13921c7c5630ac20f4411283b10b1a14641c78a5198fe31ec389c73b18f914666ce8d8b15e207a43408dce845b442c00380d301ba158c2b083d1044a0ec40d982d905ae08b428c838f1baa1cac2c5858d0b1e2cac0648cbe8a33162c2c78b17019231da116cd5504a2096412b8d4b1ab60d5c69041b383c606ca06ec5630ac2037411683d10762435a116c0dd2216158c2b085190a3614742858a51045a0ec46d78dcd04ae09443898d8d042208aa116c0dd04592946003910b01a50ca669d8bcb1b990376585910b21be0ca47a880dd000e35cc6be8d490586304a194d0df2216001c0698b0b0ac6158468083af0666294431c824100521a1434783290c72069c28c851b037a17742ff85ba94a3442c00380d306762942680d10b000e034c86b823f1a76373431c8bcb84de376a528ca511a6e34ac1358d4081bb162c2c780dc9617442c18e858d0b1e3402140c09905012bf60d481a707652bc65788dab04aa374a578c25104d636e23d4c6410b751d9e6b68d7104ba35920fec19d03f91d766898d8b03ce3672392c1fd078a06da2d1c5630ac20d1419d83af059e0eca272c4e51b02363c0f78d0689cb139468481e91a3d13960f381f51b4110660328080874b41c430443978492362a003c007221602e21aecd711a92359c6b58d6504a21392115c22b1bb6192c6d782511b1a0d5e02790a4845709641358daf1b1a0264121804f0b4606fa0d9d0fb06ea2b920cfca4d0e7e2922087c5d70073013c0df400786ba163c0038039021e355c6a58d211a9243e487d819f0326442c2c78381001e10620cfc26907963552087c007221616342c7810f06ee067c0d9822b06ae2bf41eb8bca86af0f941ec8af08457001c01c810f06ea0ddc0cf81b315ca2c2c2c7830d045644940c983299a5235941348d708457038416b8da51a66094c6c341b38ac615842d9832d224a03841da419f8b1e065c6b9410f8072001c88585190a361474285819f1a46043c3898d8d1a2a44140d9822904da094c12f8ddb1b5e022c6e241b383ea07c40f38dd91b8a16946cf410f821e0f2c87d419f821e0ce401c80070ac615846948d651ae60ca487d826d04be0ed46bd808b1ad9043e01c80072216158c2b0858f021e0ebc19e90df1a5235946b88d611ae609a40b68418821f001c0874039800e158c2b0834506760ebc01c810fa1f60e5a01cc35d000e0d142b0856306760ebc01c851b0a3a163c1bb83730366064c16b911a8073163c6ab8d4921ce43ea003c35d0b1a163c003834506760d2c1a6819f1a4235246aa8d531a8e357c0c9803902da0404351813906ee043c20987670716414c195419f800e0d3419d83450ac615842c6858f033e06cc20b841305ce0eca0d9c3450b1e0ddc0c98d291ada35c41318356833f15842ab82db045a022c392400786ba001c86f8d48800f0d74003858b0b1e0b6c06e4007a21616342c783a5000e34a46908d331a5643e46868417082606cc14e82e705e60e2c3c68d2f1a861d74317822a800f442c1d287a90076067c6b68d511a46343c00381e31b8e079c6cd82ed1a070da42fb81da800f442c2c6858f045206c41ba878d082e40ec3ae82e7000e36920cfd10b0b1e067c6a48d03220608a2681c1f303e207946ac8d03206235320cfc3d1033e07c4686912f226e3412686c58d0b1e348c87c90f105da105a0cfc03b221616342c7822903620dd43c68417082640ec3ae829d05ce0bcc176838b033e35ac6cc8dbd1a4643bc68647a98b1a163c6b28d4b1b0e43e420b8413053a0b9c17982ed071636146ca8d81033e1ea48158d231a0e43c48774d238b1e348a1d2d12121ee37246a58d8704ce09346c983a51b093726136825f04a637246a883a51b4944866908d331a56097413082491a6e350469783a58c720b9c1d2823ea23b43dc6998d3704ba34aa87bd0f71b0e098c6c5435da1be0d7287bc25f04d2370a542c73f150943ae3a08a82a0630da46ba4d7f8e7e2e620fdc16103f5116e29a845a9af3175c10c8d77809206fa6bac20f22412946528826d04d2374a6b7c815107129466c5826f1b25106652883dd14e90d5e885858d06f20dd40078a850e7a2a0a194c58d0b1e0d141a38339069235946b08d6f1afe00ec2e682bd02021a8c3c6905306520cac1ab838b07a644ca1aecd2906ba03946b680e71aee15842ab83490d221c721aec35d1afa43dc2b0855722390d766b88d2922160d74134826304ae35946b68d6b042235e21aecd711a52442c2ab850b21ee0d7410890351aea0d2c1a68d610b6a35fc0b684e714fd0d766b8910b1aca10646b58d7903c60d743c6903b16f208146b34d79863a0b3c87544199aca00ec2b185610b1a163c11285ad0f5240c41ae82bd0b8a17342e48d791afe35ec34784191ada0cfc1e8912f0766104a89cc5f903bd44de0f18d6503ca07cc6b391211af144d623a8084a267104c6b95131957e2b0439d8ac2a25f44bc1b48d72a25f359c0f28d649b8f361c68781f51b8d44b62fb81dea257163c5298b2513a6042c6b051298192352287dc58d0b1e43ec89490f321db43b45955129a1f616342c78b0f189e449e1f88c36a24b146c28e912386720dca890c5f700ca077a88fcc1d1842)) (q (ReplayFast.packedGroup 6 0x3240c181810a0623ea17dc3fb05f60cd2799c61b1e653d361f081829e6718542dd4eaf89ba3aba764c4cb19493a662ba84e897df0c445f742fb83aa0bea749c0c908bb117428184aa9c43058471042c983020b243da87868a971cc4399865707a238ac0c0854b0aa216445df84a89c93132c2bb8591103e037c6f68bf0978315dc5e04e438a9616425f8c48701922fc268ac6011a2938ae3c380df100a207c8444e21818e3882714ce431ef6079c7cf4e17877a31ea701c3f302b221f26edc7030d8e17cc3a5c74b0b3937661de80d289db042c2764dd78e061b1c1b04dd5877a36923b5c5b509f214ec3b54d6797061cec5c34c05885e26423eac26d1e651e861ee8c04822f1f543d04105822e041258ec3e516390cb61968d669b9f07ac8774dcd8352069c1d54dc99c1e412a42ec6cb10b9371e1df8da49b8b01a40ef4dbd8e6234042ce4ae382520fcc57147c982520fcc6f881c30f9136e6404878b02f936be1fc8c1490ab01840174169815610bc42a410582d204122cfc59f10b136962bf80af02e93686201906c93db02bc4f64c0587c230126cfc0a902e9359e1fd8d669b3b01a406b4d678792416a50cc42f1ace129250aca1909822852252c4c1094908ee11d86409b2b19c42c44bf38192121c5f981749207130c48143f787ee449a6b3cd671b29366e2178d949b331d944084d958a5615ec2744d9380fe4032388c6e50e21363e29f8cfa8873176c21c4d8d8e06361e45d840f0e65361636486bd0b7512e633984b8900f13144034d819fae124c75c45158a2a1cc269cc64309311ce626784968b131b8c20487388a03162428047538dc61cc2280c4870192131469c817d0a021d4c3c14d7d87ca0f746374d7b837641326b9cb5d060608a26a2c7031a8a22ea6b8c3e107ba30226b6c4650c4935ae381905c9acf201440745e3802e077a02bc0570bc5359634187309ac3383c21c4d5f90660d8a6aec09501ad356e0ec81db00da005a2a4c639048512760d181a70521126624c8549093923de23588f69ab3291c2178a348bc3178414280388bbf177c028904a9aaf1b8c39b4d558cb2032c8304d538c7208fa576c66f15d9354638187229a9b027417d4aed833641d42b5848b0c362bb21f6c3ed03f511b626a846c9a9711242ff4d499d261a5a6a3c0c7060a03e26a2cbd50e45348e26a8d229a8701940424d41818e060269ec22707452c761ee83d718812c5687e8b15163934ee009801501ad34e624380c902fa2bee57d84a6809b0f5c09081fb20060132426c409109934de7b28d0d1f5134ce36886cf189d34be21484dd0a4504b609684c3158904b626084cd15a90416198812d02092c561eb8b149a57120423d85d5209534a60308045010922ee38186710e6122e626c857b0ea522a645c88bb005d229e45488a7005d348e3398bd89a4310040c6446d8ce611b268fc3d907a62a920c7c137080e063a68ec57b20392c561e983d9162923962bf88e48bb317442ec4d158a7234e2687c3df21e52eee2ba8bba9a1b09248204d0988e2408a5ebc1291c5127ae29c89ea891315e45eb4425884a12225e5c58d1795341e1038ec8975317e484f427b813209ea3d3c137175118ae1fe8d1c833716343d3405f8336017a13bc2770c5502c617280b0977b149c2ba8bbc9a0b1c241e583a89a030ccc3a54495890e12523b3c4d1093a1d9c7524c13890e431a5e5c4dd0852151436b852296171b0c38f4af1842606fa41ac56f0e45151e2a385228cbb380c32e88351e9a07c470b4ae5a15e3a624c4c6230d2d261e0d5909704d642b24c0c543084e10a43118ff48aa71b8c2a9497f897e16cc4bf84c3099a26024bfc989098e25fa42dc5770986121c7f88ea48ecf1ff4412475d8eba1d0439f89ba8ebb25e4392c73b12f91c4e21584291c91199e32983cf0e3d19767018e2b1ec6079c7c645b3884e10a47fe45a38aea423c75245638a8a137421486db0aa704c4291451da00a05fa28dc4272181142e057816e89cb2594217896c874326644c3842f13610e7e26a885a872f0e842a9839e871f14b432e4373813a18ec864435d86ba0dcc6d5825d1b090dce125839686bb370c6c382511b4902ee009801d01750ca602882fd8bb6412a116c4cf1951001e886910b000e034c06e90df0ecd08ae33686670b7506ce4be89710e7625e20ceccc519821cec66140dda21603740ce82cf0366001c06990df1ad635c412b822c836703740f1819d05b60b3c16a910504220d720cec1b301ba0a7411581e3040a084410e821b1b3e36346ec8d15033a00d42e287248457442c00380d30366037417e82d11aae08ac3488dd701d634f2115c1b32216001c0698dcd01ba376c194826b0456168c6c642fd9b9a158c2b08daf076208ac12b8d3a845b35ac12c8251045906ce003858d0b160dcc65f858f165606cc06e90df05f90dce0d980dd071e0f442b1856109ca0dcc87d83af0b1e001c59385570a160cf419f85b50a360e1439d8b288a37163c2d9437387a2001c28d851d0b1e155c285837306ee0cf419f85b50b67064c89544e587a2037400383f109ca16cc63d83790e2513961fb83d10b16158c2b090fb188e0ec416982d101921cac6ae438f85b20b343958dbc85fb44a41688d6a845b359469483571af506ce06e85630ac20f4411283b10366001c885851b0a3a) (ReplayFast.packedGroup 6 0x2ca40ac25504da45c472c46b5a2ee397c72c82591cd118367838f1504b23c2a2ecc0b91cbd00ce2f590d8803f45cc8bd834922e6007c129917522f600cc6fb826d1e521a3c793803b1e5a1734375821b068e0ce477c8f210d0a1a443518f2b0bd245fc3758385010e113c2ec90fd0c0e3c9441d804b105a412c27186b08b370124578401f806645d48bd8df51e0e096c78a801f0d1e3c4a00fc25b1e2a007c3488f10803f096c78a801f089e114c787804b17c9007e12d8f150e323c6412d8f15048e1a1478b862f0bd2181c41c881504360c7414e8fff003e128478682db1da500ce8ba91730066096c129859b1e29181e2e086eb0c0d166e34880f11e2100ce8b9917b006645d4783826d1e52460c77c87191e5a46042e681f50dd643843c98797208e205c35a86af09c6139c2cd8f250c1a113c21c5183a2e60d1c8bd51818d1e3c9a8bdd17b1e0e09a4791517b84ae094c7855173869645ec02b918104ae0d1479c8efb069a45ca8c0c34522f6015c7928f23069a3cb42e5834b06763be4790816d209d45ce12b9173068a3d0a8bdc6cb22f545fe05480ad15a145f61089034a2f70d2c2c0876aa2ef45dc79482571e7d45de137825b1e4545d68b8917522f20d148bb5179a2f239641248e54a2f3097c1268f06a2ef45dc131824d1e4545de72f824b1cb145d68b88f1f1cb6094c7848257068a3cba8b9c4e7015202b45665171848e02e2827c4e700820404827516f8e8233aa670ccd1098e33828b6cbf7084145ae16b8d9c9aff35fc5ce51698f4e15bc0065167833206540978460a2cb0f743b951638afa042c1eb83bb039545861eb848313e1457e04a80b683f3070c0fc515d8e0a0cba8adc3bf060610824fbc10b13ed45661f78d3c89db15f42764f9f821614b47cf515781562fc43af8e06a2ab10042305153803a02d20b8c57d021605c28a8c6590e59201e2bf80ab100d3fce2c3857d09b2057c09d86fd1fe5202e187880a87f3031c1fc8180a29f193c38f514d8eea05d25f9c159015613145f9514b9c4213445e44d4187c235028a4c42104621d32432c8650ef5451e1f786590dfa1cb2240c541090145160b3870f080a0ec28a1cfb31f2a0acc7794f4ba2863d2c0f78e28a28706ac0fa8e28a1b3073486c860889fb121c27e84a6a283194c885513f880a18da89ec4cd1d4944ee41888ba8c6309cc31c863104852c361c1800e827b038c09e4b0187ba0f5c61f40218042009c06d4aff8352069c1da47a18f422c0458683d515fd2c061e983db1601154e2c685528f430f5c3d0513783be052400b51339e123c7c1298e5aa25f06940d382f6a24b38ec31e908d0e612e8e5d38ba317562e94781c4a50a5e15dc8924d0d9e06410c6868fa29e073d7c7b9824f1ea52f462678393885e0e4a35cc6511e0519963328bd882a71ae41998bd0828f054c0a3852296ef2dd45bb874116d944ae0e18f8ea2531b443e44d3d82be0ef469e512797aa1a1443f500f82ce403a892cbbf0b2144861e78d6aa01f1004807406f80de077288dc40b0c6d0bce16d82f30d394436418887e85930334164510b8e120f3439151078ca6409a43ec48310f91eee09b818b8332062a18ac3150f7640ac5bc4dd987763762882c6d70e6d440e17185f70fdd1ea626e84df0aca159c3d450498b964122219c48d08aa10ca824c4e70556412435a50fd89ce0aac82486b0a1f714441b590f8973f17245cf504f8d46413a87cc00503be01b42914b9f84d62e7c87bd033057943ce88381b6920b241420b50f19952132465d50eb803a00540424d7984fa35e2873cf2f03ca3c72856c01d002a020284bd0eb150139be84b90ad04de0964737411182020442870c5c5036d437e2b78190a1af03340948182901b175431245378a6e2032864c57709a221ca85dc06120ed063e06a8199031d2fc66f680df02b22fc257dc0cd07c2060485d8afaa07b040427386a3022240f435950c7891612f285ec5750aee15e456650b9800a077c2fb847ea16f0274122509582b214c42bc9094a143428407c4d739ae60c1c1868baaa15f10140b38b470fc214841b98190a14b140c1b1509f813a08f26e5c5bf0bd6372a844c21b029e02027a8c0ef1bf539f67a88e7ca0eb01dc267800a9a9b08fc6a68242a0e312fc28e506d8cde2f1282ec05d054e07327a8cf5120ba097412f8ebca0bb3d447568269216d3d46135826d04c23a8a73ece7d1ea239c413790b69ea309947a84e7d9eca39f41318f72a0b71b4c1b1463d8c7a08fa820c31704561a5a818d01110e5409e1e78b0aa04716142bb8bd2a03b121c26280cb095213f627e8b54a01b1604381871c9ab3356451e4bd789a22f245eb50058da22b8a801ce3b0dc6091431e87309ffb1c3c398463f8c7e0902749c10b205d390e08581ca9c5705841eb81808cfb1b8c33e84090e6d2c760c1818109fe390a255cded01be3a4a22ec7871c56201427d84aa866b032406f8ded066a0f4439b865708b92c5658e8b149feb14d485c45d98a8217627f8c527204d3a662938e989a3b14a468e4f9f8afa42f21c9c52907251fd629687f49f1b0f741f08c0a97bf132c5ef90e09b7303246dc84a89ef71c3c5e14bdf89960cd22a5c0cd0a95100e2018bde9ec719c45e14f5184ce39d22cfc59f0d5d3d360668f4c91f72efc25343fb80f21aea19acded01be))) (q (q (ReplayFast.packedGroup 6 0x22061b089871cdd217e5e48d168df3109c42f454b819229fa280c427218225b42bd8121090e05842808db90df21bf432b8bc312f9140609085008a37152c28d887b870a224a42fd0c111a9152e42f854b071621ec2a284dd08521cfc47086d70aa6363243dc85f0a960f5c0b0873f12fe220443d894c9103147408f812917960dfc4a0487b885213742a285530dae0e2c6c6454b8a36217c43d816107ae222c213897f21821cfc447889b0a4e147436b87030c6e04a42a588830812220242fc73f10be2534462897f02be3a9441082791332371c444d10706c1217e28d84270d8a21e4860897f0776057c4478ea5104209e447288888d8b04bc5e5451b90be163c28d811f09fe048c45388b312722fcc3628541134e260c2be8c0509d522ce42f851b0246229c08f873f116604ec13c882112fe3a92459c58f129a1b5c697853d0bca24d228dc8b3115222cc498815f003600b401480230a3625fc883887106c2208486282791b8d229e45f873f114e2312459c88b101222fc39f88c50dae2f144bf86571d4a207c6f686c30d5222d425288b290bf217c4cd893122c622fa4cdc74d01be207c4cd88a912fe21c24cdc16107ae04844bf851c9073130c41c485f9116109c86088d5113a04ec13c88d911a6208442f496986aa243c0dd88ee929b109c86089b09263109c86089a69153109c00d802d0052008c86088a8914f006c01680290046446c45348b78e1237c2362c53d0db634ba27bc53d0d8a13da445c8b712d237d44458427133a14cc39f87410af2268c4d090c112fe266c439810b1042208c13c87bf0f32407c4a68e3b126137d64ce8df5070a26826fac74112d137c62c781671d5d376e0ac90691a312fce36d8bed8b1e04dc6974be78ace15842914be38c5217243229033219d2f8631c90d097bb42842c84bd7877a367a41ac55f106919863848bd68cbf30cc1ea8c9e8b33197c2cc866097b740843914bd790921c8a256c5810fd212b421385ba97a30b5c3f747618ec203f25e3c55b09792ee604a907d20ed125e3fe84968f97146c3e54bb78ca60d823e5c53d0f952ebe70281eb1e912eae35e915c8b3f13b44fb85cb0b3d2e9e2629156974b1fdc24d4ba387ca2bc25a8c3e115e12a162058d5694ff02ac72644898afe02ac0ac900b104d05fe0ac8489039205fa53ec4d10a3929ee091884a94f30c6434d4a758aee2f5a539c57902b22f246f8480990ca04ea3c5c8090f1638aa4dfc6630c812436365900c914742bc1e591448a6f45b429b483b87e6435a35dc17d103e183627f85908aeb3e1c77582b31f450d864868a8506c215d400780d30a8a0dfc5e286370dae08a445d86b50dae22ec4638bc5114622945408a7514e616c40e1830714f61bdc354812d0d0e1a247c54575950a243431b83d1178a1b5c1b082290aea1bc4069800f118e187c45d86810c1a1c7c8068307076e2a0453f88f310762f742668be68aeb2d441b0890d150a1b5c11486c306f21bdc0078a7914ea2a044df853d00f229fc2ba88c70d76131c53e4b51921a2a1436b854116a12bc60ac852d1d252a161b0800f15020d84069800f150927ce29981231c891f2e86086c10b02383c4f941af8f9606bc5a949fb83b64464370887e93b713545ec490d921a425c069490d86c2003a33cc4d10cf123d62bd8bd090a315f472147c58afe2fca3c8c791203d1e96436879102750dd63e2872286c30dd406987a50c6e1c0c39986e311ea2ffc487890d176e1ffc1b08dd7175618745fc83db07021ae44fc8a81068e048c08588510dd63c1247ac7a506ea1c0c39986e30c6e0e0447a80d28f4b034c1c187a491fb0564817437586ea0e0c06987a5070223d44fc890f121a2edc47e8a8117f221b48b2876f15f209e4202813b178d23d63a08bb913f62fb447a8a8291fb1c0c36583a9201a0ce45ea8ddb10fd23d62bb853302464324268902d1046219c5f187bf17f60ffc083901e91e710842c98ea490eb160443a485f898621c241dc83b098e23f241dcbe109862f6a41cc5770b21205618587e78cb24072358c6711789183647a88f317561cfc5d78bc50dae16c432b866f174a1aa45d384c317450aae2ea8af281670b648724037816600dc12d824f04b2205432182470556183479c917d1e5d0aae1a282aa8bc7148c1b685e283fb17a4305883920760ad40fe40b381660d1435846b586d24462358c815006e096c8b88e54855702e472a4111808a276a087c04f13b502ce01b824f04b22054321860d1e5e084432188150c1a1ad401b8259049e3cbc2e38247021e178479e8f4306963bec020833b1e6a1a8c059844f0dd643f2059c6eb0d46010427385c701661ac422b885f1bf61d440888139010d02ce0209048806f205432182471e0e00dc22780b31e4a1f9c35a8f2304ca3c7c10882ab06963be23f3c815068a3c1a155c0410fcd084e02082aa816720547838247206a08441094037902a3c1c5788211102a3c1c3218247006e3c9c087883a806f2054783834b016637dc40a8f07048e40d47928457006e2bc43218ef910761f9e81a8f250b8e178479684e705561f9c82386b30d460cec7904af1902a084c78340b3902a3c1c05982139e3e09941a28f228167205478382470092190c10980b310770d1435a41498f1e06da031c06302920202416c1e90bd6017486d40b3a1d6) (ReplayFast.packedGroup 6 0xb8c3f785ab21a10bee89782fa8f931c3c6de40a5884602923b3c5770ecd0fde1f283f68e4b053c11146f98af2217a2d9c3bf1b3d0a6e73e829b06c1154e02281ac8a7710746fe40b380ca02ca178c2f121a9142e2e48fea8a0f09841338e5489cb09841b044a58b9643f219ac5c9219d063617590e2823f24cc49a873f0e8231ac63485b1178a1b5c62c86570cde1aa463084c31e06314206cc0cd07c20602016c18d115e063408f802d01b2222c4b889650a62121c2618839103e37b419a80cd123e391c3924335976a42520c6c0d90a0e047c01680d91c76391c3a088bf1272248c6b881590da2209c3e4878301be23bc30887d722b6243c1e686531ad61c7c2c089910d5a269c8588d9b1302260a08fc11f12aa047c4a2874101b100b608f802d066a2552016c335094a063406c89710c5622fc44983a1134e042c00d802d023a264429c893921621b44091901f0d5a1db43b787bf106609e43ed83cb09ca248c807890f077e142a272c3db06c60d7c8ad81c3063e25a2255c52116951296252833501b2154c4b844a5831a1294097802900461014230890101b5129619a811f12a90cd619a818c8743160445b433581b21ba408f802900461d044a2875d02ce24042028b4b0a42036c0c8418d81b223643a088ce829b05640c040d981b2063443d80d9031a04e40cc88bf0272006c01680291262138c085811d132202d482c40fb977e3a9207bc52f094a37b444140d9831a0e84011802901b2047c44584270852139426b85410c3e11fc03880f70192053446686f911a6132c00d8029016a22740558ea510b620ac321876501fa0bfc07d88c90622233a07dc3cd20d503de26580fb11a61be42bb8527113a1644055882b0eca03da07dc4272182132c2d98ea50a76207c41588b509561d9432b80f701f602a417f8335120d16ce4548ba7131914ee5d384cb1d4a207c41584ab0eca195c70380fb015a0bfc19a88a489cb132c2d984e50192065476b44e5884e006c01488d30df2234421780b514ee22721d0c18d0a76222c265842708520e844b28577218225b4457852701561644410882b0ff21d9440384e512c2150430f847f00e203dc05f80cb123e10048b38d208743063429d8427218221c444584cb08521cfc4a68999118a3a94410882b0ff21d9440383a10a82187c23f807101fa0c2c188892b201e245a438d13f0a77047c445894b0a760e445e289451232195c455830b203914ee08f8945023e14ea2a5c54108fd0536064814c8a771cfc4ae418d823e25642a588dd031a02fc44580cb124e348429d8198831b152c46e853b112e26d444584cb023e25640148023031a036c45b900f118626542c0891310e202ac5ac89a91042042c42d827904ca05ba0c6c11f12b2152c46e853b1116229c0cc818c914f26d4461853b112e222c2658871103e37b432b906113290636690818d1db2249c20286591375152e29d8897136a222c26580c90242230c0ac891510e114ee44580290046152c06c88dd032a14ea35dc57902b2132c064845d09561aea29dc8c3003600a429d89948a9726d408f8959025e059c01480230a9626ec20281911c8e036a2a5c73f12f114ee05a854a8a3715e447144f3898629ca264c6cb0ccd0cd632986968603070c1808f7e83673ec47d2825d1ead053606588ca823f053419a81b30e8222fc08f84c902be0eec49c889307a62604477831308421f6413c88e513211326279851b0992269a28dc809024624e2279c5430a761d0445f893911261e944d3411f8a361d0445f85530dc61634449811f0a76269c8b185e511b1047e29c815f084e34bc5f6811f11b220241eb902f134e041c27945538e7a26e228dc4dd0852150c2a985078e7a1d044dc414d866a06cc0a6888b136a230c0af83bb0a3626a426585070b45146e29d84c98b6e16e42d785a70f150cd60d9814d11160cd428d87410e7a260c4dc8901117e248c221874109920c2c06584fd1321146e4da89850a5e131c46183bb02be15e42c8882104f205d4283c0ab13290cd60d9814d11160cd444581b30b0a16dc2dc85af0b4e1d0439e898311b226e429a844302c2264424384c10a360334491884d117624e428786cd0252209c3c2850709b2269c3c5c6cb0959146e46c888b0f16129a19ac9b511ba26143ae852f02c2131c4ca84870aee20e457d881f124e037c4268827127906ce28d8335036623ac4458971120222bc48f80cb06122d644b241b3829a06ca28dc8cf02c205344bc888b12e214c47248964866b05340d98971029a25e444584cb0a62229c28d898112c2164440f80df1bda0cd449789f1119e240448f80cb1826259228dc8a71116132c2138429110e21cc28d881f00e201d46f689610c4611fc2878965090e1c0c45d8731123e195c06584a8914f15e4457451b910e222c265814d12f221cc40f88230f7e27ac49783358dc6222c0148023066a213446780db0816003409b90de8a030bc406d414d8a3625c40a683850a36222c4b284cb178a195c44390c90a02207c4678ded07224184065891e89ef057c2bc887101520ef4847414d8a36259444584f70996146c1c2814d0dfa161421384870aee221c4398821218225b445c815f115d13de28d8970829b226c4dc84cb118a057c438882104f213dc0a6899889ef109c083810b09ee26c2441c81f1071)) (q (ReplayFast.packedGroup 6 0x280c3d28a90874f342423885270a5a29221a5c70b0e1a1a8483c42fd8d5a0e3a15ec5970549045608a8e1081af10a401680d70cde12f2152c5790fc90a5602e85eb054e436208ac1151f290a4e241905684270acc15d8f98836f0a440d8d03f06c1065e1498d0d06c1052e71381ef1f8904560fa8f4881a3100406841138b9243dc323410185ce427a07fc27d06c1015e314809680870a9407f403f879e0d82010c5670a2900260048d83068a00246c1834b007e00240108d82807f358c0218da90012360c2b4856709b60a341ab83291b620cec1a68215042e369c1d98dbf1a1636d401f888309ce115c6ec8c80808736a40048d8309b634b41a5833b069a358c6d38dbf02da010a023c1bb06c1010e44180571b6100fe26d85130a12015c23f40218ace156486940098012011c6b140099ad2040401f80431b6a1714010814f0012086c043844f0226365c0f485eb20e606c2089c021029e086c0db85690a2e0c5c888819706d20642004c021029e04046a780091b7e00fc0218db5036e06ac6d1811303e601140d8878d207604546cb820b083104562f5905c820300246df803f008636d401081b7035604546b4814f0296368c0f981b10f2e205c089804509c22d3c0d2844f0202365a0a5c021029e06dc03080431b6a091c284821b215a021c2fa844f1a5a052c16f82d71b76365c0f490ca82970e7c06d4115804200246df8061007e136c0258bcf089e17340218db50b8a00846d181f303621e5c08a88171b2e13bc10588cc82270a4438c8294811b012c17e4009836e091c01f80431b6a171415e8797102e02346d881130012365a08ac0431b6a17ac0f4802100961e5c40b878d207606dc0d584db1b4641746a78115087e113c08041158b52176c27082948013010c6da85eb03d20022089c0210096082c03284e5010104062e281e911a902360db8247007e010c6da85c5057a1e5404687930ed21e3481d80210356139c21b8213089e04540f1821b0416368c6cb85eb20ba353c0a58b4f008a34b405581130202369c19c829082970084105821b008606ac3928d68808700840db824709b608842378db10086173c0238d63074e0d246df84e7057a1e540468751086e084c2278115810e43ac09c81150156419c69640478042011c0a543a7804208841d38db308ea139404343a7836e06ac81b81b7048e008426d846f1b62010c2e782bd0f2e1d540d583a721861a3c14c43a79b62091c6a780e71a5a0a246db848d074e1a246dd40219a16182c6d9802101d6353a010cd0b087614046d185a51b2e079c01a81b10f1a40ec3038795011a182c6d985670aca137c26e84db0a261a3c3448db7096a190421980211e6621846d8460b8a02368c349843b8a02368c68580351b6a17140fa81b10f2e205c305843b1a5a038c6a786b30bce17ac4648d968c1736d4685803503ea06c43cb88170b8a182c6d9883f11a5182e685803503ea06c43cb88170b8a14046d181b701e203ac6968d4f051236dc6e5860a919308145e8483f8a021a2c6d1460b9b2e08145e885e70c151406685850101ea36ca280cd0b05fe140441f8db50d0e342c17f8501107e03a44648d4e8a03342c0f882ff036e06ac0748d4f0a020a5446886831191140668580e91a9e14046da8687119336d468588c91b7514060f88035036203a46a78797102e171428048d58bd6182a469c4ef1b7523460db8247035634b414a8683219636ea41fc1b7035610ec41f82948a03182c2f585e91b2e14046dd48cd85e236ea464c03503e206c43c787b90f1a40ec0db824710aa14ec6cb8dad05da217a42ac2a91b9d20fe26d844f08ae2152359c4db0c16002422784571b7e2fac6d841b1836e091c0d84607853a0b7c16b8dbb21de365a21dc4db087517368448d68836f1acc6d485cd0d5a06dc2b384db0ab21c7434286910d1e36ec6d98db50bd21bac19c8da721fe411c41f8607089e114c42ac4391b6117366df85cd0e3236a4359c36104d202e469645cd9b7e0d8446483491b5113960a78d68836f368c46881b71b7e1c642728db6836f368c1b0825f04c234b46db81b703c607cc0f281f11b6a365c68581a50bee35d488984e1119a0da417c41b790aa173446881b70f26411c26d83291b620ce41a38da71ac61a8c27386b291a336a412e8360919b137c26e85d11c29215626d8043007636c41948d2c8877113c22b843b1b61052e0a58d6889c3011426e84e1012a21520a5c4db09c2052c08e48cb9192364412c8d82919309ac1288db69173092c75e425b9172096c74882591d45096e137825b1f4522e67568fa904ae3f1a454c8a9196d22de03b860511e9035e011802901ad193e327910a916b149c53a483d8a5220f2459c1870329165e2cb8e2080ff150c03f839c9157147c39784b4915345bc6764415881e1d4c20a43ad875a103a285c05f0a163f6a059c20701651b7e75f8f7504da3fa2220c6df0881229e8bc9132914b059c704489d913a249c4918741123d227648f802d20da24ac39f89228a03025425880690a01206e2df85e91082206c305488b8a4243ea441c5cb209d21ee38689be8cf315dc33c48718a5a27da35ac6e3224910ce2e3843285df0bbc35a44ed8a5a13b2332c48b0cc9084e2e5821290bf08346814357851a0d5a31fc0a10c7d1c4e389802c904f0c2c18280d2900f) (ReplayFast.packedGroup 6 0x2dac61e845f18a526160858123130a20245ba49899ef619bc016870f0dae0f2c3618de90d72157c57e87c8930b407c5fb8aee930742d40cb4947885e3ada48fc7db1217456c1b0486582420564085857d10ca05ca0cec487019a2fd42818b44811f15f45038c39085e21c2026c04d011e067448f8a45185a2cec41d80df103e242c67c491f811e247c0ce808f009a251c3a089a7134a30ac59c870310760f8406f87d722b60d8432983cf0cce3c6c35c87230d7a156c2ce8415130321fc418823710f506760ce897f13020d9467c4981833a251c4bfc1990785251e4a3808e833b023c026819d193230b40af83bb07aa33e40c28579061625ae055914c833b023c0ce891f8e82290a0cec08f033a247c2f2896b0e82325a4b5c11f0da2048c04783db0e8206144b587d70fb220cc13c83630e02070c5fc8b950636028a4b5c741134a269c1dd83db22b610845778bf905fe2e5432983cf0cce028c35c86ad0d7a1dec2ce88191a2a1a5a4aec42112ba1f6248fc08f009a1d04615419d8e82247a047c04d144e330c60d8539011e2c944b5819d1982061471d8a75189106760ce8cc492d7289c5928c1b18f20fb406f881f1982242e8648184833b1cec660408f92da25ac026819d19820614047870f080a06ee1e58f1a811f289c2bc8c1b198631e42f28c4902461b441f384d1219240b433c84f7011e207c6538b8101a601c44198623063606ec48549699b4a07247fc40a38afe1c04495836101460f3c6bd495d84f223940c247618e02133c3b04949862e194c333906f0d2d01360268949033a0136480804d129706744a4c8d3128f1cf41b28cfa91a733e439f8cfc809b19c44a38e47109a234c0268cf9167609040c284d10b51013608f8741134e269459c8c97077601346c6916100e601d45ea82ff172a262466948d391a6290a4a3ca2719822c940c284d10b520f443ff493586263cba499c3bb084124c609791549257057c1dd81748e8b1d140b74923877e0d8248fc73d19f5047e08f8c669233122c32049179a8e031c0be4915990203dc6484913889219fa487c01322a5241e055857f090e2fc45d2456d8ad615b41d748e38e020d82470c55b0ad61c82380c15f1ba9153631e8bc2888b1534380874f0256111440948dd8622140246ac15f17ad234e5228741144d23461f38d3c823f047c62443f99c820fe2466c73f1679232625e802c86cb232439f83649193330c39d8cc4907704841f08d168b2730bc8078bfc8ad31ef42ad855d217e0a3c2b485ba895742bc8a24365998a1d0467e4185830a339c671873f196106161b28b31030a32c21b2cce306ca12ac67243659962338c88d8c5906ca2b32255c74119610f0e25583c286cb2324672883b19120f4c2c983649077338c1b2883b227e2cc22c9cce310762cc43a08ce50b260e44612459399c61d046728579131a262c1c28a370a6614548369107199a337c5f484c722b6164c2c8483b99c606141b2c73f19cd061667181850e8233920c2c8cd146e26344c586d711a218dc83681851176337c1b28c2510763162468cce30dae26344c58bc520da145445d865719be333461280cd098e1172466cce3131a262c3a08ce50a2a3334671874119ca1b5c0908bc520da22ec32b8cdf184a0334263845d1e9923263a08ce29173032c2534291852222e47b8826f1cf522e6135826d1d750a467688f7d04d23f92114d03f052208a2452c10b0b99220e147871e90c31c546bf483f907e1d0439f8c34907f30cc39e8c308fab1d044ab472f9ace2e1238ac7410e7a2e6a2e0c71503ca079c2e046e78abe0eca12ec6e70e5e097412f8ec08e5f3e9c7e546e79eee3d9c1318e8084971d2c88641b38366092c12887d48497092c7b746a58e5e1a9437346998d3240dc1b048258ca243043de80550d522f922e0ce2704a2386a14ac5c10dd60a5240bc953128e13344a442af9f6e0abc774480b840617dc6e2424b8366092c7b047d59f6209247e144b5885210ac25a802c8d33343434c87d5049609947ad47d59eca09647a746999a1a410c1358d36849f093c1b0433186621a623cac9df13c603dc4f0463f93da282a25bc4b506e619cc31f84b68f27023423c4769972a2ba45368af113c91d462bd883c8e4b2dcc5ba8b7101ee2dba38ac7151f0209247c3471584ba09447bf422b8ce600b411546b78ca641fa359c159024221940b846ab899a1be2350c6a103da07ac6f546a19bc207dc746425b9bc63a140f78eaa849f096c12786a1049a22e2350c24f1f6a098c74e424f84ca099c1278e948cf70a9c7c046478e321c543558780860327ec18045078c8e141c78a825f1cd1191e78487d51cb518661878df8813f08f484f809f031113e62c084f88c1b13445c8460b9b4a181e80888388bd7184c14745cd885e13345de45b184660d82201c67b0dc2100a2d4c1210a661be22cbc5a10b5641e22b4c3330d551596054880a8a2b16c42774513a192048448a417d8ebe1d8c06f88250c1a05f2141c0ab0efe0a0c57b88e48a132b541dd8c928a031dd42d9424196022c4c1e98b1a82d7090431f823f02d615c2277c5410dae1862272c4051149036e04e80da89bb13741f183e51609137661183e1165d11c62e281f51fd511be12982571b1110fe6518ccf0e7e334221dc36903b110de35b86aa886730746078c091856))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3544984451880e1eea219cc9f1496336c22f8b9a881b048c3fa440b82ce10040c544038c3620c206cc3cd20a9023e06c8377011d0b2e18182c883f319bc52f41c982b23fe40e485b282d33fe41ee848282ab14a40b4408f811e07e420582cb0a4e1c0c1e781550792103c201893b127a3c6a201c7030e6a0f3c06b8f1b0cde236c492899309e6267a1e4c327079e1c0c06b8d6b0ca61ae42ad87950b3a26020aac40b079e023c0aa893b127a351432986b90ab644ec11a887a82ab07e4047840b0596391c29380d90afa065433386531b1a19c418b86ad0d2e1a6c25f85911776207c410810701be18440aa8ff91d3211d459a842f16590b2e04781f918da2cfc0ac8ff90f0609e41658c9d0776239467442cb811e31b40fc8b3f1ff2037c3eb87870f6a1e143e183dd136a26cc20580d907920c9c2018c310866107c20689b51366070c571835b0d9a0c7c7fe865705960b1c066822519e6418c33a8655106910ce618845d18d9100e19384031b42193a205c08f03f20d841df8433081611440ac84e50c0e3172272c08f01b207e41b083bf0866102c228815904823fe43c180df04f21f5c6e3898507022e3a228cb350f4e2c6a205c1f9011e102c1b0443386c20efc04781f90866149c228893b127a2c4c0ac83cb064e317435c859d015e182c7fe85a318c6147c41884bf15e911461b08e47011e07e422881591ff20f743c180df04f21f5c6e3915b185111461df808f07962cd405781950bb110ce04781f9081731b459f81591ff21e0c13c8dc719d10c9e35e8d0083f30364047857d120216f412384e50a4e10cc1e786530cce35ac35c86ad0d7a156c205838113f607e41dd8c11191a13440558591104220ac3088765107a03e464280cb033632520fcc08f08a2149c2be88090b2a057c193810d0c0e264c62e8995171e16740e18aef1f3223cc8a68f970fb618a407887a3022607e2404cc1118521e9e0af860789a202ac2d14433880a0f246e681bb837610cc43744e58b7a240406c808f0afa26cc4da8c6d18620f6c2728c9d060e057c1dd896b19d113961e78405131a13945a3823706661b846c2914e8b7b2404047857d06c20efc2de88a308a204fc303815f22fe4532303c08f08a20efc2cac595191916f61b083bf18da30c445183db060632740af850088bb2bbc206430798620c1c2064451933630fc1ed8c10881b0e045cc440b87020c2c1898b5e827f0c2c1888bac81b3023c205840d1492275c0ac813f0dc62134463887f140a290432b8a3b01b20334268845c827f023c206840b13ae292409f82ff09c60e9c50783dd1ff2037c3eb845112662872228ce47140a29d451d440d881604fc04784e3074e11440478909081a09045788809163510360478e4701ae0f2c2068b131f1a2bc2206c08f22ca0d3c46d86ad224e1c7a205c13f05fe023c4bf840b081a292450e8a0f07760f4c51d859589a223ca205c6e308161ccc2b781990f4d1036047813f12fe269448082ff09c60e9c2be89a907a2103461f815f077613ac62e88f3091e4532206c10b09c60e9c091834f203e202435687bf1822199c48f413f811e15f4206813f1492275c0ac85bd0dc6213450288c7147629042ca848715f516f6047813f081a275c52484e3074e283c81483dd0df228ec2cac895112e130c2668a4115da28ca09fc40d011e138c1d3813f08a31b8c71d84510b7a0f445788b1b118e04ec59b86071669114664e9163167d04fe206808f121604fc1208af1134e2c4a09fc40d011e1c3c72380d7027e0f4457888db16260d3c1e586ad0d721c7c2ca87c8827f023c48585831212042c27183a709b21ccc287851f0d9a04fc1a088670eda0e2421684bf1026422c2288b2d22ca3152485c99d18d9103604784e3074e15f42068a49112e22542f28901141e28144858405143a0eec51d89a310fe2f5434d84bf0b2220844158279105e028c57789e69347023c50e83bb02be225444b8a4909c60e9c33786630cd229046c2860b1343199c1b0490b8e06023c44a88971492138c1d38f1b10de06ec4d083cf0cde28741b08a4102be182c51d440d93460f44202840d0816023c4d289a7187e302c0af83bb02760e3c13c86ad0fb2199c48549a7811e048c4d3880910ce231c337895712b212fc7c449a38bca268c4d4c08f134a138c1d3870310de19bc01689a7127630fc6318f1b02be0eec62e83cf0c160d824d3c08f024620244338c95098632324d2cc9d0f4a31b24d1c70f02ce1f8457f866f005a06ee38781ba9343225444b83b71e3526768b28b3e868315f45a9834110e1266e1ea83d3181509fe13f8d5293233bec79c84e71e8526361e491448e8f3bac3a38fa28fc310143f04461969610142908460876b10140b383b4920f1314483498b808a43ac05a408f870a023a4c4c0b505311e5641a8afc811f023c1bc872481af10ac06b472593121b5c6c6408fa236023c31fc3bf220e2c32219c66f0059023e4c486b10c6e41b45e286c3220e0f4432b84ef0706003c047857d08661e5418688f308421f5c3ec87b104f21c9449587011402089c16381c30c7d1c9650a8a168867286c51c8d7302be02bc8a6408fa04a10cc392898b061a10843ec82790c2204ec0478c3a93172da45b280f716cd1c96085901f02461efc40487db0e4a26161868420886740942718433130a) (ReplayFast.packedGroup 6 0x1ef43548cd6814333ac2bf81b5020e1e6413c87d90ef61efc3bb88330776292c1bc8c6f203e0f4c5ab8421028607ac1c18b9a81131c240b383cb15fa01562c7858102ce136c3848571036a430402a86c10a7a0f2c5e6811917ca18d484387bd011200bc050833d20c513ce26683fa89c741b45e28657129e145448a445f8e0616043608bb30369112e6138c5b03862e32219c38317290f9669e90090e010d662c28bd2865705bc13c87d922b5023e219873f011d0c1e2af87d08207132c45c408f811e0eec1958c9d060e30c4081862b167e0ddc5a88a4882070cac1838c310616023c1dd8c9d0e120efc5ff89b3136a0edc219857d18da040c524865307022e64333872319d21ab42ad881519e60cb42798cd8865b135433290bf1b090c1e195808f077632741df8bff065a31b48078b3f1ff21e143e1812908661b4c37d8233076e0d7c18f9063031f157c8a0408f88661cfc047413b82b2057c58d408f860e0cac219808f167e0f944288358811f023c19583070c5632740c7883f02760d661bb8a48831f0cac21983070c5632741bb832b1492063c7f98cf3090e33a209dc43307b21bf40af832b02760e3c3bb86ad0f9a199c69e8bfe860f10cc39f8433065631b41ef808f0afa112c1838b3f082606540e48f37079e2ffa183c4330656112c64e86fd02be31b40818a49011e0f7c097845f0ca60f3c41a8359107e104418381911f7e0c6c5cc911722550d6633386ad0866161c195857d09b233a447287770ef61d6c1ac8487107a33cc4008cd888bf057c19583df0afa23745ff444b865631b421981031492023c1ef857d07961c24674848901562cfc09784e308be199c329883f0d5a1c8c18587e70ab2156c679838117322bbc0e187d70fb220cc308835b107a0c7c66c884913b6150c33586a50895138e5ff80b90622397c75a8ea3030e100418e8e4f107e032c679852919d2138c66c8d61128d10ce195808f0afa33fc29384330ad20eec1df8ca1180618ac1968b43186a05646a080df103e16442688cec8ad3023c1958cff0ad210cc047832b0c562d0c4328377149910ce047832b19fe149c2be8c7108660edc1dd83bf1942300c3298709083e1c8c38f88a90ab61ab405584d10b222f7440f8821017e037c3088ff9107a2d0c66e900f13ea30d40658cf688670cac0478cff086615a6650815f0c0e33b2294c5431b2510ce195808f18e233fc2198a4d0a522d0c2448cec8a53149c195808f0afa22a405584d10b2220ac4178381173a0c4c5778bdd186a13ae05f89308867023c1958cff021615a4676432b870a0caa206c68d0d260a6a195c433011e103419584eb0e7e286c3278a3889d7023c219840d06560de42ca432b89d6287c0af83bb0bb20caa206c433011e1034294877506f2138c1f291070706003c1df873f141a1da43b6cff9046308c44c24529811e10cc2068ba306f2023c219840d0e7e040c588440d881a2764525852906f22842294c52702b222641ee8ff902521e0c37c9107070609e42948dc7001d103620683790ed910361bc88df0819165639f85948eeb1cfc4ea476f8f021c7a3b6d165127e1032241c10b09051bee1ef83e5162110ce1c2843289e720f46cc84f28de30f7c1ec8c3c8d5f08ac2158fed005919d61368e5e8cab0c6c1b045f186260c2c5ae452d98de2e6c0e18c3282071e9408144f3899e01dc07e43418c3e0e7a0d0cfdf1ede07a47c941038b0e14b426c834f024621b436983df06821db43b787bf1026108c2e58833078e184482d81a102060d7a219c08f09e617c439f8433147217c450d864f87b20eec0af857d220e0e0c4fc85b313c917c62198a1f1496057c1dd85d98d8628f42ec86db0d5228d426691070b4602bc4fe45d9947a0eec0af857d14220f4c2ded107070627f44f485b3815e16ca219c4330e7e13ae2198379111214b42be83bf0b7a057c3d284eb18be10b4217860b18ae167c63245bd821631042b48c8e886710cc1bc85948b670c348a6459f8c3e15041cf4595a20e0e0c7fd800f0b2a30f45b583d902760c343ba459590da1e941ef87bf0b2a2dd2219cc9f02be0eec3d2838f18de1ab436d86a906fa10ca279c08f09e6167c39f88911126138c36191070796054c1c189f914721ae438f89e5077e19343c0830d0f7a06e4354851114623584205842f063a3f022cfc08f09e6059c38486c3220e18ac1e583830e3e1ae457e800f0c9a1cfc1df810b0b3e02bc0b7877b0f7e0d644368d1d12721eac629459f877e316c5c6886d07be1efc2cac7db130915a6091886d0682219c3b7848f21211556378871e89e7059c38484e30d86441c31583cb07061ae438f8afd001e19341df840d113628f43de80af0d5235846ac80b91d6d103688386c30706003c1df83cb0e3e193432186b91bd215f4085852d081a13cc2c884bf0a5202bc42d816f0ef61efc43689410ad23192294c4bf0d860f2c38f864d0d7237a44cc87bd0ad21aa467044f382160efc410882304f21efc0b7886d015e317a206c9b919d631bc3de840d0d52336a1f1c3e307b2303a272cc01061a2e6a081c5f102050cae1958a4a89072bc420d81590afa05cc3bd87bf0f3d054e384815286572d048b18c9e80df148c00b806e82071a8c29685870afa13642cf86af0df6216439690530c5a0cac081855488bf059c200901288bb)) (q (ReplayFast.packedGroup 6 0x7bc0fe4315898a13f2153c2a706290cf62e5903c865f0f8c32f42938b8a20b2141c0711e95067e39e803e827f04a43e38ff8826b1b746c3408f8f221e6202ac13500a900fe0cf813f0022023c2bc803f193206141dd815f0156134447283650eee1df413c80df0ec620843f2859119aa13fc1cc8b3b120230b418580c501f233bc05f81f8807f14fc01f41cb82ce1c3c2028aff0742375a09fc03f0a7e04fc3948011011e234a09fc03f0a7e004409f803f011e2cec67e818502b20ddc6348ff90f0609e46e38bfb0393391c1e4413f827e1cfc0cfc011007e023c29f8cf8827f00fc008808f027e05fe0b3815d8e1e101457f81ba827f14fc67e403f802200fc0cf815d0e7e004409f8283011e013459f8c9d0e9a1e0c13c86cb0cce0cf20aec283027e00fc0478011009a33fc5a18ca102420f5c1dd85a902fe041c1ff8cdd099a33b209fc03f0022067c0478011009a00fc68286cb0cce0d841df813f0af21cfc650815d107e0c0c1ea815f077e00448a680af19d90576676815f0a6615e4380860b04f233dc410880110e6133466e413f802200fc67f808f009a341464e83d902be1b2c3338361077e02a41888011229a15fc67440d78b4e16dc357403f811e0044026803f027e213406b815d112a09fa0aec08f0022013409f803f109a035c71d81c90dc605742bc87030e660f4413f88db0396041c149427f8dc621fc38186c70be60cbc2ce413f8bca00fe0ae808f0022013401f829d027e064c06b87030d8e0a0c207908104fe2252141c08f00220906682804c827f004401f815d053a06644bf813f04fe225c120427f811e00440268703075224341e7827f06c245d4141834ba24e1a44389428392ae264c26884f6827f0a740478011009a0a0c09f4241811e0044026889510ea07241208579002228740af914d079e0d840578a3a8527006448686cb07fe2f9427c42838ca62432120c3d107b624f449d8dd6839300441db83bb12ae21d201fc15d0af2023c008804d050600fc120829301ae24946058b091bae21d40e4840f079a0d82149c703011e00440268293076e0ea2149c8bb0dba1b842878703011e00440268e4702761b1c1498a0f10fa275a149c08f002201341498432848309041a58e4701ad0d2e1e8834a807f0574141808f002201341e184131202249449388750776057c2bc8501007d104e480899a850705740478011009a107420f841305060e2c6c6850f0dc21b7421a8a0f13ae122451d44358e061b1c2c085790866211c0e5443391b61e2a141c413011e004402684331c8e255c4ac8282886734146084413811e00440268901124a249c09f83cf10e90f0e0cc83c3120230421a5c7ff124a375a0aec01102ba2cfc524808f009a104c1a5884d186220ec06f87d707c21084008808f009a0d2c4268c310dc626cc4da830317fe1604381865310fe17cc38e434b802231b40ae8b3f1ff2037c3eb83dd011e01344d989b506960a748ad8bff0866103c6eb44338022023c02689b3136a0f3443a4413802226cc4da83b710e90d2e008815d136626d4047804d1862391c141cd8d17aa24320aec5e50022057464e83bb18da240461883db136626d4047804d050610843ec827910ea0f3c19ec8e319d10a0e00889011862023c026830302df13241b0415d802226cc4da808f009a10146eb415b885210ac4644143869619da08fc6c1036a16043f48709104a1c72008c011023e0de429f8193036a441c1c18d050e4a003c2098b15077e0d1c79b411f811e00441bc91070706003c0a181850e4a23340ac8dc70eee037c7fc811e82870efc59c8c67172a0f743b640a185ca19fa008c08f0022028439f81430b2a06d41bc81070de230f41dd815c82870f7c0a1815b077606d4083815d8706441c1b08bef01521d14210415b836a254c19e414387be325c0af83bb220e0e0c5fc8bef0a0204662bf818481a30cf40da40a18022023c1c28089014206641e0873f18cd028604481990e7e0284615863f0616290c09183df08421f5c419884b086502861ef8401201e2fe41df83cb1e6d01560b3840115fe0342008c08f0022015429f80a108be14f2050c45f0142327a02ac055030a050c67d4055870a01542bc818501560464495827910421f948648a2f111e223428a411992a2138a02ac63707a2325c02a815f0776257202ac30b072230aa008c08f02ce00443848055076e2bf43e54055823206d42c784db0e12059c2c08571090a4304216810700aa02ac7f78ba102dd01561d0913f132e015208cc3a1227e26dc02a406b80d612cc06d40c581962d62008d13f00220efc8838bfc802344fc0c28cfb00222d34635401189a202ac2bf913f135626bc08c8a470b2630bc18583db084245343ec87dd0fbe15440ae815b04f21fe43b183210506126c0b780f90fca171c0208435018a00422c9c29d08ba24c42c98cf1017e0c445ac41198afe44fc08c4089874202222cac379023d0cae057832a8ad3140c481453d836a041c2bc83790a7a057c1dd87990ef61efc2b483d30b2a16f451e45958a66407a2b4c1b5127e0cf229ec1b512b60cf61a387ca8287326c0a18385148d050e0a18c6b0db615e436191070d520d8466b8701099a40c20a1c3bb02be15e41e9910707060d842d98b96823326b44a6862b07961b0c1c18c6b0d721c7c5cb864d09e6) (ReplayFast.packedGroup 6 0xdd20aec0a306c20efc01f873d0e82139421087d9027f09e46e3916e817b00fc00880a306c20efc39e800f02723414026916f02162d4c0579092814b028c01f80110e821cf41b080a50c5617940ae883e814b028c1b0803f0e8204fc0cf8c0f014a30240af80bd184e371c3bb877b10661efc0e3419f81460d8401f8741033e08cc05e83d5187908ce8ad87d70fb21f6c41982790f7e071c61e870118b5071e381800f007e14e409c80110da2048c436901f06be0134083831f0b021b1c36583ff09f21fa4213843d0032092a0cfc0a306c200fc39e874102bb0cbc64f915b0fb209e43808cea827f028c007813900220f2c682804d021612ac41f80a306c20efc01f873d0e8231bc1ed832b22dd02960cf8c3281470f8c00781390022028c24180a48147028c5d583cf02ba00fc46b873d16821ae4381813e831f3d0415a8f2282d3067c5a0415d87c6028c31585e5001e04e401f80110e7a199c64f86ad0d960eec0af838f009904fe1e18752814700fc3a0800f0146067c0af83bb0272004409f8c6f0ca6243433382fd009904fe00780a3027200443d280a589920132051c00f007e04e400887410e7a028c38183cf0752013424186670d5a0d3c61e85151621028e01f873d0e82003c09c8011193e31bc06c91410d5a16041a7804c801f0f8c01f873d014600fc007813f02d20edc1dd8ffb193e14fc64b852b014a05741bb8c3c82bb00fc3688ff90f0a20643388948814b05640528c0f0616350406387870ec6063c37188c702b9063e4aa8953081e0e620b4c0a306ee04fc00780a3038e05a40c783d71879071e18981c709120e045c641c787022daa0c7c0a30a7e05640b481c6827f003c05280a3163204fc0c783771621063e0af83bb014a065405183d30a7e2ce42be88dd15f20f3c1c08ae9062e24d209fc0a516320eec0ca80a3160e0c2c1bb8b19160e0f542078f371e620e041e7831c801f028c1bb800f07960cf41a283bf1c8e1c2401f8c6f203635f4600813f04660c7c0c783b2868b391c01f850118dd0cf60528315001d0ce68a08360862b391c5a0400f81460ddc05180a5062a0efc1c0800f06720f246194339807e0ce40ac8d410f0a1f0c1e48b9b200a31ba19cc3c916810c560518381014a065405185f107963cbc18e83770ca60f2c1e480d92216105c19f8848814b00fc39e80a4839b389c0718eea814b0f8c05180a5039a24041bb831101520efc1238c6f1b1e15f418a8c9f02be0f4c46e431582ce24c4200870907960ec416884fc839b0f8c05280a3039a0d841bb8901007e26dc4dc8c9f20360eec0af8653079e199c6c786b90d5a1af429590410c021bb428b8862839b403c1b040a587c602920b2c1650321045e0e681170cb502f61e983db181d029618a80a501460e040518377007e091c18e8311077e028c00880a9025e163c38189fb017234c47518e851cb60d1c1a48339068a053c7298eb11d4239c46f186eb067a079c7558ea711de23b419285d5017a20342358bd50e961a6a225c24711450c5605280a3062a0cbc64f8c33007e456c3ec82790e0245ba18ac38118660c0c1df8247063a02a41e584fc814b0f8c0518377014905766498b55191502960ae80a30a5a029461e8c090776057c1ea830b0a7e071e62d811912d502961b083810a7e448433381190ab602946078c270be20eec0af83d312d5029635680a507762dd464b8c8b0a7a070c18a87ed0a1218440cd87511905029618583db08421f5c3ec87db106609e430888190f1200fc1ed86d1038e1ab408c853d02be24ac3cc88e50896263c5c6818516ae0424052453d807e25544a98b75192e322c0e18771062a320c1968c92814b15f43688ff509d21bb42e180a486b7070c1ad452d807e30cc64f832f06160eec0af84210fb2145e13c88e522dd057605183610a2a059c0ae803f01b245042ad858122de33ec1c086ad186626e44db803f0e2a14b418a8cf5065a22dc66d431586160f6c01f86d101962d5418a875f0a06357a28acc6f126e06ea051c03f0e7a0f8c28a80a3149627e44ea83bf02b2145c4268a0d12d228e228bc51513aa1c0c0ac80a313f214f450186e31c761d4c18183e1118e286c32b8a3f044e0b2228ac03f0e7a15c428b41c7838e145228bc3e30a2e164c5258901141a286c50183d322b61f6413c87011471145e1f185168b27028c1b0457187c61794525453d814627e45068a0313aa0efc1818168814700fc39e803f0a7a15c42c987410e0622444498a1b01461d4c33486631b0a199a051c3bb002228347fc91610f060bfc13c8389014628e22c9c03f0e82292a2b8c3e30a7a05ec0e48a4a8a7b00fc3a08a4b13aa14f401f874114360eec2f28a0d0da2240450186530e06224400883cf10ba199c35c8a39074e1ab435e83c30ae21a5c30086ed10c621ac13c882f01462bbc4f2457186360e2229ec03f0e82275428bc97f149514560958362823315f408c4501891245ba27fcd850f021c7227ec0b91d4506ee20281ba89c7032c5aa44a58aee452a020c04109490cf6020833c89b7145c44544b3898a2fc206bc42901ad01ae175806a876b1c3c1da4471806a11c221bc6d5086d10d62be88708867014447b441389aa19921f1c741007d00463748010878719a4331866f005a16ea1d0cbc50cc619a4836802d051d0e663818f1a83fb))) (q (q (ReplayFast.packedGroup 6 0x13e62d285f722263bd40758e3689cb3e4c70880eb1dc1084e1098f991f020aec770421389ca084c15a8ef689cb3edc1608ee889c3064c79744db83ce389a0e6c1cd1d4513260758eea896302648338222812f1c7c3618096895b43d4532448995222a5439f8a8a82a3231439f88ae812f1c7c22880970906198c3378669005a36120a2c151028a148a241d13108d711ac3a0873f15c111ae56e873d15bd11460d181a7032d10f65378a650e8229b2214c0f715ad107679f8f39091a3cea20cc1a70c76220a20bc1970c76260a1dfd06703a107ce07783be83cb07cc0f281ed1ee107ce7a481f31f290ffe41f911e87d73f7c7c98fd70b8600ca1f1c541069a06e2058c6b501610a861508ee9053e3b82150c2a10cf503be07a80ef1d710cf619e8e3301da37ba157c2af1da90f7e5be8b8116f62e1450c8b7e814318ec2fc80a087bb012420c43db95a22ae43a08ace87ab1d744dc89710e7a26d208bc5ef022d0f162048d56868b02741a243bf9bca03cc0054297877e37940728dee849f0a5c12743bf81d203bc7274097a146025a0fbc1f703d63e521c7c45710350b8628686f6855f03a46fd427f8bee1bd413f42a38bee136c1b683791ad907c615782a305423bda04bc09703c607c417083bf1f0e42ac7e2869b08ea0e3c04343bf85c2019414d804503e2025c0f18081071f053c79742e183e2389c0f88fc9032e3d7c04b81e71f0e07d47e282e11f7e1cac0f18dc30bee136c6e0829b01321a6c05a8013225a0db46ab846500ee2b2a130c08704c20efa0f8c1970536026483381f086570194022832a84c3053c87341f1812e09847ba81f11c710cd619a8e0503ee3dc219ac1f303e238d2130c261066a0e3c702433585361a5c04b81d103c6065c04c81f105c238bc395841d016a17dc009912d03ba21345614261812e07440f1819722061a5a0e8cbaf03e20794708409785360cd404b8e27035b01140e88196812f0cd40cb829b0132025c8338e38812f0cd40cb829b013206b412380b5006201140288e051c6e142c31485c9012d06b61b081ad008a38141308e36877f053c78542e185c2217a1ddc4e11a210d4e7c883531f1d0d4621488c8868b0b8c6ce43358d2e0a6c19a869a867b03d40748ef0866b0cf405c805b0866065c12380431ebe3f2401a850b0f1a40ec5bc90e91dd60afc7df83451e5d010e123835100860cd40748ef6866b21543cd878f066a0e3e0748edc86a33fa47b98855006a0f142854043848e010c7b68f750b8e18a481c88548087091c0cb80350a161e343c7903b0f7221540218fd5068a3d021a4c3491e910cf619e80b886933e1c1308f96867b0cf41a483511f0e03a47704351848e10cc0cb8351053a0b841c78f5f1ee63db47ba8f6b0c52171c20e9044871f0e3c0748fc707372f8c7e4438f9dde3bac77b8eed06a7017c324853a86a3065c2fb81dd002607421a4c247032e440c7c38f491f2e3e6419a878f0f7214ec7c78f1d068b0b9c04c818707350cf6123820d1e923e5c5f18f9880c70114031416b9aa61c240b542fb85a618ec10fc2751e01083e10f85f7059a444a01ec5d1034e0a040328d75041e0114325803d05f5083e1079102862b0194107831482f317e431d84b1031a05e471d867e865f053c0cc432b80c6021423384730bc50c56022913486271774143859a8617176c57942fd937a01d4533427f8dde43e2120cb1f1b5e32b2119cc4b183a070c5c141c7996633042178ca882af2a2c0ab8aa680831a8c02041c18382347c55a83df152d07065538ac307d62a620cfc0cb157505ee0cf817b15120f4c543419f954e2a2c1f38a9882f70f541ed8a9682d3288403b89dc82bb0574063911482bb2c8c0658b0282af089c069413f9ca2398c2738e6a820f0d4c1a8876a817b397c12f8f0a814b3cfc33a8f0a8147070c742408f9eea3afc1298fb6807f3d4472f401180ea01cc5bd400f8146248c1f1800f014a04840ac80a3002200fc38186e306c21ccc1e884091a2e1e0c06f82790fae371c8ad8c26807f02940ac80a3001e00fc39e8361011e327c3a6813f0f05023e00780a5024202f2008c00f02720294008808f090601340ab81070d96057449b81c082bb02940478ff907ba1e143df87c3038d041e2c08703001e04e4052817b032600fc29c87a1081e23f479b8733020e0d2483d4157801e04e400880a509060902047c00f014a048401f873d017a023c0cf8c32814b0f8c0ae870302ae365405288d702ba055c007813900222c440b48b190f4a013436581c18e0622ec363850f0dc21b742564169814a0574394831502ad05761f180a502d1055e1f1815d014a028c007803f0272004457c88d911ae2c1c1df873d168238ec13f8b19009a2ccc1ea815682bb0294051800f007e04e4008874106c22c1c58883bf033e0f6c682804d1666055e085832a814b028c0078139007e004405287410e7a0d841df815d026e101c228855f02ae15bc00689b713722eac119804d071e1ab43f48721038213fa119cbab0d960ea436387e90b76070637281d5224505760528901011f028c1b0803f0e7a1d0400785390272004480d89b7137231bc09180bd193e057c3d283d3009a1604365815d063245bc2bf8701011e1ddc3bd810710661efc2da876b06be0d8c4f5850f063e070403883550446185c30e86470236) (ReplayFast.packedGroup 6 0x428c14d4057842e0a6a01ac0352146010e02880630962065a01ac063042e01440a4805100c6078c02b80431f8e00d407a86871fc1010e0318051032e188c310861d0c2e01ac021818d05d618ec3438099012e003c228871f106a1c2405a890f0556006c69d80db0b7619bc35385d5075e061c20e406b80a2015c0218687067a017e2648fc28087014403180b900ae091c0cb809903c602d4021839b1ebd015e03180510172091c0cb86210c3a025c007845103c6389c71b8d111a2638140f680570d3618ec175806b1bf606640ca8147030e401c44e883107fd015e2e48687086638e4718805700bd07b66f7833d054e07b2148c2af1e5d01460288f9700c60c6c1b0856d0422142210ec2850e3501460318319063615b42b880511d7a08741b9849106c202b40548a8e843b3bd475e821b01c638da028c063063615c42b6821d04220142136c2a11c5d01461b9836103c61b7c10d8050843b15b4031821d04220c6c1b0831903c60a4410d826d05821a2c1df42c18b2e01742de86df058218a408b80330e52136a2b8c56d00c6084414c456d80c6155618d80b889b71ba41ff421d843a018a248c56d11663cfa1dfc3bf1d72038c77843bf81e203ac72742a1916637ea028c26d00b601442b8859484db38141368de4835b0a842ba4149835a0a6a031cb0b00c6025c22883bf0292124438f433f867e1982248c00f11d621a42cd41498292018c34b41498aaa0522246c87f0b350afe38f81eb8d7a0f0a0a4c063077e07aa01acf73006a1a6c7f4843310aa3f6c3cd85cf02910146314872b057e045a021c29b00a2010a0f6c6871c7107ae2288097001e23ac2cd85d310ea1c0c8408b7d17020c943128aed16fe166c0078b830c0e1f140af8ae7080a2dda0a5c14b03da07ac71a43bfa146018c14d8197013212341df8f86891b018c14d81970132419c22ac1d109b63d7a21ec14703310f7e2ce8f1c87b716fc74340638e3e0d3438f83df034e018c1ed84550e060e84391843d0ae616040078b83170a2e045be853105fe134405380ab021a3af47438e751d722f742e490f30d163afa22ac5e107b70f7c03185cb091a1c0c43f886f0e461d4c167855b07b6003c24888ab08aa32bc6228c171966070c2658f9287b7172c0d3871f07420f6c248845588aa1a522e5c6890135123624684910b951236031848d09231a4c04d448d8906003c34a85d508ab123485984551692178c0f38f73092239d22f1ce37092237920c8c12f0321178638f85db8d86166a2eaccb719661cec65a459d9e7a07bc6fd43df80c60ace851829883fb2f1416e863680c7018c13a80b880c7018c2f0871e80c7171c0fe868b0d12195c18e80630e26198c33786690566220c013801901690ace3898d6b0e3e160435685df0566011405a80271b090ace08a847d087a003c1ef40639616018a0aec54109020e74489409b822a0cbc2da40638b8e07f434484830b360ffc41a800f022a0114031898b218602d41599143003a026c0f4908913ea3b840c4815c889330740078a9083fb16742e3831d0baa1a4c5e282470e3e1b042ef81fd008a14f405a84490136176638386408bab16742e5c5550d2916762e3831d0b961a542ce871f0baa135401686c90bb117561238d6b0e3e16042ef898b03f916761ff859d0b35172e18e8693096a172c2ea861b0bb335ac381887f0ab619044188829004e02d22eac87f0ba613d22e5c2b107fd171e18b80b88b8717e45d481dd003a38ec3e945ad808a350a22ac5ad1c65114e22984548b5b3dbc0f38f928adf38cc6f280e71bdd15b67f48f97057e3f4a238c4711fce3bcc1618fd088b315bc71c438f80d241da0fec115071e07f47ed8fdd17c638c20fec11500be173c3cb87550b5a11647f2845703f9116629690011f6d115622c8e3088a7114c22a8e3485df17e431d82d30d16078c88c81dd05de0d9c00e87d31c7615b4866867e89fb13f42df80e71de607a476e45bf9cea07a475d45bd8b7e17147b9454b8a963f922dacf0b1e3a07a479e42b39ea63d241598edc856f0b0c15b8fb68b673ecc15c8fd08b5b38dc71c88411c690e3e7b98f751ee238141c78f6c8b532d6c5b0873f16b9112638f86bf02b6084c224892912421cfc48e45618ac2159c683911122260194042813108e61c422cec1150a7a084a224c4491105166e430872e8a031404743448f9d7e3a1c15a8e948563084c0c7c2b11166063a246c48d1fc2123c75e447188e207d471c8def058638ba238cf751dba0b0c7b54237908a07640ed82371ffa1684853411588e204522cbcef51c9e09b476e45959ed63f4c285c26d1d690b06280850b04da3fa41608ef48b271cc47fe863c8ae322cc052454d9ef615320efc3c505aa165c0ef454b9ee209547d944718a9607a40f78e0483fb3fa47f28f731f6a38dc7cb85c503f90e962e281f5074a11c22b7ce1d0b5a37ba2a5cf711c6a079c7ca45399fb238c40f78f90831f063c78e42b18a9614e47cc82b11f6d152e7d68fd5056a3e3a010c0210b1a355c39b850f1ab514f669484d5217514ee88b8a8522d514e615f82b91f0114b63148645108217247b84517897a152c26b44498f7a17fc2248515889a135a247c48f1fb5142e7ba82c11db91426743826d1e91140675f82c11c9d0a6614c888089fb3a1c0738ee0891b3604248848d1d6d)) (q (ReplayFast.packedGroup 6 0x3d403188e88263166c070861f17062df42668b7a822f000c32686530ca242a47a380f5178a16a4089c827010903d62cd8831091903a643f8bd501c7248448e8741124902167c38fa3056a3f22036c0030066026c34684b500e201bc326865300da0d840d6903f008a3d1c05d80850c3e3ccc1ff86dd10fd038600784ac80df00cc03782290167000c058c6530171028630985eb13dd026e0f28f8721563f12038c45503a23e1a037c00300660bdc036c65306c240fc04a883708aa17047a4406391da1d0447840338066000c028c6530639010e14789ee8067010c16d829d00061a3c348831706c201443ff859b0dd2015c02c8fdf15ca3e4c7b785c50066044402d8e3280b301644768b8d0f96133c2628b891726111c240854100bf02341cf40598e7e183202bcb8316fa2e1c2688fcf0e563f8a028c0030d1e026a021c21300061a3c34880431dc23bdc76e8ef11de617bc2e281e9006a003c536873f0e82132c2cc8d6f0c1100d601a8b828087000c348868f042600c402180511f323f9c7ba8fe30526134c2678b8c80a3084c0288f931ede3ec47ef805d0c5e1714019873d022d014625080511726297c5c684cf17110146250873f0e82134c2cc884f00b240ac3078b791f29010e1098b83006a3e4c7b78fb11fbe01742e280330e763f8c3178116806b13445be403180061a3c34881a109fa000c3478115008a16d4844801d016d00960cc8023807e3cba010c1f10e8d001e19a8f5f1c4e07d47e24003806a00c40ff8007004a19c401a8003082e008c34f802102f211841e480b0804b000c011869f006a001c01080a109aa12bc021817900620094100827b012d009601a80071a7e00c42fc80030536105c012890f228207842ac858106f60df41b6836b0a8d010e0188003000e00d417281ff032d00c601a800705e2000c2fc8031049e0b948898096806300d400385f900420b940314023806a083401a80070006069401186710b86065c2eb82be8047001c34380350bf2069401082e50142443c86680230ab62f6a010c0032146065a00bc33d00be389a003c0030d2e1a6c00380350006093c14d82032206025c10184750092350a003c03500061a5c10680030d2e174c01a8043000e00d400186970d36440c0ad83150bee069405c890f046a44b422085bb09be0a440cc81950262163c232837f0c49001e0018697032e013c01a8203000e454c887400780061a5c01a81970406001c0d285f70bae1ea434d80170546202a00bc0030d2e00d40cb8203009e1a6c18a82f90522065420391532259000e00182050069000e00b803500a2000c17d80b305e23af471b80e31de9000e00b8fe9006a01440de8f731ba2374c166831d048e09d41048fe50d2a17a40f18e3701ea019488980030bfa17ec0108137042e01bc00a8473048a021c0a283c08043065479f4017806a0144166801705de17e42e1859b03ba008c20c40178292014401a82cd006201c400b8021068a1fbc070809d0b5617f42fd824507fa0f040b38199028e0d9c2b383ae804301c400b8051006a0b3402b9003003a008202bc071002e014413a8209006a06f416680e9039a0da4238401780a209d41048035059a211488b81d903b6004c03680350b42001434a9109228215642ad8fab002e12f428b84d70a860e22018c051029200d416680f500620d143f785ab0c5642da018c14900a209d41048247006a06f416680312226015a018c14900a209d410480f50d2a091c01a81bd059a16ac2fe85fb03ae083c10b80150062012c1228779032a3c2c7a08e5f1e7218a42498112842f0214040847302622f9c39191090ab21c42107c14900a209d41048247006a06f402bcde51c0a38e471a820f00ae1e5a107c03b0292091c19b40f5806a01441668005222e44440ec81db046e344c71c8d111bde01b42fd8d5b01ea0b0c717843d1209082601a80510b4a083c34981ed877e15ba0a4c03500a20b3418e4051856600d41028051017200d40a480b30d160bc471b8fe101d63bd20a4c317050a3dcc1238dd11ba600d47f481491fca1a542f481e31c6e341c2d69113222204c4239801683c707d41d286e90b3612340c6c6e313f5052634984f91fc1014601a820500a200d416c85f900c7243c0ee4051806a08140288695006a018c16b8069012a0c7429e91171aba14ec10e8137029203a40e6818d1fce07d47ba41cda04e166a0c6c3690b6607d47a982b91ed5052601a82d7071e162c3f781a50776387471c801701ea0ae413640f587fe1bcc38f406380a21a5401a80b9050a0c5c0318d070b5a444c88880450ac204c423991090e46156400b4063806a018c4878021806a10ec0104063921e091c03181d903ba179c07480f51fce3dd41d281f50dd2166a07ac24701ea3bcc76e81f517c503d615b82bb06d23eb2074c5a909120ffc039800f06fe27fa031c4591c721eb402bc7550a5901468b88361006a082418b8043921e443a01ac05100c600d402182150535010e01a806300ae0854021405780a2018c01a8219029100d601a8f9700a23e1c0318057044603a47438267008d03a6028806300ae088c02780351c223e1c07490831dc1015e028806300ae00d470880511f0e018c0f182171e920d2407480f51dc23c747c988b30d0e10cc1a98f98812f0a5c0e6406b8a5e1aaa01ac051006a) (ReplayFast.packedGroup 6 0x56c0508625004a005c1ab803d1aea11dc23482f906de0dc4329878106c2137c1ae85228143000c340815b004617dc0d287811756008c0d280030d02056c2e8864d0142155c2fb878109be09fc067c20d0045026e04d8e2681670dfc05940bd9b1614646d540b7831a21fa059c0650a8a44da04ec145099a130c652409b9c3a092470240319eda00c47e04059838e0164024ccad0e7632aa014c1ff004702cc00180230d0a01240db809b005101c626284d11975012600185dd013a01240388215013b000c01186830d0a03ba04dc1370c6619c411f81a70d061c4c33483270f01022e2ee8085809201c632981be804b009423a8096806700cc45e4057998e003c56e4043809611e2012c02501ca01c2014c0030ca600a400180230d0a0dcc02b8042810702b482f404f836e025402280b68087008c02180030d0618cc340808502ba0d84014837301061a14027838303461f2c2568385001e27745be8b7b170622945c040858006008c021836100520dcc041868507fe043c0de8ea31d0e0a7c74a40838d0a1a0402786830c6606dc7b481b30446166c0ae830b08a601f65bd8b8b0e7e2e22021c0030ca6008c01482eb00061a14021805780ae177403e4057822206da021c00306c2010c02b405980ba10bc1b281c680af000c01186850d02013c339802905d61a0c0d982230b36016486e40298006194c00180290bba015c03ec049022500fe0cc803e80af00a4001804380461a14341800301060212019c00f12dd00c61248fae8053000c01186810d0a00a434180310706194c111805d06c2154c0568025804a393a018c0230006194c34280b9036d00a601180030d021a1404d8653005200c4339802d006500c61b0809b0502447408d8eb3006212b438b800f04ba2df405780568067000c3288633034e166c3de86830d020ba4339866d051e010c37b855f0a221514256818b0326003c86e8f3a8053000c01186810d0a026c32983610d0606cc0d685a90ce6038486e4023800600cc014802280e33bac0738fc28053069c0a3865310de00a4215835105ce118a033c08b02b618e40d38831210a3ff413b405b859e21ba018c63902d5009675180ed1d71008e0188033004a016c10a802280bb1754454873d0e7e33a2011c27b00460e040cc402580b601c40188033000609f42ee81bf0092013c00d802480b700c410880030d2200cc045803106260d5c0f6401d803a3fda02bcea31d0e0a54727403180e2000c019865306c200c402b805b0006194c1118553070e1a743288639034e0174384832f00ce027423182e7017a035c09980cf01aa01f426b40bd817a1382033c15b0f7a019c14786f70d521c842868bc709ad019e2ff84670a2901760d38d4d048609cc08080150052019c3de846702f21aa202dc03100e2015c00180330446194c2a98361037a0cbc72f405780e200c404d80030ca6015c019855306c212b419780a91cbd015e038803101360094475800f11410096001803300e2166c0d380b10ca218e43de85db0dee15140124031800600cc31c8691011600c418c821f043607b2018c003006601c402d81a701e21f2c374808b0d22194c18e829d059e03cc046803100ae01647c983eb00ba3bc2018c0330006022c01840f38d2207b202dc1a701e21f2c374808b0d22194c140855306520a74167811500ae01642728e3300b60faa078c08b0ca60d8431c80f10632087c07181bd0a0103c632983610b3604542a981bd07b501c60018071006603c413d8d790d1a03ba072c0f301ca3bc2038c14b00e200cc09880030d1e187c3108260829701c411080030d1e01c42cd80030ca600cc2a981d6823736246e0825f1a6901c6019811b01e201c4098c61f00061a3431081a70f9603845be813108722e047168b7a81e31a3c00140ef83b603c47e180ef1c6503c607880f31c4d046e001868d0d1e000c32980b903b900fe01f84e081d317743298383037d013e0a580e91f0d00ce019804f0006194c1b08385033245d2019c033042200cc0018287009e177434781bf003617740d1864d0d861ef419d86f70a1a17fc3c0811b086d044e10a81be81d3052c0fb8e10810b07cc7138ea301e23f0a041c28d0171013e00180330342020c074804f0346194c43f836117aa0214016889d01aa06548ba40e9810606840ad80e8810b0214247824d032d020e00186530342020c08983fe8107068417a80030106194c1b088b322e907763298361037a076e75180ef1bc9013e027915e83b3166c0ebc65306c207460de830f1d4506f6241800f015e17520d0c0030342000c01981bd03a2000c18986910d1e0a1c81a847d0bba12d41b081a3063a0bcc842859b0a720f7c0cc84830a7e003c05485d5213a071a0e8c003006606f4348831303d907360078482837b0d5c0d0c3190562038a0cbcf8105523eda0a2cca9098232ea074c003035a0bdc0744083835a0bdc1ff40678106135c03384bc806700cc0a2418f85c217fa0a4c00908de34d2019c00300660c640a4831b06c206840cb818f01c50686019831b0006052418c821301c60d840198197870e066403640e387fe038c1a541798bfe0a3a0a4c5550065051e5ea887e828b045c00141378ca6000a08bc0b1036d03d67b88ebb04a63eca037cf6b1f5a094c75a406da2f6397a019c03300de01b408b822880c7)))) (q (q (q (ReplayFast.packedGroup 6 0x3400b853f157a149c45688af079e034c545830501361c0c55c84d1011a02fc0658abb118e19bc28f86e10dba12f4863855b09fd026e006801700472b0c00fc73b070a2b0200bc00d07962a9c4e28199002e007c529809b109a2a6401189f0813700340cc8017003e294c4e2853307962a9c54584a51571007e1e780d3079624040ab808b0172007c72c402381be207c8648ab8802f0034241800d138a0e0c5328379153219e455c400d879e034c1e583b70af2003400b8b1702b202a40ba82791042008c509853f18f2181c63a4023a19231d200bc00d0af20f3c06983b702be005c29f80e3070a02a40ba877704f2037c41080b3004627c407487030136365462240239642181c01140e3802e057c0714017801a06540af8579079e034c1e583b7002e163438180a9017205d4693877704f2037c4108113020e27c408a81170b02243431891751cb20d2c3428227123a16244964117874e2f0208ac00d0145005e0af800d0af20f3c06983cb076e02a40ba877704f2037c4108113002e0de402e8bc1219214c45154113964243244e9410793e2288c62283ed109a305a051c3cb0dae0de46c6401793e2005c0fd8a08801b0f3c06983cb001a041c05480b907020e145b68a51061e24042f289fb181a0c740518c36820f003429f8579079e034c1db815f01c60e1448080a902ea09e441080b3013603a65e0860701d1026e0af857902ea1df43d7818512ca258c60b85a3044e0c1425f84cb04e232bc32188c70cde104c04d40b3817a2f0405940e38a7e0edc1c2805d0c0e0d92059c2a51945028665f873b197900361e780d3079600344a1819901520284480808b017245d401b834b1cd1028600683cb142629441c1837916da30dc33c8c74801b15e41e780d307960edc0af800d020e02840cc80a9017205d413c882110e60444480808b006e39648ba8e69044e038a050c107001a15e41e780d307960edc1c180a104f22084439819902220e44059831d22e904462688cb6820f00341e780d30e52041c27b84d100b9041e0068729079e034c1db810701421dec13c87bf104243242bc887302220a942658ca3100232ba088c3830b5227cc1bc8c06821f0d1c0da40a182be15e438080a0820f1bf40af857907de45641f287cf0efe02860b9881d014100361e780d3076e041c5168703001a282448089ff044e0f9c51187010eee09e43e68821072e0c7c5e08885110e149429887271455041e2bc83cf01a61cec37e8a2b11aa1ddc13c87cd1042456415289ff1442200451284cb068e3a940da8a2682031c0c20a886e81cb041c07240f3917e003c4b840f19896003c55040ef94ba003c59540ed87022d8a074c5311985039e2658cae81cb091c45385490a0d038684f81650479027e123809f006d03561eb823109e1033e1eb830d229102f62939100816f06a40d383b5128502ce846854c814302840c2404f809e19f401640b193e22c9a050c15f0a35026e2018694812f1b440e28362811b15dc0568bdc8117423404f85210b25018e217857b00c502164078551092d01ce03982fd00ee271a03cc07914f63bfc0a04083870a271203ec6ad0ea101ce09c807305f901a6217810b086a40540bb406388861252028c161154d013e2048142807f2c5400b403d82460f4c29b40318ad60dd2014ccb519561d4466140258dfa0e8a011cb25001e295a010cb1f001e295200dc159162d005e00b90ed189d005e1fb8d0f161d001e5498ae10cb22b5a001c0170006001c01182d70ca60c7400382050045001e0018023002e0084003801b004a01a488782f10d3a194c403853d036d00963f785a10109006e0038023002e000c171804f0042000c04580078046008400b801b0fde17ec034910f05e2069400180b700520d5c1408007091a194c3e5869d06c20ca4012907709aa01f2014c0230042005c178801b016e000c0ec80230042005c00d8379222d006e00180b10046005c171802105e206dc01481d5078a000c018801b01d20f52018c023034a000c5d587808053000c00b802305c606dc2ee81a505da00846e285af028616ac034912d05e21a7401481d700c500a61c283e3007e035426b40218046005c0018029022e194c5f04017804600c400b80030042081c0284021804600c400b8003011a00f488985f9016e194c1b0805d07fe00841408082811b008c0188065002e000c01e911106fe026c2fa90ad036e194c231403d8046082c018c0030ca602e400180f3012d005e011803105b2069401e820702b601940ef800306260b3416a80170d220c5c1b0805d017202b475c806f011e131426884cf0e56028452f8cf4802f00c4011803d040e005c0d28003011a341c2d6854306fe1a443e580050f2502360188003007a0c4c011820705b2056c1668017034a1a4418b86510c9a1f2c1b0808d017a052405980870a8211e42fe87e28143336466d873d195100f601e800300620a2405c403d806203cc0014031800602c40018023034a00f4018865301420d840e8859a8063008c1058030814319c40ad8146807b000c32980b90006008c1c18031007a056c326865306c2069432887bd0136046c88e80b3010e1b0c354409b870a0f7201ec06505ca44e41bf85f507ba06da018c0030162025a012c09b1ed2115c01840178046069400185f70ba2033c34786810d1a) (ReplayFast.packedGroup 6 0x3f45c289011ad60f0c60f855b13b6038207ec9790b06332c37e875b06b2121407bc32d0141039600791070cce1ab465582a51042184401440e382da2eea070c309018a32f2034c4d31d91013636983f522a10076006801d033201a48b491070e06199c04586ad009a038c276810b10221d6405380e081c700740cc8069220e1c0c045804d074e199c35e86ad001a194c41a809b1202003c44289ff14460f0c5e080ab09a221fc410882b0a4218443b281890ea202fc51080f905fe0c2434b862313b901a6007800d220e01e433386cb009a042c053805c803b003400e84ab003a003c069800d00060ef405b8a13128a21d463a80e318f10076006800f003a01a4682805d009a01e4071c10b014d0226627873b189901e6515873b145901a6006801d01ca01e403484010816373428880e280f314cc1bc800d02ce003c1c1870901122bf407b8cc5183625b46248b8101c6048c03c8541194d03de0b3800d06f21c2457e8383001e042c07e810701ee32da083c00d014d03de091800f16fa03dc60b40fd925e311407185cd0a82310a07bc1af14f50396006801d001e034c44288870d860224071871f144e288c2a08643015e288421784cd09321fe4410913c81c70034361815303721dba00ec00f01a6003400e8003077a294200ec01d001e034c0068003077a25144a186c30e3e026c3e5864d18f21ef463a810b0d521734639401d801e034c006801c81c3003c4368c4481bb1c0c045401d803a284a06bc4d101f903562bd8392819f082c19540b1841a09fa051c00d0731025e095809680c71304031401f862e007a04fc3c52005026e00686b8811700341d44075801a0d52034c5b901ad00f63828436806f003406e40258b0a1112011c6a104b5007e1e686b6803b0ef4001400d876e0f2c1e7800d003a2afc5408ab1003e1c0c011802514b200dc6ca80f122c20c341c08a6c806f2ac455f8a5907ae0584540844902020c0c11386570cde0b2456a402580460e04006801d157e0f3c540801f1202112418185e501e22b3c53689fb038602e418e80ad1d09008e00e800d07962ac41e78a81157e0edc4e5802314b20f5c188914880470074006801f159e0f2c55883cf15022404224822701720664056808b1cb1007e00e800d157e11ac1c2801d001a007c52c8adf07962ac41e78a81157e0edc4e580cf14da0e0c034401f801a007455f801f004600740068acf079e2a040568abf062202e41e58ab115be0f6401980f3076e272c0cc846b1cb6398436182cf080e00dc0788e69007a194432687ab158d008e00e800d159e0f3c54080ad01720f2c5588abf15be0f642248023044e04bc012841101c23a5a034c73d15b9009600e800d01c62afa011c00d079e007454083cb1562112455f8adf07b20edc4e5846b070629b41bc80f114f620cc3eb8984803f0e14235401d801a0f3c1e583b7001e034c63d801d0a7e33042be88d50eee037c011801f19921c0c6ca89010162312a00fc3b7079600341e7800f01a6007429f8023196633042be8c7b11aa1df43b1877709b2057c2c386fd0eb60d642428cbb1a4632a42678565003d008e0078cb3198215f463d88d50efa1ff43d787630eee1f3406f80a902be112411383051c42008c1388b27199204bc2f2809f189623442a7802500d2138c65d40698cde07e40c3886e804b32cc65481c70e71008e1f78024803f0e045c1401d801e003401980f3076e28a400f801d120222ec5938bd510ca2434660401d803e0f2c006800f18f6057c1e780d31992161c37e801d033202a465980b90afe1c0469287770eb60d642428d2319750076006800f145232a403a83cf01a602a40cc83cb18f6057c1db8cb3017201a43b08ddd19820bfc00e858101c9007e006800f14520f2c63d83cf01a600cc07983b70892089c00f8cb30e021ddc3bd80df0f9a1efc1f68b270bca312c1f38397063e008c486886d1981008e38c86510c9a092a00fc00d0892003c1e58c7b079e034c66486fd07de0f94659400d879600340078741020e007c0118ab3152e1b0c1c2838309de043c4e18a63155642f42798aa880470f2c006800f020e007c04d8703079e0d843a083b7004614fc1c28adb1186230455180a311fe22ec3388a5b17aa058406a81290a3a29bc25f8a7881470034007874100460e1429f8adb0a4e028a011c3cb001a003c083801f01361c0c3a083b70046230c4608aa3139a14cc09180a311fe22ec3388a5b17aa05848a4890d05fe2b6c838869a8147003400787410796041c00f809b079e0d841db8a9306062b4421087df06422f02011c3cb001a003c083801f01361c0c1e78361076e1b0c1c18bc509de41b40878f63217a195c01180a3044e03dc181800f08421f5c3ef87b106420b1c2c881c3025a29a207bca9d153603dc54f40a393822a3c5438a8d09e6298200fc1070e060f3c1b0800d0e82003c1e5884d0bca1b8c3a980a314b6231c32b8ab31526007c0b083d705962b5a083c3cf06c2003439f800f07960edc235838314e2041c0e08aa5130a1f6c3df89f3070a273a083c00d01d3003c071c37908d5026e1e887ff02f5008e29385331391007e5418017844e2a4a006c3cb001a2a9c00b853f157a026c0118a5302c2007c561884d0ffe2a641e88ab9025229f200fc00d003e005a011c09b001a005c48080228137)) (q (ReplayFast.packedGroup 6 0x384412c8e0c835b3c4c73382691e7903d670082591c15013607a804d04ae094473d40e181c2152a026c04d1d35012e2cf861f09aa15041ce804b0f9637220d2c66f025d060e1158696819b121c26183e1019a05cc0c18b1d0a0623ea031c64300c502ee05d85f4831f1b640c7402d834e00b20d0d0b50d31067e006871e830f19ac0c341978aba1b9a0c9cca5001e2b1208ec19f151501d608e8074831b07a470940738022003c03941699956003c5644011802205a2004c8cb0012374412a8d8883172ae455b907514c9061e226861703a505467ce8f7903ce38fa07fc15101fd061600e8a6482f72b0400e8cc682f3003c536874114dd05de625801d153105d657282cf1d8505ce06f881f0f0e201441c84fb120505ae0798ffc82cb134411641318c9a04c20b0cc7b001e2ac209fc13f1c2e2afa0aec00f0e7e2b4a044c08906c1024e12380928177091c05d415b848e35da01cc2470071055e0e48360803f007c1b04153848e12da0a8c2470a91043e08783608297091c6a94149848e42320a3d04d06c105161239034828709d41b04141846a0d8209fc2471ff504f612381be8273091c18e4137862e0d82064c4b3120e1f14064875f04ca2d52099c1f51f7101564c8813f04ae3c9477c84e71e5900b60168054826300b43f1412f805a051a08fc02d023d04ae016832c824700b43de411b805a4202051c02d0145045e0168780822b00b443a4113805a3612088c02d2275043e0169040821300b47994107805a1f22081c02d1a8903f60168bd481ef00b414740f3805a20c2076c02d0f390396016885681c700b42dd402f805a00ba070c0e11efa09447de40e184d609647ac40d989ba090205acf5d04d23a7a052c0b50149029e05383608167069c0d1849d036101361348f58805b00b421585b70b72169c059819b07861c0c437875307a203cc026800f003a24bc4b28961119e04a4035404d809a230c3a088ae81670f54026c0f3009a00b4836897d001e2312026c73f009a233c00e88ae809b02cc29984270e7e43044b689651782013445740b38166221c00788788167109c8608545005a162c2b180f301b2038400788cf125e038c4be8d1901be207c1a080b281c741b401640e181e600b4457873f20da231206cc6c501e600740a840d7883e000a02ac23900a90356659800f159d034e63e800f15650316474800f113d030e7d081e71c9502fe573800f149d02f65ad800f14c102e61418e29039e1f02034c06921e102d605a826b04d239a205ace5504de3c52036d17b213601b204bc6ad0049023603b80d48113009c00c80b5093901f65cc801d14dd016677e8f4302da39aa026c8230f7e208413c881f01be0564085812113a204f40b84029801a0cc2012d13d20321d4200ec01d0a7e00a403e87e10cde00b42028025001e02dc05140298052025c0078ccb0a6225ec03e801d001a32dc08880ab178220843fc8611009a32fc22e83ff00b2135429480d7063a02e44138ea880b332dc6628cad00b21d443f58498809b00a40078cc500fa32dc0558097199625ec00e845b195a035c1c080d3009a2e1c1878c2109d62d6203ec025001e31e4012800f012e294463e8531128a250c2bc800d18ea13440558bc1104218440448c770cde03f40a38c7300fa1c7a044c025001e025c5288c7d120231d40558c0d0a6200742bc80e507022db2014c01d0a7e00a2026c827018900a639d8729004a003c014809718fa330c3ae89750c560224046900f228203641ff855b009a03da046c0970e520074061873b001e330c01483810b36009463e862b0112149c05584d101a602e4187808d017e24c41ff831d009a3aa426a80a080531cec394800f017a030c0558bc11042184404b8cc300b200a43b386ad001a23e2061c00f0e76025c65a40c181b20d82026c4cb01961964752881f1bda0f1c254854f009900960498025004e00640d181a7001a029e3298988812f0e1400e4025803a14fc0124093801a37640014025803a15e4007800d0006376407085310ca6026c33386ad0d7a041c06b85e50e0624046b583c30e6a1cc41c0855b13b60f4436686e1005a3614313887b044a00940c28c1b19722e0405580e4804b14c40068003077a057c00e8579001e136407180ab09a2029c5e0810d0212207c4108ded0c223a642118431012e239c5bf80ed16b6121c81180cb02061bfc04990610bda009204bc531178220843088e990862108c4118819103e20cc3d880c1090e216c0728645180e246c42180970e86030c04940c192ce311c60c81c3012e0c241ad86ed058a0c8c30180c10e9d038e2bc800f182e2df465784cb01c6039206bc01d0a86199c35e86ad0136194c39d85310dd215e400783650eba044402e85911042208c415861110321d941c08e990b3610b406b83ff06ee41046998e8e81af02ac2bc800f01ca0c2405080d7088e13548284107801a000c6ec80e10cce1af4356809b0ca614c4374801d0af2003c0838d6b07860e04059855b10fe13d4410851f1a921a5430882ff097e135c25e80bf17ba05b40558ff10309041e00680031bb2038433386ad0e761ba40078365195a0a9441086110ea2017207ec1f915da02fc17f8bdc81cb132c065830917b9038600680031bb2057c00e8579001e441c04d866719861af426c852701ca32d45e0881f0702) (ReplayFast.packedGroup 6 0xf44051404b94ca010c062811716fa03440258b81114a2dea08bcb7f01ea2b9c53280430af2056409084cb02c637ca002c10b0009039e60e801d1515004600884d101cd04565db83a1033d040e0d783b9111101d655c801d01a900ae38181a9003200ac0d18081070a1b0c045807481ff0d3c51440f79a72067a028c00f158d003600680508007003400140b5801a02d2076c00d1b9103ae006840c8097003402540e9801a065a053c00d014d038600681468113003404440d7801a035a059c00d0165033e00688e08187003418340bb801a354205cc00d106902c60068114815b003414d40a9801a040a052c00d0ba5027e0068698813b00341d9409985d2052a04acca9003a2ada047c00f003a32ea042c00d02ce10041d8408396da003c531408192ea003c46040798e1604d2038c00d05361a6405a8099013d018600690bb00c2036c14c406f8ce2000434d406d889645c40ca832700de00340d181a700d901be006809b22e20f0c09790a3014901a63a08160808b0004488402f808a025401740679bc207d4746406580aa2b643a08abc80bf034c1de83b91581016e04e800f025901461a5871e809f03d4119801d009d006e028815f003501460288a5280b301e4514405595b6003c661404f9532070c545402d996a003c5684029801a059c2008029005a0ec2026c0010305010e5c1800f14d9002e0008138800b02ac2bf81551a3a10bc0424001863204dc002814500861a44347831308fa177400081a3009e1a145d5811706f21b940ea85ff06ee113403980390015010e0028041801a428a01fc4c7099a321a01cc03900b900162e380048007106c001401180e20352002c00d026e00fc34786850d22000c020800501d200d400882cd05aa0d9c047806f1ce60eac395838d18fd00d605480ad157100460068137063200447668e791d163b2c0ba81e9045d004601a800d026e0014021837703320042021ce6d1cf607bc6ef832f1ca901061e28004807f003409b81850532029416782d10081001604d800d0002428c00081370b8e003402d8299059e068400282d1008200fc19f871e808320d40c8403d8a1e147c23d84f4802b156c2ae8325001303b443d80f30e61000609b91710632000434886850d1e001400681370a7e000c004801515ca00f409788bb10de391c00c850f0a3e0b6c82584bb08f201a41dc8816807b017401b85430072017c1ce4039898a13440388cf30e7a33d201bc4d1099e059466c873d19b50056348868f034605140ad834b08fa166c02e81cd20ea01246544009801a000c34281370632019c2cd805d006e04f41a6833b002a0c1c00480fe806f04dc05682cd05a20b3c348868f001a00dc05c805502ca11b40384037859a053c72a8011835a07a472b4009a02e0b3c831400580020c641c44001826e0c6401b8011001200e41c281af00b20004347861f010e02c2000c13704d609440d5800d00021a1416c80e103d23e12000c13704d209440068319009a0b5c002803d00821a4425d848100d2000201ec00d026e0c64043803d00ca150434880430101013606180bb035601340f48e8280b3003418c81a705a60b4416680530d1e1a4431c812300b2000403484b90d86238202cc54100b1014e0068b0a8073002418c88e9006a003418c86c3161619341c2869102461aa40004009802200241c281ab0072003409b819922e201b201cc00f06320b4c167910521e9002600881ab006e003409b80390d221a4c0298009130e03840d781e904a209ac02080cf1f09014e01c83850d261a4400881ab001a04dc18c82cf035e010405d841b034100e61c28011035600dc09b81af04d6014c01c80830d2a02c416782cd08360542058c26b04a206ac4658e250162079c7c24083826e094434780830836030c16a81331c3d030e0618f8303ce388a061c1f503d23832041c2cf059a106c0418f9b03ce38f2041c1f50319015620d8de71d8a07bc7444053826e09ac128800d0632021c2a0861f00a61a1405d8055034e0b3431c812300b31bdc6a580f680ab09a412881ab009a106c0f48e9705aa3a0a029c69505a60b7420d8fba808309ac02082cd018607d40f48e18808309ac12881ab01c207d4712403d859a341c4c34011802206bc09b8319070a00f453280f513ba02a41de80bf0d662db46828b80807b0c640078a6d03fa2baa01cc2d90d1203aa008c6e9001a04dc18c81af007a003c0548055028a00e40ad813d00a60e140cc8e631bba394419d834d0022397402c844f0081015609b80a922e206c201ec00d026e0c6404181a3028a00e40ad813d00a60e140cc86c30f960cec38f8307007a1a3c3428691022e11f40c7818b059a0ee48318055155d020e09b9171026e020c1dc81b12132391c0d980ad02b906c61c281991ca9020e54c8abf157219e40414035863200d20d7c00d000506860d881a104de09ac73b41a18a163daa052c195014906160cc80a481eb06145c14001810e004400040eb8cba04dc34282d305be1a2c05c80eb001a0382075c0eb03ea07a400681ae81d703ac0f780f5001a3812075cdff01d63b6a02dc67100b60a6205ac1a10c7618cc34c402f80c200ba037c06f1eaa09a405a406f80de095c05a41b3815202b456740b580de3a5c1288e76811f023c05a825704a239fa0d8cf791d8e09a47e941af9c32))) (q (q (ReplayFast.packedGroup 6 0x1fc43b880558702166a023cbb7033e1af404d8003039a018c003822b008e05042ec4047976e067c00181cd00c6026c35e810f008e166c018894b0d5a01a402e404780022edc023861700aa044a035cbb7033e120c0018031129614ac2be81cd0d5a1cec00e8591177603bc40f810b01be28b44f88377189d01a63008109011a0082032c4870cb2451c065887680c725ec39d896e80bf1c3448c848b0e620b9c5d8405b89a215dc5ee4045808a02d434b4055813e01540a040578226268202ad1710159014e24181cd01262942028ccbb001e2b52025c06d02ad00fe04d802c800b133c002403d8c3e15043618053013606e40984031839a120c6828a51012605ba016c1eb1341007e556800f18ed005e5db80b8800f156c01840038006007c01f800f0102001c52d81cd002b00344638413013603ca003c0570006007c00b803f001e2a4c04081cd0e0602c4337802d0ea6015445a8aa28007005c01f800f1526015c00180cd0059000e00b803f001e2a4c01e8a5b093e001c32b808100ae012c01684c3000606bc06b8a850fc204bc058805f154602ec34d869500aa195404d80151d4a010c112881f0386032c3d882c48097015c00b803f001e2a4c01e8a5b093e001c0168577090e032c25f86570b0a020400181af150a1f8443f80b11546034c366805509b23a9440f88331bda0e542b4835e807b00fc00780171526020402b803d097e00b40e680cb0162419407d8054807b00fc0078a5b00ae012c01684c30aee05fc02b808101620154293803f01a606bc06b83b90b222edc4d0809b0d7a208435683c30c2213a47a28fcd0d2a21fc2168655065e00f2025c1cd007d009675288210ff21734012842f02da1ab407b403f80ae00fc268802c807f005c60f817b16522b040ac80570af2012c010852f057a0fe4539803e809700b4560817b1652056402b8579002e307c063817d0096144c0558a2b01f20c2429480428097005c60f817b1652031c02b8ac1003e1aec0168b5902e60ab40a6403f9996034c71d8c4c8067059c1fe8d1a803f2b5c0078cbc802f005c00f805f035d00ae5db802a803f005c0408bb7003e00ae338884d10fe2404054804500f21b842ad80a501c60504004401f833e1ab4000801701a602040e6848312ee25cc0bd8cc7199604ec59485830af21bf41f8809b0d961af4661822b09b21a6c25f8ea50a3a2eec40f8505024e049408680df078e1d6c0c0872d0c5a02442518749197a109426a80250041005e00f802b002e331c7238d051986149c65a8ccb158205ec5948159035e098c2688ea510a6207c08580df145634641bb8c4c805700ac007817b032a32d405580011cb645c400fc5b10672030400f834301d100ae56080179c8e0732006c5e512021c0c01f838b0066005c0bd802b01ce05dc5e18115074205241138383001a0c04021403381ba00cc00e86e900420144025806480a300cc3a0807480971d0400e88ad0096195c33486630cde044c0248063033d012e00e88ad025e025c0cf4033804214d42f2803f006603c406a80b10da2012c55f8cc1035e0ef404d8bb713421ab435e8751078618444318ff517061954747869680971b4401980b101aa14d40078ad9013606bc1dc8bb713421ab435e87510786184443186ed1fea180402186550d2d00fe010803f001e005c025840500a2072c437844b0182195c33786ad15aa2b6450c80d480a300fc3a08016809700fc0348016807f02dc0dd803e8093023c55d403f954e00740b04017801e005c56e913f0206058200bc00f0042005c01f80d3080a21bc56886570cde10a201fc00f004244fc1c2837908be41b41c189c3152e42f401f83fb0085005e480810300421c0c0078a9301020e2c05880a315a22b6c26680250d5a067c4d0800d025e03f46b28017060602647d2402180a22adc4af804b012a008402481690a62016c62181290e7632b40358c150ce21ffc09783d100de12fc37c406b80962adc04a8021009205a402d8c430e7632b40ac895f2252380c5bd87850f7e02c4653886d0702288202dc06b182a012c55b804902d20254010873b195a1b8c0ac8703118e328c0c9805b033901ae025804902d21cec4268cac809301ac62180950042012460a83f3070a288455b895f01a21dcc653406b80d601261c2804880d701ac0258ab7012a00840ac895f01b20344653837f1442415c0859069087d01265108ab700960254010804918e601f40b4873b195a1c0c4268c4307d22bc40458ca680fb024c4444049812a00840258a21156e257c7238cad0092047c6518379194e310c0858dda80d72adc4af8e3b18e606bc1de811480a3012c3a0873f035e014400788b1159605a455483b90229014602587410e7e003c4588acb02d20e8436b809b020d012e0288ca88087012c00784ad0096010c05e86b102f1010e03580bf0096003c5348043019a05e48368a6a80d7012c02180c5035e1d0403e8115227e0ee4041404b8096277453280f515ce056402180c5022e0484381809b00d61d4c5d583c280d7028c1e8809b01622e042938b7d16b62b9c5b1840f025229cc193806b21ba0f0c5bd841302d50486025812113b9045e08b8121870a166a08bc84d016219c43ff8b63170204bc1e8812920e201ba025c0f515ce299402180c5009605642cd80b116fa2e04085906920ae) (ReplayFast.packedGroup 5 0x1c35e8113025632ec00983ff045608ea009c3090fcd0046004848300ba026c00781cd001a332400180311296018c008819f000e1ab435e812b009a32ec1ff8d550fce200c18486110b3613b41c0805880230024241800100ba02ac00781cd001a3324018894b0232000c03187090c862edc3269171002213543488cbb090e241c24d8b270fee1fec0198ded0f7e312c6aa886d07fe0164042802912620e0403d82e30046166a008ce651d96066437585431d9e0cbc1458112801f003c003819f001207340018063025600e2007c4bf001a0024018894b039a000c0318483176e193400786ad0226185401c866b0d3a002c0c3807f01fe312a007c009176e194425f81cd0006018c00087090186033c01c844717b2054c072833301390036004805d09a206bc004805d090600c44a580030e76073400e80ef001a0084295811900c6164440f800f033e001c09584b3197d003e0048483000606bc018894b0a56000408c873b039a0074077859110421fe413c805d001a00840ac80630c862edc057885b10a605c424c849b0142016421684e7090a04ac22384d513ea04142a18ecf005e11ea006c4cd00490026000817f0095000600480dd000206bc001813f0e8242f404d8035001e0ef400e800d18ea2c5c00d811b0192134448b801f181a19bc0d2805f0221003e0d7809b027e1d04456811b001e231c33781a5002a03cc02f83ac801f06bc04d813f0e8222b408d83d11572037455e80350a622aec5ef8a5312020474073830500b500364a987d5128500260298001800207340008009176e001c0cf800300c6017401c812b006d0006004800100060044007874100a213145674009976e001c0cf8017035e000c02380dd0e06000400c802b004e003c06b87411522026c016805110fe1d4c080850f0a42147c3708aa1001a0024065834d002606240cc8381008627ec0e18ee31dbe3b6c7728ee70d26050c0a7806700762e7a009c0db00c22ee40098d2b01da03ac23f4027976e010402380190056000406e8bb7033e009c01f804500e2038405a85df10fe040434d850f001a039c02484750c462ee448780cb2172010c02783091dbd00fe1128703003200ac00082ff0caa00fc437887f0ea604041e886cd02ee013c073804900ea121c06582c50f6e1ecc3ab87c3214a129a01fc019007d009e00c8bb7000e21ec013866900ad009e00c887f0dc2015a00cc0270032068c0d380a680032edc00388c70cde066c371886f001a103c00080890055011e0e68a5100d6120c0238449039a332400186cf02be00c44a58063176e067c356800700ba3e7c0328059197604ac0108751101e)) (q (ReplayFast.packedGroup 2 0xe1401e80870016010c0cc80730c3100060008021001200c44a581cd0906000c02e800500b2015426780770c0a1dc447a87f30d5a1d942b289a080030024241805d001e02ac00886230b3600045db868f0d1a45c41878ea88003002400886230b36185404d81cd001a332400180630906000402e8709033e) (ReplayFast.packedGroup 0 0x44449171000222241c1800b0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29070 : (runProg 6 (evenMask 217) (s29070,get4 s29070 0) p29070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1018,(R Z4971 u102 102),Z1018,Z1018⟩,⟨Z1612,(R Z5502 u112 112),Z1612,Z1612⟩,⟨Z2628,Z6780,Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),Z4068,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1131,(R (R Z5097 u78 78) u112 112),Z1131,Z1131⟩,⟨Z1888,Z5719,Z1888,Z1888⟩,⟨(R u120 Z2867 120),Z6944,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4332 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1202,Z5224,Z1202,Z1202⟩,⟨(R u43 Z2216 43),Z5956,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),Z7229,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5376 u96 96),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6296,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3460,Z7492,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1035 92),(R Z5012 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5550 u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),Z6812,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4128 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R (R Z5133 u78 78) u112 112),Z1151,Z1151⟩,⟨Z2006,Z5751,Z2006,Z2006⟩,⟨Z2893,Z6971,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),(R Z4402 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1266,(R (R Z5269 u96 96) u102 102),Z1266,Z1266⟩,⟨(R u107 Z2240 107),Z6032,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7321 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4664,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1488,(R Z5421 u96 96),Z1488,Z1488⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7557,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,Z5039,Z1091,Z1091⟩,⟨(R Z1782 u102 102),Z5662,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z303 8),(R Z4178 u78 78),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R (R Z5154 u78 78) u96 96),Z1167,Z1167⟩,⟨Z2050,(R (R Z5774 u96 96) u112 112),Z2050,Z2050⟩,⟨(R u126 Z2984 126),Z7007,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4512,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u90 Z1341 90),(R Z5306 u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2276 107),Z6088,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3283 64),(R Z7367 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z936,(R Z4907 u78 78),Z936,Z936⟩,⟨(R Z1540 u26 26),(R Z5456 u102 102),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3557,Z7653,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z5074 u78 78),Z1108,Z1108⟩,⟨Z1863,Z5687,Z1863,Z1863⟩,⟨(R Z2812 u56 56),(R Z6924 u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z352,Z4252,Z352,Z352⟩,⟨Z1185,(R Z5191 u78 78),Z1185,Z1185⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5822 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),Z7086,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4556 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1384 u28 28),Z5339,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2320 109),(R Z6172 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,Z7428,Z3393,Z3393⟩⟩,⟨⟨Z988,(R Z4944 u102 102),Z988,Z988⟩,⟨Z1580,(R Z5476 u112 112),Z1580,Z1580⟩,⟨(R u113 Z2557 113),Z6717,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z7783,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,(R Z4992 u96 96),Z1022,Z1022⟩,⟨Z1616,(R Z5527 u112 112),Z1616,Z1616⟩,⟨(R Z2650 u56 56),Z6788,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4092 u102 102),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1137,(R Z5104 u78 78),Z1137,Z1137⟩,⟨Z1913,(R Z5726 u102 102),Z1913,Z1913⟩,⟨(R u120 Z2873 120),Z6951,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z466,Z4346,Z466,Z466⟩,⟨(R u8 Z1207 8),Z5232,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2226 107),Z5976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7295 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z772,(R Z4624 u102 102),Z772,Z772⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5385 u112 112),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6314,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,Z7504,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z5016 u96 96) u112 112),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5563 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4144 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1155,(R Z5139 u78 78),Z1155,Z1155⟩,⟨Z2020,(R (R Z5756 u96 96) u112 112),Z2020,Z2020⟩,⟨(R u113 Z2934 113),Z6976,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4418,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1278 u26 26),(R Z5274 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2244 43),(R Z6040 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,(R Z7328 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1503,Z5425,Z1503,Z1503⟩,⟨(R u113 Z2510 113),Z6414,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,Z7574,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,(R Z5048 u112 112),Z1096,Z1096⟩,⟨(R u107 Z1818 107),(R Z5666 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2759 u62 62),Z6872,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u8 Z309 8),Z4196,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1172,(R Z5162 u78 78),Z1172,Z1172⟩,⟨(R u8 Z2056 8),(R (R Z5782 u96 96) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7016,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4522 u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5316,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u45 Z2299 45),(R Z6108 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z7402,Z3321,Z3321⟩⟩,⟨⟨Z957,(R Z4915 u78 78),Z957,Z957⟩,⟨(R u90 Z1550 90),Z5461,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2529 49),Z6480,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z7657,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,(R (R Z5080 u78 78) u102 102),Z1112,Z1112⟩,⟨Z1873,Z5695,Z1873,Z1873⟩,⟨(R u120 Z2818 120),(R Z6928 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4274 u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1189,(R Z5203 u112 112),Z1189,Z1189⟩,⟨Z2176,(R (R Z5829 u102 102) u112 112),Z2176,Z2176⟩,⟨Z3052,Z7098,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z663 109),(R Z4564 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1391 92),Z5356,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2324 109),(R Z6242 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7435,Z3417,Z3417⟩⟩,⟨⟨Z993,Z4951,Z993,Z993⟩,⟨Z1584,(R Z5482 u102 102),Z1584,Z1584⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,Z7791,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1026 92),Z5001,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1620 u96 96),Z5539,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2654 u56 56),Z6797,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4102 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1142,(R (R Z5110 u78 78) u112 112),Z1142,Z1142⟩,⟨Z1959,Z5732,Z1959,Z1959⟩,⟨(R u120 Z2882 120),Z6959,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z483 u26 26),Z4358,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u8 Z1215 8),(R Z5253 u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2230 107),Z5994,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),(R Z7301 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z776,(R (R Z4632 u102 102) u112 112),Z776,Z776⟩,⟨Z1470,(R Z5396 u102 102),Z1470,Z1470⟩,⟨(R Z2457 u16 16),Z6334,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3769,Z35,Z35⟩,⟨Z1068,(R Z5024 u112 112),Z1068,Z1068⟩,⟨Z1748,(R Z5578 u112 112),Z1748,Z1748⟩,⟨(R u49 Z2700 49),Z6849,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z272,(R Z4154 u78 78),Z272,Z272⟩,⟨Z1159,(R (R Z5143 u78 78) u112 112),Z1159,Z1159⟩,⟨Z2032,(R (R Z5762 u96 96) u102 102),Z2032,Z2032⟩,⟨(R Z2970 u26 26),Z6980,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4488,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1286 90),(R Z5286 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2248 43),Z6054,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3258 u128 128),(R Z7335 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z904 u26 26),Z4692,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1516,(R Z5444 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,Z7599,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,(R Z5058 u78 78),Z1100,Z1100⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6901 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z343,Z4220,Z343,Z343⟩,⟨Z1177,(R (R Z5169 u78 78) u102 102),Z1177,Z1177⟩,⟨(R u8 Z2064 8),(R Z5795 u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u43 Z3009 43),Z7027,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z609,Z4532,Z609,Z609⟩,⟨(R u90 Z1350 90),Z5320,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2310 45),Z6124,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3326,Z7412,Z3326,Z3326⟩⟩,⟨⟨Z962,Z4922,Z962,Z962⟩,⟨Z1572,(R Z5466 u96 96),Z1572,Z1572⟩,⟨(R u113 Z2549 113),Z6586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3598,Z7771,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1119,(R Z5087 u78 78),Z1119,Z1119⟩,⟨Z1880,Z5706,Z1880,Z1880⟩,⟨(R u120 Z2822 120),Z6934,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4302,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨Z2202,Z5842,Z2202,Z2202⟩,⟨(R u92 Z3093 92),Z7139,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4572 u96 96) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1404,(R Z5365 u102 102),Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R Z6260 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,Z7456,Z3434,Z3434⟩⟩,⟨⟨Z1001,(R Z4956 u96 96),Z1001,Z1001⟩,⟨Z1588,Z5488,Z1588,Z1588⟩,⟨(R u49 Z2591 49),Z6742,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z5005,Z1031,Z1031⟩,⟨Z1627,(R Z5544 u96 96),Z1627,Z1627⟩,⟨(R u120 Z2665 120),Z6802,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5128 u78 78) u96 96),Z1146,Z1146⟩,⟨Z1966,Z5740,Z1966,Z1966⟩,⟨(R u120 Z2889 120),Z6965,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 Z495 90),Z4380,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u120 Z1234 120),(R Z5263 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z2235 107),Z6006,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3202 126),(R Z7305 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R Z4648 u102 102),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1474,(R Z5409 u112 112),Z1474,Z1474⟩,⟨(R u49 Z2495 49),Z6352,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z7536,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5031 u102 102) u112 112),Z1082,Z1082⟩,⟨(R Z1778 u102 102),Z5654,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2714 113),Z6853,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4166 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1163,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1163,Z1163⟩,⟨Z2046,(R Z5768 u96 96),Z2046,Z2046⟩,⟨(R u90 Z2976 90),Z7003,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,(R Z4496 u112 112),Z565,Z565⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5298 u112 112),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u43 Z2252 43),Z6070,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3263,(R Z7363 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z908 u26 26),(R Z4708 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1521,Z5451,Z1521,Z1521⟩,⟨(R u113 Z2520 113),Z6436,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3546,Z7607,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z1104,(R (R Z5068 u78 78) u112 112),Z1104,Z1104⟩,⟨Z1856,(R Z5681 u102 102),Z1856,Z1856⟩,⟨Z2807,(R Z6919 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u72 72),(R Z4236 u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1181,(R (R Z5178 u78 78) u112 112),Z1181,Z1181⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5808 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3033 107),(R Z7065 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4544,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1371,Z5326,Z1371,Z1371⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7418,Z3339,Z3339⟩⟩,⟨⟨Z983,Z4936,Z983,Z983⟩,⟨Z1576,(R Z5472 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,Z7777,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,(R Z4052 u78 78),Z161,Z161⟩,⟨Z1126,(R Z5093 u78 78),Z1126,Z1126⟩,⟨Z1884,(R Z5711 u96 96),Z1884,Z1884⟩,⟨Z2830,Z6940,Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4328,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1198,(R Z5217 u112 112),Z1198,Z1198⟩,⟨Z2206,(R Z5854 u112 112),Z2206,Z2206⟩,⟨Z3105,(R Z7175 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z697 u16 16),(R Z4580 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5372,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2333 45),(R Z6276 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z7464,Z3452,Z3452⟩⟩,⟨⟨(R Z1010 u28 28),(R Z4961 u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1592,(R Z5494 u112 112),Z1592,Z1592⟩,⟨(R u113 Z2614 113),(R Z6767 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,(R Z4974 u112 112),Z1019,Z1019⟩,⟨Z1613,Z5507,Z1613,Z1613⟩,⟨Z2637,Z6781,Z2637,Z2637⟩⟩,⟨⟨(R Z189 u72 72),Z4076,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1132,(R Z5099 u78 78),Z1132,Z1132⟩,⟨Z1889,(R Z5720 u112 112),Z1889,Z1889⟩,⟨(R u120 Z2869 120),Z6946,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4334,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1203,(R Z5225 u96 96),Z1203,Z1203⟩,⟨(R u43 Z2223 43),Z5960,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7260,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4604 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (R Z5377 u96 96) u112 112),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6298,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3462,Z7496,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5013 u96 96) u102 102),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5558,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2673 120),Z6813,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z247,(R Z4130 u78 78),Z247,Z247⟩,⟨Z1152,(R Z5135 u78 78),Z1152,Z1152⟩,⟨Z2012,(R (R Z5753 u96 96) u102 102),Z2012,Z2012⟩,⟨(R u49 Z2902 49),Z6973,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4404 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1267,(R Z5270 u96 96),Z1267,Z1267⟩,⟨(R u107 Z2241 107),Z6036,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7323 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1490,Z5422,Z1490,Z1490⟩,⟨(R u113 Z2507 113),Z6402,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3510,Z7569,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R Z5042 u112 112),Z1093,Z1093⟩,⟨(R u43 Z1789 43),(R Z5663 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z304 8),(R Z4180 u78 78),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1168,(R (R Z5156 u78 78) u96 96),Z1168,Z1168⟩,⟨Z2051,(R Z5776 u96 96),Z2051,Z2051⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7010,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4514 u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u90 Z1342 90),Z5311,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2277 107),Z6092,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3317,(R Z7368 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z941,(R Z4910 u78 78),Z941,Z941⟩,⟨(R (R Z1541 u26 26) u62 62),Z5457,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3559,Z7654,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,(R Z5077 u78 78),Z1109,Z1109⟩,⟨Z1866,Z5690,Z1866,Z1866⟩,⟨(R u120 Z2815 120),(R Z6925 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4254,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨Z2155,(R (R Z5823 u102 102) u112 112),Z2155,Z2155⟩,⟨(R u107 Z3044 107),Z7089,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4558 u96 96) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1385 u28 28),(R Z5353 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2321 109),Z6182,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,Z7429,Z3395,Z3395⟩⟩,⟨⟨Z989,Z4945,Z989,Z989⟩,⟨Z1581,Z5478,Z1581,Z1581⟩,⟨(R u113 Z2558 113),Z6719,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 Z1023 92),(R Z4994 u102 102),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1617,Z5529,Z1617,Z1617⟩,⟨(R Z2651 u56 56),Z6789,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z194,Z4096,Z194,Z194⟩,⟨Z1139,(R (R Z5105 u78 78) u96 96),Z1139,Z1139⟩,⟨(R u109 Z1930 109),(R (R Z5727 u102 102) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2876 120),Z6953,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z472,Z4348,Z472,Z472⟩,⟨(R u8 Z1209 8),Z5234,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2227 107),Z5978,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R Z7298 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z773,(R Z4626 u102 102),Z773,Z773⟩,⟨Z1466,Z5389,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6316,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3467,Z7506,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R Z5018 u96 96),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5572 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),Z6824,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4148 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1156,(R (R Z5140 u78 78) u102 102),Z1156,Z1156⟩,⟨Z2021,(R Z5758 u96 96),Z2021,Z2021⟩,⟨Z2942,Z6977,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z532 43),Z4420,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1279 u26 26),(R Z5276 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2245 43),Z6044,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3220 64),(R Z7329 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z883,Z4689,Z883,Z883⟩,⟨Z1513,(R Z5426 u112 112),Z1513,Z1513⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3522,Z7579,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1097,(R Z5050 u112 112),Z1097,Z1097⟩,⟨(R u107 Z1819 107),(R (R Z5667 u96 96) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6874,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z310 8),Z4200,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1173,(R Z5164 u78 78),Z1173,Z1173⟩,⟨(R u8 Z2058 8),(R Z5787 u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7022,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z602,(R Z4524 u102 102),Z602,Z602⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5317 u96 96),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2301 45),Z6112,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,Z7405,Z3322,Z3322⟩⟩,⟨⟨Z958,(R (R Z4916 u78 78) u112 112),Z958,Z958⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5463,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u49 Z2530 49),Z6484,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3578,Z7658,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,(R Z5081 u78 78),Z1113,Z1113⟩,⟨Z1875,Z5697,Z1875,Z1875⟩,⟨(R u120 Z2819 120),(R Z6930 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4276 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1190,Z5207,Z1190,Z1190⟩,⟨Z2177,(R (R Z5831 u102 102) u112 112),Z2177,Z2177⟩,⟨(R u64 Z3063 64),Z7109,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4566 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1394 92),(R Z5358 u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2325 109),(R Z6244 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3418,Z7453,Z3418,Z3418⟩⟩,⟨⟨Z995,Z4952,Z995,Z995⟩,⟨Z1585,(R (R Z5483 u102 102) u112 112),Z1585,Z1585⟩,⟨(R u49 Z2579 49),Z6726,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R Z5002 u96 96),Z1027,Z1027⟩,⟨(R Z1621 u96 96),Z5541,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u120 Z2659 120),Z6798,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z218,(R Z4104 u112 112),Z218,Z218⟩,⟨Z1143,(R Z5112 u78 78),Z1143,Z1143⟩,⟨Z1962,(R Z5733 u112 112),Z1962,Z1962⟩,⟨(R u120 Z2885 120),Z6960,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z484 u26 26),Z4360,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u8 Z1218 8),Z5255,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2232 107),Z5996,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),(R Z7302 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4638 u102 102),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1471,(R Z5398 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2490 49),Z6336,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,Z7533,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z5026,Z1070,Z1070⟩,⟨Z1754,(R Z5580 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2708 113),Z6850,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4156 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1160,(R Z5145 u78 78),Z1160,Z1160⟩,⟨Z2041,(R (R (R Z5763 u96 96) u102 102) u112 112),Z2041,Z2041⟩,⟨(R (R Z2971 u26 26) u62 62),Z6983,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4490,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1287 90),(R (R Z5287 u102 102) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2249 43),Z6056,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3260 u128 128),(R Z7339 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4698 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1517,Z5445,Z1517,Z1517⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3539,Z7600,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R (R Z5063 u78 78) u96 96),Z1101,Z1101⟩,⟨Z1849,(R Z5675 u112 112),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6905,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z344,(R Z4224 u102 102),Z344,Z344⟩,⟨Z1178,(R (R Z5171 u78 78) u102 102),Z1178,Z1178⟩,⟨(R u8 Z2067 8),(R Z5802 u112 112),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u43 Z3018 43),(R Z7053 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4534 u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u90 Z1351 90),Z5321,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2311 45),Z6128,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3327,Z7414,Z3327,Z3327⟩⟩,⟨⟨Z971,(R Z4927 u96 96),Z971,Z971⟩,⟨Z1573,(R Z5467 u96 96),Z1573,Z1573⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3601,Z7772,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3880,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1122,(R Z5088 u78 78),Z1122,Z1122⟩,⟨Z1881,(R Z5708 u96 96),Z1881,Z1881⟩,⟨(R u120 Z2823 120),Z6935,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4314,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1194,(R Z5212 u96 96),Z1194,Z1194⟩,⟨Z2203,(R Z5844 u112 112),Z2203,Z2203⟩,⟨(R u92 Z3094 92),Z7140,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4577 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1412,Z5366,Z1412,Z1412⟩,⟨Z2329,(R Z6264 u16 16),Z2329,Z2329⟩,⟨Z3437,Z7457,Z3437,Z3437⟩⟩,⟨⟨Z1002,Z4957,Z1002,Z1002⟩,⟨Z1589,(R Z5489 u112 112),Z1589,Z1589⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1032 92),(R Z5007 u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u64 Z1629 64),(R Z5545 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),Z6806,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,(R Z5129 u78 78),Z1147,Z1147⟩,⟨Z1967,Z5742,Z1967,Z1967⟩,⟨(R (R u120 Z2890 120) u128 128),Z6966,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4381 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),Z5265,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2236 107),Z6007,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3204 126),(R Z7308 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1475,(R Z5411 u112 112),Z1475,Z1475⟩,⟨(R u49 Z2496 49),Z6356,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,(R Z5033 u102 102),Z1083,Z1083⟩,⟨(R Z1779 u102 102),(R Z5655 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2720 113),Z6857,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4168 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1164,(R (R Z5150 u78 78) u96 96),Z1164,Z1164⟩,⟨Z2047,(R (R Z5769 u96 96) u112 112),Z2047,Z2047⟩,⟨(R u126 Z2978 126),Z7004,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4502,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5300,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2270 107),Z6072,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3270 64),(R Z7364 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u90 Z920 90),Z4728,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1522,Z5453,Z1522,Z1522⟩,⟨(R u113 Z2521 113),Z6438,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,Z7608,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R Z5070 u78 78),Z1105,Z1105⟩,⟨Z1858,(R (R Z5682 u102 102) u112 112),Z1858,Z1858⟩,⟨(R Z2809 u56 56),(R Z6920 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z349 u72 72),Z4242,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1182,(R Z5180 u78 78),Z1182,Z1182⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5810 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),Z7068,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4550,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1381 u28 28),(R Z5330 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3361,Z7419,Z3361,Z3361⟩⟩,⟨⟨Z984,Z4937,Z984,Z984⟩,⟨Z1577,(R Z5473 u102 102),Z1577,Z1577⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,Z7778,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,⟨Z1127,(R (R Z5094 u78 78) u102 102),Z1127,Z1127⟩,⟨Z1885,(R (R Z5712 u96 96) u112 112),Z1885,Z1885⟩,⟨Z2831,Z6941,Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4329 u96 96),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1199,Z5219,Z1199,Z1199⟩,⟨(R u43 Z2212 43),(R Z5856 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R Z7179 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z724,(R Z4586 u96 96),Z724,Z724⟩,⟨(R u92 Z1447 92),(R Z5373 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2334 45),(R Z6280 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7474,Z3454,Z3454⟩⟩,⟨⟨(R Z1014 u28 28),Z4963,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1609,Z5496,Z1609,Z1609⟩,⟨(R u113 Z2616 113),(R Z6770 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 Z1020 92),Z4976,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1614,Z5521,Z1614,Z1614⟩,⟨Z2648,Z6784,Z2648,Z2648⟩⟩,⟨⟨(R Z190 u72 72),(R Z4082 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1133,(R Z5101 u78 78),Z1133,Z1133⟩,⟨Z1890,Z5722,Z1890,Z1890⟩,⟨(R u120 Z2870 120),Z6947,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u8 Z1204 8),Z5226,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u43 Z2224 43),(R Z5968 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7267,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z755,Z4612,Z755,Z755⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z5379 u96 96),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6300,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,Z7497,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R Z5014 u96 96),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5560 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2678,Z6814,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z249 8),(R Z4132 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1153,(R Z5137 u78 78),Z1153,Z1153⟩,⟨Z2017,(R Z5754 u96 96),Z2017,Z2017⟩,⟨(R u113 Z2921 113),Z6974,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4410,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1275 u26 26),(R Z5271 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2242,(R Z6037 u16 16),Z2242,Z2242⟩,⟨(R u126 Z3209 126),(R Z7325 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4674 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1494,(R Z5423 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2508 113),Z6404,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,Z7572,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1094,Z5044,Z1094,Z1094⟩,⟨(R u43 Z1802 43),(R (R Z5664 u96 96) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6870,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z306 8),(R Z4188 u78 78),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1169,(R Z5158 u78 78),Z1169,Z1169⟩,⟨(R u8 Z2053 8),(R Z5778 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u90 Z2988 90),Z7011,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z596,(R Z4516 u96 96),Z596,Z596⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5313,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u107 Z2278 107),Z6096,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3318,(R Z7385 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z944,(R (R Z4911 u78 78) u96 96),Z944,Z944⟩,⟨(R (R Z1544 u26 26) u62 62),Z5458,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u49 Z2526 49),Z6464,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,Z7655,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,(R (R Z5078 u78 78) u96 96),Z1110,Z1110⟩,⟨Z1869,Z5692,Z1869,Z1869⟩,⟨(R u120 Z2816 120),(R Z6926 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u8 Z356 8),Z4256,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,Z5197,Z1187,Z1187⟩,⟨Z2174,(R Z5825 u102 102),Z2174,Z2174⟩,⟨(R u107 Z3045 107),Z7091,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4560 u96 96) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1387 92),Z5354,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2322 109),(R Z6236 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7430,Z3399,Z3399⟩⟩,⟨⟨Z990,(R Z4947 u112 112),Z990,Z990⟩,⟨Z1582,Z5480,Z1582,Z1582⟩,⟨Z2574,Z6722,Z2574,Z2574⟩,⟨Z3635,Z7787,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 Z1024 92),(R Z4997 u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1618,(R Z5532 u96 96),Z1618,Z1618⟩,⟨Z2652,Z6793,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z4098,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,(R Z5106 u78 78),Z1140,Z1140⟩,⟨Z1955,(R Z5729 u102 102),Z1955,Z1955⟩,⟨(R u120 Z2878 120),Z6954,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z477,(R Z4350 u112 112),Z477,Z477⟩,⟨Z1212,Z5247,Z1212,Z1212⟩,⟨(R u107 Z2228 107),Z5980,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R Z7299 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z774,(R Z4628 u102 102),Z774,Z774⟩,⟨Z1467,(R (R Z5392 u102 102) u112 112),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6320,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3488,Z7507,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R Z5020 u96 96),Z1065,Z1065⟩,⟨Z1731,Z5574,Z1731,Z1731⟩,⟨(R u49 Z2693 49),Z6833,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4150 u78 78) u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1157,(R Z5141 u78 78),Z1157,Z1157⟩,⟨Z2022,(R Z5760 u96 96),Z2022,Z2022⟩,⟨Z2946,Z6978,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),(R Z4474 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1281 90),Z5282,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2246 43),Z6050,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3237,(R Z7330 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z895,Z4690,Z895,Z895⟩,⟨Z1514,Z5428,Z1514,Z1514⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3525,Z7597,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z5055,Z1098,Z1098⟩,⟨(R u107 Z1827 107),(R Z5669 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6885 u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z320,Z4212,Z320,Z320⟩,⟨Z1175,(R (R Z5166 u78 78) u102 102),Z1175,Z1175⟩,⟨Z2060,(R Z5790 u102 102),Z2060,Z2060⟩,⟨Z2999,Z7024,Z2999,Z2999⟩⟩,⟨⟨(R u92 Z603 92),Z4528,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5318,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2307 45),Z6116,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3324,Z7406,Z3324,Z3324⟩⟩,⟨⟨Z959,(R Z4918 u78 78),Z959,Z959⟩,⟨(R u126 Z1554 126),(R Z5464 u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2531 49),Z6572,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,Z7675,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z5083 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1877,(R Z5699 u112 112),Z1877,Z1877⟩,⟨(R u120 Z2820 120),Z6932,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4294 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨Z2178,(R Z5836 u102 102),Z2178,Z2178⟩,⟨(R Z3076 u28 28),Z7137,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z688,(R Z4568 u96 96),Z688,Z688⟩,⟨(R u92 Z1395 92),(R Z5363 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2326 109),(R Z6248 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,Z7454,Z3432,Z3432⟩⟩,⟨⟨Z996,Z4954,Z996,Z996⟩,⟨Z1586,(R Z5485 u102 102),Z1586,Z1586⟩,⟨(R u49 Z2587 49),Z6728,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1029 92),Z5003,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1622 u96 96),(R Z5542 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u120 Z2660 120),Z6800,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4110,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z5114 u78 78),Z1144,Z1144⟩,⟨Z1964,Z5735,Z1964,Z1964⟩,⟨(R (R u120 Z2887 120) u128 128),Z6962,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z485 u26 26),Z4366,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1223 u56 56),Z5257,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2233 107),Z6000,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3193 126),(R Z7303 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R Z4640 u102 102),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1472,(R Z5403 u112 112),Z1472,Z1472⟩,⟨(R u49 Z2491 49),Z6340,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,Z7534,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z5028,Z1072,Z1072⟩,⟨Z1755,Z5585,Z1755,Z1755⟩,⟨(R u113 Z2712 113),Z6851,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4160 u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1161,(R Z5147 u78 78),Z1161,Z1161⟩,⟨Z2043,(R (R Z5765 u96 96) u102 102),Z2043,Z2043⟩,⟨(R (R Z2972 u26 26) u62 62),Z7001,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4492,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1293,(R Z5289 u102 102),Z1293,Z1293⟩,⟨(R u43 Z2250 43),Z6066,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3261 u128 128),(R Z7344 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z906,(R Z4700 u112 112),Z906,Z906⟩,⟨Z1518,Z5448,Z1518,Z1518⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z7601,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5064 u78 78),Z1102,Z1102⟩,⟨Z1850,Z5677,Z1850,Z1850⟩,⟨(R u126 Z2778 126),(R Z6917 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z346,Z4232,Z346,Z346⟩,⟨Z1179,(R (R Z5173 u78 78) u112 112),Z1179,Z1179⟩,⟨(R u120 Z2081 120),Z5804,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3028 107),(R Z7059 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z613,(R Z4536 u112 112),Z613,Z613⟩,⟨(R u90 Z1358 90),(R Z5322 u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2312 45),Z6136,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7415,Z3328,Z3328⟩⟩,⟨⟨Z980,(R Z4932 u112 112),Z980,Z980⟩,⟨Z1574,(R (R Z5468 u96 96) u112 112),Z1574,Z1574⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,Z7773,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3881,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1124,(R Z5090 u78 78),Z1124,Z1124⟩,⟨Z1882,(R (R Z5709 u96 96) u102 102),Z1882,Z1882⟩,⟨Z2827,Z6937,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z372 8),Z4316,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨Z2204,(R Z5846 u112 112),Z2204,Z2204⟩,⟨(R u92 Z3098 92),Z7141,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4578 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5368 u112 112),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u45 Z2330 45),(R Z6268 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,Z7458,Z3439,Z3439⟩⟩,⟨⟨Z1005,Z4959,Z1005,Z1005⟩,⟨Z1590,Z5491,Z1590,Z1590⟩,⟨(R u113 Z2603 113),(R Z6764 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1033 92),Z5009,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u64 Z1634 64),(R (R Z5546 u96 96) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),Z6809,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5130 u78 78) u102 102),Z1148,Z1148⟩,⟨Z1969,(R Z5744 u112 112),Z1969,Z1969⟩,⟨(R (R u120 Z2891 120) u128 128),Z6967,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4382 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5267,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u107 Z2237 107),Z6008,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7311 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4656 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,Z5416,Z1477,Z1477⟩,⟨(R u49 Z2499 49),Z6368,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3501,Z7542,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1089,(R Z5035 u102 102),Z1089,Z1089⟩,⟨(R Z1780 u102 102),(R Z5658 u112 112),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2725 113),Z6858,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4170 u78 78) u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1165,(R (R Z5151 u78 78) u96 96),Z1165,Z1165⟩,⟨Z2048,(R Z5771 u96 96),Z2048,Z2048⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7005,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4504,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5302,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2271 107),Z6076,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3271 64),(R Z7365 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4905 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1527,(R Z5454 u96 96),Z1527,Z1527⟩,⟨Z2522,Z6440,Z2522,Z2522⟩,⟨Z3553,Z7623,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,(R Z5072 u78 78),Z1106,Z1106⟩,⟨Z1859,(R Z5684 u102 102),Z1859,Z1859⟩,⟨(R Z2810 u56 56),(R Z6921 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z4244,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1183,(R (R Z5184 u78 78) u112 112),Z1183,Z1183⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5815,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),Z7073,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z627 45),Z4552,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1382 u28 28),(R Z5335 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),Z6160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7420,Z3375,Z3375⟩⟩,⟨⟨Z985,(R Z4942 u96 96),Z985,Z985⟩,⟨Z1578,Z5474,Z1578,Z1578⟩,⟨(R u113 Z2555 113),(R Z6715 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,Z7779,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z183,Z4062,Z183,Z183⟩,⟨Z1128,(R Z5095 u78 78),Z1128,Z1128⟩,⟨Z1886,(R Z5714 u96 96),Z1886,Z1886⟩,⟨Z2833,Z6942,Z2833,Z2833⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4330 u96 96),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨(R u43 Z2213 43),Z5861,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7186 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4588 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1448 92),(R (R Z5374 u96 96) u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2336 45),(R Z6284 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,Z7479,Z3455,Z3455⟩⟩,⟨⟨Z1016,Z4965,Z1016,Z1016⟩,⟨Z1610,Z5498,Z1610,Z1610⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,Z4991,Z1021,Z1021⟩,⟨Z1615,(R Z5522 u96 96),Z1615,Z1615⟩,⟨(R Z2649 u56 56),Z6787,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4084 u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1134,(R Z5103 u78 78),Z1134,Z1134⟩,⟨(R u45 Z1892 45),(R Z5725 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2872 120),Z6950,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,(R Z4340 u102 102),Z459,Z459⟩,⟨Z1206,(R Z5230 u112 112),Z1206,Z1206⟩,⟨(R u43 Z2225 43),Z5972,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R u92 Z1459 92),(R Z5381 u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,Z7503,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5015 u96 96),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5561 u102 102) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2681,Z6820,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z258 8),(R Z4142 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1154,(R (R Z5138 u78 78) u96 96),Z1154,Z1154⟩,⟨Z2018,(R Z5755 u96 96),Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z6975,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4412,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1276 u26 26),(R (R Z5272 u96 96) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6038 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7327 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1497,Z5424,Z1497,Z1497⟩,⟨(R u113 Z2509 113),Z6406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,Z7573,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨(R u107 Z1815 107),(R Z5665 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2757 u56 56),Z6871,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z4194,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1170,(R (R Z5160 u78 78) u112 112),Z1170,Z1170⟩,⟨Z2054,(R (R Z5780 u96 96) u112 112),Z2054,Z2054⟩,⟨(R u126 Z2989 126),Z7012,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u92 Z597 92),Z4518,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5315,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R Z2294 u112 112),Z6104,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3320,Z7399,Z3320,Z3320⟩⟩,⟨⟨Z953,(R Z4912 u78 78),Z953,Z953⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5459 u112 112),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2528 49),Z6476,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,(R Z5079 u78 78),Z1111,Z1111⟩,⟨Z1870,(R Z5693 u112 112),Z1870,Z1870⟩,⟨(R u120 Z2817 120),(R Z6927 u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4273 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1188,(R Z5198 u96 96),Z1188,Z1188⟩,⟨Z2175,(R Z5827 u102 102),Z2175,Z2175⟩,⟨Z3047,Z7092,Z3047,Z3047⟩⟩,⟨⟨(R u109 Z660 109),(R Z4561 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1388 92),(R Z5355 u102 102),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),(R Z6240 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,Z7432,Z3412,Z3412⟩⟩,⟨⟨Z992,Z4949,Z992,Z992⟩,⟨Z1583,(R Z5481 u102 102),Z1583,Z1583⟩,⟨Z2575,Z6723,Z2575,Z2575⟩,⟨Z3637,Z7788,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1025,Z4999,Z1025,Z1025⟩,⟨(R Z1619 u96 96),(R Z5537 u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2653 u56 56),Z6794,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z5107 u78 78) u102 102),Z1141,Z1141⟩,⟨Z1956,(R Z5731 u102 102),Z1956,Z1956⟩,⟨(R u120 Z2879 120),Z6956,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4352 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u8 Z1213 8),(R Z5248 u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2229 107),Z5984,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),(R Z7300 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z775,(R (R Z4629 u102 102) u112 112),Z775,Z775⟩,⟨Z1468,(R Z5394 u102 102),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3489,Z7531,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5023,Z1067,Z1067⟩,⟨Z1742,Z5576,Z1742,Z1742⟩,⟨(R u49 Z2694 49),Z6848,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z267,(R (R Z4152 u78 78) u96 96),Z267,Z267⟩,⟨Z1158,(R Z5142 u78 78),Z1158,Z1158⟩,⟨Z2028,(R (R Z5761 u96 96) u102 102),Z2028,Z2028⟩,⟨(R (R Z2968 u26 26) u62 62),Z6979,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4476 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1284 90),Z5284,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2247 43),Z6052,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3255,(R Z7334 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z896,Z4691,Z896,Z896⟩,⟨Z1515,Z5430,Z1515,Z1515⟩,⟨(R u113 Z2513 113),Z6420,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7598,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,(R Z5057 u78 78),Z1099,Z1099⟩,⟨Z1837,(R Z5671 u96 96),Z1837,Z1837⟩,⟨(R u126 Z2769 126),Z6892,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z340,(R Z4216 u96 96),Z340,Z340⟩,⟨Z1176,(R (R (R Z5167 u78 78) u102 102) u112 112),Z1176,Z1176⟩,⟨(R u8 Z2062 8),(R (R Z5791 u102 102) u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u43 Z3005 43),Z7025,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 Z608 92),Z4530,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5319 u102 102),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2309 45),Z6118,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,Z7411,Z3325,Z3325⟩⟩,⟨⟨Z960,(R Z4920 u78 78),Z960,Z960⟩,⟨(R u126 (R u90 Z1563 90) 126),(R (R Z5465 u96 96) u102 102),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z7770,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1115,(R Z5085 u78 78),Z1115,Z1115⟩,⟨Z1879,(R Z5701 u112 112),Z1879,Z1879⟩,⟨(R u120 Z2821 120),Z6933,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4296 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1192,Z5210,Z1192,Z1192⟩,⟨Z2201,Z5840,Z2201,Z2201⟩,⟨(R u92 Z3087 92),Z7138,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4570 u96 96) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,Z5364,Z1403,Z1403⟩,⟨(R u109 Z2327 109),(R Z6252 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3433,Z7455,Z3433,Z3433⟩⟩,⟨⟨Z999,Z4955,Z999,Z999⟩,⟨Z1587,(R Z5487 u102 102),Z1587,Z1587⟩,⟨(R u49 Z2588 49),Z6739,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1030 92),(R Z5004 u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1623 u96 96),(R (R Z5543 u96 96) u102 102),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u120 Z2661 120),Z6801,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1145,(R Z5127 u78 78),Z1145,Z1145⟩,⟨Z1965,(R Z5738 u112 112),Z1965,Z1965⟩,⟨(R (R u120 Z2888 120) u128 128),Z6963,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z4368,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u120 Z1231 120),(R Z5258 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z2234 107),Z6005,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3201 126),(R Z7304 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R Z4646 u102 102),(R (R (R Z828 u72 72) u96 96) u112 112),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨Z1473,Z5407,Z1473,Z1473⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,Z7535,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5030 u102 102),Z1077,Z1077⟩,⟨Z1756,(R Z5653 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2713 113),Z6852,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4164 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1162,(R (R Z5148 u78 78) u96 96),Z1162,Z1162⟩,⟨Z2044,(R (R Z5767 u96 96) u102 102),Z2044,Z2044⟩,⟨(R u126 Z2973 126),Z7002,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4494 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1306,Z5295,Z1306,Z1306⟩,⟨(R u43 Z2251 43),Z6068,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3262 u128 128),(R Z7362 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4706 u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1519,(R Z5449 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,Z7602,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5067 u78 78),Z1103,Z1103⟩,⟨Z1853,Z5679,Z1853,Z1853⟩,⟨Z2787,(R Z6918 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),(R Z4234 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,(R Z5175 u78 78),Z1180,Z1180⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),Z5806,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u107 Z3031 107),(R Z7062 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨Z1360,Z5324,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z6140,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7417,Z3337,Z3337⟩⟩,⟨⟨Z982,Z4934,Z982,Z982⟩,⟨Z1575,(R Z5470 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3614,Z7776,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3884,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1125,(R (R Z5092 u78 78) u96 96),Z1125,Z1125⟩,⟨Z1883,(R Z5710 u96 96),Z1883,Z1883⟩,⟨Z2828,Z6938,Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4326,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨Z2205,Z5851,Z2205,Z2205⟩,⟨(R Z3099 u128 128),Z7142,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z696,(R Z4579 u96 96),Z696,Z696⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5370,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2331 45),(R Z6272 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩,⟨⟨Z1008,Z4960,Z1008,Z1008⟩,⟨Z1591,Z5493,Z1591,Z1591⟩,⟨(R u113 Z2605 113),(R Z6766 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5011,Z1034,Z1034⟩,⟨(R u64 Z1640 64),(R Z5548 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),Z6810,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4126 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1149,(R Z5131 u78 78),Z1149,Z1149⟩,⟨Z1996,(R Z5746 u112 112),Z1996,Z1996⟩,⟨(R (R u120 Z2892 120) u128 128),Z6968,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z512,(R Z4384 u96 96),Z512,Z512⟩,⟨Z1254,(R Z5268 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2238 107),Z6012,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7320 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4662,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1487,Z5420,Z1487,Z1487⟩,⟨(R u49 Z2505 49),Z6372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z7552,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1090,(R Z5037 u112 112),Z1090,Z1090⟩,⟨Z1781,Z5660,Z1781,Z1781⟩,⟨(R u113 Z2726 113),Z6859,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R (R Z4172 u78 78) u112 112),Z300,Z300⟩,⟨Z1166,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1166,Z1166⟩,⟨Z2049,(R Z5773 u96 96),Z2049,Z2049⟩,⟨(R u126 Z2983 126),Z7006,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4510,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5304 u112 112),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2272 107),Z6084,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3274 64),(R Z7366 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z932,(R Z4906 u78 78),Z932,Z932⟩,⟨Z1533,Z5455,Z1533,Z1533⟩,⟨(R u49 Z2523 49),Z6442,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,Z7652,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R Z5073 u78 78),Z1107,Z1107⟩,⟨Z1862,(R Z5686 u102 102),Z1862,Z1862⟩,⟨(R Z2811 u56 56),(R Z6923 u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z351 u72 72),Z4250,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1184,(R (R Z5186 u78 78) u112 112),Z1184,Z1184⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5817 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),Z7083,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4554 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1383 u28 28),Z5337,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),Z6164,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,Z7425,Z3392,Z3392⟩⟩,⟨⟨Z986,Z4943,Z986,Z986⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u113 Z2556 113),Z6716,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,Z7782,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1130,(R Z5096 u78 78),Z1130,Z1130⟩,⟨Z1887,(R Z5716 u96 96),Z1887,Z1887⟩,⟨Z2839,Z6943,Z2839,Z2839⟩⟩,⟨⟨Z406,(R Z4331 u96 96),Z406,Z406⟩,⟨Z1201,Z5223,Z1201,Z1201⟩,⟨(R u43 Z2214 43),(R Z5867 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3124 45),Z7203,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4592 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1449 92),(R Z5375 u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2338 45),(R Z6288 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,Z7489,Z3456,Z3456⟩⟩,⟨⟨(R u92 Z1017 92),(R Z4969 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1611,(R Z5500 u112 112),Z1611,Z1611⟩,⟨Z2626,Z6779,Z2626,Z2626⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29070 ok29070)
