import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 1044931881915957412) (lf 7527136356769936703512) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502109321) (lf 122606552809508) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 765693304540315668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 16040583335) (lf 837756400431480862) (lf 16040583335) (lf 16040583335)) (node (lf 5436465225) (lf 7231871349203642138632) (lf 5436465225) (lf 5436465225)) (node (lf 8657707057) (lf 8707628905994274553894) (lf 8657707057) (lf 8657707057))) (node (node (lf 14295408773) (lf 864783498371137576) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750265880) (lf 9150485872852442087464) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967257) (lf 78069352218636) (lf 8120967257) (lf 8120967257)) (node (lf 8523849851) (lf 1044931877552980016) (lf 8523849851) (lf 8523849851))) (node (node (lf 352291) (lf 1117005970372755534) (lf 352291) (lf 352291)) (node (lf 4362592317) (lf 9371810782835944980538) (lf 4362592317) (lf 4362592317)) (node (lf 942181) (lf 936856480001851404) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1062977062656868412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 918817895189413912) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 129757338239036) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 765702100364902436) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 3473789) (lf 10671480971) (lf 10671480971)) (node (lf 105564995944616) (lf 8265060166213724373022) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085556937) (lf 7231916385199915925512) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867093) (lf 936839987327369254) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 107213927448620) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1144006672785571880) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1044925280483049484) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 8707800048277673082928) (lf 2089087) (lf 2089087))) (node (node (lf 11611185285) (lf 6715326495137909162008) (lf 11611185285) (lf 11611185285)) (node (lf 17181450416) (lf 9150512907644345892928) (lf 17181450416) (lf 17181450416)) (node (lf 1925283) (lf 1153055653616320524) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 9003074061943710777406) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 6346436652957855711262) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323595) (lf 1071931485486940168) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 9445534696641506197540) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 663567) (lf 878307490654584856) (lf 663567) (lf 663567)) (node (lf 16443023509) (lf 9372062969021915398174) (lf 16443023509) (lf 16443023509)) (node (lf 119311307415701) (lf 1098953083654176776) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 8781442906086034505770) (lf 16712130803) (lf 16712130803))) (node (node (lf 1532059) (lf 1116999922454822970) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 9150449846254446313516) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 1062942977795899404) (lf 2056347) (lf 2056347)) (node (lf 9445881518900173848766) (lf 9445615769131380408370) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1384489) (lf 7822176175558769311768) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 9150593976835685220424) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 8707655914397899292686) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 9445831958406169002064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899020805) (lf 3260777) (lf 4899020805) (lf 4899020805)) (node (lf 12819243179) (lf 7600833264370896437278) (lf 12819243179) (lf 12819243179)) (node (lf 100948774286038799349235726) (lf 8707529810309797806088) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976881) (lf 7674701308757696561188) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013707411) (lf 878304192522305566) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728711) (lf 8707800026287440527368) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943288) (lf 8707718980185845383210) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581552459926) (lf 954873085252239432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 9372062976718496792620) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 127550328602636) (lf 1040479) (lf 1040479)) (node (lf 8658067553) (lf 1099005860212703288) (lf 8658067553) (lf 8658067553))) (node (node (lf 57727112224777) (lf 7084369463003828371480) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1004393985495842824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 9445615749340171108366) (lf 16040911015) (lf 16040911015)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 1004399485067329574) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1153002877057728532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369638) (lf 7600923336363444011038) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436448841) (lf 8781397851398063046664) (lf 5436448841) (lf 5436448841)) (node (lf 13577380158383141290032) (lf 7010555472807673069606) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 3691192343) (lf 1008913530189774888) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399003) (lf 918826691282436136) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901657) (lf 1062927584632881164) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 882802288551755824) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400995) (lf 1117009268907638868) (lf 1400995) (lf 1400995)) (node (lf 4362575929) (lf 9150593969139103825978) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 1062963868517138444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1071986461069115452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 9150512885654113337368) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 639585914816921608) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 8560054952304818077732) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 7822347315643144585246) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123159329751240) (lf 801715504221143048) (lf 123159329751240) (lf 123159329751240)) (node (lf 13724936103172250566740) (lf 1153012772662378534) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3825410057) (lf 918841538581725238) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 7600878308063751618604) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 91263223513100) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 8781695110963702595632) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10847144912192706764834) (lf 7526983234382605828120) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630403) (lf 9371900858127027437632) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8707601871202370748430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8707908145663846449220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 7379454321087469649950) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960662733) (lf 6272532570977943535624) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735143) (lf 1062939679261130788) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435924489) (lf 954870333587488792) (lf 5435924489) (lf 5435924489)) (node (lf 134152365310100) (lf 7084324435803647606824) (lf 134152365310100) (lf 134152365310100)) (node (lf 9003002018649834406036) (lf 936823494652952584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 9445534699940041080874) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550627475) (lf 918839882200645667) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 7822338316140471222316) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 96761050169356) (lf 8389402717) (lf 8389402717)) (node (lf 8658083965) (lf 127550328635448) (lf 8658083965) (lf 8658083965))) (node (node (lf 57727112241189) (lf 9371702677753190219800) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 9372062992111659581512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 855761998687207438) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 9003083092232709718120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879637135) (lf 774706005648179230) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 738665109437841416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8657952849) (lf 8707800041680603316260) (lf 8657952849) (lf 8657952849))) (node (node (lf 10182981044251920580612) (lf 878307491057238046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 7822257249148155150376) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 8707908112678497615880) (lf 2023647) (lf 2023647)) (node (lf 141303956300021) (lf 8560226092389193351210) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 253977) (lf 1144024269602144328) (lf 253977) (lf 253977)) (node (lf 140200551866551) (lf 9150422830154240180278) (lf 140200551866551) (lf 140200551866551)) (node (lf 2089183) (lf 104457765879820) (lf 2089183) (lf 2089183)) (node (lf 8658034753) (lf 1099009158747635768) (lf 8658034753) (lf 8658034753))) (node (node (lf 57728185999369) (lf 7822239225953552613400) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754491495030974873608) (lf 1004417075240370184) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908841) (lf 9002947934765865107470) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 7822320290746845429784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 122607358115888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 747687701855387684) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 3473785) (lf 3020005387) (lf 3020005387)) (node (lf 1450033) (lf 864777998195752990) (lf 1450033) (lf 1450033)) (node (lf 663629) (lf 7231889363602151653384) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 8707664934791293583398) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 878304193461829676) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124557991190806554) (lf 927833890537193512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 747687700647411724) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303654074) (lf 1071953475719888944) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10773096719422698307588) (lf 123156242071648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362543153) (lf 8265042170506912530496) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 1062977062656868364) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1153055653616320572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 954846692208443416) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 792708304429219848) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 792723698129174564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 3539327) (lf 1006739465) (lf 1006739465)) (node (lf 16308953267) (lf 8265096195010743402526) (lf 16308953267) (lf 16308953267)) (node (lf 1728707) (lf 9445534681248343408648) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 9445669805729839185958) (lf 16712114389) (lf 16712114389))) (node (node (lf 118757524684948) (lf 1116999922186387510) (lf 118757524684948) (lf 118757524684948)) (node (lf 1423205656265465914) (lf 7527109346167288709164) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810587) (lf 1062940778772611084) (lf 1810587) (lf 1810587)) (node (lf 141304358985919) (lf 9445795912016963928112) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12282306727) (lf 9150296712871999160344) (lf 12282306727) (lf 12282306727)) (node (lf 97926681079912863791333380) (lf 1116998269026631744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 765690006005432334) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9445795923012080205892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 9150341752166807830558) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 7010402333927667777544) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718443) (lf 855774093315112996) (lf 17114718443) (lf 17114718443))) (node (node (lf 401417) (lf 89620399226904) (lf 401417) (lf 401417)) (node (lf 31339772796967) (lf 7822194198753371848744) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 1098953083654209544) (lf 680007) (lf 680007)) (node (lf 9372063017957968363702) (lf 1153014971685601322) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14765211796) (lf 1008911880586788928) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405495) (lf 8265069181109560524844) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 1062946276330831884) (lf 15101305045) (lf 15101305045)) (node (lf 70927023808609) (lf 140746078781496) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 31338833174537) (lf 7379472332187444281368) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 1008918475039309900) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1062927584633257998) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468623) (lf 7822239229252087496734) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315726417) (lf 8781695104366632828964) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 7822284270745919422504) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 9445795890026731372552) (lf 2023575) (lf 2023575)) (node (lf 141303956185305) (lf 8707908131370195288106) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 794655) (lf 1008918477656555596) (lf 794655) (lf 794655)) (node (lf 12819292319) (lf 9371810780636921724982) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 129749620326412) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358969537) (lf 1153025966801928252) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 97318121824393) (lf 9371765728147973521432) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 122607358050316) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032745) (lf 9445777878926756741134) (lf 8121032745) (lf 8121032745)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 9371846792941266337816) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 122607358148656) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8707610890496253411364) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686313) (lf 9150485867354883948574) (lf 11879686313) (lf 11879686313)) (node (lf 794705) (lf 9445498652451324379144) (lf 794705) (lf 794705)) (node (lf 68727597867123) (lf 1044926379994841126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546503) (lf 1008900885470511148) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 1008898683830009896) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885001) (lf 90163980304396) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 7674728336952530599984) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773348923200854310916) (lf 1144050657881211000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922736) (lf 9150503900445091135552) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892547) (lf 1071986461069115404) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8781587032269226901566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9371954879332323426328) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 882780298318807048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233612) (lf 8560081973902582349860) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 122889) (lf 878294296514854936) (lf 122889) (lf 122889)) (node (lf 8929061901273685835922) (lf 9150593953745941037086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 936823494652919816) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523817079) (lf 792726996932493354) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959676955) (lf 918841538850160698) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 7379562415175108132908) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 93462515236876) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 1062947375842558002) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282290311) (lf 6715371531134182948888) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 9445498655749859262478) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 9445777915210640457808) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 129754184655018) (lf 6862963501421172195358) (lf 129754184655018) (lf 129754184655018)) (node (lf 1695823) (lf 6272559592575707807752) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 1062939679261163556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457404407816) (lf 774708756708950046) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 105015642841255) (lf 9371720700947792756776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 9445588724443871952904) (lf 1777875) (lf 1777875)) (node (lf 70926621122617) (lf 1044928579018129450) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1302559) (lf 107215269625920) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 9150593961442522431532) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1044932977064558604) (lf 1810645) (lf 1810645)) (node (lf 70927023611969) (lf 1062963868517138488) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 26940786647049) (lf 8264916047727113371672) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 9372063005305799114848) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 8560145012202737745934) (lf 16577798375) (lf 16577798375)) (lf 3260715))) (node (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819193999) (lf 9371765731446508404766) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 9445471630853560107016) (lf 5436465229) (lf 5436465229)) (node (lf 7315529777) (lf 9003074047650059616292) (lf 7315529777) (lf 7315529777))) (node (node (lf 1253525) (lf 107212987924510) (lf 1253525) (lf 1253525)) (node (lf 66524816023577) (lf 9371810772940340330536) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 747675606019325964) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 9445534703238575964208) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6510092313) (lf 1144026468625399884) (lf 6510092313) (lf 6510092313)) (node (lf 9371810785588751548574) (lf 8265096208204882935862) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1153045214564942032) (lf 1044939574134423564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304291852480) (lf 1044949469739221052) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 128104984289445) (lf 9150422813661565763608) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1071979316391034894) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 9445831922122285285390) (lf 136904835915977) (lf 136904835915977)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 8560081976655523119240) (lf 7600923333064909127704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 81367887446036) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 9371783745845017919518) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 7674593206973476683784) (lf 6510223439) (lf 6510223439)) (node (lf 13577380159482921549904) (lf 9445498668943998795814) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1745045) (lf 878307491728326696) (lf 1745045) (lf 1745045)) (node (lf 1531963) (lf 900812292772921384) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 855761998686830604) (lf 6510288921) (lf 6510288921)) (node (lf 8389615675) (lf 1062946276330897456) (lf 8389615675) (lf 8389615675))) (node (node (lf 417827) (lf 113262784905294) (lf 417827) (lf 417827)) (node (lf 35738356228145) (lf 8265042167208377647162) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 1062957271447273484) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 1071984262045827132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 9371864807339775852568) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 140751649374268) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 765702100633337892) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 9150503881753393463326) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 7674638242969750470664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329300565) (lf 1044926379994873894) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1677893641) (lf 878304194132918326) (lf 1677893641) (lf 1677893641)) (node (lf 1126002723126591642) (lf 6863008545114027376684) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 1062939679260966924) (lf 680011) (lf 680011)) (node (lf 70927023726655) (lf 8781587024572645507120) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 15369347237) (lf 6862900447727854010392) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 927847084676726848) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 8781316789903305113614) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 8707800059272789360708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 6715371534432717832222) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 1152996279987568648) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307430383788) (lf 90163980468260) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5436219407) (lf 900827138058944536) (lf 5436219407) (lf 5436219407)) (node (lf 11946721428) (lf 1144001175227432990) (lf 11946721428) (lf 11946721428)) (node (lf 134704470204565) (lf 1152996279987929096) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 9445525692740786323498) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 107214866972730) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 864785694777147436) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1071950177184858124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 8560226096787239862322) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663461) (lf 8264898033328603856920) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1008916276016054344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9445525677347623534606) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 8781713156148537688168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751668233) (lf 3342697) (lf 2751668233) (lf 2751668233)) (node (lf 11879669903) (lf 7822194193255813709854) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657952873) (lf 8707718976887310499876) (lf 8657952873) (lf 8657952873))) (node (node (lf 7748434236364146507923) (lf 864777994168983582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 9150404808059149271080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950812216) (lf 9445588743135569625130) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581552459918) (lf 1008916280780783688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117023) (lf 1144008871808827436) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 129749620293644) (lf 778271) (lf 778271)) (node (lf 8658067521) (lf 1153049056546455608) (lf 8658067521) (lf 8658067521))) (node (node (lf 31339370061833) (lf 7379517368183718068248) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 1004399483054063624) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8560226076996030562318) (lf 16577781927) (lf 16577781927)) (lf 3195187)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 864774699660869656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906121) (lf 122606687027238) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129196200) (lf 9445777882225291624468) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 7822284265248361283614) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448841) (lf 9445480638052814864392) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 7674638259462424887334) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 1116999921246863400) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 9371864816135868874792) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 1152999578522468364) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 936845484885508144) (lf 17114816699) (lf 17114816699))) (node (node (lf 1466531) (lf 116561319788628) (lf 1466531) (lf 1466531)) (node (lf 70922862567481) (lf 1008908579434659898) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 1071971067906097164) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1099008059235991612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 927825094444171288) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 738665108095467528) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 8707628904894762926116) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 8265069173412979130398) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123159329734856) (lf 801715504489578504) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 8560226090190170095654) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84628054252196339615170568) (lf 927848737836482614) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311917) (lf 8264961094718503436332) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 91263491948556) (lf 1810643) (lf 1810643)) (node (lf 115457138711701987074490430) (lf 9445777897618454413360) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10847144904496058220550) (lf 7600770210677578252312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9445471634152094990350) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 9003056050843736145988) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 7600815249972386922526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 6493893499862860808200) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 1071946878650089508) (lf 8523735119) (lf 8523735119))) (node (node (lf 401421) (lf 1008895936929988632) (lf 401421) (lf 401421)) (node (lf 16375906452) (lf 7379472340983537303592) (lf 16375906452) (lf 16375906452)) (node (lf 9003002017000365523092) (lf 1044909887320457224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 93462515351594) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 8265060173910305767468) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 855780690384781324) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 129749620326456) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 31339370061863) (lf 6715389545532692463640) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 1144024264971616328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 882783596854083598) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 9445804950002544263272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468647) (lf 9371720695450234617886) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 738665109706276872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8657952817) (lf 8781587017975575740452) (lf 8657952817) (lf 8657952817))) (node (node (lf 1243039678052057092) (lf 900827138461597726) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 8264979106917989695528) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 8781695088973470040072) (lf 1826967) (lf 1826967)) (node (lf 136905775554793) (lf 8707800044979138199594) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 4362330137) (lf 927853686511222860) (lf 4362330137) (lf 4362330137)) (node (lf 12819325087) (lf 9371783759039157452854) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 107756703416332) (lf 1826975) (lf 1826975)) (node (lf 70926620958785) (lf 1153055653616320568) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 97318121824421) (lf 8264961083723387158552) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 116009482878988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274569) (lf 9445669792535699652622) (lf 7047274569) (lf 7047274569)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 8265042148516679974936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 96762593771568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 747687702123823140) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489035) (lf 3506553) (lf 5167489035) (lf 5167489035)) (node (lf 401453) (lf 9371810767442782191646) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 7674611221371986198536) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 9445534697741017825318) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 864785697394393132) (lf 12282175639) (lf 12282175639)) (node (lf 105015911211163) (lf 8265096200508301541416) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 765702099425329164) (lf 15101272265) (lf 15101272265)) (node (lf 70926889558077) (lf 1153018270220517424) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10773348923201055662114) (lf 123158389555296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 96718788228421268288241712) (lf 900825486912454720) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 1071984262045827084) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9445615775728450175038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 9371900836136794882072) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162573) (lf 74770548883464) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824868412175078228012) (lf 792723698397610020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 122893) (lf 136352529055779) (lf 122893) (lf 122893)) (node (lf 12550824083) (lf 9150539910550412492830) (lf 12550824083) (lf 12550824083)) (node (lf 1990867) (lf 74770817679368) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498644) (lf 8707908129171172032550) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 118757524684936) (lf 107214598537270) (lf 118757524684936) (lf 118757524684936)) (node (lf 1423205656064114732) (lf 7600896322462261133356) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056415) (lf 1153012772662198284) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 9445804919216218685488) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11342766215) (lf 711652312329994264) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115941660810297348) (lf 9372062987713613070400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 7231889366900686536718) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 9445831951809099235396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 756691607138664478) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298815690) (lf 7231763262812585050120) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773452495) (lf 882795691481989156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 663561) (lf 107212585271320) (lf 663561) (lf 663561)) (node (lf 34638441930791) (lf 8264916056523206393896) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 1152996279987961864) (lf 974919) (lf 974919)) (node (lf 2039929) (lf 855777391849996330) (lf 2039929) (lf 2039929))) (node (node (lf 1802394) (lf 1008913531800387648) (lf 1802394) (lf 1802394)) (node (lf 12953575611) (lf 8265096202707324796972) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1071953475719790604) (lf 15101305037) (lf 15101305037)) (node (lf 70927023808577) (lf 1062953972912341048) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57728185999399) (lf 7527046284777389129752) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 1008919574550937678) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 1071934784022216718) (lf 7047274535) (lf 7047274535)) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819194023) (lf 8264961087021922041886) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 7315726385) (lf 9003056033251550101540) (lf 7315726385) (lf 7315726385))) (node (node (lf 1220755) (lf 1008913529518686238) (lf 1220755) (lf 1220755)) (node (lf 66524279136281) (lf 8265006128515753967656) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 9445804897225986129928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445854497302812360920) (lf 9445777894319919530026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6510092319) (lf 1008918479804039244) (lf 6510092319) (lf 6510092319)) (node (lf 17114325175) (lf 8265042165009354391606) (lf 17114325175) (lf 17114325175)) (node (lf 9445746397716005191888) (lf 130849266171916) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358772929) (lf 936856480001851452) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128104984289447) (lf 7084387477402337886232) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 14160461836) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 8781713106670514438158) (lf 7047028777) (lf 7047028777)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 7822338305145354944536) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 116012436029496) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 8781397866791225835556) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 900806795214782494) (lf 12953460909) (lf 12953460909)) (node (lf 114912858317001) (lf 792708304966385672) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528306159701) (lf 1062940778772758566) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 1008913530458210348) (lf 12282224791) (lf 12282224791)) (node (lf 855786745484361882) (lf 9371954888128416448552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 855774093314916364) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 8560172052492199690288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11611218085) (lf 139651063988348) (lf 11611218085) (lf 11611218085)) (node (lf 17181450430) (lf 918839885421969472) (lf 17181450430) (lf 17181450430)) (node (lf 1892515) (lf 1099008059235991564) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 9445669818923978719294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1116976278794076184) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 936823494652559368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233580) (lf 8707655926492527198244) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3288457225) (lf 878301993096364056) (lf 3288457225) (lf 3288457225)) (node (lf 12013838485) (lf 1008893186271871006) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 1044909887320424456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 7674638261661448142890) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302683) (lf 927848738104918074) (lf 1302683) (lf 1302683)) (node (lf 35738356244511) (lf 7527136367765052981292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 855777391849848844) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 1153019369732145202) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503646887) (lf 7084306412609045069848) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 9150503904843137646664) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 792711603769704462) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 8781713142954398154832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 7084324430306089467934) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 666607515399782408) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 1071946878650122276) (lf 7449976937) (lf 7449976937))) (node (node (lf 3422724115) (lf 878296495940796446) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 7084369471799921393704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 7674728314962298044424) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 1062942977796046890) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4228112399) (lf 1144019869408149568) (lf 4228112399) (lf 4228112399)) (node (lf 106115691372703) (lf 1008900882853265452) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1153019369732063244) (lf 1810637) (lf 1810637)) (node (lf 8658067577) (lf 1071971067906097208) (lf 8658067577) (lf 8658067577))) (node (node (lf 57727649128485) (lf 9150359763266782461976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 1144037459111149664) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8781505941087655018510) (lf 15638257863) (lf 15638257863)) (lf 3309867))) (node (node (node (lf 7379454317793297612932) (lf 3506545) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 7084387480700872769566) (lf 16040583339) (lf 16040583339)) (node (lf 5436465229) (lf 6494001586253917896712) (lf 5436465229) (lf 5436465229)) (node (lf 8657903697) (lf 9445795905419894161444) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295441557) (lf 1144021518340046878) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 7527172394363048755240) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 765690004797243404) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315186392) (lf 96761050234928) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 794689) (lf 954876383787122766) (lf 794689) (lf 794689)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 1062953972912341004) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304291655872) (lf 1062963868517138492) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 128104447385737) (lf 837753101896597528) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 1004393987374891044) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 6272631656766815633428) (lf 136904835915945) (lf 136904835915945)) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 1044928033423917192) (lf 7822284261949826400280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 1153037514090479652) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425576) (lf 1062930883168108564) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 16040583311) (lf 7379562407478526738462) (lf 16040583311) (lf 16040583311)) (node (lf 6510223439) (lf 8560036922513145774088) (lf 6510223439) (lf 6510223439)) (node (lf 13577380159482921353264) (lf 792724797640802342) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 14295408773) (lf 900827139132686376) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399027) (lf 9371846801737359360040) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 936826793187459084) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 1098975073886732336) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 1144027568137027662) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 918836586887086138) (lf 4362592313) (lf 4362592313)) (node (lf 942183) (lf 1153029265336860684) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1099005860212703292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 7822347312344609701912) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893197963) (lf 140752454680636) (lf 13893197963) (lf 13893197963)) (node (lf 8389501035) (lf 7010528450110397169700) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 918821193724297246) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912791199944) (lf 8560081958509419560968) (lf 114912791199944) (lf 114912791199944)) (node (lf 13724936103172250681444) (lf 1062940778772791334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3825410069) (lf 878307492667850806) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026797) (lf 7084369473998944649260) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 1071946878649925644) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747998) (lf 9445669811227397324848) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8412490009117514285188) (lf 7084261376612771282968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 738668408241160206) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 8781587035567761784900) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 6862945487022662680606) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510062301381) (lf 6051171642093026263048) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 936838887815708708) (lf 1957999) (lf 1957999))) (node (node (lf 106505) (lf 918841536568459288) (lf 106505) (lf 106505)) (node (lf 16376021156) (lf 6715389554328785485864) (lf 16376021156) (lf 16376021156)) (node (lf 9003002018649834406084) (lf 855758700152324104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 801734196187250730) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 1144021520219095098) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 9371810775139363586092) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1153014971685486604) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 9445804920315730313266) (lf 2105473) (lf 2105473))) (node (node (lf 31338833174565) (lf 9150341748868272947224) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 9371954905720602493000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 78069352562702) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 9003074085033454960744) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899151881) (lf 3178861) (lf 4899151881) (lf 4899151881)) (node (lf 16040468651) (lf 8264916051025648255006) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929432590) (lf 6272631650169745866760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449944145) (lf 7674728330355460833316) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 819747499480105000) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 9002947931467330224136) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445145505848) (lf 7674728333653995716650) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581552427150) (lf 1117002671837872200) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325111) (lf 7084387493895012302902) (lf 12819325111) (lf 12819325111)) (node (lf 1843423) (lf 134148203675660) (lf 1843423) (lf 1843423)) (node (lf 70926889394241) (lf 1099008059235991608) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57728186064937) (lf 7527091320773662916632) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 122604673761288) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8707800029585975410702) (lf 15503777959) (lf 15503777959)) (lf 3227955)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 10994736881380184383522) (lf 9371810764144247308312) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 1004399485335765034) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 6272640672762163413028) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731336846) (lf 8265006123018195828766) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223437) (lf 765686707202113544) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 8560081975002093977638) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 92369916493864) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487963) (lf 8265069178910537269288) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368585) (lf 81367887151116) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 1044931877553012784) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 9371954898024021098554) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 1098992666072973324) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1153051255569743932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8265096191712208519192) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 747672307484426248) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 8781415881189735350308) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892837519) (lf 3473791) (lf 13892837519) (lf 13892837519)) (node (lf 12550856883) (lf 9150512888952648220702) (lf 12550856883) (lf 12550856883)) (node (lf 696403) (lf 7674647250169005228040) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 8707800042780114944038) (lf 16712114419) (lf 16712114419))) (node (node (lf 84122774184073) (lf 954870335600754742) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423172670715281452) (lf 9371765739143089799212) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810635) (lf 936839987327189004) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 8781713125362212110384) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 7822131139562495524888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1008911877969543232) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 747675607495917582) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 9445777908613570691140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 7822176178857304195102) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 639585917635510280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182222) (lf 1098968476816965668) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 663565) (lf 1008913529116033048) (lf 663565) (lf 663565)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 1062924286098374664) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 1044928579018096682) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261716) (lf 927848738507571264) (lf 1261716) (lf 1261716)) (node (lf 11732417495893935570974) (lf 9150503889449974857772) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8389369941) (lf 936845484885409804) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841345) (lf 130849266171960) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786663433) (lf 6862963498122637312024) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 8265069198701746569292) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 936826793187835918) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 9445831971600308535400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243151) (lf 6863008537417445982238) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 7010501413119470108680) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449747505) (lf 9445669804630327558180) (lf 7449747505) (lf 7449747505))) (node (node (lf 1243039678253408260) (lf 918841536971112478) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 9371783751342576058408) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 9003056017858387312648) (lf 2023623) (lf 2023623)) (node (lf 141303956300009) (lf 8781587021274110623786) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6509813785) (lf 954875282128011340) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 8265006136212335362102) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 114354578489356) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 936853181466918972) (lf 8657838145) (lf 8657838145))) (node (node (lf 92919941079177) (lf 9150404799263056248856) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 122606955347980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258185) (lf 8781695092272004923406) (lf 7047258185) (lf 7047258185)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9150485864056349065240) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 116010288382000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 7674593222366639472676) (lf 7449960491) (lf 7449960491))) (node (node (lf 3020005381) (lf 3187075) (lf 3020005381) (lf 3020005381)) (node (lf 401449) (lf 7822320294045380313118) (lf 401449) (lf 401449)) (node (lf 6510223433) (lf 8560054936911655288840) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 91263492096038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 878307491996762156) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 9371900844932887904296) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711950553) (lf 792723697592205324) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366077) (lf 7674701315354766327856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 7822338327135587500096) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1099005860212703244) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 8560226103384309628990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 9150593950447406153752) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 74770817318920) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 7010555471708161441828) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288457229) (lf 878288798956634136) (lf 3288457229) (lf 3288457229)) (node (lf 16308986035) (lf 954849990743326750) (lf 16308986035) (lf 16308986035)) (node (lf 1728659) (lf 855758700152291336) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543))) (node (node (lf 118757524668552) (lf 878307492936286266) (lf 118757524668552) (lf 118757524668552)) (node (lf 1423205656265465900) (lf 8264979109117012951084) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1826971) (lf 792726996127137804) (lf 1826971) (lf 1826971)) (node (lf 141304358953151) (lf 9445831940813982957616) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503532199) (lf 9371657641756916432920) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115943859833552900) (lf 1144019866925105216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 7674611224670521081870) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 8707908152260916215888) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 96768634470564) (lf 9371702681051725103134) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062970472097464516) (lf 7674485120582419595272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 936838887815741476) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219401) (lf 1144021517937393688) (lf 5436219401) (lf 5436219401)) (node (lf 34638307680295) (lf 9150359772062875484200) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 7674701293364533772296) (lf 581655) (lf 581655)) (node (lf 70926621139049) (lf 882798990016872490) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 14765211796) (lf 1116999922857476160) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405471) (lf 9150539918246993887276) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 1153018270220419084) (lf 1843421) (lf 1843421)) (node (lf 8658083937) (lf 1062957271447273528) (lf 8658083937) (lf 8658083937))) (node (node (lf 57727112241161) (lf 7600833261072361553944) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1117009264142909524) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 1152999578522845198) (lf 7449927719) (lf 7449927719)) (lf 3195179))) (node (node (node (lf 756688309476966532) (lf 3441009) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11476983951) (lf 9150404802561591132190) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 8707601867903835865096) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657936465) (lf 9445777891021384646692) (lf 8657936465) (lf 8657936465))) (node (node (lf 14295408787) (lf 1116999920575774750) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 9150449844055423057960) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 9445831918823750402056) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284712) (lf 9445795908718429044778) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 532505) (lf 1117004870861127756) (lf 532505) (lf 532505)) (node (lf 140200551833759) (lf 9371864823832450269238) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 140746078781452) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141303956119745) (lf 1062957271447273532) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 128104447402121) (lf 7822257240352062128152) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 14965768204) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 9003074035555431710734) (lf 66527500509225) (lf 66527500509225)) (lf 3178813)))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 8265060162915189489688) (lf 15772115115) (lf 15772115115)) (node (lf 13893214411) (lf 129749620514872) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 9445480653445977653284) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 12953460905) (lf 9371846796239801221150) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573325) (lf 792708305234821128) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329415253) (lf 1071947978161717286) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 1116985074887098408) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711884953) (lf 882795691481792524) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 9445615768031868780592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11342749829) (lf 6198817661073102192664) (lf 11342749829) (lf 11342749829)) (node (lf 140750441922736) (lf 9371864829330008408128) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 1153051255569743884) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 8707908142365311565886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 9372062965723380514840) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1044909887320064008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 9445525689442251440164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435940873) (lf 878304192119652376) (lf 5435940873) (lf 5435940873)) (node (lf 16443138213) (lf 9371954882630858309662) (lf 16443138213) (lf 16443138213)) (node (lf 102762089264516544363790356) (lf 1062924286098341896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 8560081977201117233194) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 954870335869190202) (lf 1269907) (lf 1269907)) (node (lf 69823350956091) (lf 7822284272944942678060) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 936842186350477324) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 8707718984583891894322) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503515783) (lf 7379454317788934766616) (lf 15503515783) (lf 15503515783)) (node (lf 117111478853765) (lf 918844283468480584) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 7010555459613533536270) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 9445795929609149972560) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754184655012) (lf 7379472335485979164702) (lf 129754184655012) (lf 129754184655012)) (node (lf 61028197556239) (lf 666607515668217864) (lf 61028197556239) (lf 61028197556239)) (node (lf 8657952877) (lf 1098968476816998436) (lf 8657952877) (lf 8657952877))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 7379517376979811090472) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 8560172030501967134728) (lf 2023641) (lf 2023641)) (node (lf 70926621024313) (lf 1071950177185005610) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117047) (lf 9371954890327439704108) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 4026990604) (lf 794719) (lf 794719)) (node (lf 70926889590881) (lf 1153035862406725688) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 31338833158153) (lf 774702707113295896) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1144050653250683000) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 9445588727742406836238) (lf 15638257831) (lf 15638257831)) (lf 3326251))) (node (node (node (lf 900812294652502150) (lf 3178869) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040419471) (lf 8264979101420431556638) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 747672308692598792) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657903665) (lf 9445831934216913190948) (lf 8657903665) (lf 8657903665))) (node (node (lf 10268876933) (lf 837761900606865448) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 7600959370658021179432) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 792711602964119564) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410180968664) (lf 882802288551723056) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 303139) (lf 1008919577168183374) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 8265006138411358617658) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 1071961172301299724) (lf 843877) (lf 843877)) (node (lf 1157564758855778496) (lf 1071971067906097212) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 128104984289417) (lf 9371783742546483036184) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 950356289404665892) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 738671706776043540) (lf 136904835899593) (lf 136904835899593)) (lf 3162431))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 8265006119719660945432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311039013001) (lf 1153044111160246308) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 1062930883168141332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 7527136360068471586846) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 663631) (lf 8707610875103090622472) (lf 663631) (lf 663631)) (node (lf 13577380159482652917808) (lf 792724797909237798) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 2080579607) (lf 1008898686447255592) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399019) (lf 9150503887250951602216) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 1044913185854963724) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 1153018270220484656) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 70922862583865) (lf 8265096210403906191418) (lf 70922862583865) (lf 70922862583865)) (node (lf 942187) (lf 1044949469739221004) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 1153049056546455612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8265069170114444247064) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 1062965524495695952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501029) (lf 7674611236765148987428) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 11289920815357227327522) (lf 9371864810638310735902) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123159329751244) (lf 9445525674049088651272) (lf 123159329751244) (lf 123159329751244)) (node (lf 13724918087124272316500) (lf 1071947978161750054) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 7527091331768779194412) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 1153011673150554124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 8707908134668730171440) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10846928731713944436742) (lf 7379409281792660979736) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1614019) (lf 954868682440998976) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 7674584203072756809742) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 9445669822222513602628) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 7084306415907579953182) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 6124958618387998687240) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 1044925280483213348) (lf 8523735147) (lf 8523735147))) (node (node (lf 3288440841) (lf 927848735823216664) (lf 3288440841) (lf 3288440841)) (node (lf 16376021140) (lf 6862963506918730334248) (lf 16376021140) (lf 16376021140)) (node (lf 8117540287063797563540) (lf 882780298319200264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 8707664936990316838954) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550660251) (lf 900827140743299136) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 8265042159511796252716) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 96760781733900) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841401) (lf 114354578489400) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 22542605918217) (lf 756688308603781144) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 1117002667073142856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1062927584633225230) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 9445795942803289505896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3195245) (lf 4899282953) (lf 4899282953)) (node (lf 12819243175) (lf 9150359766565317345310) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 6493992579054663139336) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944113) (lf 8560226089090658467876) (lf 7449944113) (lf 7449944113))) (node (node (lf 1243006692703223812) (lf 864777994370547742) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989974220062870) (lf 7084387486198430908456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827015) (lf 9445669789237164769288) (lf 1827015) (lf 1827015)) (node (lf 113643749955257345633878072) (lf 9445615764733333897258) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140077751713934) (lf 109964250021960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 8264979114614571089974) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 140746078748684) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 1153051255569743928) (lf 8658034785) (lf 8658034785))) (node (node (lf 57727649128457) (lf 7600878297068635340824) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 950373879711924232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8781587005880947834894) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277107)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 10994736873683535806474) (lf 7527172385566955733016) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 122606955495466) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 6494001601647080685604) (lf 1925227) (lf 1925227))) (node (node (lf 909820593553129611) (lf 3449251) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176328683662) (lf 9150449838557864919070) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510223437) (lf 765686707470549000) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 9445525690541763067942) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 837764099630121004) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 9150512894450206359592) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1044916484389896204) (lf 16711885013) (lf 16711885013)) (node (lf 16846250171) (lf 1062946276330930224) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528088969221) (lf 1117015865977405536) (lf 55528088969221) (lf 55528088969221)) (node (lf 8657575997) (lf 9372062984415078187066) (lf 8657575997) (lf 8657575997)) (node (lf 1990885) (lf 1153035862406725644) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 1153052355081388092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 9150539907251877609496) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 765686706262343688) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 9445498667844487168036) (lf 7315497005) (lf 7315497005))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 927828392979054622) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 8560090965708674318344) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 8781587019075087368230) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122707067016) (lf 1008913531129298998) (lf 84122707067016) (lf 84122707067016)) (node (lf 11658900736126696767532) (lf 7084387488397454164012) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056413) (lf 1044926379994693644) (lf 2056413) (lf 2056413)) (node (lf 141304358985975) (lf 9003074054247129382960) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10847144912192639614982) (lf 8264852997332330070040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 9371954901322555981888) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7674593210272011567118) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 9003074065242245660740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 8264898036627138740254) (lf 130304007577771) (lf 130304007577771)) (node (lf 990906280989769924) (lf 639585917903945736) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485263) (lf 1153011673150717988) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219405) (lf 1116999920173121560) (lf 5436219405) (lf 5436219405)) (node (lf 34638441930803) (lf 7600833269868454576168) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 1071931485487333384) (lf 974937) (lf 974937)) (node (lf 17114783927) (lf 1062942977796014122) (lf 17114783927) (lf 17114783927))) (node (node (lf 14765211796) (lf 954870336271843392) (lf 14765211796) (lf 14765211796)) (node (lf 11732696719620923932726) (lf 7822347323339725979692) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 8389369933) (lf 1044931877552914444) (lf 8389369933) (lf 8389369933)) (node (lf 8658083961) (lf 134148203708472) (lf 8658083961) (lf 8658083961))) (node (node (lf 57727649128487) (lf 7084324427007554584600) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 8265096220299510841420) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1044913185855340558) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 9445831973799331790956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583345) (lf 7084369466302363254814) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 7231862342004387381256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657936489) (lf 8707908128071660404772) (lf 8657936489) (lf 8657936489))) (node (node (lf 10268876947) (lf 927848736225869854) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 7527136365566029725736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 9445777875628221857800) (lf 1630359) (lf 1630359)) (node (lf 141303956283625) (lf 9445669807928862441514) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 532511) (lf 954875284275494988) (lf 532511) (lf 532511)) (node (lf 140200551866527) (lf 9150449851752004452406) (lf 140200551866527) (lf 140200551866527)) (node (lf 106390194929471084095537232) (lf 127550328635404) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304358969569) (lf 1062953972912341052) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128104447402149) (lf 819738703387082776) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 116010288283660) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 9003056021156922195982) (lf 8121032777) (lf 8121032777)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 900803496679899160) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 96763399077936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 8560036937906308562980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3219847) (lf 5167751181) (lf 5167751181)) (node (lf 532529) (lf 8265042151815214858270) (lf 532529) (lf 532529)) (node (lf 663625) (lf 8707628889501600137224) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 936839987327336486) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 918841537910636588) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 9150593959243499175976) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 90163711868940) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792889672658419804) (lf 9445588746434104508464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10773348921001831055364) (lf 136352529088632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953567408) (lf 8265060184905422045248) (lf 12953567408) (lf 12953567408)) (node (lf 1990887) (lf 1153049056546455564) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8707800055974254477374) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 1008889887736987672) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 855758700151930888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 7674638258362913259556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940877) (lf 756694357796782104) (lf 5435940877) (lf 5435940877)) (node (lf 133603213631667) (lf 9371900839435329765406) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 882780298319167496) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 9445777892120896274470) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150422824656682041388) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 93462246801420) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 1062947375842525234) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875314855) (lf 6346436649659320827928) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 7600977402648716738632) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8707628892800135020558) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 8781695128555888640080) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 1062946280693907620) (lf 6715389548831227346974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815684) (lf 9445372551661757775880) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718415) (lf 1044925280483246116) (lf 17114718415) (lf 17114718415))) (node (node (lf 663601) (lf 878294296917508126) (lf 663601) (lf 663601)) (node (lf 93696104730989123407855638) (lf 774711503206318120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 8781505937789120135176) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621122665) (lf 936842186350624810) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1802388) (lf 105564056027200) (lf 1802388) (lf 1802388)) (node (lf 140200686117051) (lf 9371900847131911159852) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 97860561813516) (lf 14832804045) (lf 14832804045)) (node (lf 8658083905) (lf 1044949469739221048) (lf 8658083905) (lf 8658083905))) (node (node (lf 31339370061861) (lf 7822194189957278826520) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503843527) (lf 1117015861212676192) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 7674701296663068655630) (lf 16040927463) (lf 16040927463)) (lf 3244331))) (node (node (node (lf 900803497552822404) (lf 3457393) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040419495) (lf 819742001921966110) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 8781388844198808289288) (lf 53331750412365) (lf 53331750412365)) (node (lf 8657936433) (lf 8781713118765142343716) (lf 8657936433) (lf 8657936433))) (node (node (lf 10268876933) (lf 89620801880094) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 864783495753891880) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 738668406630367244) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315284696) (lf 9445831937515448074282) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 794649) (lf 112163273277516) (lf 794649) (lf 794649)) (node (lf 17114325151) (lf 8265069186607118663734) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942040) (lf 936853181466918924) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304291852512) (lf 1153029265336860732) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 97318121808009) (lf 8264979098121896673304) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 140751649374220) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 9003083042754686468110) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195197)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 9150503878454858579992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 129756532932668) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 6494019616045590200356) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593097067773902854) (lf 3441021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751766697) (lf 7822338308443889827870) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 7010555456314998652936) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867109) (lf 1153012772662345766) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6715326495144419672198) (lf 94568939749420) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998078618) (lf 9372062974519473537064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 936838887815544844) (lf 761931) (lf 761931)) (node (lf 114852675792886373586534460) (lf 8560226095687728234544) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15369314469) (lf 6346391613663047041048) (lf 15369314469) (lf 15369314469)) (node (lf 140750441922736) (lf 8265069192104676802624) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 1153052355081388044) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 9003056047545201262654) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 59927477755949) (lf 1143997876692549656) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 1062924286097981448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833036972) (lf 801730897652367396) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 401423) (lf 864780748853870616) (lf 401423) (lf 401423)) (node (lf 16443138197) (lf 1116979577328959518) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632852) (lf 1071931485487300616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 8707655929791062081578) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1008913531397734458) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 8265006130714777223212) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 1044928579017981964) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 9445588747533616136242) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322021408760414342) (lf 7600815246673852039192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 7674638246268285353998) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 9445804936808404729936) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 11879669927) (lf 7527046288075924013086) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 7674512142180183867400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 1153011673150750756) (lf 7449976913) (lf 7449976913))) (node (node (lf 10403094675) (lf 878301993499017246) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 7822239234749645635624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777815) (lf 8560226073697495678984) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445950943320) (lf 1153014971685634090) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999886538786652302) (lf 918844288233209928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1116987273910353964) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 114354578456588) (lf 778319) (lf 778319)) (node (lf 70926889590849) (lf 1062977062656868408) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 57728185999397) (lf 9371720692151699734552) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1004392885984198664) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 8781532962685419290638) (lf 16577847527) (lf 16577847527)) (lf 3506477))) (node (node (node (lf 900812294652502148) (lf 3195253) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819161231) (lf 9150422816960100646942) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 747672308961034248) (lf 5436465225) (lf 5436465225)) (node (lf 7047094321) (lf 765703200144965670) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220741) (lf 878304193193394216) (lf 1220741) (lf 1220741)) (node (lf 11511308769138242404392) (lf 7822320299542938452008) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288969) (lf 78069083783180) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 936845484885475376) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 9150449853951027707962) (lf 35738356260913) (lf 35738356260913)) (node (lf 876645) (lf 1153025966801928204) (lf 876645) (lf 876645)) (node (lf 141303889002688) (lf 1153035862406725692) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 792726454291169416) (lf 7379562404179991855128) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668906181) (lf 1004399484933111844) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 765693304271880212) (lf 136904835899561) (lf 136904835899561)) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p29726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1240d787c70f021fd419682491102338225bc141063d105e65c80ed19aa0df4641817f060e30ec1c5c08304620cb4105819f91061fd2076c00519ca03b46648ce104c2324c1198613190605fc0cf8c5f19720af465680db05a20c2c15287e50f0e1f5c80d821081db33240028ce50b9e06840768881192608c461d40ed8342001467285cf01da220464940ed800a3394641819f034232e40768fd3025e0af465682d10616272c1a889cc81db067c0d080ec81d30af465640059906067c62f81a11972061407482d319aa001466f81f90b8a40740d28cdb004a12e461d8813072a0a82198c8830f2d00160d08cb905a63354664819f000a1c543898ce119ce172c1ca863b0c3a324c076ccb918763f4c09782310712273a002ccb90db616b40cf8c5f03a6174c00285f707b60cc435488850f161e9c0764335874e010c2e883c681db067c62f8c3b005e3f4c0764331896e12e466d80eb874e010c2e883c8800b068465c86db0b5a1a9c656819f18be061442e885f0f021e143e387a50fee219c43f86a90d4a12dc25c85870d16336c1d380430ba20f2c2148cc9000a338431982491875001666482cd187600141988335060608c415c8c930036187410f4005805e32e40e985d302fe0bac0738005035503a6641819f18be32e432181c103f2337c2d686db0ba603a425b84b919b60e9c02185d107920f6c2fb88610f121fc443e40e99906190c0fc8cdf0ba632e436d85ad03821a5c0bf819f18be2f9c4068cdb074e010c2e880eb0bee0f6c1e483c70aae1324287850b07160bfc3f687ef0f021e143e387a5082e000400280e887170dec3bf838a81d705fc42e885f0f021e143e387a5082e000400280ea901b067c62f80350c8607e466f85d3034232e436d81c102fe2d24406487d964e32e2406c3a50b5a203443e83b5206a1aa2321c19f18be068465c901d19b60e942dc80350972190c66f86db204a1aa481987c70f0220341da9035885218ac31f8ce0a06732e40e985d3206305fc0d440e99fa603a2812c1d30ba605fc43e8b498f021f1c0d44643833e317c0d0901d19b612e42dc86a7195a1a5c2e28c3b19922d244408c93010608c4321842920492d2661d8cdb17ce3384228843504922d242ac84ca910722543e948818c3a18ea409ccc90b720e9465c8ce707161c4c36c86a91102220c3c387890ff2204c19a83b5049208c42148ce119262d3630e863c8d4f05fc0cf8c5f034232e406d868d05a20aa43f08781101a21f45a6901d19b60e942dc803509721a9c1d986d30db60f6c3058cde969b32e4168817f0d1a067c62f80db05521f843c087ed038207e466f86db164f3f4c180419f834232e40c2803f033e33842e581a5038207ac0fc82bb0582320c66f8cc9195a33940bf85d305a21a3431d861d19260c2c0d482a7065f1f2444b87e2833f30ec1978c93007e068465c82bb058233246568ce504921c540c1868d0b66067c80e81c103d607e46418cdf05a21b6c352887d0f021f1c3f08417000a0aa20cfcce5195a188c0d08cb9030a336c2288435033e06940f581f91906337c16886db164e2d3436382e509be1be20cfc1a1197217140cf8cdf159a074c817c25f19050cbe0418235065e332222bc4df05cd114622b852d08a1409e7f781548343409c66d85d104a633846648c3b049a324c0d080830c2608841978c5f205232b415e8ce50b66339438a8c5f005e020c309822117ce40bc434c633013221a43cdc8470f3540be1d38429078e0f2c816c50d205715642645029805e0e9c04181810616036c10887d30f021e5c3d1809901d610a425b83ca865f184c0c082bb058232e46568ce5061616cc38a868d04221f4c3eb87810f0e1fd443e87e5065e1a9417682a6a04f30ec1268c930106094c67086130302332411085b5086a00cc8128cad06160844810d0210fa5409601983a505760af462f8ce5097202641da90238f3220464438810a0431e04809501f810608d404c501d830a010c2e881a4a037020c61d50198f8e1e043f682fea02f221c3df50158c42023410f50138f2e026242cc78710b21622808cc3b016a3152807c5510a1615d231fc63f0b1a190a806c181009206aa3d7c8a70f5d402e29f844e976f125c2488487176d402617b82ed05f226e2803c2f105f627821c5ccc919ce0e2c65c5005808e174c0d5500383163fbc01180e1029d400630181f90b7e096a7ffc1a101fe0b2a448c13f103b02342a147ab8d1e17043594791911a223c404460d8c1a29242f88a988f1f2244449878f0f2220743d583eb09aa04aa7fec879103918362f985ef14a1182e306858b0c153fee2b284af0a1613ca7fcc1cf038631ca7fbc565093a10742354ff58276057a7efc5671fbd3fce1ff83f109e51c36387870d0b5105160a28022882f174c0d64411882e136c2084ff1874e130c2e683ca9fdf04f409f80229fdb146c0994feb90963fa644e88329fcf05140474fe5913a212a21cc41b08713f8e21284708e5f15a4279872f0a853f862b383d1083a126c2354fdf87a211ba7eec3d10aca127c235431d8e161cfa09ac5650942154c2b9412f826a137c097431b863a150418d4fdb828e05827ecc50905e61b8a7ebc6650cbe3e027eac13b02c13f4e62f812519713f460c08307041934760be819498df31bc018802b187131be68e802718dd) (ReplayFast.packedGroup 6 0x324c002904318e106a60768cad000a31c4130827b1946338c2ea88130f8e22543dd903320d903b60028c7102fa32e40768ca303ae2fa43fc87bb112a1f1c5f38c83035233543fb8c9304f21e0c62a47f7835233545f38c8317d21fe43dd88951972001463880ed1946075c43f907110cd06a65f38c8317d21fe43dd88950fa61f1c65c800518e203b465181d702fa0b4c3fb81a9034e324c2c1887c97d303b481a8ca297cf2f9c649827518aa30ec07680b519452f9e0768ca3000a31c411187f90f7622543e98be7050640425f3cca3000a31c4111817d19c6185480d4b4985a6175482f47f99972001463880ed1946075c83640ed81da1fe464940ed84c203b23fcc0ed0ff23324824906d0f7622543e98b24968b022c2a14b2584de217c0028c7102fa09b4107808518a91fe60768cb9000a31c40e28267190503b683d80ec85b7097c82d8c9281db0b6c1bd80ed06061fe46648b4920d91fe61818cb9000a31c40e28c8304be324c81787d3112a1fd43fc480d8a3213ca3fcc37b10190b6e66a82db1972062c0028c7117ce2fa43fc902519920df45928ac905de0b4c17881df139e320c5a08cdf0a3a17740df826b00b6016467184f30dda1b0c6738723168940be65c800518e205f40e28c8304d23154042820aa04b0ab407647f981da0c0c0028c7102fa07048398c930ff2320c83c90248ff307048398c9301da0c0c0028c7102fa07cc66f85b104d640ec67140ed99aa03b466481c1209241b43df88870ff240bc649830720cd40be002902f04be0812821c22d187540be0e081f31906332465c82d3000a31c40be904920da1eec44a87c720861fdc64940ed81da335416d8cb9000a31c40be907d038a40bc6418c9304d231540428cc906fa412418389cd04160bbc3ea88970ffe415a83eccd505b641f46498cc920920c1c563507da0e641ee8248cc8a0f322543dd906c81db3354664904901da41e46499073205f32e40028c71038a40ba83cd04919720df416d800518e205f45f38be9060e2b1c0e281df1906337c2ee826918aa021410587d5112e1ffc83c82cd20ad41e6563818b164606fc178801500b6016459b82b90a3a1a4427940ed853a33248248cb919aa0df416d8b2f060e324c07681c120e741b43dd88950f8e41ca076ccb905b641241be800518e22b2459781c5060e03b464150778b7e17740f98604a0eb14743f6c6c30df11f060be87ed0fe2225443687c70f8206a40d3857d0002065a81bd037033141ce82e8cb890ff185443f501ba036083a837cce318aa418630a906885b741bc641826918aa4184649808520de320c664826705b541b60028c7102fa41b216dc221000a31c40be8cd5060e082c3e9889505b630ea837d0611926088465c800518e20714837826d18aa41c6024817d20e206ac2be858303264154834507182fa1f1c3e48895112e1eec3ea81930afe41a2837c00518e20714110817d19aa0b4c6649043112a1eec836d039032141ae02984f28ff721b43fd5069810a083a833ccb907120cb243fc5d510fd41962a884c8a0c7146430086f8a0c3088465c800518e205f41278ce1187616dc01881990f7622543e3905ca0bf05f40e281a8a0bb0014638825f04c2320c66a81c50fed410e3e387d32085416e0028c71045605f47e8820b19c602141388c54a0b3160c0d7505782b60d3282ac8830f7520564238814a0a716fc31c50518d521eea827c17d03314136047852d02a5412e0e48c82a09300146389047848630ea822c049035d410e183820d0416160c00181aea08317642d4503f87aa008a81ec083013140ee30a820d0fae221c3df81929fa318547e85039800a31c481bc031187540d60028c71206708e461d50258fa61f1c106820b0b06000c0d54b498f7e221c3c3c7f906590b6e041800518e200c40be87bb05b6083c2bf819885b71eec0028c71006205f43eb87870fca0b6c64181910dd7071465c42db8f760014638803119aa2d2466f9025195a17740c3800518e205f45f38be9033206442d585bb0b7a07046728cdb0c0a181c3758ff305b601640df50258f760014638803102fa0c3c0cc858120430a9c7e9c2cf19712d263dd800518e200c4593c17d0b620662442c05b037d1bf60208ff08deb1bd426e86fc8297185c31d414982960524011487f83021f1c3e981ab10fb000c10742fd82d20bf2435c59d0c75219e671828518a921863eb86a72019217e30a8ce2901b0c0c1968cc88f071fdc0248cd5101a06aa003c783000d21762e5863a902705fc0d481ab05aa012466a827918a920362ea827b19c51fde0bf82d30352069c2ea804919c609f462a43b5874a16e425c83b48fc3112c22185428f5b22543f047938f261eb23d3c53d08a5001661d80050196328a3d2c05709e50f2e1d383ca8f1b175c303478b8bae18123c4c14102991e16810820e8f031e3443546a9912a1f1a353c7870f951a96309820c8d1718e4321c6190c36150a2d6c083044e082a20bc7c90343225c3ea4005800a06841338cd487170c2c66441a1800a105c1c581a0882f0604076438b81da0c1c66441a1800a32e461d8cc906fa097c1c58c9281db097c6494005800a3322074c0db054900160768cd5000a33940d0830501d106860d08c8301da335420b8c9319720df4169800519ca173c0bf8c3b04ca098c6718c550baa)) (q (ReplayFast.packedGroup 6 0x12bc2ab84c8a06712bc264502f8b7e18ea262c4af0989214642988509fe303ec264407f8ad205ec7f8407d80fa002403f50258bae40862df8606a0371914343501184d60b9a807c6510caa16a2670c6ad0d5e16a21a7c34f15b215a46708ff195a614543b7885e9fcb0ab418d4ce182e229046708fd382f62b22672c703064e1c6a670c34f15b22b363b8842f86c60e6a1a7cad70d2e10bc56386b115a20d3c56487fd15a61d2c382854d09ee15840b88a4102762b342b78cdb158a1afc346834719061c9a346c4f7095a12fc072868c99b715ac1ad811b02c12b362178ac70d622b442a68697069e2b243fe8ad309ee1d2c3828cdb02e2290409d8717095a212c44e8833097e03940a8855b0c562b3266dc697085e2b1c3588ad1069e2b243fe8ad30e9613dc2a684ad0e0a158444d88a3113a214c42588a9107215bc25f80e50d1a2904440816d158a26dc43ec51d0f6d1a3609d81510ab6123c566434f8a9a12b419e83270d1a1f5445184cf10a620e425f80e50a9a21f4562834f15a605cc5208179023626dc28e813090ff04ec0a9442f885e290466d8ac919c226dc0a080f910fe338e2aa815099c3336c564842f02d6290266dc7fd15a605042178a4102da26dc656c0f90299320e3e988328ffb159428a87fc98bf212462ac8a711492fa615682e297cf158435f83410e4d10be56b842f028e054a433c0f902a110be3588ad110ce1554569874b028e12b434b84f7085e212c44e8833097e2c96072814c885f13dc2978701095a158434b856f17ce2c9445288a7106222642ad84bb0e2e10bc5664be7828e0c7c15f814c964b158419b83670e4e1afc562488581f60542440c5610d7e0d2c393487f82e62b4a43ec6bf06821f52077c0f701de008a1a7c8670aca155428a85750aee1dbc56b8ad9069e0cdc1a08343158a290408d8fd4869f1dbc56c868d1146214c41c889b113a22a42b084ad0faa0d3c2678acf0976127c24e8acb075e2b32433c54d15ad217e2aa8576906b0f4420a4813913a226a3ffc8350e36223c44f47fd8aaa1dd42bb47f990661fde44e88188fdf223c41a47e786ce046c7ed47e39596128456647d58ac21c043a6868d0e4e226c3e9c89d11511f2e38586c30ad21dc41ab873c8f8f175c39d47bf9fca226a3dbc11302611e1642987b68e47214442988928dd7044c36782e28d1b1d34380871a8afb043c7ed43878aca403a1bfc6b10a1e1bda0cac03703290d3e3a2876f15ae2b6432587010e510bf62f285e309e506a638581998d9e1cf20c7c1870bca2212076c00518e2066465190331972063c66a8199194633241bf81a901da32b40028c71059e075c83687bb0f7a225444b87fd0fde0bf41a6432f8f5a1eea16dc5bf0c090a9e2e086048353063c0d3ccd501da0e1c6564199831e33540768cad070e03b4656819919ca1a340028c71031e33540be82db192606a46418269034e315404282130fae221c3f2902083530b6c64980ed195a0664672868d000a31c40c78cd502fa0b5415387e710da1f343ec832f18aa09c467186150baa06a2197c0850092416410942db81da32b40cc8ce50d1a0014638818f19aa05f4131825f04ca31546418ce305aa01242ea82a7065e06ba0ccc00518e20d3c0cc85ab0b6e338416d838b849e220216dc34f0332063c66a80ed195a00146388c93061e0b6c62a8269190615f416a87d7110e0e2a2bec18f19aa03b4656830f000a31c41a7817d208608321c5c58102fa0e2a16dc18f19aa03b46568c93061e15f4671800518e20d3c0cc85b119be16dc670817d01360214147821320ee1f5c3ea86ef110e225c65c8ce70f961ffc39182da8afb0d3c0cc857d031e33540768cad000a31c40be826504d609c46498c8318aa0c3c16a8049010a06bc20b8212869f063c66a80ed195a0014638817d0c1e160c0d38c8305aa1bac671826504e20d3c6498c5519c20c3c02480850b8e06bc3e488970faa082c3c1c2210c751bae0768cad031e33541c3800518e205f40d38c830b0603b4656818f19aa0b5430a8c9304c6315402481af0f92225c3f18587054d069e12f826b10be324a0ccc18f19aa03b465681991fa6063c66a80ed195a0014638817d0f06338c132826b04e2324c6418c55061e012404282130fae221c3e586eb034d1e0e2c2818f19aa03b4656800518e205f42ea8c8304be09a46498c55061e021410987d7110e0e2e3f282a6869f063c66a80ed195a0014638817d04ca09ac1388c93190631541a782d500921f5c35381ae870f0c14664434f82fa0c3c11786a485b7063c66a80ed195a0b3c82e838719260c3c1a7419782fa065a0ccd039000a31c4664904701da32b40028c71031e3354182817d03321eec44a87c70fa6083416d8c931906098c16a904518a906a60d780030425063e0028c710352324c821818e835306a40028c7104c209cc65181c31905063e0d4800518e205f40c788870fae2c9465181c319060a0413f906e831f063c3df800518e205f481b418f8fca03b4656800518e205f42c0818f18be036c1c582aa831f001463885bb19ca16f466d81a9031e15fc0be80411fe210a461d80830f0906a60028c7102fa06a4641826704e60a0413f8ca31926338c62a822320c21f5c44387bf20d906a63c181a919260014638906d20e21eec62a8895050a21fc67147838352) (ReplayFast.packedGroup 6 0x21e441244d7911e135a42ac88f111920f644e883c904722744114841914e2102401c80310dd211e4018862902f200c40b479f908e1e7a3cac8470f291fc643687f08b13225442a8588908b216c2c4484390ae1622293c8450a4d21064208526907b210c29344d7907a135a41fc83f09ad06b60bf81aca0fb157483e50ad8276427e08781608e5715843954fd98d7a3f623e3c5690f8d426628e9098876b00d41da5061830241827fac56b1fe90c762b4831c9fc7159c7f143c3874e0f0a1e4c3a70791038e25a80e2834b06140d241bf830e06fa2bcc5650af115d62b285748ae715942b944cb895e132a263c4af098d109e1d58426878b0e9c1e243c7874e0f1a235c56708d515ee2b2857a843f062410f446d8ace11b2234c56708d111be2b3846e88e3159c23847438ad21d0a39dc5690e751cfe2b4873e98e3001463842b983160ae20b2c56b02c9057e2b5815e82c315ac0b0473d8ad21cf23a0c5690e811b26289909e8d2b1b2434a50158312405209ac5130269273e4e790aca19b15542bbc5650a2615da865c74510bd43262b285150aed273e2aa89cf02d221fc52d50c7809601d4862c00b015d430e67086f4a18304ec08d837102cf15ac0b34fd58ad63f52264c50f0ab212bc08184c8a17f14bc0a843e7875e0f9a85ec55b029d42ee246862b1f79132635884c8a17304ec0a750b7828e0dac0b1c56b02c542d684486e2a15f15a485750b38b821acc858c5970c0942be08d83751fa91f1e36687c6a15b2cfc0bb89cea15713c409850a9826204bc278805f0df217a41f6509f8aca427a853c2950d0d4296451882790a6209a851c83911451fde3fb8822a1431714303509f8aa612842ba509d89de105284dc553114b1274226479191161b7a1c9c7910725206e447881a910f229c2b088a50e4d1f9644387e48fe71c142b083470d7e1c9a3e9c7d30fe5426636386faa12f0bc435e86e4833315ac1ba8198a12b107422944bd895a12f2849c5650aed42461d78faca11f0f3c1f5508b8d1222344478874a107061416250718d861bda837c3af07c941261629049058d41962df85a8835315a40d4505d83d231e2824c03f034920e64298838a08f159428b8576a07733ac63b81c9191120a645388289fb7175c32c4e8998aa21c243bc87910ed15f61b785690af938d664f8e89038e38d27e9c56b1fb5226e325868685c30b8444d4cada05a1b8a56cc0ff00450416082904895af10742a14ad58a7e1152404c4af0ab2040c4044ad38a9a20ca170c89d11150b7e16f84f105c120ce38086b9095a13ec350883295a3417436f4ac98a5e14c418f4a41895a1a8425f47e78ad61f9a0d4c369035126de28b886782264192346c2ad058d01fe4338a41136e32b44338a410ac61a3403f8ad502263f4c56985650a2e15dc3a2903b15921dcc0988ad715b2039407d90710d721c0456884ad09f61534419c4bf106620e444e8853111622a445186df0e4a196c38b503b90ce411a816cfe911153f4e4338171148132b64338a410aaa05c456948678d1a0d3c564903b195a2b4c2aa8866995b1a341a78fd2958b1ae43ea47e3895e40b2346c68d14821f8c4dbc169136d22162aa815290631c0444047e38fc62b4c2aa908a8fd3229c3f447e38d1a29040b689b701f2055c3468a4102da26dc2988cac8d1b1f8c2b5868d15b2410c26f883115a615543b9857690631f8c3468ad92086043c837468d8d1a40ac569468da0de2b5c2a4807f15aa140438085610ad6420c56286bd021e3f5419b8727114a229c41888490ade04ec3468ad10ab22212346cad70a9201fc56a86a10d1942363289084a11703e40ab48678276219a844cc55111120ee453883b09ad421636486cd0b51420e03f8ad50eb62b5a815c55510fd2b1e257902a90131444264480781ca05423f1cac9208e420c562807f15aa2b2417686bd0ad63f4c5698555210a05d44db8517021e3f542ba833715ae1de414b907b158e0c9c1c9880710122274447889b111a41c467286e30a9e14143f1507180fe2b5434b86a120e1421e456882f90f220ba842cfd315a615542b58ac90aee145c81d508380fe2b543b48ac8a10317bc3158f80a0f715ac1b78fda99b71414567c5ef0dc901fe5678a4100fe2b4c3fe816f15912b3e03f8ad30ffa2b24836903a95970d441cb407f9fa601fc562834f148205b44db80f910f90d3e09d8cda80ff0d3c56b854900fe2b6438087450ac205c45208acf20f6229428c88a71596212483e507f81f204ba83ec4ff092615ba83dd06720dd41e62598542a0e71774303507195a23fc62578ff0a0bf3fbc0a9434fa0e2290482f87fd15a60d3c0b689b70a3a1bdc2789064a0e3417c3fe8ad320da41be0bb89b6a0db1474833c10f20cb03e4098505f9fa62b4c42fc5650a2a217a82ec4d307d5416e36386f6959f15ac2b086bf0e4e1c9419b83470c962b1c5678147015a058a82cc56b20b113a627484f120b30d547ed480b895e41923dcc80b0f711fae44787ea8f53223c3d450578c563f3a362c6c50d8216a2824c0f50045411e0b78a40a07705d44db4805914a0a5c4538805072501fe1a786c300fe2b243b886f709be147428a89b715a640ec822c56906c61cf42a08160a08715a41b18fd4a07705b452050398e121c1c2d4469589661c1c34a50378ad21c2c1b78742a06b))) (q (q (ReplayFast.packedGroup 6 0x85418d50e182324382453c48908360f3c45351bf89f6141450851118ee644428dec29f0c7d444688890932377137426f9044907f20fc37251118a6214bc1b1911123730d8c39e51b786be05928dac7030c561c728d9c0ad02c54406880815ca36305040a850e58a960ebc87251af8d7a45f28d6c21f04fa46ae3848742a353405c3cc51a78c621c728d1d1a32352469c75c82431a6946a61118239046e34e28d3c22b045a35228d1d1a31c6634541188e1ea347468c689823d1c454696115822f1e1d468e11382251a31468651c8169157910162808404a33f01041e54c5f98be15728cec10b021226c2202c4fb0a1228b21fac40507ea13ca8cdc5db0bb213ca3c9c793025546662a284bea32f463455b51958936113a443c8870ab9464e4f5816914e5464653e816913ed463e1d784bca31b05a4519518b8e0242d439351898dc61c8e391855c95732ae44d8817114692ae60bb81691571461e51d918582d22afa8c1c35323030854190517f8ab6054a8bec4fb22f71a842a68caca17f150485f5159828245628b7d16f0819221e4438848a2f31a843715177801601da8bac3590731439e27c90e6885b10b442051738112008a8b8c06f004507be1a881ee97d3187442e41ef8d8e2fa415686f905be0b1c162803f0b8a07bc0d25101a20211928b7c03d079545b61d58542a2d7173c359516986c2195c3a051678df61cf43a086af22cb175c81c5163a0721cea8a4c76722912fa626f84dd06a22fa28b0c1b303fd457e1b0873ca2bb1dc4838515b85be097c18d48458282456a40ac845102a0ec28adc2ad22b31c2c18f51578e021ae438b86df0cb61c928aac2fb0be21b9a8a9c6010df5454610e8320a29f156c2a14efd89723bf28a6c009037d452e3ad8b5aa2931d845af5147a09e451640b87c4a2871d1489251418a2e449289fc6530c9e16a2892c55521251e268928788a2571c04895913d91321c5a872c4bb21ca10fa21cc54b0872439425d513b904e22ba816d02d0dbd224e38188408f131e242aa8156907f20fc4495139826e05424e7c11100f11e263c489cf226f03ec2ac8156a26b1c2c3a1513187a211a2813c11302652d0e292843c9683106c4204b3f8a7e114a59ec3cf20012cee02083c896730f242e4845295a3059c053c0a1014e008a52dc55b204d17d603385f515a121b6361873a8f132cfc3c48b3909262cf42a284f7139e2d0c3b0907d109a21b45a08feb21de039402f812e90db2cfc59e85450f122ce45a1876120fa213440d884b1fd2124c27b886d075e2cec8988a5b224a44ce2ad90b8a26305c459f486d939e12f425d80e50d2e21b2897c46501761a1a896c6bf21b9449e2ff85a8a037026c05d901b08e143be40d885521dd443620e8470965f17441e54b25821e3fd23d5c2c30f560b2a48ac4f10265244e417884e8f132cfc59e84f7093215143c48b410ece157442589cf122624545a186a1224e01c40368fef16491e2659f8499139e146c2a284f716861d842ae884b109e204c43b9125225e2cec315912d221a1c5c3818789165d44be4e78913122a156c097807100da409a886c697221944b62f486010d120a5403f512b98aa20a4380864b0e4a134c23251298c8a1d0a893c4f7139e3fac072812ea24b03e44e75123875a1a5c262437586ea0582883c3cd220d448641788ad0e55447e03b8039029d32b665684bea23b040c0a7511b8206131a868c10321a1446625d90a3a1461c5a88bc56102121afc41f88af0e492c967f48b24a22b43dc456511388be421c392511189e20582887c5550a2615d2592c54d164a12fa886c6f50df2442e361877aa21314f422a510780be104a87ec75b0e021ae487e510586de440e385873ca20320bc3da50ff8e021c9287ec64b0e4943ee2928724a1f3086c19048798a1621e287bc82f08c543d638086b90e4943ce18c85428ff3051c0b347938f2622c208bc3ed0ff212ea071c11701c543c6210844ea1df1a84876c5ef15a143ae2e3863aa1d3107c2a1486f823a21ba873c3af097a10dc872c825106d438e08186b28fef0f943fb8436a1c3045401150df8d7243763808726a1b718ac34250d989be3fd2157c5e90df1038e15780e2a1af107423450d58aaa15d2869c10321a53fae2a2875d0d4215747f584bea1a704ec868c559029d433e265833505952b3e3b38acea1531c1439350698b860f1a803c1b105cd401636f84d307c9400620d845e9ff30ab416f4ad38882150a453c64b08bd22762e183c2912f1b1c37c4895807200f4263488f80a213ca446c5c70b921bcc276840c90f315442b9486f822e008a436c51d2151218e800860a90b7185c31e48338e9e20ca3c7c5070f1d215e3a78ad2832b16f40ca485382fe41a217bc2f7200d060e0e68ff881d3060c07446a583aa40122d6c1810b5915be0c086a48553060c15442ab83060aaa152c183054906ae0bf81aa835f05fc0d7420f8302083a105c181041508460c08210841b060410642138302084a1d8c3a507610ece1d283b2832705f40c944618abe118225fc4ad097d12ee25684ba8abb15742b747278ac21c9a0aec56302b91ca62b087288e4b1584392472d8ac21cb2232c55f08c9117e2af845e88c7157c231419182fa064241fc853107d207e429881e9087225c4214007912e001a407c897101d1ef644b87bc904b) (ReplayFast.packedGroup 6 0x15442d180210d4205a446480f9136e15548d882b9058d25a63fe85910b32180c3ad862b0a9e10a41d385511d6a158c7e78fc51f5e1dcc2f7898d12d21c040b480e50e2e230c91588990226315441889268aa3142c2a884c4a5634ab435952af874e4ab6285855122354aae3508fcca0770ebc3188d8298f731ec81d81d503c2386a91dc6c30ee248ea954c3a724354a9e0088019025e0b2c0cd8078a54b16642cf8659003a056400c80af0b22180c95252a38e22150a75ac5910b3e18e4738c3a7075616642ad814d02a6113c2a092a30ffa1b2424e8eb50ee6424c26e8e709d6b05a407c8eb4a54b265c4cd898312ce17bc6f6496992c225a442b8964a1471a8485152a3829a03e48af52a1874e0eac22a4fb79f6a3c7c3308fb6a52f07dc0d2515f82e205a44664eb58b32167c32c801d02b2006405785910c06235464288c71bdb192c04e8dec9ce3457c39d4c85919e17bc4614c7b99d63ad40e38e70830731ec94b81831c2e07646425211a3a23fb2907d211241d4a7e0c691f5048a4822189c3130a85486e288921a8eb34a7c3b5875913314a7e4aa875112b94a5e63d8ca51c72071c746411f8e8a16a494a92970ec21db43aa811ea08b07e4824442f8a82054a08fc99712b2266c361811f09be1474469816d208a23e208fc5690d8612c401083a9003213cc217839b06ba48fc08f529d82da234a94dc51d09620ea4363811309e54a5e2d4929712a61d8c4c952978b524a5c3a2839aa5330d4c1ce529786c226543a48992a52b1d9c3ad8992a52705a4479498d92f225a41d7898ca52348a431c86190e754a3e27b855ca147153485184bea1b7124486d528d8aa2131a945c1b106ca0b9a261c4c307912f9e3a68be6a5130db488151278bf6449a38fc29325111c6638c85210e3d4a2631686849fd714047f55287a4160b12942c32923214a0e0bb89b49497192c525528185760c7a93fc18b03120c8a352c17f0d4941468288196865f0cbc155527d809e01d293dc5c503f649e601d81a4a4db07d493652778b2a18f293ac1fd0541496e2b485650ef5304629a85332301300610c821724de496c0df4bff8bba0b6a5f1c5e1037d2f7e6008bdf17fe07745f14bdf83c6075c5ef4c01982230040ec8be4a4e70bec178921d232549c61ac8396a4df16640de8022981717740df4c09809e012c1454b8197022a4a5b2c34916c92fee5fd8c1117fe07146044bfba4de2fec0eb8c0aa4df072c0e18c00a4db1774935c04f037d49a6309820ea4cf16dc8275265975a05c45485263833e0cca5f0cbe118122f8c0e38bfe97c32f840e181cd17bd2f865f081d917f5498601c8078a4bf1bbc359525da0a2493a536c34306820cf4536525b803216a292cc34915f1495e19e8a54a4ab0d2c1a38a7aa493011c9244b81868a2e02929c085041d49463b687570ec62f6a0d6c0470359493e0249248a49b0d0c576524b8c2e1962924c5d50355491e31a85a8a48b01242e981aaa48749045278177133949060b88169138548fe07c814c832300c40c8523d8a6a14a40a9523b8a3a1bea91cc1db03c2326a91bc5190a3a01ea91ac02b1a3948ce0188d1ca4630f3c23e8460a45f05b40b98a0492db25bc4b68022a45b1ae43a78724a457145c098515f8b3e457c32c52298c2e18e285dc7612175484e026812d2425489e0518fe6a1bf1d1c86f52258806170c01e83c8a1cb13e487252238b7e171c37940df89fe11f42ae408781be021c011522189fe15242ae435b82360d6c0b251218906192c8908725099e134c2ae891308bd448645688af105e214422f84cd0ab9229e32588a70d7e4482719cd491c66091c787521f807a170c20183c6a43b05c44d0521b81f6131a90cd2191c8e385c0e88c72a43348640e281dd1909486665d81c71d3122e60bb88b8a42f21dc42751f187b6180a63dcc7b03b6073c0f38c6298f747c40f081c918f547c68f88c66a42b38f41218d54a42700e403d5211a42239541168d6ca42308c41158d1ea41f3b5c69e82431c4d4836165920b81c20ae28fad20b23ea34e41178d18a3eb08d48fa520b9ae239641168edaa413482411882431c5548266a0822b1a45481e11a8f7aa40b07240e78e329da73b4c9028ee1046235ea902c233049234ea769cf6f1da608d46b45203931e17bc4b152018bd2006400883a7121601d420985ef120947fe00b8019210947f6769822d1ad147ee47a8767231147e624e8572a39b35d41168edea32346440bb91cca3ef39546b682391e1547d61238e22a3e706140c48e2e8e471c8c37251f183aa383a8f7c5510a16424a8f6c5d90da11cfe39f87410d9a40e2854c6b9215147ae2a3855ca3d3151c246855c815302a40518022a3cf156426251e58282054a891c54f2245478e292845ea3c3059429f84ef08e1448e380862b0a1615448498745070e11cc20d90fd1152208c409843722461c5a89dc41b0c9610f489d8724a3bf14bc2988320a3bb109401141578ab204040ab4145a39605940b181190289476e8428740829b05342988156a3b31c0c38d51d7a072423639e908d0e7d2d0e38b80971685475679280c71b1d474e0a38162a3a3137c2778412a39f16c468e9051035547360b889a2a397050c08a8160a28b45141d851c986aa058a8e3c6e305c21c7a274c70b09d21cf28e2c467094d470e20d8462a383)) (q (ReplayFast.packedGroup 6 0x2de699c814d0c5603942a784290da64c848de8777170e18fc7b2933b06ba0d5c5bc4b878da61ddc202829f072e0d741ab873716f23c147b486670dc2222c7f4881314821c5c3818b86a37b0e848de8fcea6434ce40a6862b01ca153c21486d3263e4cc499d835d06ae2de47b3839526414cee14e8396a4833b1c8c84b79a4824cec38190a316f14cee92082f30e06428c516533182b21b4c3bb933123414ce6081814ca66f05a44e453358b92186c31c5333853e0e82998c98d066e0e6a997c61d0c714cb62df860324e3165431c515b853649c21a8c35115960ab48ad532b93820bc44f44f55813a118260ecf55183a10b46b15329809601d24c6c70113194c9e381870115d94c9619483491edd3186092812918c14c8e129863ea6330a4c98c532186c20e5a98fd31b261927f60b489fca63b1b3c3a0524193ee0bcc5b3513d8e06224c89e498d931a437a894c1592322490438185f122521c5a98bd31713d60bc44e1531b8b1e167431c531986523c3a98bc2f305f62b82702ce05024632f298ac32913ed224e2b18892a62713ec2828bbea6230f5420a530f88ee47aa976c405148228b28c1c14123ca14bc8c147e38ab21f8c976530d8b8e1aca3f5c2f30d7a21543f58fd905ae1a5c15182c6a6170f6423853098ab2150a983c21505114c160558022a6070d5c18e530193ea469c4eb52ff8a7e054297ec4d108c14bee311825ca34f1c0c8d3445789ba115a071c13d01c542a61a490a8a34f0ca48d352f98d422d0a97bc141055a2b240aa52f58c62025c21e510389ba440a433c51b10cd4bce2e4919ea5e3013c03c442b90263fa42a784fb0d4212ec21586e6a5df11b423883d1095546ae91491ab0c7120762b4870b103a0c82867c29b07311c663188718a067433c819442b88561c5a867c50d219d2d0e40988230a9e18c45a152ed866a132a937c185058544a617086e096d74b741e24a83867e0cec5b54a6d94da49bc541508b8c56153c43a889f21b644a438b48358a26127c41a46e5a1161b92975c0e5020645f457452e986ca3fe2973c491012e18bc21f8689104f209c43d52e58dbe4b8e1708716a587106c1e792c28ea738ec3a98ebea5c30db438592df8282460296ec0ff029936de6e88da9045636da96dc13f02a54b660b488e89d8f3b1c7708f3d06163dba763d2d91db60c1476352d9861e0c1c79c52d7875212c427952d58c5e1a12969c26b04ce1d0a968c26104be0b9a855c4dd21554b3e088805c9e0f04fc212808e8723062c0c382e4871b0e341c483911e250e36783838d1ea149be19d926e8dcf12b42a5883c8dc31b8426786e6a59b1ae4395c64b0e56421c8e148938272224a851c4fb2145401e1b986cf0226401a965c2cb05861a3c15c52c9814a3f8a46ec8dd11be008a47bc8f711f2008a85ac073025d3f4e1b58fd28fab1a8427d86b906861f5486f838921694b1e7f592c581ca053288ec55902824472961c6b90e0a192c88947d58d72152c35087d4a583144c24f8574a57f1a5c95c51298dfe44a295cc55525714af60b789b2a577136c2ba52b98a16040c81952b782360dc47ea52b582de267a8c7c54b231d4a3e2f885ef137949be19c833d14f146d60b7817b135d46b61d68550a2431d5489051558a9e46d2044c08923592b3e284915489ff13fc567488d8b7e223292ac18724dd48e61a09254a34b077c91c4115822a057a274c36f09d11d4e11191a48d2b1d4c34a4fa18ad23e82913c545251d130e2e684c297cf1c045f351f98aa647e28dfc425244d43c628491be908b156c878437586d221120cac11b06e905f60be8194a563158442b52a7821e4162946c50b25191a56382833d23b90ad615a8694a54b044c915521b8c96478c39451dd8d721c9a89dc46f08da0f648ee511ba0fa124c427909b90ee1a2222fc47d079e117a7e2c2cb05861a3c3594fab828e057a7d4c3a70ab2446a3b2cfa90eca1d744aa4fa992b21dac4cb4fa189620ea428e86c309e53ad638291209bef0c9c8da4df5922e248431789769be7167c2c8863b1bbd37a628791e6922f18ac31689169bbf156c9504da38c06480c7e249b78d423f3a4c6c8a912f3204c38b496d88f244ea4b4c559243520ce1d385a30b221ff495888330ffa3ad42cf85990aaa25b44bc89690c5615dc3b986590ee600740ac8019015e368c4db8981133202744c64da39bea056c05f8fa1072a3cba4bcc01d02b2006441980af074e15442cf85991316260c0b4809d11a645043b9899b0cb2192c6fb8ddf097203e46d1496d90661ff44b6897702d21b2446992a50ee645024b6c555003a056400c8833015e167c2cc8de9136e25b4364857712d61dcc04e89790cb2192c6fb4de98aaa1ff475a83a7075611544ba498d8c9637ca4b6c55510663ad41d383ab136e115400e8159003202bc2528bb712d602746f448338ffa3ad42cc85911f5e180c452896d12ee4ad44db883292db1ff42c885991f5e180c1d385511d6a25a44cb8967131605a42f783af11a63ea4317892101f24a9a452c3a70756426a419c75b074e15440088021003a00642b18555114a25b44af854d09f617bc7e68fab0ee6263435c88330dbe039444491b118aa24e41a490de914b0e9c1d588a4a56b0e9c1d5909b12e925a63fe896902d24ace91f88ce92d326dc4b44faf8a26127c86a49b7874e) (ReplayFast.packedGroup 6 0xf921b4c6cf06d244d21f2c50507c90dd62f8909685471af48e340d9854603641ba442b891241ba213c513093e15ca1f2c4bb106e3fa47fe888b200903660b780d8866b1c2c40e83210c42109a08bc81b07c903660b485551416153c248862b022e10ec50284ad0d4203643c488251406106c04e913d13e64b848958a0c81b31a8427d85130922025c149842b0c6220ac3d088730bd21c7c32283352582280c04e843908c203641d691068877045c0b48a0b0c5612442a7843b0f122094501841b013a224c4f992e1141a43f432591149127469c44c882925fa224a412cfaf022d10ee248854f02d210ac439871f0c8a0cd43ea88251142440c8de43358832106c501849f2261045e0b48a0b0c5612442a789ff0a0a17bc19a8a05075e1a8408b80c521c90cd60b4843b02d2282c4ff85ef0c621e2431584910a9e04e48d3889911421ebc43b86830d1219141488335141a45bc4f0810b068a02fc0ae516fa31a15048b746318c561244149842b10e61a2221dc9f3028245ba215c823012e18c45a192f908761a5c8d68a04866b153c0b484290692437c4548813085628148d392ad0c460cd412e51bda23a27ca8d3c703257e1c5a405c50b101540fe1d4903e8e330cac38c516f8206338a41ac49f07a2144c8b78834a31b1b3c1b987428fff06c40ff47d58922025c317843c86eb05a451b816905461ffc88e8a2d140e1f540a68a3901ca0dd44f586bd05da45f2371c6bd05da1b8a3ffc1690ffe28da8b8c5bf0c051ffe0b489f70546281c2a783270e0605340728103145a4bb435087fea253106c37351038a9e469a859c343067e2dea84dc77f0e81424609f8542a0d320bc41b501b85fa06fa66ece6f1ebe07147594cad8b1649c260ec5990b461b4496b4acb8b46167c1d592a2946316442cc8602884b0eac21280ee914f164c2cd860489ab13ec65642a3a47e0a8a215c56302721c0c21543cd849e18fa151c2a3267241a40b4855508521b4c518854b079a1dcc2bb8a170bde0ebc26a89dd16d64ccc305909089ab0a4c97343cd854641a40b48555147e0f349608a2b09220274966834923ca27ea1e6c2a3267205a451884290da6285c2f783af16d60f344e3860b00fa019c66e43cd85464ce40b48a170bde28c41d7854b079a0a4414f92e713b90f3650b8a3f072e0cdc45383cd06a627ea1e6c3af091217bc27d856302721c148ee88a9115622b445786e7103621dc3c2841907ca0fb41e684d520360572453ca17091228fc60e8a2b1596229c4f74b2f80862cba848c5ef2121149e26b8526a0d30a8c56e4fc78b1a16543024f9f8c5e1a227b4c4090c153d9609e82b89ec3066c1654f53a41a0b12782c58d0b1e1c42702d293119922561fe8895078d307651f89fb142e4b0c5154b8d9f3e056c6f74b678c3a087a21fc1850312095221dc43b0a3e10fa58acb1506920d145bd4b15971a0d2c5b34aff98c23812576c19b04a92b7e2f78fb895bb05a451b440589ba137c17242a3829a101499c82a3162927f63b983572206424a3e9d32b05f60bcc56f42a38aaa479407282a315fe18ac2aa86d30fa61dcc56e85770c151f4e31587d313fa0a6c3508aed02d24cac4fa89d706b24c924fec6a113f92bfe214931b05461a5c0728aff0ee60e841cd932306ba4a1a57fc4290c7e0a6c3e9c397066e1a843158c1d21be22b443b81691382124414a83118be21a2216cc5f115fd0a8e350869701ca0b64782829f03360e841cb82c504ae1dcc19b82a3041205a44fa8a3306221f4c86f431182721c0c1884f058d4218ac2a78f05052227f436d81692602124479bd09b114127f67b38773072a27f47a98169069227d2782c6a10c5605a44fa931913ad0b662aa869708521b4c31f931b053e4b6c16c8396962b10143509339162705a45164ae9a66a17242a1870f0c71215e1fd9068880b053499c840515d22c4c2aa862b01ca2c547e78f650ee64794315854f0ac6215a58acae9162615540728f050ee6479458a4f058aaa1b4c2bb8f6b0c1601f47e68cf502524a3a58ac4290c7e18ac2a78aeb066e263460e4aed962a0bec5194aeb85360e5a574cb130aaa18ac21486d3263e42cc15f8add23ca2ba256ec7730aee0e6c7b38fc7251e0d742f785f105e62b72574c62b01ca153c574833715d52ba631580e50a9e158c5768857983a215c4c6834913ea0bec5744aed9e963d4c79b8f5f060a17c457686b925d5307631589fc85b303cc07f819b058a062c90582d903fe08042df86390b2a167c8b88602948313ec5204b1381ca2c4c5c3c55523c92c4e589877316f30a741d04b13a6760cdc2a7862b15d726344fec9fd0e06428c8c64405970e2de499c8405029a18ac072854f0da630747e78f650eee4c5c58983751482428c7f48703111627dc5678aea983b2e1c5bc862b0a9e10a43699331183a0d7498b8f6b0e6e0e547b48f050cce3d842df927105b530762a7814d0c5610a431f933116f24ce407283970522093c60e908b82821c2c1904c1d880a18ac2a79129262e1b3c5898a410fde422a589ca2d05f62c4a5c3cb79267218ac2a784290da64c7c8598b8706c2153c0a6862b16f21b4c2149339263e42cc5c382bf0dfa03942b19159237a04e438190a30e2e28b4589889905f630728dec9f715d617c417d8f5e970f1b4c3bb839b1f8e0cdc2f8898d1635)))) (q (q (q (ReplayFast.packedGroup 6 0x2b43a1853d0a8211c42778166958b15343508ac496d31d9c9a04b45a02a18745a2821e867f17c4853433b867e0cec5b453bda35202629ddc61301060264198c331041d4ee6962917ca4c3013c930428b8e6e0a2a9dbc3772159408e8118098977702e40598c3091cb04ec47488e51fdd224e44993710be62eea70fc2351c3d4ed632d8d52a76702cc6a8512b8b1644aa9d8cc4b018a33f22ecc5d923363fcc1e4850f0c15203630386050d8e20327ebd3b11fae3de432d8f7aa7633df47c186711f1104ae177806302554ebe7a88e5f038a3aa286fc23104563482854c6b921be42a29d6c00d05714eae15d814ca7534ea436e86d91f094ea67c886db1f0d4e9e0ee81d11c254e9675081c51ca9451e01b914707614e8e6358c8f045a30d29d0c1f90c0d44061e78481013a44029cfc51d22a54e762db824724653eae0878faaa737192c243870121b621c49ccc82918aa4004269872485c71b1c171481d8aa620729cbc55b10fd4db61af8396a3d71efc8f55357a6da05928aec7710e82457439e86fb0caa170481c4199833215040ca50e98336449c1004161a1d216a2043c51726ae021c0b050d58a2e43529cad35910910d9e1b390aca72704440368feca7233e3472f822f1dbd4e3e35785bf0de94e3638087490e494e2e08d8160968311dc8f58b41109120561d28814a7130d4c10f486190c2214a2c3c6c30e810cbe2bf8587065e413a99fd33f175e1d245d653878b860f22929c61324a54e161fd83c28c7b088431e43f587ea182a155c7d7202e1f9415553838b2a181a9c0c08326ff184c108537d8bba4dee0c781bf00b213ca3b2c76524bb254c4c9875f131d065e92e8196a6f328e451b874714694826009800b00e947d68fa9209049208cc68941ada652012c85680ae83570b440d640038356000c107474d8e9a4d1a9bbc5130ae54dd63a490daa6e70d7c8d95371a47e27149b88b1702d240ac5285371a47e05dc4e250c1815a43024e7c0ef029d04c609889cf025d225640489690b9a03ec2ac8511025e22541c3472b88f21caa8dac1752569039e06d80e69d1f071c0ec8e8e9d6b46d44d28171140d1eb628c85150955108e21184708b0b1d9c2c2472388363ad22c2c76116390aa62808722835b1aa43d681ad0b0a0aa29b7c10f20854db628e8087826604c40258039010d4dae9b58f2b0cca3c929b5c66d0cce3ee29b4c13902160d140ae4e3b8b5e1a941d8880f0f9138ce7198e3a866b1c2c2b483349fe314447f853678aaa42e29b2c56b027645b29b1c0f702994d664148c5526b14d863b991eea6bf14542bd535d9c62391c0e78e10a69704ec0b14e33a69638cc11b82391ae138ce9a58d51048638ca9a5c245048e08ec6a44e3b9c764d2c68a82491c654d2e11f934a9c7738ec691823d1cb12d062af854716814d6e3678742a6b3119423184d321f54d5e0878164841b18541065355810a082a9a9c1750f114d4628a876f212545ae8b582c6a69f1dcc1cd5089a1122f9a99ac5150ede4492989c0ab26492a0e2fe85f9207129b65418a6c9bef1d8c6fb488d8a3222328ccc4f7233148062809312a31f110c99a414389f2463a08ac143022930060c38c00a2af1d1c8ab512f890e44ba8b7c3a9240117d628285f4a1df13e487750138066404a814c23120513ad63aa8eb49bef153c6fb4f99a2de113a396c4d30e593e5e7cc8f970cb63e5289ac36d22694d362f9911aa697090468c534980ce17cc67753478e021c729a2cd05018e36fa580c06516014d0e3808728a6831d845d8533f8eaa1d845da533d8eaa1d8451f53338eaa28f2998cfe104e24afa995c7610eaa2f72992c41d26152f562a4854517a94c86287903482ab03fc0aa52878bde4a1a98cc0b119b14c5e210808ea2db12c48b64ec384623b0a8b5d16b05854c1622a8451083a12a2937c18b24dd4c0620e846ca20f12d425982b895b31c0c31691068437086c56c4ad78ace2b5a97ec1b504014be605293049f3f0a4c7cf52ed90de0b9a96ac29325a9038e07980e2a1db019487652eb8c5a4b9e1498688a5cb156c31b825d0ba21152966c06501d94b0e35086dea57f107424d9130a0f316a43869078a5774bfc2274cdf99be399c0e38eaaa05b40b425f491589ba245287cc14921f2008a951c5c9079549fe0a0927ea5270394095528780be0faa938c2ed05f227aa261c0410985493619d924ca42f09c48c64a8386862a0a906d2170d0d482e06c8a0e967b0ab459e51c7839a49228dec18b03120c6a8d6c16b1425469e297873c863b0db418e518988f22e7a8bcc5c90b8e13128b7c5c90c7544f638086b925c944ae2ca863aa1bf22ac42a86de9907437c641883ea22b14fc0a9510786521c72835c05720d5439659f917ea12f1234913506f89f645e21f2c6a107c941a635086e29fef0f647fb4b399672113a2c0c6a119c90aae1558581209d40162de904e9f5f15548d84b3d86ca470221dc3af0876290623a8b3c907f153452046e18a0a17bc1e784ad107d0e4e1c986e096cb153467248938be217bc57d48258aa6127495d90d6903b12742ba47a18a2e15d21e0c3c10aa11a360a0917e8c6314048c443e589120f92310c21523bd0b662f782d888c30d2c5b2443ba0d210ea1f2c54b075e0f9221dc4fb0a9612ea19ac3350a8510e607c868c81b348fc06c43e58bde) (ReplayFast.packedGroup 6 0x11ec2a784d08e5b1c0c2b2929b124a02749b48553090e1cb49a8895c8f7324ec3dc87fd060622c64a688e88f7324ec3fe816911811cb63dc88b10f6a20bc32583490e5a119249dc96b02de24ea4b5c17b02ea0c0c83688cd129b14542b584b10aaa04ec892876f159524ee0ba923f116924ae19e8728907b043c7d044d18abe20f42688f548e531c14325872891df12a407648c7874e0eac2ad844c8e9b1d344c2897f118e4cd44c048c78e9a26144bf9199247e231c84e894d074e0be44b588ef22d624ec4c190af12561af49569166a2d71d344c2897f22931c2c4bdc5650aaa05048b6474d8e9a260a4b5d23f118e42740b5894c8e9b25fc8cc923f118e42744a6916b12f61d3444c889f18aa21545f391bb12562604363851522911d3684e894d12fe1d341938b8712751d368b5897b0a9a42744a6874d12fe1554311862b254225aa8b5c3a7255a25fa8a4d14922d525fe91f88c7213a25fc4a651bb85f21ae48375199a47e231c84e894d233225fe0bc897ea33342744a691990eae26128ccd09d129a4cd44c0875f130545ae0b588eea2d305041bc516792f641bc350888b10262d928b2c56b028e45b284ec98322ca4474962909d130225ec350916712fe45940a0875d0a0246647f4884b23d245fc4b55167a2ca42744c083a70b4616442aa89fd2362261407290e30aa24ac44bd5165930642744c0916512561af401085a30572459c46382f322d245ac47790d3277225ea8b5d09d0042168c8b282b922ce231c419816d12fd45a64c1909d13021d743a3897f130a20cc88888eea2cf0e9c2d1896901f245aa8b2d23f118e45944bf834f02da23ba8b2c34f106623ba89cc35f215942764c187fd12fe44e484e88eea27344e449d87fd12fe4a9c0bb88c6a27313244bd87fd12fe151427b84b106061c0c89c88ef0ad60d3c09d892b159a261456586bf068e1d2c2ad8887091a25aa89cc7fd227145761ae839aa2971b1c8a4c56b02364b5a89cc97f213b05b491f88c69fdb14e429984f29acb154c2b9482b9aca1b746ca48238c8640ba231cfed0a36427221ec62b0a9e106c23c913908c620ac414882310e210f40658684a27318ac2a780b3017e436c413843ca25f10d46ba5123849a4a5a326c6150c9943e632292eea1ef0a541778f0287cb1d6c1f250cb89f217bc96150b7a25e423a824cc9d208f02fc6275011a10641227e9c74721e539060c2818b1c82061472f830b23e5380e7e98e03025231727e9c125024632ca290c4830c96148274cc3cf08fe192c8f1922c908344e44204b5b838a3c02534d27f21f1277691f89dd16b605a45344b5b9d3240ac5ad4e99a47e05dc4ee4e858a1e2b1a5b1c7010a9e18ac248841b0c964e6c9cc80cb104210f25aec10f1fa525e691f897916b92d7e05690b692f325e45af8b6285470bb427d86a105452d8e36489d30f120e7c2aa85772582275414b89dd2736277c3b789db256a42bc4e582ed0d7a4ee486989d696bf4d4c4bcc97916b929ae87e841b0c9625b49cd88ad016a43da4bcd02b0a261b241cf8b5f14d2297c2aa87fd224a153c9608a670c561dcc5308a6b224643f43808a6311521a844bc4b5f8d9205a42b6839f13a61ff406c89da96bb27442aa816910fe29721cfcb5d073e2d7c3ad8b6296bf1d3c5aecb5d16bd2d863a2909296bf0e7c5b0874916bd0e7e5ae93d9073e44445ae8e8514ce1d140b490109d0b0e7c8888e851d3205a49ed504582d2299a808d14113b53bfe2a990469d334f1c1cf4e858eb629a25aed0cb073d2d665ac8eff1d2e070c7224b5996b238dc0e58e1496b307140eb8e8a873f0e7c5ac87610eaa2d8a5acc39f16b61d245ae4b51a08a0b12490c171123f05dc4cf439f96a20e7c9f0891f12421d148a486c316b229a41b191bb22ce41c25acc16d247e27725a8c39f16b5045e41686d7022d2a0e361851915061bea5a3ce9903b63a1259ad3a718fd2cae361858722ca1cf21cfc761073e246c48c914b0f122d6436193ce873f1d1459583730d9e4c749df914b0f121d8448d8b5922ba137c808839e96571d843a2891912362cac4ec810922961e245ac87cb06c21b0c59a858722ba45a4322851916a22d1c8dd8a6502720d1488053e1a2961e229efc16502c613c42a091b8a7bb272c085899ea7b71d6c4ee514b8ec61db45ad4b59a292452c5ac53d98f121da43c4876316bd4f5e2aa8578a1d7185c8755395824e00a403441ab81b606aa0d6c26d035903a616780e8a0e707cc839529780764a5a97ac3db00ed4a2e089928aa463144c3bc9124a3bb4384279518b879e120423250fb88364bd2290d395244d147e3a8850108fa147c9188829105e2124456855d0a42477228fc5010d72149428f8886a173156407d90b8a1e71a8435c918a88bf43ec22f4317862e43ca9eac6c322094c863589320a7a7154c24e844ea78b18049e253d18eea43228dbc10f236d4f3e1b0851d22b94f363b79288a7974afc1428fe0a793146437d53c78e8a45029e2c51908294f0e2ad911508a9021e0878086a783477c8f251a78d86469c9a853bf8316061c16f53418eaa1d2458c500d828e1c2c1b783208007175430a80028b071aa4441900d0b06214a8cdc4e709b613bc270919b03fa0fe43034ee59dca38540ea8cde9dcb06340f08cde99273b941f08c9298df00b463750a786ee)) (q (ReplayFast.packedGroup 6 0x3ea498789891096204c373915506120c3479e481f853e12040c98e71272e23d2388c193053e12044438481053e064c2aa83030b3e168c3889365103d221e888881f906623d2396c6a1130d1a8e3828347110d0a7e351923f22be0a7a251cfb91ce2128a351c29f1066064a34ec5ef0be2241234ac8c90d42234a312c6a112cd17ae0bb88f287473b5c75d82371c4d0a8e8888aca853f064c18184b1053e15942aa82a322222492151c48103260a7c957874d0b3e168c2cc859111e223e4359875b0d420a8c4758a310bde3f343b9865911f6192c7e442a391f21d6c2aa85770d921dcc4768b6311f50a7e3a682a311e614043b38483053e235c91f88b507461cb42ae43a38ece213442a8acf11f21a8499c88f0853f1d3415188f309061d9c280819311f21c0c2a4855d1096204c56c88db053e066c97d87170d2e1a841d182ca89ff1d9c28085490aba213442a83a723f613fc837869711d6162447843a3820623c2151c193247e0e8c1b1933b090216442cc860503260e8c2f5836320860a8c18180210b460d3c15c83a70022006403a91d10952231c5db86251f2a3d0c1828f788c4b17c48b745eb8b3e1644268d3970c710e8e0c9834f09020c0c01085a3057204ec2b5859f096216443bb8acb0ab618e41d1934b073a0a6c1318df51d8d0e8e1af81928547064c26f835f1fa9064e24084d1032617ac0b78175054623cc46692b70a361602151c1930aaa15dc3a286c909a205d41d1816f247e22d446988c5255e4adc193854f0c56232415188ba8bd705ec26845818ad6043c8568377183912e625c85808b1314348f344b985c241ba1d1c481256605d426843938b3e168c2d385990b22047a0c9c393090228c4268874d0746167c2d185a70b3216443bf8695023e12e44c788b312ca2f544cb89890906488438183271096204c672871d15b21a8c34e8625123a249c2f985eb0ce6242c2c4819b0f76064c14c8e3c8973168c2d385910726167c2cc848109a21dfc34a811f0d6628c425c920313264aac4c344b98b46169c2c883930b3e166424084d10efe1a5408f86b314620e9c4958967131617bc7d68fcd0972382c07c881e92571d3424084d107261dfc34a84832402168c2d385910b3e166408f8a31064e15242ae884b1026339435089610bde3e1a34ac4810e9a167c2d185a70b32164408f8695131e25944cb848324421c0c19385491096204c6fb871d12ea188c2ab92a08d2b156434a85a30b4e16442cf8599023e120451892a9190a234c493c3271f0d1a562d185a70b22167c2cc811f090228c417c8f6302f2480a1c9c565060612c42aa83930d2a249609d8aca91cb05d446a469587261344240874d0d2a25944cc88f5079e11fc3ab892b0c9622b4417809d08c91a561c984d10e9a1da449288eb11f61a5432588ab115a206c417887711c924960b784d087271344240839312ca1da491f88c312ca1424957896712c205ac3508b6511d6227c85788550dc6249a1c9c39309a1240e3b48996872748fc2408903256e4abc1bb8fd509be44943a2817511a6233c46488bb064e0a5c64286a105da0ce41c94903a47e004400c8077090228c43a685a3003a164405792af0d66240c0b588f511f223c403285ef0d4233b2481c5a30b221acc51888d3119e22d4464809d190a1a846f748ef82de22d2451c16911e9207e0bc88d289a348fc26889031182018c240895505f6006400880750b32164430285f119751ebe2868fa88f231a844a74723874e489c4b4894e8d6b4a34160855089a312043a688ef0ad21c8c91f88c112aa0e9c00883a900322564381875b0aaa4abc4a786b50bd217bc4a38513081a12844a5862b09a2201c85146b592aa25643ad92af129e1a842a685550e06142424387910e361ad4451889f0a26207c42a90ed128d1e464aa8959129e1a842a6875b0e061644194878903361e4438b86230c564a844a54791914620e441f80e51f891ad628487910d6a1af496b8169124a046c47447918e36204c3c847238902254c477874d074e1c8c4aa929512a6121c91388490f5e25ac80393b7124a23a404e9368921305dc4a948ef8e9a121c2408955074e2574382874f0c9648b4457885111de254c913872291df1d34240895512ba1d3c3258705245a22ac40d88ad105e21dc4729231128d239624385050bde0f3c85b4723929e25a44b544d182d22392240c93b247e12044b587230ee20d841cd44818e461b0c91f84d112760c0c008859f0b4600842d385990b2200644a988cd0ee238141b191b90b0e15044c082b90902146408f88ef22a601d2477c519125e0e9c1d485990032104c3008909037e018c6458cd905aa32c2240c4d10e9a48fc4668011003201dc4b1848100ca23ba4c0c11b05ce0a0c0b34723a47e2604391898302ee23124c1c4d1247e26048af85a30606167c388855b26ca05dc45a496b82ee2302391c9810e9a134491f896b0a8e1c8a4c0c4d10b460c0c2cf87111276254c91f874d12d626049b2813b069e156c49789730d7e0d1c1af81630736026c3a2872a930348fc2688e0492ff05dc469496b91aa05dc4ca472d8a921cb2458c361219d1ee61b083988f6b4a7c8fa47b18ee2161a396c0110042007400c88f689a324ec3a687b90ffa0c0c45889590aca4a6c492809d26d21ed441787b102721c0c396894b0836) (ReplayFast.packedGroup 6 0x22f449b834f12461af4179847d128615242f782a8898f131416084c686ab0d548e984650032004403b856d053e1b4c3a685990b220e5c14e82690536182445c869d0952120c0d28cde88cb05dc267829f08ca1a52267c7af09aa0a7c3a684cf11a6232434688c508ee4b1a267c4d5069e0da414f874d09fe24b44c586bd05e615243188477099d13fe26a829f069e0da43a685450a024b1425f8fe91116212c7ec930f0d1a24a226ac369053e064c3a688bd09fe250c2a487af127a04ec1a789230d7a0bcc31884d508ee039485e893889ff064c14f8465127a1a844a144658d2e0e9c2c440df8352064c23289350a8e064c0d48465126a0da414f85010e9a0e9c087813b12d242b47fa893d066e026c2a284ff126e037c28f884d128a21540ca894320d2248a27fc1a90a360a7c36992b70b0111960bd8464899f1a344b7446586d642b44b5443d8c4a258221cc439206d0da614f86d303261d143b58369126a1d64882843989e241ea1b4c29f0eba064c4a1829f0ea21d744cd874509d106a621e88b506d21d3421c88f309060a7c94a85010326238436980110042007400c88f90a9215744248c5521fa23ec0d4846511b910f61b4874d087223cc241829f252a14040c988e1087a23ec47c854918be43f221ec6d3074e167c2d1859112d20c244788639110e23e435989b686d31d3421c88f309060a7c1d3836912d223c496388f886d3064c470874d087223cc241829f0da622d421e87770da60044010801d00320da446e88f908cb1af417984fe887b1d3421c88f30906167c14f9295032623843698011004200742cc80190c8a196439b830911da23e426784ff05e6456415688dc887323e4957829f087a23a40c988e111e21a842a684fb0b461b4c2c886b30ebe0044010801d003225ec37f870b11f61ae421c906f21e6222c1a0881311ba1c6c1958b3d11b510e60088021003a006417682f911ba10e445a443d8326238414f92af0aaa23c48d889fd11f2039495888fa853f0a7c23287fd087a1dbc0c988e10e9a1f2c47d88f911d21d5c14b939b0d1a23b221ec46502de22cc21e88d52292257246ac4650ffa0a7a21ec4650aaa22cc0b7874d11aa235c3a2843d12b1235e14f90c908c9235614f93d108c922ce0b7829f08ca064c3fe8934907b05ac45e47cb88ca0a7c36193cc88cb1dbc232829f032624fc41e899511e61f2c0b78952907b11943b788f3053e1d342cf801d0b32006439088b30cb220f404e80af17f2376c1a5892f2536457a41ec465107a254c0c98353127d22ce325874c907b11943b7816f11e51dbe23281930ede24fc41e8b5d119920f60ba883c9137025c6c4476f907a0a7c0c9889b0ede25145ae88e48edf1dbc1bb91a6913725343a68b5d113605d4469489b8eae0a5c9cd868d02ea231241ec29f107a1ff444d48a38e922d8a44dc51503261d3449a895912f64494385874512ba10f6325868d087a252a41ec46512a611940c9893f053e1f2c4ca874d0c960d540a3816301361f2c4ca91831236167c2d185a70b321644243811f26b221c438f89928a8f05e445e44cf88ee151c26784d30aba244c800471182da2322242c1e503be319a232c711053e1194242481f9b1e02d47924485903e15b42538019003a02bc3a684850b3e164431c883d1bca05c4443c8ed0c5623e241ec09d02f623a240fc56d094e006400e80af0e9a12140c9859f0b32207c3e58659107a027447688fb0e4623e241ec5910b3e18e42428de51bce37d4330829b1b7d207e2c8859f0c7224e44a188e1013a18ac6f24465853e1c4440f8465107a4a9c4bf483d853e1c4440f817b12b1120628c840c88cb1d34242856d03260e9c008859f0b46169c1d485990b2200642538465023e120449b884f0a32103c20688770bd2180403a88ff107a0a5444d8944903f15b40c9874d074e00441d48019094e207c49c84650e4624dc4a28519081e103441e860100e9207e3a68b5d02ee05ec46288c10e461f2c46a47b18a32104a391c54708361c0489047118d1a1ec222fc6bf08bd140e32586bf0e4912062d185a70b2215b42cf8599023e0e9c0bb9227117a25a449e44658b46169c2c8856d0b3e16640c9811f0e9a12140bb88bd08ca21240bd87110e4511961e785a30b4e16442b6859f0b32047c242882909021194281817b1269120662a88290a3a026c04e88e1107a452c8db89451246120449a47b1832605ec49a871102ee22f2388c193227205c447045038c8a192c4a283610f61117e325845e89030d0490d430d8be6423a184c70b0ad20eac2588141229d0a7e0c989410e9a0504186829f013602748e488f4853f064c4a0830d06a60c244bd870b13324abc14f81410aaa0d4449886bf119e262427e84ad132e1bfc3a6801d003212040578fd509be44942ba874508e6192c9c69117115a0f3c417896523861b244ba4481a392228a186c29f119e05d44aa4309853e233c0bb898e853f0a7c47a830902e2263a184c29f11ea05bc4198954853f064c5ae894083270a7c2408711131e265c381874d074e167c2d185a70b32164408f881f12ea064c09c816d119e25a44c484ad09ee2d020c9c29f0902265c3818711131e1d342a4881f12ea106c89089990c5616442cf86390b46169c2cc811f03260c0c2af802111ea0d3c91f836320860ae446784df0a06))) (q (q (ReplayFast.packedGroup 6 0x18bc5844b17962e2ce472b82491a412ce612282471add2c5e6c88e6f04863e0258ac1c918f92b8e12e825522f24cba291d1130a46445a394c3490e512b3e00780170a3a146403b4acb8b42164c31d4abd83923a52539cd0d1c0e08d47004a5599a6397c0f08f86949b35d47c682351dbd0e8e298832284470e8c526822b044529365268e5494a7294c76f823d1a89294e11382251ae929361d182251c6d088e76b82231e15290e1d483ab08d2037a4dbc9b71486351c11f8d629487092411e8f02936f3bec6ae82411e950d1e58a8a7314fa0d1c55e48018d4e20024cdc99b242a08dc11e8d26933735d472f82391e251d762af91288eb31d6460c8bf1046230323acc759181e08f45f64759844e08945fa42298eb208a44cd82270eb9266e1148edb047a3502114c23f048208a469c4753814e0512091c75302460494646475398b204a46ff423b84761d4a4ccc5010ab91d4e3a98999048e387a4cccd15045e34d24cac6c705cd26368ea8ce6930f0a4406a80bb2689261632a86cd2269260e0328a488f43154c3d0498189321a224bfc5ef160525ee52a8a53256229324b7c9c7256227024b5c0d926e125a691f92428147028c7f149638e921d3c58e49618d861cf2483d33714a922de48388b692bb1d84590458592ba161458b495d8b0a1d6c58c494d937205a4521490782ee241a4a2c58b0b2a476a0f1c2ad03720b7a0ecc1d903ba078c71c41d99e02076472349438aea15e428a8778927f043c9ab909e927712742a985788ea708ec3a9433b867629d419c8a7e926b3ad449a817702d22a3249ac1751d6924be494900905ea0ba44f6492da24e1bd2495c5b500660ec2494c929137640244e2492992522b6c1798af492530bac8048ae2924f119c25249258b96094c94b844704a603ac80e81f90829248e2d881e11a39247630a820e9227162c93b49058106071c116831491ff170c7f984f30c0623ee28783c891f3143c27948f58b8a4e82476c5c503f21812475cd8f018a339a474c0df23ae196246ac76111a923966628c8f061e32aa470c7070e12403c8ed48d79ee2235c79d48dd830e062414448d7861e3b7a46ac48d23d64552443c88718fd1efe3df8716918b003403c48bd84aa22e68d1839e910f221c75148b39f3218fa452cc9d03aa3c32443c1e11c2520f63158f371bed20b625984af24bd201e2e193848963062425984b10c3a4192197c5bb209d0aae19782ab0421136627284d902651fae01e92a28f970f6c03e46ff87c21bfa3d7c53b0a56053a3d5c53b0a56054a3b7c537095e14ac59c83c48ed7156c229475d844a35c23acc7590eba34d41198d488ebb092411a8eb88eb3354475f82311e1d08ee11d82390482089c715423b8476348c1118d40847708a411d8d128ea312bc984474d82de2a8239cc7570ec62f72396c55b16711c96248849917711c6e276873908d11c665c983af174d105e2bf8210862b18549248417041d0c4e18a83128d971b2c82043b387c20eca388c74927351bfe0168e3a88f700dc23d429f8a9e0a7a371c36327bd18c61288be88c4b185c817460980be31ba2dbc74721e9162645280de8b031414876454782121faa28fc4fb205913fe3ad90ee89d3124496a44d589223e7a267c4b11595132e3a3898c8947152c873446186861182241c725210e462a23ec55b0ab20f2a23dc5bd228a05f223bc5170a3a1dfa232ce4f1c8e1b5c72643699c8e0754708435586aa0da471b81cf1ccd0da60e481c31e3d0d567558e8b03b63852184c35506124d740e581d31c710d561aa8b4703ae077c74643559c22383c0f28e168613070c0e48b5a854716dc91a429f88f643ea0d4ca9115161a8454741958b1e42c20c9c657214d05b63968992823f066c3d540df8352037c7388193223a0a7c06f811f247e064c3a6816d253a1a84388416da53a14043ae816d12de2324987884d10aa3f641a8892c82db4b147f5847702da231208fc19501be0a7c2cf85a30b4e16642c8811f01b225ca0d4c19301be056414f86d30e9a168c00e8591003206a4184895912a625ec957870b0d66253c4ae86a10e8e02bc04e87791bf106a60b880de8327037c14f81a906aa064c36988330eed064e1aa81a901be064c3b9893f247e0a8a1aac193126a0c260b780de8353064c18481a901be24fc49a914110790c260c981a9126a05cc06f42a382da22f20d4c0df10660a7c0c981a9126e17bc3a6847f0da628c406f9295094506a60a680e503260a7c369874d074e168c2c890cd127e120c4a190e31fd6162449e41959066037e14f923f03260c2445e850901be24fc0d4813b0aaa0a8c49a82f906aa06544a192af12461d7c49e86bd100e45ea1aac1a90276064c06f8309127e1554258856b15950a8e0d4819301be0c2449f8555027615ac25882a2861348fc06f81a9053e0d54466899306120d3c82c892f09be1af41798fa9130e0534072917d0e8a1d1c274899486130d5406f81a913260a7c91f88cd0a121b4c4a9925d05f20da449786bd08ca11f44c386a120de22244458c5510262f9c4ca830912e61c64970891a88fb264c1d385590996459434b870b0dc642244ca4465919a24bc35e895305f21b4c92e899301ca45f4081898686d31f9c0d443558352051c44242a9905a22ac74c40df8352037c91f8369053e064c3a6846506aa) (ReplayFast.packedGroup 6 0x1e7c4028f8d0686397c2de83db000215b444984311efe10247c383cd1dbe160c7c7896b132b077c7a8496b8c2a05f43dd8883041d160e8e2826b1baa3aa40e485830f7605f2449c03320460ec2402ce5f00660f6c0ac892b048e205c3ce80990106020476f8dd5100a03347bf4805881209f47c3865b1f1d200e0fc87f9834a1f7601f814c8f3f334c330c0c51ae919362eb81fb214118fe296911488b300042b684ab09323dfa219c2210c7d0d0e041808106863b7a212c6711f0d0e0e0648f7e869702cc6ea4159886610d47bf80d787fa3dda04fcedf046a35d2000c0d7170e0002039ce1f134d000603980d70fce035c039896b11261164110815902820c0c0a3836b18be02b410a852f0ff2375476f811926aa02140aa87d70fb6405c3cf809f000201140248cd31d5249b403a8f8703362c9c72f434384c63752175cb97174a0ebc5c8407381ae25ac97082eb1e260d0c49a84250c9a01cc7b8834b190a0e0c70b40739e26109406b896b042a3b7c11083030cc23754142827f1f1e3aa410687d70d4e471c33680728cc33c4c21280c3017601ca326c2971519109614b829515e50d0e94c82eb92d6085476f92e111261164110814106060a6c49a82eb1ee246f48ef8425014a02ac13882691f1e3aa42ea820d0fba200c326866106960d0c08989951c2d198647989ce884b25ac17592df0a7a08547b8829b1dbe4b84449845904420c0c6ea92ef010a4d5413587db1d521e7c024809f167a0d2e8598baf06962db2175c893028209b41378dd525de14f493f852d1126054405c842519a601b417540739efe334c03984aa85d712ac1758f7e82bf088415040d781ae04ec442815e81c7038c011415f9126057c06b42eb85d619820afc15f1efe02b4278c0c11ba90bae244872482bf064c71c813b095602b459290c11d1627ac3d6816302be0cdc278880522a60baa4f5ce3903263a2c0568b25218204ec0b18e71066e49c4402c17513ee27ac51c88050fe53a2e8608b9716fa2db45d787f31152204c8aa8bac9ce305d451a4e4d9baa38ee0598d749c73224c715c13b26e5224e2538f7f0922224a70fd20b1429260e03189829c2f2e5c06c8baa885f14bc2174c259e26032c6ba4bed940203645044bdd97e209bc21f4bb9845a35d2540c359073529561358ea881af48fc06b496b8c7e2a047c649278d861eb45ee4893894e2f342438f7e8cc312ac5dc84971efd15e62a7934687eb2a1c3158a9081af035c1fa8f130aaa43342bc90930a2a19849968f870cce3e3c49380bf1ba919862aa90930a2a43347c68bed1f1a3c4c33986611f0e3e3c2eb86030b8a09721fac0d70aaa43342bc909309ba137c28a88931f1a18fc991932d07ea0a647c3807d0c1a29544b548938aaa424c28a84df09ba47bc8668b6b1eee15e45f6912f07eb0a646118c2507ea224c7c34bed97da2774343862f02d22a925f6c62b0c5a274c0b48a5e81af24d406b83a1053618fa06bc9351f1a2a0406b829b1e25035e06b80bf0cc23dfc5a5cdd5238a3e3a540ca8117da2f42540c62d0c562d2a435ca810fe629da3aec58f10d51ca6382875d11521ca25c7cd5d1c8608b47654b4d9aba390c1238f4a9483073470e44838442120a343c62d0c5e2882291ce5b1ae608b476e44839c66468c8bc8b4c88f3192c23c447f8e021c0c5c743eb88fe141c35f864b079e148a154c5ef0a0a125c35c848305520f3c343881b01760faa21dc35f26e602b48f041178876045c5204e1188fe1a1e2f7868689731af417684b88d0f192c34388711052315474c44b98a9a12e2707ca432275086e363821a925f0dec49743b38b5e0eca705c4fb1fa51bae928933e811309e4044435d86ba1baa491c02b124524ae21a892a905b1704416475f8eb64ee22ecc58b0bb1160624b858088bf1d5422f44b98ebe12e2703c75b219506ae0e881aa9c0b017c7724c57816a315a6ffcf17016a3772679c64b19e537e681c87429bdf0ea41d58b6291c323848464d5187e601e25fac49525990bae1758bf4856b0ad46a0cbf1226934e632b80de9a6b125c9664a9f86d602b454f846a82c31c340b04d238eda1d8c5e84ae18f6a0e7a175c2eb05ea2b82690c763171534560c38189050d190e321863a9a2714bc2ba4ced8a76059a672cf791caa07247504caba0c6050c54b4c858d8e4a2a637c49d21ad2bb614c8aec98cf02ac7fb42af855e1a220a3c14706d6460262fc0ad1f5531661b8938a836f06dc1004c1d8b7e41ca60cc5f307d9303e31b924687073dc41c18f50981b0ddc0c991cb01be1d4a0c9c377032602b4278816497f3294c7894bf593d60ba44e14bf18cae037c8074aa9a07221b2413cea30cde3a92379c5190de51f5636186af0d5a403c3a1828d036a40e2274c4e9104e1f5223cc479238529ae5358aa897db18bc4ee4a6b8d72124431587010e92153c5354be99aaa342c0618d8e97cf1b0c5eed22325212f3e97784a6927f0d7c49f4b958cca3c325c9c16913ad120e325848285c70d641714b658a5e14f42274b6388e2037a5aec6890e2a1b7a5adc635168f086412c4b418d861d0a54fc4ef0ff1286e5a38b41153e2d6c89c8a1a96b72d6c0bb8bce968f2d1c5ca4b5b968240ac54f4b4182d22d0210dc11325a1078e1b280e303c64bdc10d8fe4968f05d45a0d23f143525fe4bf8b1c9673)) (q (ReplayFast.packedGroup 6 0x382405b8e179b9e07246d24e099a3207246b74b6396c63e026b4cc6b199a08bc6474c85990a2c1a691c0b9018203b2642c1d30392390a637c0b3018a313a5a5c5c50ff1221e5a58886984b374468082471b492da61238d68928b155c1338945037d2d8e72b822f1db12d2e5a581c903aa31aa5a5ce571996071c75148f9895e23e2583cea31c26077c74a4ae184b62b8233bcf7b1caa091c6b6448f9a5602dc6d6442584f62382140cefb0732074c1408e8681cf348c5cd8761172d001e33b8001000e3c3c33786751e1a3c2c073848f193a109413e8a559a9202c46dd41db83b6070c0e78e5683b7384c0ed8ea291eb23842e286818b9e1bd2326c18521860614326840b19c241c233bc0070002039c33b868111ea35c47bd848f018a33324f5c76d16d1273e5b48bab132b1d6c5d6492b8b8a1e2a47ac6770cfa3e02430c56b23b921768708ff482cf43840b3439d850a0e72349c0d5018e35b218cc3190d260ae240bc3fb0791204601d927c800f001c78780010cba3c42172c86f05c9201663784db23f11e960218454837302bc0dc87a48f3f21b42a0917e8f3b138c29c873a8cc30d842c3455786e64c72278c4db09ba179c8b14459885e21b2212c25904520e7a003c00700010f1e8a090cd00f90ea60f381cd1d4506e602980ae8007220c00140e38372038a1c1c0d1208d0d2e139839c86870f6c252433187522d8a0bec3db078d039e719825d073d009e09380e6800f19dc3358f888003309400380270c2e000406bc25310b900060038c25004e00042148e5f01ae07040be8cd304d63aa40e48f87204a0f6c20484031efe3ddc19880370b7a0ec476f88170f3a35d40c0c22d0aad05f672f81c714a9035e72f8027000e3094000842901ae334c0c08f7f06623b7c6ba8031045a155c3cc90171a3a05f42d88f771f0e07f420190248663309413184f08303009c0038c25000210a42238f771aea099476f822d0aae46a40be40d781ae3dfc0648d7481af017c72f8027000210a42238f771aea16f43cf8edf045a155c8d49234804f3e340138f870662001c612866119a6060401d8343038200047c68d75085209c41328dd51dbe020411a92690fb61e6c80f803301ae10921a1cc25000e3e340138f871aea09ac75485d304d63aa41388dd504ca3b7c309823510c10cc63388f7e804f001c61280010bae0d2c7548027030223d45838330830300046ba8f8d0852397c12381811dbe020c4e78556830330941328006804f000461280071aea175c7c681811cbe23d41328edf004e0cc6669848f08061142013c0010852009c1988799203d0cc61ed8811125603247bb83fb1efd06060008c25000e35d47c68429048e4e743e1879b0aae099476f402f806e3212003cc25000210a4017833112d6334c0038f8703023aa46ba86ff1eee111c1c14181984a00bc198896b19a635d405882691ba9001e612802f066225ac66985cb04a63e3c000842903f235d40d2901d0686009c01f8f771c12201476f834b1d52011c00387c9160e4922003c181074a203c00383b501b611647c8434b984a35d4134834a900b0cc4318802e8663309472f83311c76375413191cc8f7b022c8bf43319cbe000421483311f0e16c43de8edf100a3aa40e48d751247155c8d49232900b201466989eb184a07c44ca807e900b00042148923100a1f0a3dece5f06623e1c2d88f8f184a098c6ea8b4b1d52072492787c90f7a48cc6ba4b4b84be3092198ce5f1f1e3094000842916960cc2402c79b1009321680b9004969700bc72f89eb0c3a40ba4f5c02f1f1e309400084290442093c198cd751dbe0d0c04fc6150662155a017cf8f005e027c1108f8d169649ec4f54c5f806e065a04fc02f1f1a027c3cfccd3184a35d4131879e96973e3472f8b27848e35d2017cf8f1f1a00bc4f5c65b1f0d20166ba8557806240f2017cf8d1f1e30940008429100a17140fc8d7513d6334c8918edf010624743ed879b013200bc0198e091eee0b0491284030aae3fc403e49eb984a35d40008429004e27ac0fc825f049a3aa403f8b0783a23d42402cf8d000210a472f8d75006220144f5d3bb1dbd273e3cb885b910649a2402ce5f000230947c68d75006210a412f82631baa020404c8799202e4ebc9ce479f816237522c1c04b00f1123e204864c88b30af479d4431850223a2212c07900960d2a0acc4090955000622c81591eee10942e4879f07fa487c7bf8f8700022014247400182b23ddc3cf921f1f0e11641fe8f7f084a172472f80010442216c3328f8e800305647bb879f243e3e1c22c83fd1efe10943f58559007a0e9c0008431091f19fc78944318b6235d4018834308621e6480b8d1d03923aa40c3804f20bd10c62478098884b05647bb84591f1a1e7c1fe921f084a3dfa0acc4590f3e05646ba8f13086210247c380010ada160a218cf131aea033c7bf415988621e7c0ac8f8d12d7172c402c253252d0566218879f03ee11641ed8d7502b220147bf84091f0e25ac1108235252e3b7c2e7825f1d523d4437a81d327522c1a4b5c5b5000215b4449865b01022d2a402c805046a3b7c13180b71ba920162da88930cbe020c0408f8f1dbe09f46ea44318f3e35d422c80010ada10c478980cf1efe10247c38583816a199c5a544319aea11643cf88051f1a397c218822d079a3b7a218cd7508b2) (ReplayFast.packedGroup 6 0x31bc540926c83b7001c0f980d70bba16fc0ed860683e7035c0fa81f30705073e30b81ce86970d2c45e41cf839e1baa1cecb4b0a450e2e01683b285434e3c55441cf8bc2061c32b843081af035c1c58007075217fc4ab89910e820e740e782a104a6195c32a8ae104e2123c06f870719ca303c493439d8752255c06b80070716185c2df85d7073a195c13788e8873b0e2c00385ff204a035c1ce81db850210241c141cf81ae0ea44c886c30bfe1d04003838b0c2e076c0e7879d0032195432645ff81ae0ea44c886e31d721b8c1d48991000e0e2c2ff8e0903fa1bd414c90ea8bff1b8c1d4899112ae035c003838b0cae0a642ff84a921d619d2371c0070716035c371839d8cae1954142827d073a22f2371c28107522644003838b0c2e200c00380d707522644493863701ae0ea44c886c30716195c212828709520ddc9cf89348397072c0668b1a884b195c06f81890849161650382f316d90f362e586388753035c003838b0c2e0d8432b8655073a0f3414e82710536189431d83a90dc61dbc2c246e3853a001c91d888d0dc601f444392428753035c00383cd05360e2c875862504e20a741b086570caa0e7425486750752161233ac6c30de50f363dc80d6873b185c0c285cb11d1035e37583a1159e035a0e5cd6d018a332206bc38b01ae072c1ce86ea839719d41e686eb01ae072c1c543cd800e0e2c30b85bf0bae409432c8fe10c71035e003838b079a185c06b8b070ce92cfe6958d6f186a1bfc6b5467d9db208b472b43cd800e0e2c30b85bf0bae409432c93310c710ea659f8e1685030ea433e83cc8397072c1408f0c94ab089c6b648a58ab64aea22cc13b22d10ea652a8d0087170ea41d0838b08b22642334c18904f21cfa1e6cdbb016e3c2a1d4c38b000e0ea430e824f0cd24c0c10f808b22fe0f32334c3a90716098445c438b871622943344a559a92030c6b648a58752001c127861d17b2200e9c7863a8ff3004c8bb476f891e3392349c403007a181c3b792130bb10e2e375838b074119f606780b51b9919ae6018c1504722fca1c5c0070b7e0e2c1d444f189e219ac7858693199119ae06480cf193913c66a4869318690ea62788007075225ac1d0867c87530ea43fc800709e219f433583a08ff3200c3fc81cf040e19d23fcc67d053a1fe2401c67d0742001c27885cb04a6200a3cec03b14a919f600384f10b960ea4375886d0a821b0c8bf9290839f22940e78e868cd7094c2e585690f3a21b429785410c8519a63348f110cc63c32334c66b0cfa3e0a0e7c8a5039d0ea64c886690741073e1d48c7e8397072c75181e51d29072e0e581cf1e911c6e234871b07ae458a334c6690ff3001c27882530cc3172c3fc44f1917a198414e84f104da38ec45cc587132113c645c8def0cc20a740038e3b12ae17fc2784e3b8cc22b3e14e86ea91731984334c29d132113c63618205271e1bec56784f08cc322e433485850cc219d25a5c66313d7395c6b7822d1db1273e8fe8e508cd322f43348b06932b05dc5ed4669932a2cd445c80070736273c3348e8a939f09b45a549959d4e396c0e28f4c8ecf1d9c99941db83b63a1c9028f0c9173265412a88b9132b38ec13689cf0dd61da42c389eb1329273e71d826d0dd6161c4e74e179c2e36b271dc7411c7636b46d281c51b8938ee59f800718de2d2c71d80b70cd235ca5a5c5bf23362d2a59fc0b3167d2d2e0ac840908822d2a71dc0b31ad936c66d88da5045a3402704ce091c7520362e2880c94ab48dc37d4383a0920e0c52a4ee59dae481c6b64e7187b612aa704ce091c7335b40588dcc9c13032405e8d00911f01344474d39818a3522452c8a5039e07346654c6f98de340405c8c348d034a5c93d8680969711c42544b3f9c1234aa58dc0d318692c66287851901d51e9e29787a695c31b0c436826f0e7925762979108925714c459f48f588aa2f3a337c4a9264a12aa003c66f000e23d4137839a91eb001c47a866f053a0a6c0008b4b1d3119d69a0867491eb0004570866f000e23b6130839a904f102403e467592ba2c6a337c6750cde000400386eb08b234e447a47418e821d8c3b68b188e832bcc3b08af68ceb0004570866f000e098413285870dd519be00080070cde19d476d826b1d3119d63378001000e097c570466f80022644003829d0cea00045ec8991000e0a6c1b0839f0b0a1d04132892b1c72209c0e9866e8e833a643a086cd11d919d6000800715c2099474c86751ce2161276ec6eb04d6099c2c34edb8bba23b2763c5c50de91e362e2878c9d7f323c6668235186923d60c2826f11e93ad656491e497b74cf451b874914712f665ed932b17b21d245eb4bdb8e9e1d9c3ad8bda9d333a647c0865d1f0539c67b48e708bff17fc75a83318b460eac5f883309d7309c413685869d6b17ec2ff8b2b04de2aa2337cf4b0cde3d2274cc6630cde3e22746ce591d4a07147a54e8ba74a3d1a117cecb1e9608bc721499193d626445d589958ec62f5a4c8c7691329255e4ab87630eda26424abc9510ec2255a392c4970e492cd67458b351d293a2e74581c7274e390a745cc6b038a32ca738ce710cba396475281c7199939c67538e5b038e333a33ac6751efa19747bd46758cd219d47c44c858ab64392583cb07190a3d240e28e569c77332461a80b7189d38e67c08e1f9db208d46b7448f891e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc414d85610e0208742c3816915622a843a4862b23060d1c89688a911563fa440987a90e2e1a5c7ff84bd149e066c1658f5301ca1b0465544bd89fa0bbc87b829502564a8c77e421d8ac22d1c26484190e9608740b48ab114fa1d242a687f3115222ac7f487a909922ac427e88f3053610fc5ad855b22fe053457592dd0a7e03947f792e5097a12fc36283ad0d2e113c0958a4f15da418c13d82790cdd04ae084812a843b156c14d821c8ac31064090874b0ee2468220cccff0e961dc44d184190a4b48fc4d74419968e1dc43a58a390e02158414d84c923060e843a28831115222b445788770f0a48fc50e8a2d13ee04e429293690dce289c04d80bf08321d5251cd23f1471268e91f8a39135e2f6c41888af0f0a48fc14d88cd11961a348bf839725ba27dc7f79369017e02745dd8a2727964c4c03e827b15d91d5687c93748e9705dc67f874b02e21dc456189b30eaa12648c1886b115e2144913913715691d2e0b88b471a8233fc0bb874b099215248c1923f0d7e26b44d184f70d471264351421d86a6085410e91c09a8333fc0b88771247e4a0a10ec21d23611dc63b88b4696772cec05d80c71a15322e74f8c8b03ba387268ac177247e487267fc29b26d92d1e5a3877719fb0a6c1d047bf8c561efc8f444cb8d42132a67dc06f2621339616580e10589125624a922091631dcc45847718ee222c266dc1c518f1329e73a8f6303ba33ba62bc5530ae92d1e1b08aea8217042c8804ac18ede2a6a540ca8102ee2d1a540ca81146d29d60b48a748e23155436490cd25822a8c3b98aad0e222b0253bc16914ed30663b78a9498073cfc1858ee2948314fc298844e8ecf1d9c9bc41c38386300c7478a409447288c51e4c159e2e33640638d7e8387300c63c81c31915300e6538e8f1c792fce223825c97db13f425f4a35946a26bc06c8a1c968f05a455d4a8182e226ca3a3c6b90e021d1c35092e320dd2056540875b0e9e2b0a171c11305c51aee5a3825c8d6f1aec35b8814918b00544624be38d7a381a34cc2950d312f267f68742968f068c5a385a88eab1d843aa8ac2967b0bc483743318b220cc210ec2bb04a903f607e812f007600e416541ef86a63fe459e8fe5037609dc0f78275043a37bc670430d80ce0c3242cc06718311d067cd83071ddd1a7e0c590828d3341f424985f3241919261af87408c8f196c79145b78b6e455c32486470d3e1a6442c4bb386de10e2580cd670db636823a9d3a91ea106d60da82771bf110e621c8753201919d62458b00822f11d408b45858e9219d2290d2710b0910ae27c842a85ef1d5429042f585ea0bda5aec74f1c2120460f68810924b1d6c5ae47d59a2a1f5241ec76310791ece4928b2e814f02b406f80a68e1f1c3c8a84527a3462d9c7194007800e3c4a26bc745000d11760bb89cc8217042c256813909f20f3c26b85270f6611749b44ad58a622b525cec17702f6282a5c0c17114b12dc6316911a856b1b0c6a086ad05692d2e0ba8a36907705d44fb48218eb603622bcc175134d045e1d784f9079e045a21bc7490af100a620d83cf08ea20ec4108436804f00a40134b3b98ae310a58dc1c919152afe3a48bc889171da455f43e78a0e019424583e696032ecc3a48bb0957f1d6c3a78bb4913f227c51d874914792a065408abe95cf1d6c50542e18d42153483782e123b129b605a80cf1bd51e76536879c959f35fc7cd80cf1e2d2a063a48ac0913f1d6c3a78a3e85531d3c15445878a9a161a3fcca8114751fbe10b8f068e5301340288ffa8e3b04ec38e8019223d1c7609d911f0ff2002400b804b10b9149609c87288947153c0a184a30fde149444f871c944726d406c8a22950326cc06c8a2093f305a456042f782420bdc1778b6e928b27cc3f989e0924f249c5dd93b0924f034405f80cb18510ece1d98bb291d3405410f84550b1a2cea45ec0c701aa35da446c88d0196034461b48b9948e4964573489b913630dc0598c509137031405c8d02911b352c0628c9e90071e3c136888d10051e3e3c780cb01a230ca446c0c5017233fa443ca4702d226ea401cc330f7302cc626479d88c22e045b8471f819630ca230c4610e3d0d264f9834913491e3e64d80c51a8d1dbe24b85ef00ca1e3c66d475384fa474a370c55f0dc11d068e587528e3f48e453746f3947a0d244fc46e38d42286a33ac64b090e1c7a2bcc62b0af119864098df68c9b1244317889a8bff05bc4d1429fa206429414f45e182ea26b22c3c54f1435123e06180cf185111b60648cfc88630bdc49443b3952603645ce43a997da26921cec17525790e0e2aa8fd509be15d21a5c55521b215d2150c17502de267213fc46f08da136c296857483eb018c0338a1483e72c044e241db9b4e02c468f41cf839e034c6f341cf817a02c46c540d781ae34f405e8cfa81af02c40648db480030004003c0d7000e09a406b8007074209fc14188b90dd5001e0e780d704d6061c63781f11bde013c4a286eb039e0a6c1cf829d01ae09ac12f81db000e19841ce41cf839e26440e787b917b1073e06b81db039e0e0c0fa81f30dd507d60fa804f0b0e1b0c139879d117907d6027827717c6426440888bc83e7035c1c1804f039e076c8ba81bf0bc61e741a541cf81ae001c0da81870742073c6f782a10dd5073e9c781ce83b707cc00380d70bba0b6c0ed8edd01ae) (ReplayFast.packedGroup 6 0x117e0848545073e41f44248c5510520f6c2b6814113ba0d4c99d807f0b0220c422f8507254e4dcc03e84a917ea27522c0c1090ac61604370c17114ad1606084856306a6050417bd34b26e6026c17b8b288ac70d3c28283590a0e4cec03f4507821215141cf907d109e21dc426881b09260f6c27b856d052a17cc42c8981075a0ebc3118a5f0ab64c12282c17102110b5e0bb810882172484084c9dd02161bcc0a680e525621cac08586f313ba0534072883f1fd2222c41b8ffd0d4214144bc8109073e125c5f185811c0e2cb44ef84d30a2e4a1c813410b829a1cac08587890ffa0b5c07c89da85af1cac08587890ffa0b5c82245058e56042c3c489790ffa13e42828507055244dc4ed42e181ca44ca085c10b0e550b5e815872a8273472c053934a82131cac0848789021740ac91f91b482131cac4ee86e10e064d84154854d0ee64f5c4bc91110ffa48fc1cf915d0212267c9ee89db1396158c06c8139068a1af44e9849d02162752084c72b0ee6457488887fd0212411417982d682131cac88887fd208a1cac3b9915d2222042416bc16914ad042639589dd26c20aa435086e10ee6449426e8555073e042435e8fd9235e0b8444480e50fd205442a0873b0e7a09ec19b82d706163b42370c72b247e4d843b9855513fa4f5c154897922221ff41cf89cd166e296408380d922ba2cc4591849d05e61af43708b328e571d2c9a9872a8e9748fc4ec8919123605a4532814d01fe1922395d23f13b11c460e28ea2855f1a5c38a82ae8de74ce4154c7110de62d4c3c482a92056298a154c72b16ae1bcc5a987fd16aa25e44ee8701073e036450d82a9169e127486a8b928e571bcc5a987110f12444491f8b9314c51c463798b530aaa05bc43f8a628de748fc0bb89d6897b0a4425e84be8dcf4e443738e7b046638ba373c22b048a3bd233cc65d0cc63e72337ccef038e3ada323c6650cbe39bc75981c719d1151e32d865f1f71147e9b58f331f9619fc7df44c7898e3c7c793865f1e51131e26386710cca3cb2263c6471e4112fe7db866d0cf23f0a25ec6670cfe3eea23fce0519be412c638447988f233dc1248da888f309141218d08883f107c229441984923cc2091c12315fe08cc70143eb9f7a09247bf4347a03a131a172c26504c637ba14dc00d00420384172421d8be62f1a098c169113d04069df810082230504190410181c64bb2039d15b043a155443f8101043a01cc3fe8a75020201cc53b821d00e60404458814d01ca0444958810302d229c2088c16914f10406039821d020224cc08889ee8203087403987fd02021d143ad914113d9040610e80730ffa040449889ed02234d8c07c81108203087403988b10ada0404098829b26c622541a392b101ca044441988de868f286c06c8a70822348ac08884188537268406c89e4826329e406c8b7482030874039814d01ca04c4958829b01ee04044f4429b853610fc380917f027a1b242aa92db247e22ec4f180230552319c4f34131843a01cc458923f13e101ce10e855510fe0d1c039821d0ffa04c48c2813100e6087467e877307d60bcc35e814d01ca05a456043eb8a120bcc35e81090aaa1b24960816915862a94557829b23060e5c435833711561cac3d4854701724a4a098c073043a1ff4098923f147504c60398131247e26ca098c073043a1ff42b680d907d6460c23c847f0ff22ef45c293630a2e14142f790a901f21a5c7b0813088ff087423c807307d6460c8bf923f11a2234c4fd8a170e0a0aa451592dd18ce3fba23cc073043a22c491f8a3e87d71ff42b686c9097a1fe2039c34700e505760b4860c80e70874039815d0ffa33f43b983eb08f211fc3808b8702d22a8c53f8a990a9e1fcc31588a91fd2204c38b869725721584559447f8ffa27e223cc3eb043a01cc09085550ffa0bcc23c91b102a204f40b492cb0336182c03e860d130632ea23cc2f30d7a03948d78169020630621f5c21d00e633f43b9815d0aaa1ff496083eb13f21afc380829b072e0cdc89688ad105e05a45518aad0a9e18ac23c8711016a25b21f5c21d0aaa4b04039815d05e60fac0a680e5235e05a40818a6b14350fae03982f3043a33f43b9815d0ada053407291af0206286c06c8ab682bb05741a3c74519f905760a6917f0a7e1a3436487fd19fa1dcc0ae847f13f205a454c83eb155a4b74081849d0e5905760a680e502120bcc284815d05360e5c3c7833700be1e4c896415d829a039417986bd0d9233f43b981690ede2a72039c21d0ffa22c41a3821d02ba22c42aa87fd0ada48fc5118701097e26c450f88310a9e18ac45488ad1fd2204c41787170d2e4ae4517851f14524b040398561a58a050a28fc09d08f112fe0ae821d0ada1ff491f88b11446053407292b10206286c06c89ac897b4d8c2aa92c12726037c07c841999c649bc7f7415d843a1ff4458815d068f1d148a0889e82bb0874458917f0a7e04dc0a6868d0d921ff491f8347083226c4379919d106222bc3c292dd02060574396809d093a28a220cc7fd0d921a340a6834701ca0a6c1cb8337225a320c45588ad115e215443b878502061afc87889ad13ea28449b485ef092e02fc05989251a910d1e0728a19147a17bc35e810314661534350851e843b33fc10e8347247e464a1a3cd15043b33fc3a5821d157648fc56e421d99fe2d1c26484190e96)) (q (ReplayFast.packedGroup 6 0x22140a680f71fdd00667a99011275a0692008d33904b200443b1801104b20b5c481401181be05b400e9141002200642aa842700ee16442cc82d70c06008417082e500ca096c6778331132d0b9600e80df02da155421382d7087a259212dc02105c2125c032825a85c300740b6914105ae1a54467425b8042037c0b6801d2282004400c8555084e01dc2cf859119ce334c24e87150c7233c2010c0df02da00748a080110032155421380770b22166416b860304b2168c35983a71f9a33d47d983e106e9007600e816d0b22167c12d8638803b05b416b8589003a0b94518401d84b20dec16b877902da16242d185910d66037c41a8021003a25944b3862b087a45247c58327126d00760b6858904b20dec16b877900421d148a4801d04b20b5c1d382e1064e18ac8408f75075e2622170c2d712820f9449e40218b2205b406f883504b2168c16b86b312ee0e4c4ba895f0bde3e141939149127100760b6856d05ae0044010801d0032265c4bb80d9205623da12cc16d01be0e9c2cf859104b225644c5807300fe37cc32089771bea025c3268d83093e0ebc4b3425984b20b8417b807300fe18b42cf85910c7605b42c4839300e601fc1cf80970e2635c217bc16d00e6167c2c8863b0b120e4c03f82d701be1d1418682f70c9a127c4b2430d82da15b435080d9205623c2170c25905ae1e444aa425985c2168c16b85910d6600442cf830d069e252c31c8258869f05b406f859f0b22154c2c4849d0c7601cc4a1430d82da096c18682e102da168c16b85910d66167c4a5863900e61dcc48b8fce861b0b8416b8745061a1d6c4ba430d861a05b2170c4290b460b5c2c886b30022167c31c82e505c20966039807f122e3e2c6cd8259047a069414e8f2e85cb16442cf863902da037c1d5849f1fba290c138827d04510b8616b8955129e0f944a3416d85c205b44ac82d712aa253c350834f05ca252a1c9c2d70dc625d20b6c17b02d90d3e2cf85911bbe18ec3118429069e10e41c985a305ae164435985990c060b843bf87651f9a368434e81c1074e3ecc2d782210bde251c449847b052e020c73e8f35049a3bda21cc5910b320b5c30182e10efe05b421c876507260cc421e8d970196446a21cc5450a92262a1c9c16d05ae0b843b285a30b221acc4aa8bd512ca0a5c0bc934d119e242c07c8f6082db0e4c6ef82d705c21d944a98297131e05b42d185910d661dfc79a83930b3e166431d824f069e218c9018fcc872725cc16b898f02da264c17082e58eca168c2c886b30b3e18e43bf905685c30b8417282d7131e05b403985a30b221acc06f859f0b320e4c31d88c70936368a1c9c2e105ca0b5c4c7816d00e601fc2d185910d66167c4b98641012e366a172c99300e618b403f42e180e6167c2c8863b05ca0e4c16b82e10eee37cc48b839e866317bc21e42e181be169c19880ad05c10e7e039807f0b2200446ce8f8d04b208f40d2829d1e610bde16b83a713120e7c4ba42e587260bdc4c582d7132e01cc03f80df0022167c2cc85910eee18ec21d82930932489c42788770872231c24d860312ce17bc795829d05ca0694373443b8b3e164431d843a85ef01cc03f859f0b2218ec17b843b812e377c4bb42f7931601cc2cf85910c760b5c4cb807f01be0044010801d00320a4c24c9227109e21dc21c88c70936259c2f782f702e24dbc47b443980e601fc2cf85910c76168c16b86b31bea366c97386db1ac50e7e04b903a86eb05d446142a985522fe2186c93b01bd0b5e1ba830d247e0b5c460902b02f623321bac30d247e0b5c47788c0861b0c342aa9351061a155406f856706ea04ec8f284ce86eb0b5c0ba92d8869f037c1d383ab0ab64652186c2d702ea242216bc7fd247e0b5c71580de85ef05dc46488c311a615345b842e1a47e0b5e8af85eb11690aa65298ec31aa9096603f810905ca38ca114c22904b201fa12dc0df074e0eac9e94173871e135a085c53f0a621284227410984b61ed403fc173021205dc91f82d7021604ec86882a900fe04241cf89df13b60d8c4ee84390d4227343818499055e3fac17089d282e748fc084807f02e605dc4ef41738212132415484f713ba0bdc3c4817902e6267c09d8bb322fe27344e9832711a90bde566810a80ff1bcc03f82d78f1205ec08442af89ee15143df407f8a0a01fc1a7830d14ba0424433891e80ff117c4248c5506ea0e7c24982d70a0e117c4278877109a21544258813109231541ba86bf021215141cf88d911b62774380912d21fe0cdc322933b00fe05dc4cf845d0a362cf45339393072e0a442818a6107a24afc9648a5f01de18ac21b90ab055e1c5a16bc9dd05ee4a9c22f884918aa0dd435f839f21fe191416b843b0c962752283c2f7061a04240b88a5d254e05dc4e844939062277222fc39f0212489c22ec49902110dd617b810905ae272c95386e085ef04241ba817114ae04ec1af82f686eb27743808375021213dc2a2839f093205c42ae8a59109204ec62a93730a062cca1bac6bf021213dc2a2839f0d450c36186807f08be158c0848545073e41f44248c5506ea1fcc99d835f17010dd6084817114ae0d7c99d430d88be158c0848545073e41f4426881b092613dc1ba8699061a05c43228b290876295a1bac1090a8a0e7c83e884d10aa212462a84f706ea1fcc59b8911121e117449f81710a0d) (ReplayFast.packedGroup 6 0x2a048459284917722ec69f82491de122ee11982311b2122d67668f4904623582178c6d300e60bec17888b506b61ddc36488250eba4c3445d89b5134e2d744d548bb971a22ec6f68a3f0d4228ca45dca2b0d42289245ac18f13e244344f38ded269626822cec59d00e61fdc415c439169900864f590df004118be7108d3704863b2a2cec59d00e610cc12e459d853a01cc21986d30aaa16748f2810902a6099409f88b3043e18bc3168fc7161217c458b459d8aaa0a7403984330da647940848153029a04fc10f858d0b3a3f1c8718b170db6196c41548b39b323e241218e76905739e46cd82431f150b9617281690d0d17ee2fd8f6e8fef10cc03945038a062d8a36bcc3f03a234c236ac6d51b2a358436c8d968dab2c0436b882a80531fdc36a8028916308946a744398872358c1218e4890c734dc1158d168ea71d4c9d48f490dae3d3a41ac62d16711e4e41b91708e8f01f40279261254a06fa387c6c9086514c62988b348043008469f447988f230922fdc5fb046608ac73145fb9c4a0914770455d800e10646aa45318a6215142ae457f845a15fa2b1c22d12450b9e9df82e6855f1d84157429b8a9a158a00dc01b053506de2fd81b68a8f19742a343658a9a1d1a01bc037200901fe052807e863f1e4c0394255a346095215bc365237a164418f870f056e16223dac59902a51c460c5868f0b1100a62af80288e1b1fa441a448f8e221c32218c69f0f69038e0c380e284bb38cc12e43a38a5e0e8a17ac431125e24a417a8a08845f08bc2478e21048a3b3a247c22b04663922236cdc7048a3712061c46d01da030c2478c4a88db218c23648ad81fe03cc01140df81e603fc06f42c985720b2244ac7e904a1123e4c3848e8d27170c349407b87b601ea2d1c5a30e85075e0eb8ca48187030c05b8c3090c702f4431446da68a035423648938bb61b82445c4891721079e0ec81e703c238c2444c76116f915fe018857e8007000c3dd457f810606043cc8797202e220c68e857f041d21fe2248ad290df220c80941e783ce0762435c0a70dc5219e1318261269505e64d681791561218e4c393450162353230fc61f043d131e2e58782897f172c0a544bd898e12f433984be90c31b1447c485d8bce1622110c0ad05c104be110812e8033088400c414b8442052a1cfc221073d1fbe1108aca80ff1fbc03f45278442149a1a3c221068d21668e0807e907f2fcc03f407380e601fa41bc221225520d611088e88d030884340483397ba01fa3aec2210eb920c6576807e8dc31b8403f46438442190a0a3c14700fd20be5ad807e90530884489482384422d123fec221205d1fe611088b28fd308845b3411f823e01fa3eac2211045189611086248f7f088494b47b584422d42326c64d00fd1e4e11093888f234c1c03f46218c4201fa3c4c22124f51e1611092748ee3300403f476f982201fa044c22101111d96110901c8eab088480a474b9ffe01fa31ac63500fd094e129807e84a3094403f424d849a01fa127c24f00fd086610c807e842f085c03f419b833601fa0d2c2210349087e110821e84bb097403f46378c6e01fa0d1c1a300fd095612a807e85330a6403f4215842a01fa241c48315c601fa161c18b030a03e416146bb8d7601fa39fc105158d1cf604581528e572f5c1948b8883e707d40f946a99e961b6c7c0412f8582173c93c812e80071aa4001471b89ae3e32173c6c7020318ec17340118022040235dc0110d751c4e00892f8815300440544649802219220dac011036919a600886688e23004438d40e38022038a386c0110e7d1bce00888608dc7004442e41678022059a0b0c01102c11b860088c0e8d9700443ea41e38022078a362c0110d891afe008892c8d67004456846a38022238234ec0110d951a660088a828d2b004459540878022021a33bc01121c1193600890e88c9700445344641802241e2082c011020918ee008886e829300440a4414580220512301c01114b517ae008913e8b53004467040ef802203ba2d3c0112109168e00890388b3f0044801459980223fba2c8c0110e19162600885a880470044011434f869e3b7c6a282431c5d15867f485608b031d3c5e5421d843a25fa2b3d28f142a17cc4e2456385f61d1a10ec5f10439132e2a684ca8abb09247248e1903a231d22a2c2450a8a32f40e28c868a8b07740e38e9a8a6314a41228c3f03ba358a294cc2b1a22074468b4507985607146164505848630ca281c5031cde08ac7784503848a08cc71444cf83a63442249c1df039234a222fc45f03be2af222fce1303a6390a22ecf490e22395a186c30d0ced10fe7da8ead03a63d62186c30d048a092468f443d994e10f40ef81e1198510f682e8e4e88773c9c78682491a9d0d761ae8776887309141248d16884f04241328e3287570f6c30343a799160e9c0e88cda874f330c0e38e4e873f0044895863b0b42185c5544393a62a28da1bace2d0486350a1a7c34f04562ee21a7ce5f0462349a198c3311cbe349c1248e7a86630cc45938f8c866309141218d9c861b39a41218d8885cb18b417242f78a5214d40a742e58c5e2a92170c487092212645e642d79d7a34fc11e8ed884b71c2c93f42578312061421f91a300fd08ee12b823b00fd096696f807e82db4b8403f40df802206248b9407799123a740ee8e1a8043090c714401d8022))) (q (q (ReplayFast.packedGroup 6 0x1cc3b2805908e603bc16f85c508a20b8439283d1090101c622b889680b7006414e8073247e2a0455c80ef05be18b42f885c51f023d7c19482e324e5006602d805908e600641ca8073247a04e40fa869f05963394162821d15020574038911d01fe18b40f78cdd0de21bb4084826504c60c64707815b0c960b84912888f0ab614dc226421d81ee07d609c805b003201cc377923f043901c633881f504ca01c4117421d950218b466e842703e904e602d8019053a01cc3bb8139043a4ba44c282a7247e2ae493985f106a1087602d801900e648fc0ae413980b6006403982cb027203e40aeca81232218b41948e8c82731ddc02d805900320e54039870b25d203dc5408ab924e604443168e4904c60304236405ba47e016a07bc0f90595016e039843300b60b1c00c829d072a01cc99886250ffa187430c828f0222431c1a6405b803201cc4648b0680b30164039829d01de03dc91f801908664e5c2ad805b1502490c4638b0680b7016c02c807308664e5c2e3829d01de03dc91f862300320a443a287730eea04bc1e0807d0272057490c4139920e4dc435c90f102721a24372887510aa08744de89c11c0e271a10ec12502d225ea09cc60d02d2159a02dc073053a016407780f7247e188c00c83950e8a4b7421c87ef0eba10cc3c1814b0272156c30c828f02224ca40a68021241e0d34072805b043a111c3b987750ae204bc99390e326e2131485182d8887301cc02c837b8c3a1e0a07bc059053a01cc2df80f705bf1f740d240f785be0164163829d01ee48fc00c839500e64f049078409069b10cc9cb9243150246441948b3485bf016403982db8c3a1ff2163c29d00e620dc810412f8e1e01ca07bc0730eea20dc16d405b88be016c12182310c5e074c706405b90c6124c2674059a47e006402d812f01ee01cc14e87dd034a171421f858f0b1a162c0c28395027248f43b282910e8a05349e182bb069a0b7c3b987750aaa15c444286d123ca14ec09f8599043e223c02c82c7046222ec74081d31d9d0d360398a81069a1a244398813029a4ce415d858715b23ad48c8434d859e0ca48c8814102a6053415d8ac8859f3d2c0e98ea480b701cc14e80f700b601cc34382e5030a01cc3248867007e00ec091421d95021dd4364821c858f1b5c6b1412f81ee01cc1ca829d025e0b3c3b987650d6a1dd49b8814d030a039401f8139120e25ec0b4896e81fb04bc9d580fd053a006403982cf0ee61dd41639370859f061492187dd0c910b1e16687650da60bcc3bb89c713921ad431687d309960b4c1678e90825f4eac14e8073025e03e416340fd853a00641ca80732756061416f8ae50c5a03f4163803f027203e44a640fd8582173c09787bf18c226e207bc10904ca006414e807301ee0c344158531247e03f44138b1683eb03f472481c91d35056e039837b166a15141948e4902b6386207bc1f50212098c14e839500e610e40c4855b269645fc0a691e52486022c07b80fb0e1a4e4c178415b83a231b463b8c4502b60b4c2ea8049035e20041a6443984c60994039830d0c7e2f3a0fac10904ca0a743ba81f508ba118c21c42ff85a61f0417f44638ae21dd414e86c9103a182c9b88291053a1dcc3ba846300e613642f78b0515fa43f4744858489b32c5c039446396062c4458e8b5d16411176039910f0c163f5c21c85530aea145c22e82450c5a0874733445d8c1605747da44398b3a4dc20fac073061a01cc00c829d02121dd421c826503ea2c5a21ccf690a610d4666e845d048a391a0fac45f087203f60e981df1c32196c70d407183a6077c70c401984be01c4084835120fe01cc14e8351025e03f40d2858b003201c412f81f486a3136400c807104d20e54231934b04be01cc172814d27820aec92042e386a246420fac2e324d6146c3db82bb03e91366038846300e60a7402d446380e20d1e12f8108810f31941198c74803301c4134825f030e0a741ca80730eea0064364860b068e140c10e862d0bf636dc0ad860d010e05721a3c29d003201c4039805b8eca4f0a02ccf81199a07a47a540198eea01c412f83950ee6042476d8073068e1594134826b030e0a749a5814d0c7e4f0444282c1007e006429d813f034a166483f80e30b1e016c02c82e50da211c427985130ae22edc7eb835d9b1208c4775434784be042491f881085c74bc401d810880e3061c038804f00e604cc21941f585c60d72099c14d22fe00e42cc407180e209a463740ef86b60532038c29d00e20d1c930814c80e303bc2f481f5053a01cc28d807108c648440998447105101c60fa80712726061c039843305e3156c3da40ef83ea061c14e807305e2146c9c984d920ee17746058433026621f42048403108a03ba26cc25f053a01cc010876512d64842178c25f00e63074178834686b7172c01f81a4868f41fc0fa42f192d60082099c4d90266245481384eb26f507d6134826b04be0a741ca829100e623044618775106e10cc5ff86c9104a1d1c0ae88b506b623341a382f103ea32541188c3c868f154c285834700412336466937086b70d6c0b28119037d233648388cd137e2d744de48cd825205a45258cea82bb159c9cb815c918701cc46188c988662a042ad88c7865247948c840198b16165c0dd8018918709a41ca934a9183097c14e839500e61dcc41b88c1030e3034857914c9183) (ReplayFast.packedGroup 6 0x169c84d4115822a09b48e542cf8806489490f93210c15086e09d8144805311d420d83cf095a152c1d7802883cb34ac11a8e7e825b08fc3bc401d803a04b4787401d83ca374400e82711f11073609382b8803b00747bd80cd1ae100766b8801d01963c3a096c0cb1ae1007616a821b03ee35c41e3803b039a061460f8c21029a0b047c580b31ba2160c02593290a3610241fb801d025a1aa4279871b22164dc20e6c1cd1ba207960598d70839b079466682cf1e1e073411442cf83ca3334134869483cb35c40f280cd1ef507960e0821b0076012c03c84091f020b3c78781e51e950b3e134821b0382012c01d807908120b3c7c0421b8436097216acccd018a35c210dc43f04350ae692487cf0f2a011c24b8068843737446b886b30d72097433a81091cb210240fe825f00fa23147b48397078e3a9409086d30f0a01242ea821504c2086c7b782b91e720b540d787cd0fe23d2c0e283008ceb042412e8e591f0219d40e4825f1d4919d6084825d04be19d21e3c019078e1c6a33ace591f0216c46b880310ce91ae60588ccc8d6b0f6c26146b39ba23dec05b8d708d2b3a940e88f4a8ceb065c75245c18b821c42339c23f0efd0e8699c8b2e839b073413a8ea4844308848fb4237847e0e82110c221046e08f468f458589c616120d5ce6d1efe08ac777402783561e8c0134671975605dc91f8a088cd7264417889570dd619ac38487070d7e42fc07f864904ba0984084466b93221bac36182f10e7609ec114899115c21baa189c4d7064a0c4a324cec703490e360b9838c8c5f2e745a58bac8a6301049c34427884e3bd41248d44884f08c41198d9c86d3109c1b441e783ce14c21b4d21906d22c54634436983c20da221accbd196e10d4619462587c23bca242c5a709090bc61788990856316a415882c48c1b3c2c5ca8f108c0f3e6c1c08f7e8abb171c1bd431986320d3a21dc4cf0ab90d76772835d049208cc69e43978b1e165c303431f9a4e031463c42f185e21baa189c76d1a410bc63a2842f12c102362c6831f01160234189854306c23c1211fc019072e189413d82790c5e1924039878905e208fc21d860d0cb63c4412493b48c1b4ecc6e0423f8c1a090411f86731add1836335823d0c1919ae6cc86671b21192600c82f104b918be00c83970c4a09e4493462580320bc4114460d9e1e3e043338f8885e301cc3fb917f0a7614d42ad81410a82208c00c813f0a4e1f7412b82f101de18343ba86c9097e1e4c2ce460d80321fdc8bf814100e604fc293853b0a6a156c2a088230fba095c17880ef0c7e4ce430684bf0b3a180439693130951183600c839706c21dda16ccebb0462353216bc2d705b116760d9859c8bf7156c0a991e5027e22522dacb2f0d9203aa2cecc09040d0166239845100b1161e0bb817b1375161627084b310b9109e90c81df084d159e6c48d870cb6362a2a2c52d0ab62f3a298ccbb234a31a2295c48d111505e60bc8a8a8a47495c52245038a0619c43328e768a0739a432d8e6a89f704ec82686e289eb071c65f414f8b32053a275c5a70e85136601985b5086a21a2267c4cf048208f47c644cf9b3a08fc6ba44c584ca2d043bf4493975a05c4548906d1739122e33b86b2890b109439d448195ce2822153c67509161ce2151c2a7139d000e00182a2847706140c4823a88db35f46bc865b1af508861108d4c88cb1c4c985802288c74d8c178445f8a2a416a22ec58d043d09161b6908a810f35a404382450456325a22bc18724aa1902226cc87039233a221fc263021104e609c843f0492091468d443f96d239420adc15b171d075673a8e1d03aa31e221ccd27016636aa218d0ad04da2c92213c1d303d2318a1a2ce191cde075463a40fd868a03f411a82491d9503f669b823301f90d167678d6304623d2a19dc42706762a3c1a28b6e884f0cec5bf43c186c24d3a14dc29b0cd608f41218bfc872b09ec34a4383a15e24d2176c2ed1c150dd629d888f0b310d962e2843086a30a5414b8af0869b023c01142e58a6e14ac227415b82b608c431742a785ca389412182a685370a6c33542d785ae08c41138f0c8633008433181f485cb273c11882a685c70b8c11682311bf90b8e70082431bf50b1e1638d4285b334fc4588d6e858f354c1128d72854f273c69d822b1a350a6e5f7823717d508be3a986d5048611941178e7d0dba39ca117c6db0db239d2110cf0b048638da10eced714aa3c2a0fac52306ea08c41158d2483df0e5c00c839a82bb07a42424145a50a2a02054d1cb015205120adc8631ab904e67318d7b04863dba097c6710cca22ca07ecf4b046a357202dccb3191a08c4619405988e60b847ef87248033016c1ca805900324d2c9cb822080b7006402c8473072a0e0a00cc05908e60a743a280190ee61dd41c3805b0922125c09780fd02721b242a9857509ea145c0ad8169142a286450885670d42153489e415b952a2a744d3829b153104e61c38a1b0b0e056c55381391545056e0b4855521aa15d42898a0e827317c427d86a1227903f600c8059092e124423980fd221e2ef2097c0730c5a03f486a82e481fb1b242a98a9b0aea05a428b8a1680b70a7400c877526e2016423983870ee601cc2438491092e016c09786c90b3a20d45848a1b161603f41b2405b95fa2bec524881d02d2145c4de4019853a25a402d8019053a)) (q (ReplayFast.packedGroup 6 0x6450445318032282a295c019140d147600c89e08a2f006450644d7803226ea263c01913e5130e00c8b7c897300643bd44ab80321df2249c01912b5123e00c8bb489170064547445380322a3221dc01914dd109e00c8a8a87d7006453d43cd80322a421e0c01915250e8e00c89a486f300641bc439f80322eaa1cdc019175d0e6600c8b6c872b050441143938f5648f43f0438f9b8602dc79243838a3223ea1bfc32700010d9e195801c86cb16a444b43578032057c126434188220a9a19ec0190efe0aa421d863113350c6636482a68627107489882a6847f006411f42f989ae3dda175c49715bd0ace11483cd04a90a9e15982eb20560a9a178c0190ef60002176c62b00390ace159816f05e10bae0bd82b2856b1b844ae42b380320acc1538177247e27fa159c01920562a1491f816913fd07be194801c82ab0dac8de836b0282051c42c86210a7a0acc0aa81ef09150a9e00c8b9106320a9c5c18bb3054e2e0c15a87e716e50ad600c8bc517220d045e18019178a0ad41758bc105da2e4215ac01905d62f041538b8317222f0c19e8a9706ce42e48568b730afa2efc19b82b485d700645c882f9152e0bac8368a1285d700641ab42a780322e4418c801905d62f14153923f07050a9e00c8bc306062e4418990b920da0a9c5e0435782ea2e4219ec01905f22e42175c01906260bac5e08b9120da0c62175c01906262e44175831982de2a5a175c01917220cf4390830321720bac5e1431380322e440ba8a1285f348fc8d642f1a47e15e2176ca1305f204ec70590d1177d0bae5df8bc517060c9c56242b585da2f12153cb8316e612e45df429d80321dfc000423f8aa6250a11bc1411ec908be00c8886840f085c12a41678276059a0f9c20104ee09520f7c0a1042e3f9a0cec019054d058600c923f137205d456d408982c2173c04482de82c309542ae825c8113006412b82c1033a05840448229097e1dfc377859d0c0502262ad801902c207bc0ce85cf04ae1dfc3bd86310dd21bbc15a80890eaa1b2c22a845304e60f241fe820682c3173c0738161055107be00c80e70d621dfc1548631087505861bd843a81cf00644c880190e8a07bc0f980e70d5e16fc33540e7803207cc0f786eb12ae039c26b8745073e19ac3568161062608bc194823682c3156c2b481410e161f1c3d58160846f0064444422f81ce4e5c04641f3803207bc37586c301ce1d140f986af073e4f0c0a693c9098507ce3a286f483df006411781ef0dd61d140f990bf0a321bd443682cb03361e32117c01903de1d1437586f503e61464287853112ae039c8bf93c30a8218dc4368395106240920f7c0190dd6039c3a2879f00321bac07381ef0c6a255c32a85a883df00640f786eb12ae1d140a682c10986097434c8ae083df4f0c07341738c7e11c2073c01903de11cc11780e713221bac4ab874503e605cc11b848d231107ce00c86eb13221b0c3a286f683df05cc00c8991092600643b087450dd626441178be70d86255c37d829d06fe07bc4368699113a0bac0f9823e853b006491f86eb05e20dbc098423f9f4619747d242378d5e1ab42f5886d0a7a123a117c0191322146407384d7071e1474295850f046e1d145b5822f047e3e8c315862e847f006417590bb0e3108de00c86eb13221b0c3a2938f252108be00c87ad132107ce00c87450dd626444ab84a7095607cc34c886c83e7006437589910d86255c3a2864f0ca616a437b41ef8032264437582f109ae1d845be83290e8a1b0c37b86af0d5a20ca098c0191269023600c9264810f45fc9e1892b0b86205a039c3a32361006611f801880b347941ac40198032023402c823700e61b9c1e091250a2a144c28b8393113e04c403285550e3a021a091c58d2705023602c80190aca1fdc2a9808d00e620dc1e081351dfe0a748108123069e008418c867b0c2e196424e920e824704d441b902100fa18742ae826504be048c117880506d22c7c0f98b0f12c633ca046c07307320a6c12a808d06f5048e9c787828033048c00c405986ca01cc11f82370fba03bc16f814d084e173c07c82bb0c9207bc02c8357003240ac098423783de098411b4131826220521c9c3930eb616021c9cabf178d0d5e1e0835700310d9611f8b7886c7133c6aa436184623b021a9c5df0cb1086e6ee8ddb0cc63762091c35303dd01661d191e4803301640918237003225ac000907f0f5648f42e587f70ab6086c039435f898e18c430c861b0eb21eac2a141238246095402c87f700e60d663de87e8824701643fb855b00e6048c39e87e882470064091834f00e5086e10d8642824748fc26b8019073601cc1af814480b307bc02c923f0246265402c84d7247e01cc1b1814480b301cc1ac807300320a74213826504c61d54198876500b20d841f58d8e86c3151447a4359847e10ea091c237024609840f74123821201cc1ac8361046e0064340800120fe0e4c09182c105760d9437a436197ae1cac316801c86b30d6411483590b0600640c286d300e603f421386dd09ae2f6445d83610b8a1a8a1acc23f11da08fc039923f08761d3c039843b0da60e644db835906c22dec17987668b0708fc12e88ed0211109e2138a4c8a47108484842d597e20b5223ac8b9249a148a21fc79d06f20a8a204c10d00450f3e9d180bd1b610f1e09f9316872f31ec323847e85ab) (ReplayFast.packedGroup 6 0x4f0c09480f90d0d03be07780d104be07ac1338ed3003a009c09385c501fa04a41c28e1f03d248fc26b412781a207ac16f40ef81a207ac0774027986a009464780832746008466380d102be025c0e081f903d6332c63f8cb30ba6026c627827104da333c662861505a640c43e481a1101e084c01388e48137026c637402785760af462e83b519a1009601380d080430094010812702124ce42da402784c631ba012c0d102be008400e812702123afc0f581e501fa009416082bd14e6009c76282351aad049e068815f0382008400e825f04ca098c0938131016235cc69586290cb635bc0fc8d190056065a098c0d102be008400e84791ba607e432d8dce824f03440af8021003a30d4667824718d607e432d8cca824738e46644025800219cc068876503f22c6401240eb80820532010d3390041009600086730fda0bc2010c5c9026203ac1e483c3004a0104223844b08860dec15380d1241e4e8c1f187f90296008409181f5183a056c0e081a5039a0ae409382e31a19073673f822d1a5506966fe81cd1c2504c6098844708b104c622c85c90262052c95f41318b92052c22c8393027a04fc1dd85c9026215b41e78185034a40fc9e2829c879f0e4c09f81410fd214d429d85c90896104c1dd920f0fde19cc25c859907061b0c83583ce87271724225845b072504c62e48459089604c422dc5390a661504321413188b61164225841301a20e4c1dd85c90a7614d409f813d02761fbc2cc903f0d922aac33984b907061b0c5a0813120d6099c967445b88b2112c20980d108ba0eec221844b0b921fe43f7837b0dce19cc25c861907061b0c1c9853b027e04f42cc903f20d61ecc6d8920f08b607d222ec44b0776110c2e480d10a26057c3fc87ef06f6186422e8599072511760688cfb03f2121c9074459a5e60532209d3770001101620982a6848317241bd42398e16050443f4227899e3c4a068c22701a234e2113cc9d186a090411c8227003a31ac3188c8e85cf0b9c3864241993a090461a435b993e352c0588dbc80af05341ad803901f24ca402b41318cd605ac5134057829a03e402b8131029a03e41ad803904ae482437143659b8602cc6aa435b80ae053407c8131124e053407f80f304ae029a0d1c92704ae029c098410b84f2095203ecb410971015e442805504ba015c2aa923f04ae053401c85990096068c085804f04aa1874392931b195a414c2e3835b00fa15dc24f8513025a19641b2845905190d6e4428141027e0d4e7a983730d9e1c6a03ec057247e01f2085d23f088e042c03e41a38e5a15d202bc885027e095c0a68057115902ae13a892680af22140a0854100aa095412e902b124e09d413e8279111a015c2c785c70b7e060c23a935b1ea5015e442805504aa14ec0a085550a82249c13c888d04fa40ac09f8057212619a426e871b0e19015e12a8565124e09e4055827d04ba187412b858703721d0c28a812c80ab22141ad853b247e159412b814d0fba0aec2cc81a306a601543c7892704ea015c029845d080a13cc12b84a486a748fc1a9872d8a2601f21a9c5550aea221429d856504ae1f742cc888f21260d6c0d1923f00fa127c2528c090452185c3998352894b08642c34055845205343ee888506b6068c08185b504ae166415d853b247e15542b2863f0f1e249c02b805300aa1174202857509e612942c3d1ff0d8a04b2252c53b09e604f409f85950c6a185c2328289094a1cd4209880d08b1101628a840488bb48fc2aa885f2126101620282f486b7050409f814d0a4e1f741ad81a508ba08a22b7c5d30392473a1abc6c309710b4626f863b26f90a962d384aa8543161c36a817513850a0e150822e841b14c419484c681d30a94697815f06ae094c13380e905a23562074cd911a7e35e46b7830b041a1f5c3ec87e50ff60ccc38a8d95058235840748d0e841b08349298d930506341a168c15f1ade0d5c69f82531b220af46ca871504ce35e418383330fea220c106826b1b250a960af8d6f06ae34fc1298d9105a215bc15242d182be0d5c69f825305a23642152c7d90ff61f5c3f28d6f06661c546ca82bd058235646b08d0f01b60a922b7c30b27563562168c6131ade15bc42983071a0e09b46bc42a585a20a921f5c16907d51cae1f082a68e4b0974997825480df01bc153471d84a6114238dd2dd00210f461e882a686cf18b41b347198a260a9a389d377054d1c4613e827104a91c3e7ab81c51d5519c60b4848a80330064338443f803210fa16ac01905a9131600c84c48b0f00642c34179803205e21a8c01906a10cee00c833a8903006424042f580320bd2230c01908c11c3600c879c869300641a44475803211d2384c01912890ece00c83b2875300641d445218032148222cc01908b10fd600c83f4835300640d446fb8032250a23bc01908ed1bae00c87848dcf006492d46dd803248ba36cc01911cd1b5e00c88e28dab006457946d180322402365c01912a1057e00c815e8d7f006445f46b980322bba359c019150d1aa600c8b988d3300644a4469580322e5a340c019174119ee00c8a028ceb0064544466b80322e7a331c0191751194e00c8a048c9f00645d2464980322e8a323c019175918be00c8ba68c4300645d8460380322e6a2f5c019148d167600c8af08b07006457a458180322bda2bec01915f115e600c8a008a8b)))) (q (q (q (ReplayFast.packedGroup 6 0x2d46598ca906160b8c137831a850b09c405a423d861632a205acc9b186608f4114827d016a313211ecc9b196630cc11e850f0a1a144c626827d0a22323412a8447050a020c65b886f09a1144e64d80b5186514362df850c8a2316fc914450f993630cc0678cb88a1b10a491444d1996a326c659823d04a2323418385ac88b7044422d411980720dd206fc4d11faa046406f416382c604ec8d944d19faa03fc0b191bf0cee061408485a10b261342182c30511ad058e9cb902b094e0b842878fd5023242b409d850d02c640ac0738271085e01f4475450f8a1e4e5c12a822908660242287cfd50232037c9a5450d807201d40fb829908660c321f5cdff1afd0c1618283ea8a0717243c144f5860e035a26fc60d1ef2199c7be44cf890e12645bb42b58a720ad4345430f8d3e1bbc1b4420583a2081203ec07d0ce50ad629e853909721c1c33984cf07f20ad418744cf8a722d943d380410b921b841e483830bb2127a263c2e1094e03b2187c67309720c0439742b5877e0c3c15a4305860a300a262cee71c5e326474181c708f5130e0c58189237a0b8c46b84c3060b0c1c1828ec88987062c0c491bd05c6300c46b44b7892212644b8415b982a0c140ad433b8bde0cea254c7190a160f22252cde71bc6196c6f24371834a14441e4421388ce0fe208dc6cf06e2046c2798fed242e084a250c4b50a6e14ec2068022857330bc05b8c4885470ae4151449f861e0a9a24dc4df09de0fca23cc2a70682080c1958b2e88d70eac2ed85d721ad117619b830721160b8a22dc30705c50b3e34982ce88b3155438c85748817223c03d43eb86360b8e171817508160fac171444d8a5a4bfa1f5d02b07d5102e17181770815106616a8712882b1c6416a857487ff10741ff44138a9a4462208c12d0af5026e2d3809a85c748fc171440f911e354427941b183620a640cd82cb058a081c7a988ad220e1a44447916085c70b8c207902b0815103e0bd84c6881b085c047440b898648fc41d440787a211ba201c4af004d1006447807487ff0f44235402989f200a21fec26109890dd629a8374836b06d429542b18b4a0ac211ac235277502ae12f80aa87f714bc22d401f8ab6148a00dc01f00350f6e11a938080f30f6c03c43f987b612a21e1c3db07850f261ed83c8878b0f6c1e243f787b6182a153c415054d0fce20682a687e3103c15343bd877a0a9a1f7c49b054d0f8e1fd82a687bf0ff415343b7876e0a9a1ddc3bb054d0f761ff82a687ab0fdc15343d387e60a9a1e7c3f1054d0efe1f782a687730ee415343b5877e0a9a1d8c5f9054d0e961fc82a68727102c153438b8bfa0a9a1b1c403054d0d6e20382a6868b1004153406d80da0a9a195c50d054d0c8e1ea82a6861f0f4c15343018a320a9a11dc23b0d750bfe0738a3485c717fc263409b830e026a16fc2550c3a0972017c02f0fad078610a832283ab075433781e116350b6685a82a683a31804153407780ee0b6463b81d11c950b660e284f485ab128415342bf9afe4c646ee42b9857230dc05b8c50857302f40648d028547375c6bb80b119a902ee1ad82a30176031c68142a3986e02d462842478dfa0542113c50303923ab432d8eae844b0d8c2678419044d087610e82d9047a089469e402d88220a9c12382a3005a328a151c3dd07c63282123c411048e0a9a145c28b06f10a761ee83e101d9092e01c8273009e12dc070864a848f3c7c65283df1e3505e60bc86dd162508e622392a283d710440f582a68463357c6bb8d1f1a5a363436d837d05fd01ae0358462845b3ee41f08fa68427139467641f583ea38540e88e4483eb07740e38e9683d700840f481b70462324a0f4c1e91ef1079e0f38f7883d3361c1188ee883cf399c1218d8683cb0c9401040c18182033468541d983ee057a0dbcd811876361c208872a826b04d415341b183620a640cd81cd0c9a06dc15841d7893e0a9a0e6c21904a906d651b832713ed056e6588ef9018e356a094c15b0251069628d82a683430ca4310417f889a0d120aec6d111fa0c9c486415b864a0cac5c541318382015a094c6470652130a082c81f1bd503f6363812c81df079c0ae81d903ae31ca068c7b1054d026e13981b4812f15a411c40918336015a034c8ad029d011e31f844e805b3c641f08f1e804f143c8358104804b094c02b4021804e00b40348025004202c46d240218122011c0128069004e0084016860901a204a4058825f04c209942de8dad1b8a37246e99051169101662248058812303440e0815e808f01a4012802d004e02c46d8402580d200940138021005a1824068826304d21c4413681f50546057c0e08047045a073476a92490b7a4142023c1c1012e02443048e531c46384c30a80470dfe492433e87c90f9a1f3c0d0880f0fe21e540ad821305a60c3c71f809b07b6019418086d30f25026e1d893950b7237f415f8e5c80d3034404d8d0104d2034404d8d01004235ac0168d190b7a009c3048d2b038e09c46b99051249100b60688291031a009431180fd04961f7c41c802701de34ac023817f004235ac01683a50b96057c0e081f91ade357459f86a507c2174c2d784290f921f3c3e8863d101e1e54423860f071601a49ca85f71086152c34d8bec81fb03140134025804a03f2094c0b104c6372a093c19509563f1c16a40fd803a009c01080fd029a) (ReplayFast.packedGroup 6 0x2c46934087850a0532039c617084501160c4809a80570094015883f010e0034022823904b901161da87248057021c015800d077e098c1328073076a0eec022813080e701cc14c802b04c6098410b818904d5021e0158215042e01cc00683e3077e0f7c01283bd076e02ec253808704c605ca043c00d07c600941ef80730056085c10a83bd076e02ec0c484a70222055c2ac8203010d044600683b7094e00941ef83e300e600ac10b8215077a02ec1df827502e502ee0c4826504ee09ec13e820302ce129c32b8475017500ae012811100560954137824684d7059c4b44247804a0a948e2800d07be226a088c02500e60b0414c8111055a25a2088c00d077e0aaa043c247010d011629f852d233e0542015c02504aa01cc0158025054a0a6425382f1032625a2015c02504aa0b240888025054a039c00683e307be09c413584a70cae12e47178c991de636e4741802b008a15ba164c33700e60b0414c82c9237a0572164c025054a042414285c9094e0a6419b8073001a0efc01290bf04b218e42e48337084601f415686a308e90b06012825482230c1c1718337022214e40a091df0ede00941528ae902110afe17191df23610af685f807c80e701cc0a642ad84c602b415284a6826311c4253407380e600341df813104d209ac12f82ab855605cc25342ab804a0a96223810880e700341f183df004a060c07381d5054a10bc0398108854b010499c8238849b02ac12a42498406015a11ec4af233e1eba11bc25d0b921c9210dd3390791055e29f813d08c9021e40482a0801b003401283f91ce2111c222883f021206241318265264a054c0758598801b00342e4844702fa055c1e140719b2e37c40588cee801b003435a814c801b009495c8109001a085c0b6802525ba0f242c78352801b48fc11a82990f964ae4012823d2056042412f8261042a098c132800d11364b74386808700e204b2006d02b247e1f2c11b845f0e1a0afc006846d043619e40588cd6801b170c1d583c90b2e003402082c8846f06741fb8236847b4ae496e83c4846f0afc0ea8474846b009412e423389be183433f866d1f05067e1ce851081eb16641a640e9864601bc0d98478802b005407a814e81b71bd483a84b880ab0dbc17140258742009402a831880c30ec42c440558ba2010c0cd83c900aa13241fb40558ba2010c1e480db0d620af4012923f0d1a0b8c0cd80550f9610a4129824d041240ac03085ef138a05a452840618f9603a40cf8ccb003a3b640308234833f1f2c0cf80650457271c19384d6833f067c65742098be6019c6578ccb033f0c2c64a40db8ba2010c1e492b9004b066c02b80430ba200941c182530992021c0a682c1016b1be41ab86f480bb1be41e784f2804b066c91f868d05c600940488253049a05342e8804308fa43942e8804302060f2415d847d01ce06141df8673060a09b413383c700d2017408e82f5100500960cd923f0f960f7c02185d108fa0094872409f87d213341f640998d8a0a92019c6c50b4e04b2017ccb30a1e00bc660803300b6094c1268cbd191a30cc04f80991951027e38a830b0666067c1ed40998066143c02d8c3304a632f41268c8d0c2600bc6608cb30e2a020c26c8cb70b6602643198429165e0aec3f140998a1e00cc02d8253197a09346468c330106216c432405b996600bc6608c690b7600cc02d8cbd0e2a026465f86110cb6197c65d8cb9186600c482787c50f0218cc2148435100e215c1f18041101639c204cc50f013209bc65a409980b632f40178cc119661c54019850f04ca09c46468c4d060e498c929405b98661ee4019850f049e3234634802f198216ec6198031209e1eec44180830066143c138820f0c2a32fa019ccb300661414634403380b632cc3188099197900be659802f197a00cc04cc249186500ce019814c80e70ff425c4033806632342878c33049a31a401880730f861e6c04f86fd0852026204fc0730f861e6c0198c8d0a1e09346348c33006200bc21a8099813202041318c4c80e700cc646850f049a31a46198031005e499c65e4033805e0824084802f00e632dc21a803280e701cc0178cbd196630cc2e7861300861bf462d90290a2501ce15e8429006632dc021802f197a32cc61985cf0c261462019c02f197a32cc1198c33010600cc80f879711060af411e937e805f32cc01782c10c62323415e8ca9061601cc171402f8a1e32cc634802f191a1414127402f98d2171c659822b186600c4041809f19520c2c15580db18b602d40c084290c721bf43078cb7005e084205ac7990f2e405c4418417209d027e2878cb318d208ac61980830a3632ec04f86350c2e186430d8cbf046e099c63e891d20aa02d211bc2091966116c65a40b58d1e020c659822b17ca175448e87d70fb61a9c3cd8181092232e405a82370ea2201c19740b58a1e32cc16682ad035e0b8c0248307189a09b465a409f996631a41158c33010608242e380b50c7232fc214809e8a3731a4659822b186600c42e385b1209e32cc634822b1866020c3dd87c311061e6c0c084290c72183c1074519858232a48148c5a8a270af465445118a6205a41e6450f8e3e326a286d02b0505134691f8282865f00dc65b428582064bca05accb318d2323411585d7016a13442e08cc1050a31341378cb5060e4d543eb9017065e00c461944d1991a)) (q (ReplayFast.packedGroup 6 0x1e4086870f0227077c0e48e96821b399c70a81d31c8903ee6f180b31b0d01e61b192250dda1ca403c40f190f239b47588fbf1aca48940e485470fd63ed2071c74526be1d140ce83730aaa48fc17a85731eb6391474b8719095219740e387cb07ee17240bf407b80120a642684061a47e01ec0048269001a018424b840704be099c075829901e203bc17083c701c503c693e80e1801a0b8c07080ef892e03a6006845881c31264243866b099e0ce4151408f8cd605bc555407b801209a40068061092e101c24c848704be099c0c380eb053200948ef808f0b1616542ee85e5037a03a40a4927d068a0c8429e807a811f0024133825f04d200340308497080e1264243818701d60a64012808f01c203a42e180ee81d30a9c26e83010e3244d4255819d087a2c32070c497030e0094191818f02920adc06fc5c90211023e18d8187009e49f41a283d324d6052408982dd1fda0c82043cfd71f2e0c1c7758ee90cb63bb203bcd2309490186012800904be04242e4826704d2061c0758299001a018404383cb011e01dc17180dd01f649f206ec02b0545023e12f826704d2061c02781bd054600ac07782e2810f009408485c9030e003422584430c6a021c151802b05c61dbc18d80e1011e004c0a08456811f05241a64087830e013c231927c80f7061c250876f029219040478457021a0bf2030c00904d2003412f826700c203ac012800904be04242e48187009e014a03bc5c9079612bc3b791df02922ba2030c2a300560afa02ecfaf05c500ae07684f50245002600680250012009c015803d047a060a015d23d004a009c0048309001a0184015805d0012009403d8597037609540e0838300ee013c80d8187010d01ee006802b0012070402e838300c200940e681870d8a01ec0278589037e12cc27982070c7501ee27784e1081d018600680270012009411c818280bb009c004802500c20934004802700ba018491e81bd0382003401580dd068a0dc403d40dd801a009c0158009038201742cb802500c206ec03b85e3037a17942cd84f304aa021e3b880dd00a501de01284b50ee20952030c025061101760138009004a0c24012800d004e00ac0e6818700ba021c0a7405d84e60952013c027001207041fb802700120704006802b0c0a0d8c12b8025004e01dc07380090382003401585dd0386091c093402781be00340158025039a095c01384af09660f24030402780ee039c0128009001a00ac06f805d01e2056c0e186ef17c2073412b86c504aa085c07483c91d0a009c06140e9801a00ac06f805d04ae00940e6815b001201dc07880e703860ec41db84b901d2021a0adc00d0056002406f805d01e200940e682570d8a095410b838303820d8c91284af02b616245fd840b111e10242ec415b8b2e0eaa078c025039a095c12a82170706070400685dd04ea1624061804f06c64894011807b01e21aac81a405d81be00340158383001200940e6921f079605f425783b102b6061c36285890d56061c0e0802517be017410382d082b7037c006802b0796487c03b80e7001200945f081c30dda1bbc1878e85040e100c06140df80ee039c00481c1001a00ac012800f007a010411e82470386037c0934077801a00940d38077008208dc28a8d6501bf1bbc1654077801a00ac06f8077047e05f203bc3cf034e145401281cd001a00ac00481c102b61b142b283b10b1212cc279836301be095410b82150de60b4431d807716b20de4386866d1c69069e006800901be07041fb83dd0821056e0c4825481bf095c99a800903820fdc006802b0012070406f8363048e003401584a9004a073468984ea81bf00940e685a7266a00f412e824723560fdc1dd40158b4e179c043400983660054144800d001200ac46e828d042e037c02b414f833a04b428f40df804a080c01e804b08fa01a2029c47d029d002606f81b3002a0a2410b8791051a237401281cd00124ce4006836309e20f3c015826b004a097417181a700824bcc86b80af00a6056c7f6874304ee0ec4258923d11fd09de012800d025a067456781ff08e9069e00684f1005609ac17b87af089a11a4057906b02b71b142d3869d23da04b40ce815a8013009406f81b3002a1e441718289042e0a34006802b267248941e48009008213b42ed83ab217e1d0c24b87ff034e1c3445e8f1484d7136c1ee800909820532004c3c30792435c00480ae81bf06cc00a828d01be05320adc69102b500560d9801501d300940e68247004a09540c4800d005600f491283c9079616141a28459097a00f401580e70a3e00cc25c83750ad21cc43f04015848e00f42ac8025040e003401581cd04ae095400a8279004609ac90f817d01d2015a135c257001a00ac135887900661ca2135c051009a003401580e7076e095c86884970a6a04144308672848f009412a800d04f2030a0d9c025001a06cc11ec03d0473095413a80c28367061c006802b004a11f412a82750366053c02780c283670094103818700ae06cc45640ef8b220962043c5a70b4500ae2e485c309790036012808704ba0a64015800d247e1432006c00d07be0f8c0128369001a0f8c1ef802501de021c012834682e71d242be41678eae1d8c5904131849e02ac124411d8b9208f2088c141066903f608e84f30d9e03f2043c00d00560b5404340bb864e0bb204dcdab18f2) (ReplayFast.packedGroup 6 0x10bc029821300fa016e13680570336042a029c3f9097210bc029865700f9014e2ad800b001a0fe420e8455124e093c63784b923ca0b8c8bf813d25b618dc39b9325221a4b7407a859f07ae0a641d5820902b900ee2148071016217b42f98563016d002e8bf800b0076014c073822504ba08a42ad82570a7e150409f814115aa1e9430f815700fa0cf404484b907f21cd458c83e30df1014e005803b04ba156c16a917f0a7e2b543d285d1043500ee2ad800b00a6039c2b2803b04aa0a6c8bf8541072900ee91f902b04ae18c41af84bf027e0504035803b181201a2029c55b0016095c029902b247e22148f2806b027e0d640998527097e3022029c00b00a648fc25c855b0016016c12a829b012e0d6202dc25706be18c425f813f027a1f740a6805b0345014e4cd85cb00a5025619480bc80d7008417181e506520f340b4820c8017002c0ec805980421a34171832922fe04ec05e400b80b211248f2806b00b240ac04a8515266a159400587ab0fde0b8c21f86c7017a0ca4050802080d7002c02c844901ce0d3c25c806b02760ddc0b1815080d7002c02c87ef01ce0d3c25c87ab012e01ac0af814d028a0084099803900de012c1fc8657014901ae171815f086201ac01081e5065204a40b883cc812b002c02c80c9013a1eac04b80948193039c339834e813b04b40ce834e812b48fc815800b012a0d3c04e85110ed2461a04ec7630eb619c4240409585c60164815856500161eac3ae87ef054a15c405e8329004204cc02880fd1ea64ab498640598212002e13280590e8a039c16a902b00160c74009c85f0339002e91f82e3012a1fa4009800b25ea00840f283290a21025691f808b012a0c9428840959d321bac010408b8c5a07ba02cc68d00b20254373826104ca022c04e855b05aa40ac99a842f231a1d0c27186cd1122087c2c691f102720cec58b408b8ab61a343aa8059012a097c1308189097204b481580c908aa04e48bf814d0e1a022c020810081931b1c36086e91ea5025604a83590661025604a8330817b48fc0cf4095817a156c12f826504c6057c0e0844708820dec2d580c9012a034c7c78dd51cbe065c75440d38aba090c6038317058903260e08d9f1a66342c6c28c5f1a4d02f66028c2304862fda05bcc4307c23612058cee70c4a3262052c3ef264a118c97a40a1911e04ca04ec42f00f9023e228889307e1021e012871c810b1ff4281834081070d84163407b844218c410e407984e20ffa030c23508a1011e2ad804680b73024456405386f60aa2026c4b3105a0ec434f8588802b156c31a841e801344741714003801203ac0018263002a013418c802500a6037c1e44053801a0e1a026c01501d6003402683870789013607480158006013424b8491093200541dc82e10d2a02b43a64015809a000c075801505c212dc1e580a502ae434200ac079001a00240268497090e1264073800304c609b403080eb053200941db8109231e18d41898b0d12fa161402980150972016c0ea8aab014206b2029c47d01ce009427784e706460f4c2cc805303aa0ad42a1407980f20024026849706c6000c131826d04b20b8c03e80e70002034c64c830719b101e60268497079e003429e854108d245fc170404d809a0024001826304da00340b682e300f217242e1808680f30134004800304da053407380490ce62d04081854122fe467a026c0e709720126004800304c609b40068f7f1f7e3e6c3a08eef1fa21f643fd86070659000e02480790006039c00684b91bd602cc6c7400380120124026829912d200340048049009a01e4001806101d60a64012923f0f9601d41a28363002e03ec11385f10b922ae423e86c306ea054a03cc04d0092003424b84870932101c047405b8932121c0b7866a809b002414c80eb00063fd4026810f00e9000e030800d004a016c03d80ed00f202e46d78da71bce37946da81c7000501e6006807b00f2170c02480090312086413080e7085e23ac27584b880f7016c024800d092e12442438499080e32145e6405b809201840048299001a009403d8497090e12642038b0d00b601fc0648cf7038e33e203fcc45188e0714626405b816e02f4283805a80f70184004824f001a009407681cf01ae02740fa807e80f301240308009053200340128079049e01ec076847f039e035c04e807f862a02140418d0480f7125c2438499080e0da45864079809201840048299001a00941cb807900f6121c24c8b0c80f7003403b407981d600342378407260201fc26d83d9078a05f42c985cd0e7d0126006827f001a0d2c077856500c2002414c800d004a0124147824f00f201ec16780ed013a071c0ed409d9b5e02c4696407b844e378c059856680f30184024828f042a0024127821701de03ac14c800d247e01e403d8f9705461f2c1b1407b85c6062419c847502c21b3c31d92d080f3002414c822e8093002414c84d101de018407580090532003401280e300f2012400480ef05320034012810d1b4e044c73385f1091602743404049801209840778061001a009403d80f1021a39ac6d38e151c4e175402490610fae1a9c0d782e91c89044e1fb83631a450436077806100120a64006810d07ee0d8c07681c71a4636ba086c00d00c203bc0898061001a03bc38740f1804a0034004829901d6018407780e300f314540fa80ed01e2))) (q (q (ReplayFast.packedGroup 6 0xd8c029807500722292018c01f092e121c24c802700d6002c1ff866b06fe2f4a00fc02701ce001c09e806b00163dfc7ae8e6d003e37ac0228031038a3ac412f82670e810116005815f03fa348a018c00b0852363c01880810321007e005813d1cda10a41348eb1038a007c6c781910f861e6c0c082631ddd007e13181aa800f007c003802780164f5a003c007003e002c0738257004e01144c6804b0265011614b829501ce126406a80cf0cda1b546218d9f03f61c42013c0e700163c940668d54800f007c035800b000e009c0738be9071e002c5364027801601842df855b08324d7c24b91f10bae000c5b280450209001e00593d70526002c07380071e4a1264080401f803e0504013855b00be025424b8414812b0b6c149800b0129017e0a0802705b6007c149800b00be02561118dbf0f1202e4002405f803e009c035800b09320404140401f8dce1eac0a085bf004e0fec0a5855b00d6002c3ea801f0276017c189849700f5017e057804b012a0082013c00b004e09540128046804f017c005855b0c7e113c013827d0185017e005855b0c7e113c1d681410c461d142f4805f06c6125c04f881b10ea1a0c32280028283002c030813f80d6002c114809d0ed504f600581f902be021a09cc00b201504a6005802504a21142093c71907e5048e191840481c30c0c070411182220b8a08cc3030361044e12582e2821f0784171410d83c60b8a085c30305150406181812881f70c0c10640f582aa0b8a078cbb305c503ae12282e281d3051c17140e396be0b8a06fc30308c1034e181834881970c0c38440c9a7aa0b8a062ca9f05c502fe8f282e2816f0c0c7a940b3a5020b8a058d1bd05c502ae12c82e2814b05b417140a1a5120b8a04ec3030ea9026e2c882e281331c2c171405b82820b8a01dc36d05c500be1b582e2802f0c0c1bc400f802e00cc447400b801e0b5491f802f0f96002c006829904ae20bc01d857122fe4f0c0a686370066046201dc00b001e0b5491f802f0f960a6441782570ab6016c01d825d04aa18dc8498515085e12140ce409783361f2a02dc00b001e0b5491f802f0f960a6424e902b00b601fe1b280cb017e342a038c421027e103202dc04b218a4bd2017c00f247e40ac16a800b0076016c03f8071012e00bc0328089933a05bc26b402f8e2248fc8158429005e022463c8c430afe326413c8263042a11d460a40978e2248fc033802f10be0fdc0ce9348805f4cd42ab82f5005d024604887630ed22c72048c5810eb6160a044c16702e61602040c081277901fe007902b093a15942ad800b001a15c48bf93c325b614ec31b863500da01c602d800f00ae002c00693c3049e156c8f282e3007648fc16a842918de01bc0388089012201fc0598c2a80ff01fc01b4091816630e2044c0b3185d01fe3e1879b0f76220c6378429060e0604830889b04de3102038cc4918a631146148181235200da037c06500ce08aa02dc00b0076016c14c883104ea07fa036c0af0372005c019405b8532249a022d1f10f8e067201dc00b001a00ea007c00b001a003c01dd3c304a60242007c00b00b6042431a863704aa01140a6800f00760fbc073855b272e45fc21792db00da01bc1ad803906ea00cc21c406f80760fbc022805b04aa002c9cb842f0ab64b6c03681090c6a18dc91f800f01ce0c7c25c809905324b4c1508529018a02cc03f406d81ce02bc388826d009601f418f405b801e00ec005800d278617ec1278057009e02ac0ff404f80de04ca022c045001600349e186350c6e45fc0c6814d001e00ec1f7825500da016c1ad81330096013c08c828f0bbe47fc925405b831a0954036800b001a00ec2ad91e505c610a4044805b00e102260c6825500da002c006842f007610a425c807d04e231bc44d845d00b6324405c8db280db002c00693c30c6a18dc0364045801608640c6814d001e00ec073800d085245fc9e18637049e015c0e0847b011212e43398099008a0c040e881190491022678e80cb1b0901c60738f9305f20c1c773406d801648fc8bf814d0532003c01d80e7001a09b403680711bc202cc6c2407184ce19cc04c83010232200c15081dd038a3202036c00b007610a402dc5bd228d003e91f800b002e003c0c4805b106201d202dc1850312061c0c5923f0076039c005800d0852016c0368001098a075434682e31c820c2c23d8f4080db06140c38673040a0c3c45b405b80b619cc377869e80b700ec0c281890b4a061c2c983ef01ce002c00684290002130c262806d04b60b8c419805a80db039c00085a11fb6016c035c68d05c5016e0c3818b1c820c2c7498cb11ab624147a2405380da0b0c231403ba47e00ec1fc841d029a00e497a83d9009611c402986570971014e01d814d00724bd402583f9083a0f64238804f01ca156c8f282e300164b6c9cb87cb001a115431b862301ce014c05e87030206066c0bc8255214609ec2128ab905ce0faa029c03b029a00e497a804b07f210741ec84710c8a156c8f2800b272e003422a862301ce11cc148868510f6214405e8e4d05c6039c193849500d500ee2ad800b001a0fe420e84550c46039c9cb91e5029a0b8c029800100b6249c59d8253049e02f404d8327007617a408181790a9a446c035c45302d206d202dc0530ab6002c96d814d07f2039c233805b09864c4c45640538016) (ReplayFast.packedGroup 6 0x19cc06780f481a301842a7848d0032266442588130c561c0c6fb91030e2e1a8434b813b0d3e266442788770e964344068829903363394103886a81a316741a8831080c3153c24680191332212c409862b01a21c0c6fb87170d2e06a42ac810300c103462a7848d003226644278877109a21544258813109231542808673019e05ec2a786d70db202941e084370b6e1e1a067c62b010613545a186db1ecd00660bd8018808705c402140cd89f218ac1d784130e0602fa002c1690085000620080050002309a063d1e70aa2025419540c381060972036c5c700ce12bc036409d812a0272060c85f01cd02e62e380588163155405f409d811e00341e880d081370f4404740018002047204bc001022102560008e70812300041a1408f8002129a044c001098d021e0008724810b00041594083800210ca040c00105fd01fe00083b280f700041d4407980020fd203bc00117cd01c6000815880df0004241406d80021a2a035c001195901a600091aa80cf000498f4061800240ca02fc001243d0176000922880b3000431c405380021ae2028c0011439013e0008bd0809b000450d404380021aca020c0010d5100fe00086988067000434a402d8002180a015c0010af1009e0008a20804b00044d4402380022a92010c00108660d9a00fc8ad0299006e01c814c802b19145e4400f834a419a005c0e500b9002606c83cc800f114c00080e70d2a03641cf40058f9601d419183f28003002c01187a1001200040058007004a021c0078497002a001401680c7036d005600780070012025a007c007272e008c0058009004a229401f84510c6e2d942a982e514822b5c4228129010e061400a8565000204d438c8341093600cc007806d005607b400d82bb050e042c0874007800e00240118021007a002c00f800304ca018431b84a918ad008600f80090002002c010800308a20d041278497004e00b411c8355052e080c26b402180161c4413280c2803f008c00480010016042412a8637009a125c00f8719009e0d0424f80030086008492582a31c121174020404f8046125c38c8009053203bc015c02b0016002401180150aca0142026c00904aa0a6401581090c6e002c01180150aca01343e58719009e0146172805f1149013e01187cb0e3200ac0058009002a159401e80750f56003a026c009021218dc12a80230002002c02783410e32010c010849f01ba0134055404f801603b4004825505324e5c0138067011100ae01185530002002c20c935f092e1f2c01380ed00ce024417589c48047002400580e70046156c015863f00d6113c01280430e2201fc06082650e823dfa021c00900060094137827b04a9008e0118043005700240018006804712e433986c30dce0024000800b00a2013c2ad814d014a18fc8bf876b089e14ec012871100463824151813108ba00ac020c0d70571008e0208009004a0004011829903e50146004800b00062d943a1404f8ce612e416186550ca200042d480da80471f2c1a284008037006c1c88022809b02c404d40438e6e12e2010c2710005007e00580790625002600f800900421fbc0af804f00b1008600f815f00b207dc000800b061a2c5c0848265025d002600f815f0002002c24b804d03ee002413182650c6201da004c01f00a217bc0af804d03ee008424b800100160d740f585cb00860f2400484c9064a0682028c4970002002c0f4801f02be01340fb84970002002c1318d231bc5013624b80010016079c24b800b241e007c0af800b009a0a740f885ed092e0704131826500a239547508dcd18be3df2028c01f02be002c026829d03e20eb42f78497003e0984131815f0382002c228855d0462090c6d38e451c2a398492282d306fa4062026c497009a014400f82650002002c7b982411fad014624b804d00160144120830c80a3002c73282431b010136005920e808f05a4229404582e205dc1d1403182ee14c200fc2930002002c09f807b003e095416b84bf0cca020c119401f801604fc03d8499092e121c2ad80010c620dec30e85c9010a1fe44228b65114a107404e81130072007c184820100a2049c586401f8ab6095c03440078016011a000c00b000e0004373801f002a00c40fe8045009a0d8c02982e508a222942df805f8072003c03a404d83fa156c3e583f70dde2024912813922fd01161c984770f9500c600581cb0016007c00a80010dce001c018805f01021bc41c5804d008a09c49cb83130006211403640458002007c018800700be0204377869f001600541d8838b0b121bc409e855b00d601c4022806f059622b4158832307e2000c07087371fb501be000801f0062001c02f80810dde04f403782ca8103002c3398195114e1c6404785c30f16000a037c0010dde1a7c005801f002a017c1c583b10b12013437686f1000e00c407680710dce04f43a580f9115a0ac4191937b0de607d4141405f800e00c4000813d00d6002c24b83f701da1bbc07b806e808b002c1ff90950b7e11aa018c01f0532001a00fc0070ab601ac0af81fd03ca008400f923f01f61054013c00b1a69007e003815f03fa008403581e5000204f4005867302021bbc0e88bf5059603e407d400180d6009c00f8499006204040004031800e04f40188027003e1264243849701ce09a402283a70532002c58682710625011600581fd0096)) (q (ReplayFast.packedGroup 6 0x135c9a683010002006c016804506ee058c85f82bd07fa09c406e401b802a008c29580130036145a000c015004614ac00985170002006e0478193008900060028015004e008c004862b0a56039c00882910a9e006414c84d7269a0c0401480130a2e1b0c2b4849100360002014c0050a56004c28b862b01ce12440088291001217a4038805f0d1200b443d86ef10a237a4913865280470014013862b0022005400c8299092200240098023011e05dc1cd86d50ad21b0c031802f02d20224180845306ee00a41d2811b007e0bbc1cc4029800a00540bb8027004605a4229801307360ddc0b18009011e004400c82990daa018c017830101121b0c2b4862b0922000401e90bf09362b8403e827102c9008e00a801302ee008c0c9839a804f00540134019804a006401340158022004c00493350926155496d8015078204549b380ff10d500560098009266a05a428b401180ae00940048029266a00543238019033600ac00486af0b1e00a436180250186081c05b874b06e60042015c19b010d005600a802906ee011a014c005002600a40128009091e18ac381801900560e6c25c848d00623ef40068fb10992198c15783af0d2e0c0437a86f707621b0411d403180ae00ac25c80250026123c00c8009271e01640cd81cc80570094009848f0032002442f8013001214542b2849300ae0094004811903361abc35686ef25fa0b7c2c4402980121d140604025804a02940a68009004a4cd436180830132016c015803b01660972012c025002602c41cd40258026053401480f9004900a60a6801500aa058a00ac14d01f20112004c005247e014400480350ada03640b484808013001400a800901ce001c1e64009800a039c00380090026064c24740278062191a012c1770a2d00568158005091648fc1d18009079a4ce401383e50049002600980350ada010c020800900a201340148053079a01e402780152672109a00ac0050a9e106c2af8555095a1a8400a870321461c5c07288411131005600280990156025c27484e509c6138400a4053800a014401480350ada15545b080d880a3010c91f80508013010c91f80090052014624581690a8900a600280350e32142c0218029079a0f942134029800a00d42b68043009a1c64285923f01b22084240862f020e045c32e8028809b001432488210ce900260268008809f010c245875b0799002601a856d0026010c020803b000a00243158043006a15b491f807b00260104027848b0cea0dcc21d86bd053e014417985eb0532066c0048043006a15b491f807b0aaa01bc3af802680a3001428484910be20bec14a86e4809f010c01a856d247e05a403d4009800a010c01a856d00121882026d1430069010e81580348083067403f4035800a039c0038647000a039c003803502ee01049db85308083001407380070026123a01fc5691eb2306c03484f30b9216fc24d4033812a026a016c00500ee42ea009c005006600b43908013092248fc99c8653007e14ac0b892270746212409d8c5518b2032a01fd02b000a15542b6923f005a4ce43298721002600cc38280d300f61454298803f019a158434b88191152032c393889709a617a42154033a47e00140168721002614c4019870100820e8c021851d110222a445784c910a2194c2b0803f212e14aa01fc02d0a62009401f867a8067038c815803280871afc0864041800a001c2b6902b247e01ea01ac00501ce0102019c005005a14c429587230cf500be002849103821f2c076402d806640ac01992b7000a00d4380854f0c561c840098043005a00cc2b5802f02ee1b2c1cc87f3115222ac26488130f52193c38b910309fa158434b830102321b54962812a805f00bc023c1630299010e002872100261b4c003803582ee191a019c0050e42004c01986d3025a00d4020c007011900d6002855502d247bc84983cd084e0f9438c40138e8a004c0734033806600d401f81690ce900fe4518004806b04840cf403382d2122c00283cd0046009403284890a2a15542648427075e03342b08697103222a41f3809f09a617a486e889701be02fa016c005000e1882013c169084d00960eb8458804705dc0234005804600140164023800a008c0bd804e804740ac002802302d6001491f8026800b00140ba8033247e01448158024806705ec0024025800a05bc012402b813203ac1fe80a08033020c0454005803248fc015902b0009006601980350086006201ac033003244dc019854901ce1264020899910963fa4280804d0d4212ec1d680f9109e21dc4268673006a00fc27f85ef012a4bac08f822c807f03e416c403581ce00cc24c9227109e21dc426881b10aa212c7f484f70a9200fc029829500c200ac02180411fd61a842f8833f097617d44c086df0c2200d431386b6808741b4021406182ee00ca00cc1770055003e039938f00b1001e00c86730c560184003839f0922019c7b38fbd21a60254327800f0a56148409290af25620e6a033c007073e1b2c339806d21a6193c03386a11f82023c96e80a9066e132c1cd8199247e1482036c083000e04ec2b586731eba0034040855900da031a040c39f0ce6193c03386a11ed5018600c862b0ce600841c6801d049e053496e923f01e605d404088cb014e13ea00ecf670712007200cc17100c203442a7848d0032266442788771096) (q (ReplayFast.packedGroup 4 0xa6493e840100ea06b4147873501fa005a00ac0051e12304c60b842d1a91004e004855525b61c640038123015e31ba007c001000a008400687630c56004c00a8011064e003a00ad23f000e00040b785e080274ab4004400b80020084006806b0012001c322805d0c2e171c2a880130016005491f9197000a00043b1829721b621cc409887118aa4d0c1c08436802b195c0484013800a000432280090ec600840eb829721b61964052866110e5002e00280010c8a00243b1829721b621cc7f48813028637dc005401181620022007d2c509450026000800702f605bc0ba8524800f000401080f5000a00043b1902b000e004425c8009011e00cc05d80ad001d004600080050ec640ac003801109220a5c01080f1064e02ec41e85e9002600cc04a808f013a028c18080b501721684039804b003d004e002800109223d1c1c283771ed90046815800500021d8c14b864521b621cc4098df701e2001c25c800500021d8c315801d271e0172004c005000212443b180210c563dfc7de832700d603240048fbf2496031429e80e88013000400287630922008414b8f250c563ef46c7809304a639b41278eef1efe0c9c322861504221f5c80b803700923e9a000d23f000a004400a80190532039c2488291004a002400980270c56153c01185170a56) (ReplayFast.packedGroup 3 0x640ac91f80008007000c05e40018002000c0bd8b4a8007001424880050002000c05d8010800700040108003064e001c0048555014a1bea001c001000e003c0008005000e35b40018f730042093c049800b0019003e14b8f0a801b001c0068ed68007000401080030b920172006c001000a1d8c010820b041e37dc30786151142021443b829121b5002e00080210fae405c14b8f0b04a600dc72a4007801e00242aa80bf000a000400482970e32075c0058021001a0c9c41e85e900260f544428001000a37dc44c8703064e00242aa909300424b6c91f82970aca001c2a781370a76053401c8015049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29726 : (runProg 6 (evenMask 217) (s29726,get4 s29726 0) p29726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h87 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u92 92),Z5013,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1878,(R Z6312 u92 92),Z1878,Z1878⟩,⟨Z2674,(R Z7218 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),(R Z5266 u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2056 8),Z6799,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2860 56),Z7497,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4274,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1437 u26 26),Z5387,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3108 45),(R Z7647 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4664,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1628 16),Z5716,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2492 49),(R Z7016 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R Z7787 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5034 u126 126),Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R Z6588 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7413 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3877,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5287,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2086,Z6822,Z2086,Z2086⟩,⟨Z2958,(R Z7533 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z565,(R Z4364 u126 126),Z565,Z565⟩,⟨(R Z1516 u94 94),(R Z5417 u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6941 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z926 90),Z4925,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5771,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2517 113),(R Z7036 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,Z7813,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z5193,Z1111,Z1111⟩,⟨Z1972,(R Z6728 u70 70),Z1972,Z1972⟩,⟨(R Z2785 u126 126),Z7443,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4084,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1353 90),Z5311,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2196,(R Z6846 u92 92),Z2196,Z2196⟩,⟨(R u107 Z3028 107),Z7575,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4544,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,Z5470,Z1579,Z1579⟩,⟨(R u109 Z2327 109),(R Z6967 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3262,Z7717,Z3262,Z3262⟩⟩,⟨⟨Z989,Z4946,Z989,Z989⟩,⟨Z1774,Z5808,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z7114,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,Z7842,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3797,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1176 87),Z5215,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,Z6760,Z2018,Z2018⟩,⟨(R u56 Z2844 56),Z7462,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2232 107),Z6870,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3074,Z7608,Z3074,Z3074⟩⟩,⟨⟨(R Z773 u80 80),Z4600,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1607 87),Z5507,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6996 u70 70) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u56 Z3278 56),(R Z7761 u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1005,Z4992,Z1005,Z1005⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7157,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,Z5018,Z1042,Z1042⟩,⟨Z1882,Z6356,Z1882,Z1882⟩,⟨Z2678,(R Z7264 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1196 87),Z5270,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2061 56),Z6803,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2866 56),Z7504,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4296,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1469,(R Z5395 u126 126),Z1469,Z1469⟩,⟨(R u43 Z2252 43),(R Z6897 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),(R Z7653 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4684,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1637 16),Z5744,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2505 49),(R Z7023 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,(R Z7791 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,Z5039,Z1099,Z1099⟩,⟨Z1943,(R Z6713 u70 70),Z1943,Z1943⟩,⟨(R u56 Z2747 56),Z7418,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨(R Z1278 u26 26),Z5292,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6829 u92 92),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2972 u26 26),(R Z7538 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z582 16),Z4484,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1528,Z5447,Z1528,Z1528⟩,⟨(R u109 Z2313 109),(R (R Z6949 u70 70) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,Z7679,Z3235,Z3235⟩⟩,⟨⟨(R Z958 u23 23),Z4929,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5778,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7078,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7823,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,Z5199,Z1115,Z1115⟩,⟨Z1983,Z6735,Z1983,Z1983⟩,⟨(R u56 Z2792 56),(R Z7449 u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u8 Z366 8),Z4100,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5317,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2204,(R Z6850 u94 94),Z2204,Z2204⟩,⟨(R u107 Z3037 107),Z7587,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4557,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,Z5482,Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R (R Z6973 u70 70) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u56 Z3266 56),(R (R Z7736 u92 92) u94 94),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z993,Z4951,Z993,Z993⟩,⟨Z1781,Z5815,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z7137 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,Z7846,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,⟨(R u87 Z1180 87),(R Z5220 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,(R Z6783 u92 92),Z2043,Z2043⟩,⟨(R u56 Z2848 56),Z7475,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R Z483 u26 26),Z4216,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,Z5367,Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z6874,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3079,Z7618,Z3079,Z3079⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4620,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1611,Z5660,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7001 u70 70) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u56 Z3282 56),(R Z7766 u92 92),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z1009,Z4996,Z1009,Z1009⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨Z2628,Z7161,Z2628,Z2628⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,Z5023,Z1067,Z1067⟩,⟨Z1886,(R Z6456 u92 92),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7401 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3862,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1201,(R Z5275 u126 126),Z1201,Z1201⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6811,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u113 Z2934 113),Z7518,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4328,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1492,(R Z5401 u126 126),Z1492,Z1492⟩,⟨(R u107 Z2272 107),(R Z6932 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3153 u126 126),(R Z7657 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4702 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u16 Z1642 16),Z5756,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2509 113),(R Z7027 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,(R Z7796 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5045 u126 126),Z1103,Z1103⟩,⟨Z1956,(R Z6719 u70 70),Z1956,Z1956⟩,⟨Z2754,(R Z7424 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),Z3886,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1284 90),Z5298,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6838,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2988 90),Z7556,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4504,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5456,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),(R Z6955 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3241,Z7684,Z3241,Z3241⟩⟩,⟨⟨(R u87 Z967 87),Z4934,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1754,(R Z5786 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z7098 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7829,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5205,Z1128,Z1128⟩,⟨(R Z1992 u70 70),Z6740,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u87 Z2828 87),(R Z7453 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4114 u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1362,Z5321,Z1362,Z1362⟩,⟨(R u43 Z2216 43),(R Z6854 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3047,(R Z7596 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4570,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1599,Z5489,Z1599,Z1599⟩,⟨(R u109 Z2356 109),(R Z6978 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3270,(R (R Z7740 u92 92) u94 94),Z3270,Z3270⟩⟩,⟨⟨Z997,Z4957,Z997,Z997⟩,⟨(R u107 Z1815 107),(R Z5830 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z7141 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨Z182,Z3826,Z182,Z182⟩,⟨(R u87 Z1184 87),Z5252,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,⟨(R u56 Z2852 56),Z7480,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨Z1422,Z5376,Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z6880,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3095,Z7623,Z3095,Z3095⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4630,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u87 Z1615 87),Z5671,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(R (R Z7005 u70 70) u94 94),Z2478,Z2478⟩,⟨Z3297,(R Z7775 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1021,Z5001,Z1021,Z1021⟩,⟨Z1866,(R Z6056 u70 70),Z1866,Z1866⟩,⟨(R u56 Z2646 56),Z7166,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),Z5028,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,(R Z6460 u94 94),Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z7407,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3873,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1228 87),Z5282,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6817,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨Z2947,(R Z7526 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z556 107),Z4350,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,(R Z5410 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2276 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3180,Z7667,Z3180,Z3180⟩⟩,⟨⟨(R Z908 u26 26),Z4728,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5765,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R Z7031 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z7805,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5050,Z1107,Z1107⟩,⟨Z1965,(R Z6724 u70 70),Z1965,Z1965⟩,⟨(R (R Z2781 u120 120) u126 126),Z7429,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4060,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1306,Z5304,Z1306,Z1306⟩,⟨Z2175,(R Z6842 u92 92),Z2175,Z2175⟩,⟨(R u43 Z3005 43),(R Z7569 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4524,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,Z5464,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R (R Z6962 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,(R Z7701 u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),Z4940,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1769,Z5791,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7106,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,Z7836,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5211,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1996,Z6751,Z1996,Z1996⟩,⟨(R Z2834 u120 120),(R Z7457 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),Z4194,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1397,Z5326,Z1397,Z1397⟩,⟨(R u107 Z2226 107),Z6862,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3065,(R Z7600 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z724,(R Z4584 u126 126),Z724,Z724⟩,⟨(R u87 Z1603 87),Z5500,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6987 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3274,(R Z7755 u92 92),Z3274,Z3274⟩⟩,⟨⟨Z1001,Z4961,Z1001,Z1001⟩,⟨(R u107 Z1828 107),Z5867,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z7147,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3522⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3830,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1188 87),Z5257,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2052 56),Z6792,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2856 56),Z7484,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4248 u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,Z5381,Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z6887 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3102 u92 92),Z7642,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z796 16),Z4648,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1621,Z5693,Z1621,Z1621⟩,⟨(R Z2485 u80 80),(R Z7011 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R (R Z3312 u120 120) u126 126),(R Z7782 u94 94),(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨Z1028,Z5009,Z1028,Z1028⟩,⟨Z1873,Z6160,Z1873,Z1873⟩,⟨Z2662,Z7172,Z2662,Z2662⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,Z5014,Z1038,Z1038⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R Z2675 u120 120),(R (R Z7248 u92 92) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),Z5267,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2057 56),Z6800,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2861 56),Z7500,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4276,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1466,(R Z5388 u126 126),Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z6893 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3115 45),(R Z7648 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4668 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,Z5720,Z1630,Z1630⟩,⟨(R u49 Z2495 49),(R Z7018 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,(R Z7788 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5035,Z1096,Z1096⟩,⟨(R u109 Z1930 109),(R Z6598 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7414 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨Z1254,Z5289,Z1254,Z1254⟩,⟨(R Z2096 u120 120),Z6823,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2963,(R Z7534 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z576 16),Z4472,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1517 u94 94),Z5443,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6942 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3220,Z7675,Z3220,Z3220⟩⟩,⟨⟨(R u90 Z927 90),Z4926,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1678,(R Z5772 u126 126),Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z7050,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,Z7819,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨Z1975,(R Z6730 u70 70),Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7444 u92 92) u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z363 8),Z4088,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5312 u126 126),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2201,(R Z6847 u92 92),Z2201,Z2201⟩,⟨(R u107 Z3031 107),Z7577,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4548 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5471 u126 126),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6968 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7718,Z3263,Z3263⟩⟩,⟨⟨Z990,Z4947,Z990,Z990⟩,⟨Z1778,(R Z5809 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z7117,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7843,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3800,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1177 87),Z5216,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨(R u56 Z2845 56),Z7464,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z455,Z4213,Z455,Z455⟩,⟨(R Z1409 u92 92),Z5360,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2233 107),Z6871,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3075,Z7611,Z3075,Z3075⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R Z5508 u126 126),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6997 u70 70) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u56 Z3279 56),(R Z7762 u92 92),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z1006,Z4993,Z1006,Z1006⟩,⟨Z1856,Z5984,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7158,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1063 u23 23),(R Z5019 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1883,(R Z6364 u92 92),Z1883,Z1883⟩,⟨(R Z2679 u120 120),Z7286,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1197 87),Z5271,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2062 8),Z6805,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2893,Z7506,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z531 43),Z4304,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z5396,Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R Z6900 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),(R Z7654 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4688 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1638,(R Z5745 u126 126),Z1638,Z1638⟩,⟨(R u113 Z2506 113),(R Z7024 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7792 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,(R Z5040 u126 126),Z1100,Z1100⟩,⟨Z1949,(R Z6716 u70 70),Z1949,Z1949⟩,⟨(R u56 Z2748 56),Z7419,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u87 Z345 87),Z3883,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),Z5293,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6830 u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2975,Z7552,Z2975,Z2975⟩⟩,⟨⟨Z589,Z4488,Z589,Z589⟩,⟨Z1534,Z5449,Z1534,Z1534⟩,⟨(R u109 Z2314 109),(R (R Z6950 u70 70) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3236,Z7681,Z3236,Z3236⟩⟩,⟨⟨(R Z959 u23 23),Z4930,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5780,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z7081,Z2522,Z2522⟩,⟨Z3437,Z7825,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1121,Z5201,Z1121,Z1121⟩,⟨Z1986,Z6736,Z1986,Z1986⟩,⟨(R u56 Z2795 56),(R Z7450 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4102,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5318,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2206,(R Z6851 u94 94),Z2206,Z2206⟩,⟨(R u107 Z3041 107),(R (R Z7588 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,Z5483,Z1591,Z1591⟩,⟨(R u45 Z2334 45),(R Z6974 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,(R (R Z7737 u92 92) u94 94),Z3267,Z3267⟩⟩,⟨⟨Z994,Z4954,Z994,Z994⟩,⟨Z1782,(R Z5816 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z7138 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,Z7847,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3817,Z175,Z175⟩,⟨(R u87 Z1181 87),Z5221,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R Z6784 u94 94),Z2044,Z2044⟩,⟨(R u56 Z2849 56),Z7476,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4220,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,Z5368,Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z6875,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3080,Z7619,Z3080,Z3080⟩⟩,⟨⟨(R u16 Z783 16),Z4624,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u87 Z1612 87),Z5662,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7002 u70 70) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3283,(R Z7768 u92 92),Z3283,Z3283⟩⟩,⟨⟨Z1016,Z4997,Z1016,Z1016⟩,⟨Z1862,(R Z6042 u70 70),Z1862,Z1862⟩,⟨(R u56 Z2634 56),Z7162,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u23 23),Z5024,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R Z6457 u94 94),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z7402 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3863,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5276,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 Z2066 56),Z6812,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2937 113),Z7521,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4330,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z6933 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3171,(R Z7659 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R Z905 u26 26),(R Z4704 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1647,(R Z5759 u126 126),Z1647,Z1647⟩,⟨(R u113 Z2510 113),(R Z7028 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,Z7802,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z5046,Z1104,Z1104⟩,⟨Z1959,(R (R Z6721 u70 70) u92 92),Z1959,Z1959⟩,⟨Z2759,(R Z7425 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3962,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u90 Z1286 90),Z5300,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6839 u92 92) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2993 u126 126),Z7557,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4508 u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5457,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),(R Z6958 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z7686,Z3242,Z3242⟩⟩,⟨⟨(R u87 Z968 87),(R Z4935 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1755,Z5787,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7100,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,Z7832,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R Z5206 u126 126),Z1134,Z1134⟩,⟨(R Z1993 u70 70),Z6741,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2830,(R Z7454 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4116 u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1365,Z5322,Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R Z6855 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3052,(R Z7597 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4572,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),Z5494,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2357 109),(R Z6979 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3271,(R Z7744 u92 92),Z3271,Z3271⟩⟩,⟨⟨Z998,Z4958,Z998,Z998⟩,⟨(R u107 Z1818 107),(R Z5845 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z7142 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩⟩,⟨⟨⟨Z187,Z3827,Z187,Z187⟩,⟨(R u87 Z1185 87),Z5253,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨(R u56 Z2853 56),Z7481,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4236,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,Z5377,Z1423,Z1423⟩,⟨(R u107 Z2241 107),Z6882,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3099,Z7626,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z787 16),Z4632,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u87 Z1616 87),Z5675,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2482,(R (R Z7006 u70 70) u94 94),Z2482,Z2482⟩,⟨Z3300,(R Z7776 u94 94),Z3300,Z3300⟩⟩,⟨⟨Z1022,Z5002,Z1022,Z1022⟩,⟨Z1867,(R (R Z6066 u70 70) u94 94),Z1867,Z1867⟩,⟨(R u56 Z2647 56),Z7167,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),Z5030,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),(R Z6546 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7408,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u87 Z1229 87),(R Z5283 u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2076,(R Z6819 u92 92),Z2076,Z2076⟩,⟨Z2949,(R Z7527 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),Z4352,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1513 u94 94),Z5411,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6938 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3181,Z7668,Z3181,Z3181⟩⟩,⟨⟨(R u90 Z920 90),(R Z4732 u126 126),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5766 u126 126),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2514 113),(R Z7032 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,Z7807,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5054 u126 126),Z1108,Z1108⟩,⟨Z1966,(R Z6725 u70 70),Z1966,Z1966⟩,⟨(R (R Z2782 u120 120) u126 126),Z7430,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z4076,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1341 90),(R Z5305 u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,(R Z6843 u92 92),Z2176,Z2176⟩,⟨(R u43 Z3007 43),Z7572,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4528,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1575,Z5465,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6963 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R Z7704 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u87 Z980 87),Z4942,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1770,Z5793,Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z7109 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7837,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5212,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R Z6754 u92 92),Z2006,Z2006⟩,⟨(R u56 Z2841 56),(R Z7458 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5353,Z1400,Z1400⟩,⟨(R u107 Z2228 107),Z6863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,(R Z7601 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z732 16),Z4586,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1604,(R Z5501 u126 126),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6991 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u56 Z3275 56),(R Z7756 u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z1002,Z4963,Z1002,Z1002⟩,⟨Z1837,(R Z5868 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7149,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3524⟩⟩,⟨⟨⟨Z191,Z3831,Z191,Z191⟩,⟨(R u87 Z1189 87),Z5258,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2053 8),Z6794,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2857 56),Z7485,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4252,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,Z5382,Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R Z6888 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3103 u92 92),(R (R Z7643 u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4652,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1625,Z5701,Z1625,Z1625⟩,⟨(R Z2486 u80 80),(R Z7012 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7783 u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z1031,(R Z5010 u126 126),Z1031,Z1031⟩,⟨Z1875,Z6296,Z1875,Z1875⟩,⟨Z2663,Z7189,Z2663,Z2663⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1039 u92 92),Z5015,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1880,Z6346,Z1880,Z1880⟩,⟨(R Z2676 u120 120),(R Z7253 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),Z5268,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2058 8),Z6801,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2864 56),(R Z7502 u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 Z505 90),Z4280,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1467,Z5389,Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R Z6895 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),(R Z7650 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1631 16),(R Z5730 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2496 49),(R Z7021 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,(R Z7789 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z1097,Z5036,Z1097,Z1097⟩,⟨(R u109 Z1931 109),(R Z6600 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2736 56),Z7415,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u87 Z342 87),Z3880,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1275 u26 26),(R Z5290 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6824,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R Z2968 u26 26),(R Z7535 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z577 16),Z4476,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1521,Z5444,Z1521,Z1521⟩,⟨(R u45 Z2309 45),(R Z6943 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3232,Z7677,Z3232,Z3232⟩⟩,⟨⟨Z932,Z4927,Z932,Z932⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5774,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7073 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,Z7820,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5197,Z1113,Z1113⟩,⟨Z1980,Z6733,Z1980,Z1980⟩,⟨Z2787,(R Z7447 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4092,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5315,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2202,(R Z6848 u94 94),Z2202,Z2202⟩,⟨(R u107 Z3033 107),(R Z7579 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4552,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,Z5472,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R Z6970 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3264,Z7731,Z3264,Z3264⟩⟩,⟨⟨Z991,Z4949,Z991,Z991⟩,⟨Z1779,Z5810,Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7844,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3810,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1178 87),Z5217,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,Z6780,Z2021,Z2021⟩,⟨(R u56 Z2846 56),Z7468,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨(R Z1410 u92 92),(R Z5361 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),Z6872,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3077,Z7612,Z3077,Z3077⟩⟩,⟨⟨(R Z775 u80 80),Z4612,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1609 87),Z5653,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6999 u70 70) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3280,(R Z7764 u92 92),Z3280,Z3280⟩⟩,⟨⟨Z1007,Z4994,Z1007,Z1007⟩,⟨Z1858,(R Z5992 u92 92),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7159,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1064 u23 23),Z5020,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,Z6404,Z1884,Z1884⟩,⟨(R Z2680 u120 120),Z7398,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),Z5272,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2063 56),(R Z6808 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2902 49),Z7507,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4306 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1472,Z5398,Z1472,Z1472⟩,⟨(R u107 Z2270 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),(R Z7655 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨(R u16 Z1639 16),Z5746,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2507 113),(R Z7025 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z7793 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨Z1950,(R Z6717 u70 70),Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z7420,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u87 Z346 87),Z3884,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1281 90),Z5295,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6833,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2976 90),Z7553,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z593,Z4492,Z593,Z593⟩,⟨(R (R Z1540 u14 14) u26 26),Z5453,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),(R Z6953 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,Z7682,Z3237,Z3237⟩⟩,⟨⟨Z960,Z4931,Z960,Z960⟩,⟨Z1731,(R Z5781 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7086 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7826,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,Z5202,Z1122,Z1122⟩,⟨Z1990,(R Z6738 u92 92),Z1990,Z1990⟩,⟨(R Z2813 u23 23),(R Z7451 u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4104,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1360,Z5319,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z6852 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),(R Z7592 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4564,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1593 u23 23),Z5485,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2335 45),(R Z6976 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3268,(R (R Z7738 u92 92) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z995,Z4955,Z995,Z995⟩,⟨Z1784,Z5818,Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z7139 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,Z7848,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R u87 Z1182 87),Z5247,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,Z6785,Z2046,Z2046⟩,⟨(R u56 Z2850 56),Z7478,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4224,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,Z5372,Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z6876,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3083,Z7620,Z3083,Z3083⟩⟩,⟨⟨(R u16 Z784 16),Z4626,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1613 87),Z5667,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,(R (R Z7003 u70 70) u94 94),Z2435,Z2435⟩,⟨(R u56 Z3284 56),(R Z7770 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z1018,Z4999,Z1018,Z1018⟩,⟨Z1863,(R Z6052 u70 70),Z1863,Z1863⟩,⟨(R u56 Z2640 56),Z7164,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),Z5026,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,(R Z6458 u94 94),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z7405,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3866,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5279,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u8 Z2067 8),Z6813,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2942,(R (R Z7522 u92 92) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4332,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,Z5407,Z1507,Z1507⟩,⟨(R u107 Z2274 107),(R Z6934 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3176,Z7661,Z3176,Z3176⟩⟩,⟨⟨Z906,Z4708,Z906,Z906⟩,⟨Z1660,Z5762,Z1660,Z1660⟩,⟨(R u113 Z2511 113),(R Z7029 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5048,Z1105,Z1105⟩,⟨Z1962,(R (R Z6722 u70 70) u94 94),Z1962,Z1962⟩,⟨Z2770,Z7426,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z356 8),Z4056,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1287 90),(R Z5301 u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6840 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7558,Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4516,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5459,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R Z6959 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3244,Z7687,Z3244,Z3244⟩⟩,⟨⟨(R u87 Z969 87),Z4936,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1756,(R Z5788 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7101,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7833,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5207,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),Z6742,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u87 Z2831 87),(R Z7455 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z372 8),Z4120,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1371,Z5324,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z6857,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3057,(R Z7598 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4580,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1601,Z5496,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6981 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u56 Z3272 56),(R Z7750 u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z999,Z4959,Z999,Z999⟩,⟨(R u107 Z1819 107),(R Z5860 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z7144 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3519⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3828,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1186 87),Z5255,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,Z6789,Z2050,Z2050⟩,⟨(R u56 Z2854 56),Z7482,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4244,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,Z5379,Z1430,Z1430⟩,⟨Z2242,Z6883,Z2242,Z2242⟩,⟨(R Z3100 u92 92),Z7629,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4640,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1617,Z5686,Z1617,Z1617⟩,⟨(R Z2483 u80 80),(R (R Z7008 u70 70) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3309,(R Z7778 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z1025,Z5006,Z1025,Z1025⟩,⟨Z1869,(R (R Z6068 u70 70) u94 94),Z1869,Z1869⟩,⟨Z2648,Z7168,Z2648,Z2648⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),Z5031,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1918 109),(R Z6553 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7410,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1232 87),Z5284,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2077,(R Z6820 u94 94),Z2077,Z2077⟩,⟨Z2952,(R Z7528 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z558 107),Z4360,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),(R Z5415 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2278 107),(R Z6939 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3182,Z7672,Z3182,Z3182⟩⟩,⟨⟨(R u90 Z923 90),Z4921,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5767,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),(R Z7033 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,Z7808,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z5055,Z1109,Z1109⟩,⟨Z1967,(R Z6726 u70 70),Z1967,Z1967⟩,⟨(R Z2783 u120 120),Z7433,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4080,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1342 90),Z5306,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,(R Z6844 u92 92),Z2177,Z2177⟩,⟨(R u43 Z3009 43),Z7573,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4532,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1576,Z5467,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6965 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7708,Z3260,Z3260⟩⟩,⟨⟨(R u87 Z981 87),Z4943,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1772,(R Z5794 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z7110,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7839,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R (R Z1147 u70 70) u94 94),Z5213,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2012,(R Z6755 u94 94),Z2012,Z2012⟩,⟨(R u56 Z2842 56),(R Z7459 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5354,Z1401,Z1401⟩,⟨(R u107 Z2229 107),Z6864,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3070,(R Z7602 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z750,Z4588,Z750,Z750⟩,⟨Z1605,Z5502,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6992 u70 70) u92 92) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3276,(R Z7758 u92 92),Z3276,Z3276⟩⟩,⟨⟨Z1003,(R Z4964 u126 126),Z1003,Z1003⟩,⟨Z1849,(R Z5872 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7151,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3525⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3842,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1190 87),Z5263,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(R Z6796 u92 92),Z2054,Z2054⟩,⟨(R u56 Z2858 56),Z7488,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u90 Z499 90),Z4270,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1434 u26 26),Z5383,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),(R Z6889 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3104 u92 92),(R Z7645 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,Z5712,Z1626,Z1626⟩,⟨(R u49 Z2490 49),(R Z7013 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3315 u120 120),(R Z7784 u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1034,Z5011,Z1034,Z1034⟩,⟨Z1876,Z6302,Z1876,Z1876⟩,⟨Z2668,(R Z7193 u94 94),Z2668,Z2668⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),Z5016,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1881,Z6348,Z1881,Z1881⟩,⟨(R Z2677 u120 120),(R Z7261 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z3854,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1195 87),Z5269,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6802,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2865 56),(R Z7503 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4294,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1468,Z5394,Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R Z6896 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),(R Z7651 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1632,Z5738,Z1632,Z1632⟩,⟨(R u49 Z2499 49),(R Z7022 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3322,(R Z7790 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5037,Z1098,Z1098⟩,⟨Z1939,Z6658,Z1939,Z1939⟩,⟨(R u56 Z2745 56),Z7417,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u87 Z343 87),Z3881,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),Z5291,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6828,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R Z2970 u26 26),(R Z7536 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨Z1523,Z5446,Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R Z6945 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,Z7678,Z3234,Z3234⟩⟩,⟨⟨(R Z957 u23 23),Z4928,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5777 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z7076,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3418,Z7822,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨Z1981,Z6734,Z1981,Z1981⟩,⟨(R u56 Z2789 56),(R Z7448 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u8 Z365 8),Z4096,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5316,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2203,(R Z6849 u94 94),Z2203,Z2203⟩,⟨(R u107 Z3035 107),Z7584,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4556,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,Z5476,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R (R Z6972 u70 70) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3265,(R (R Z7735 u92 92) u94 94),Z3265,Z3265⟩⟩,⟨⟨Z992,(R Z4950 u126 126),Z992,Z992⟩,⟨Z1780,(R Z5814 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z7133 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,Z7845,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3811,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1179 87),Z5219,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,Z6781,Z2032,Z2032⟩,⟨(R u56 Z2847 56),Z7474,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4215,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1411 u92 92),Z5363,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2235 107),Z6873,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3078,Z7617,Z3078,Z3078⟩⟩,⟨⟨Z776,(R Z4616 u126 126),Z776,Z776⟩,⟨Z1610,Z5658,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7000 u70 70) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u56 Z3281 56),(R Z7765 u92 92),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z1008,Z4995,Z1008,Z1008⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨Z2626,Z7160,Z2626,Z2626⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1065 u23 23),Z5021,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,(R Z6416 u94 94),Z1885,Z1885⟩,⟨Z2681,Z7399,Z2681,Z2681⟩⟩,⟨⟨(R Z244 u70 70),Z3861,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1200 87),Z5274,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2064 8),(R Z6809 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2928 113),Z7511,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4326,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,Z5400,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z6912 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3151 109),(R Z7656 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z899,Z4700,Z899,Z899⟩,⟨(R u16 Z1641 16),Z5751,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2508 113),(R Z7026 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z7795 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z5044,Z1102,Z1102⟩,⟨Z1955,(R Z6718 u70 70),Z1955,Z1955⟩,⟨(R u56 Z2750 56),Z7422,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1283 90),(R Z5296 u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6834,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2987 90),Z7554,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4496,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1541 u26 26),Z5454,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2316 109),(R Z6954 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3238,Z7683,Z3238,Z3238⟩⟩,⟨⟨(R Z962 u23 23),Z4932,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1742,Z5782,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z7828,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z5203,Z1125,Z1125⟩,⟨(R Z1991 u70 70),(R Z6739 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2827,(R Z7452 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z369 8),Z4112,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨(R u43 Z2213 43),(R Z6853 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3044 107),(R Z7593 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4568,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1594 u23 23),Z5488,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2337 45),(R Z6977 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u56 Z3269 56),(R (R Z7739 u92 92) u94 94),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z996,Z4956,Z996,Z996⟩,⟨(R u43 Z1789 43),Z5823,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R Z7140 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,Z7851,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,⟨(R u87 Z1183 87),Z5248,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,⟨(R u56 Z2851 56),Z7479,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4228,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,Z5374,Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z6877,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3089,Z7622,Z3089,Z3089⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4628,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1614,Z5669,Z1614,Z1614⟩,⟨Z2456,(R (R Z7004 u70 70) u94 94),Z2456,Z2456⟩,⟨Z3296,(R Z7772 u94 94),Z3296,Z3296⟩⟩,⟨⟨Z1019,(R Z5000 u126 126),Z1019,Z1019⟩,⟨Z1864,(R Z6054 u70 70),Z1864,Z1864⟩,⟨(R u56 Z2645 56),Z7165,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),(R Z5027 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R Z6459 u94 94),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z7406,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3868,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5280,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6814,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨Z2946,(R Z7525 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4340,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,Z5409,Z1509,Z1509⟩,⟨(R u107 Z2275 107),(R (R Z6936 u70 70) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3179,Z7666,Z3179,Z3179⟩⟩,⟨⟨(R Z907 u26 26),(R Z4724 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5763,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2512 113),(R Z7030 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7804,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R Z5049 u126 126),Z1106,Z1106⟩,⟨Z1964,(R Z6723 u70 70),Z1964,Z1964⟩,⟨Z2779,Z7428,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z357 8),Z4058,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1293,Z5302,Z1293,Z1293⟩,⟨Z2155,(R Z6841 u92 92),Z2155,Z2155⟩,⟨(R u43 Z3002 43),Z7560,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1572,Z5461,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R (R Z6961 u70 70) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,(R Z7693 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z971,Z4937,Z971,Z971⟩,⟨Z1768,Z5789,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z7103,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7834,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u94 94),Z5210,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1995 u70 70),Z6747,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u87 Z2833 87),(R Z7456 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4192,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1383,(R Z5325 u126 126),Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z6860,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3063,(R Z7599 u94 94),Z3063,Z3063⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4582 u126 126),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1602,Z5498,Z1602,Z1602⟩,⟨(R u109 Z2360 109),(R (R Z6983 u70 70) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u56 Z3273 56),(R Z7754 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z1000,Z4960,Z1000,Z1000⟩,⟨(R u107 Z1827 107),(R Z5866 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z7146,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3829,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1187 87),(R Z5256 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z6790,Z2051,Z2051⟩,⟨(R u56 Z2855 56),Z7483,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4246 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,(R Z5380 u126 126),Z1431,Z1431⟩,⟨(R u43 Z2243 43),(R Z6886 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3101 u92 92),Z7632,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4644 u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u87 Z1618 87),Z5688,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2484 u80 80),(R Z7010 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R (R Z3311 u120 120) u126 126),(R Z7781 u94 94),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨Z1027,Z5007,Z1027,Z1027⟩,⟨Z1870,(R Z6098 u70 70),Z1870,Z1870⟩,⟨Z2652,Z7170,Z2652,Z2652⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,Z5033,Z1093,Z1093⟩,⟨(R u109 Z1924 109),(R Z6586 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z7411,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3876,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1238,Z5286,Z1238,Z1238⟩,⟨Z2080,Z6821,Z2080,Z2080⟩,⟨Z2957,(R Z7530 u92 92),Z2957,Z2957⟩⟩,⟨⟨Z559,(R Z4362 u126 126),Z559,Z559⟩,⟨(R Z1515 u94 94),Z5416,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6940 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3184,Z7673,Z3184,Z3184⟩⟩,⟨⟨(R u90 Z924 90),Z4922,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5769,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),(R Z7035 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R Z5056 u126 126),Z1110,Z1110⟩,⟨Z1969,(R Z6727 u70 70),Z1969,Z1969⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7435 u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4082,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1343 90),(R Z5310 u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,(R Z6845 u92 92),Z2178,Z2178⟩,⟨(R u43 Z3018 43),Z7574,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4536,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,Z5468,Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R Z6966 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,Z7711,Z3261,Z3261⟩⟩,⟨⟨Z986,Z4945,Z986,Z986⟩,⟨Z1773,Z5802,Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z7112,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,Z7841,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u87 Z1175 87),Z5214,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,Z6758,Z2017,Z2017⟩,⟨(R u56 Z2843 56),(R Z7460 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4208,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1407 u92 92),Z5357,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2230 107),Z6869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3073,(R Z7604 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z772 u80 80),Z4592,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1606 87),(R Z5506 u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6995 u70 70) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3277,(R Z7759 u92 92),Z3277,Z3277⟩⟩,⟨⟨Z1004,Z4965,Z1004,Z1004⟩,⟨Z1850,Z5972,Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z7155,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3533⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3843,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1191 87),Z5265,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2055 56),(R Z6797 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2859 56),(R Z7492 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4272,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1435 u26 26),Z5384,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z6891 u70 70) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,(R Z7646 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z5714,Z1627,Z1627⟩,⟨(R u49 Z2491 49),(R Z7015 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7786 u94 94),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R Z1036 u92 92),Z5012,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1877,Z6304,Z1877,Z1877⟩,⟨Z2669,(R Z7217 u92 92),Z2669,Z2669⟩,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29726 ok29726)
