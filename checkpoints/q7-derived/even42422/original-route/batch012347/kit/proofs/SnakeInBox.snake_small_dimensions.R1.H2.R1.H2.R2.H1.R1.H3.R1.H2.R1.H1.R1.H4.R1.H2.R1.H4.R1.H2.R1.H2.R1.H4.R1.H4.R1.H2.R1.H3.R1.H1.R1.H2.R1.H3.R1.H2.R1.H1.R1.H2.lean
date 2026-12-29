import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s31350 : Store4 := (N (N (N (N (N (L 3589 215327 3589 3589) (L 8468586027 16518897262656 8468586027 8468586027) (L 8177645701662856 24441805854 8177645701662856 8177645701662856) (L 32407655081 34418269198 32407655081 32407655081)) (N (L 27017941637 218445 27017941637 27017941637) (L 7395364375 66123806 7395364375 7395364375) (L 32405562061 12804404311080 32405562061 32405562061) (L 32409245391 14526164535352 32409245391 32409245391)) (N (L 7656974857 221561 7656974857 7656974857) (L 5660817894048289818 27699223616 5660817894048289818 5660817894048289818) (L 56994457 27681922094 56994457 56994457) (L 16808995413 8174890991509540 16808995413 16808995413)) (N (L 14103629349 62971971 14103629349 14103629349) (L 101059 14591654406168 101059 101059) (L 28627557 14594331945024 28627557 28627557) (L 17351060346042 17624996046952 17351060346042 17351060346042))) (N (N (L 75403 199979 75403 75403) (L 14914706983 17069861826636 14914706983 14914706983) (L 11688645606021706 14592978742302 11688645606021706 11688645606021706) (L 65919723 15349987703844 65919723 65919723)) (N (L 53288587 215387 53288587 53288587) (L 33201942183 88110 33201942183 33201942183) (L 109141 27425544238 109141 109141) (L 15195230769 15350799829054 15195230769 15195230769)) (N (L 10069198377858062 83523 10069198377858062 10069198377858062) (L 8740697655 28507678796 8740697655 8740697655) (L 6237280849675981850 7261199237939254 6237280849675981850 6237280849675981850) (L 66448085 17618537318442 66448085 66448085)) (N (L 14107824649 17068642594840 14107824649 14107824649) (L 7473132551373956 8878989144779800 7473132551373956 7473132551373956) (L 62245541 8881882342146124 62245541 62245541) (lf 13449173917023294))) (N (N (L 100997 220471 100997 100997) (L 32258742440 32263437424 32258742440 32258742440) (L 6020685853350202382 14595394670622 6020685853350202382 6020685853350202382) (L 12815647313021004 16797526452262 12815647313021004 12815647313021004)) (N (L 37557382 199017 37557382 37557382) (L 16257413657 52465710 16257413657 16257413657) (L 36375 17072540151904 36375 36375) (L 34557255345 34423815796 34557255345 34557255345)) (N (L 20071465632772 47737891 20071465632772 20071465632772) (L 8470158879 55639124 8470158879 8470158879) (L 65119 17341768857654 65119 65119) (L 17075645566134 17623908145202 17075645566134 17075645566134)) (N (L 24876765833 33337176094 24876765833 24876765833) (L 102985 8739763483875352 102985 102985) (L 61198023 17074675576944 61198023 61198023) (lf 9059734283993280))) (N (N (L 52240007 222127 52240007 52240007) (L 32664020627 33325903896 32664020627 32664020627) (L 15187877453 32245342238 15187877453 15187877453) (L 8882986311862476 29976721456 8882986311862476 8882986311862476)) (N (L 18977856170500 216433 18977856170500 18977856170500) (L 48583321 32260022326 48583321 48583321) (L 126615 17342305170478 126615 126615) (L 9023792653377712 17624970881032 9023792653377712 9023792653377712)) (N (L 5299825134215644166 53560908 5299825134215644166 5299825134215644166) (L 21998972991536 13764315331608 21998972991536 21998972991536) (L 58983 8741142436823098 58983 58983) (L 9024343486091448 34420609084 9024343486091448 9024343486091448)) (N (L 12804953031818 30115938350 12804953031818 12804953031818) (L 31325523653 12529507520542 31325523653 31325523653) (L 6489413298765205544 34415120392 6489413298765205544 6489413298765205544) (lf 206089)))) (N (N (N (L 9735 198949 9735 9735) (L 6589009423 26222853184 6589009423 6589009423) (L 20223499 27400363038 20223499 20223499) (L 8460291869348008 55343124 8460291869348008 8460291869348008)) (N (L 13766479907972 221519 13766479907972 13766479907972) (L 5588619561984091158 24471694376 5588619561984091158 5588619561984091158) (L 16520780028104 8879678487035944 16520780028104 16520780028104) (L 16524813913294 34418290744 16524813913294 16524813913294)) (N (L 24870465161 212349 24870465161 24870465161) (L 33737762475 33336389696 33737762475 33737762475) (L 65385161 17347405463598 65385161 65385161) (L 13097123769010260 17623904475172 13097123769010260 13097123769010260)) (N (L 7661178377 65111672 7661178377 7661178377) (L 11428729413 12527360039960 11428729413 11428729413) (L 30726757 7473269960645704 30726757 30726757) (lf 16807942717))) (N (N (L 6836920372497540 198961 6836920372497540 6836920372497540) (L 8737021481 16521179750484 8737021481 8737021481) (L 53843653 13219120837662 53843653 53843653) (L 62772939 16385209064484 62772939 62772939)) (N (L 88709 211297 88709 88709) (L 8668024526163094 52516936 8668024526163094 8668024526163094) (L 6128983214411523092 14593538697274 6128983214411523092 6128983214411523092) (L 12955629021876272 16385215880254 12955629021876272 12955629021876272)) (N (L 115353 51195928 115353 115353) (L 8740695599 33876408396 8740695599 8740695599) (L 128723 8739492632498230 128723 128723) (L 33354359 6697698719199280 33354359 33354359)) (N (L 31317118629 45123102 31317118629 31317118629) (L 101959 7471889128649752 101959 101959) (L 8601235784829092 17344721647692 8601235784829092 8601235784829092) (lf 34560406257))) (N (N (L 6033927 212283 6033927 6033927) (L 91699 22588444696 91699 91699) (L 32132931215 26876612638 32132931215 32132931215) (L 32408721069 29975148586 32408721069 32408721069)) (N (L 54075014 209257 54075014 54075014) (L 50688695 58769454 50688695 50688695) (L 114393 12806265531438 114393 114393) (L 32408720049 8174062599686152 32408720049 32408720049)) (N (L 45437605 48788515 45437605 45437605) (L 25954186935 58784864 25954186935 25954186935) (L 115297 7472306008916026 115297 115297) (L 13237654830239832 8316593237949496 13237654830239832 13237654830239832)) (N (L 6486041818646664 13766462820387 6486041818646664 6486041818646664) (L 10890808841 8740313239693336 10890808841 10890808841) (L 60657319 29966215176 60657319 60657319) (lf 201987))) (N (N (L 70153 204101 70153 70153) (L 64317093 88094 64317093 64317093) (L 13040392777 13766462823464 13040392777 13040392777) (L 8882779749193900 16247773255728 8882779749193900 8882779749193900)) (N (L 8138259 212339 8138259 8138259) (L 33468797593 25818595386 33468797593 33468797593) (L 23374409 16518473613358 23374409 23374409) (L 32302643 34396993550 32302643 32302643)) (N (L 31052354215 54041667 31052354215 31052354215) (L 34544647865 16513104886808 34544647865 34544647865) (L 120549 16517672001594 120549 120549) (L 9024343214502072 17618542561342 9024343214502072 9024343214502072)) (N (L 23801976485 13218583964707 23801976485 23801976485) (L 28104297097 14041341775902 28104297097 28104297097) (L 32407670441 15347297571854 32407670441 32407670441) (lf 198933)))) (N (N (N (L 71301 207141 71301 71301) (L 14911036943 14595423774792 14911036943 14911036943) (L 54367883 32241638430 54367883 54367883) (L 120427 31733897236 120427 120427)) (N (L 71179 217429 71179 71179) (L 24878343847 27424495656 24878343847 24878343847) (L 43603 8458015774642216 43603 43603) (L 123505 31197024316 123505 123505)) (N (L 29173822089 221565 29173822089 29173822089) (L 33603544234 27701320776 33603544234 33603544234) (L 47691 33319088174 47691 47691) (L 66448115 8174891259944998 66448115 66448115)) (N (L 6587435529 64547 6587435529 6587435529) (L 5840189336935760900 14039194295320 5840189336935760900 5840189336935760900) (L 30722597 8881057171548232 30722597 30722597) (lf 34023009005))) (N (N (L 18092549 197939 18092549 18092549) (L 10703754299202600 28496952404 10703754299202600 10703754299202600) (L 62233285 16517668303902 62233285 62233285) (L 8812479994762410 15348377609254 8812479994762410 8812479994762410)) (N (L 73231 218465 73231 73231) (L 8739122729 58808416 8739122729 8739122729) (L 32805070020 25009650746 32805070020 32805070020) (L 32409246441 34415151172 32409246441 32409246441)) (N (L 20003 44123688 20003 20003) (L 17062723119 32266313806 17062723119 17062723119) (L 25475661 14180672904246 25475661 25475661) (L 33353319 34405906480 33353319 33353319)) (N (L 24874667657 24445217822 24874667657 24874667657) (L 20745735 7190826466705432 20745735 20745735) (L 27577927 8741145926484052 27577927 27577927) (lf 34560402113))) (N (N (L 10235399 205117 10235399 10235399) (L 10774259677545490 25004373016 10774259677545490 10774259677545490) (L 8389164252632262 14596199980062 8389164252632262 8389164252632262) (L 32408718029 15972893773866 32408718029 32408718029)) (N (L 7088659 204141 7088659 7088659) (L 25952612009 64558 25952612009 25952612009) (L 108231 16517131430958 108231 108231) (L 34557252305 8174887233413128 34557252305 34557252305)) (N (L 45435525 50364451 45435525 45435525) (L 50429622 33887942776 50429622 50429622) (L 24202299617360 8880230658773050 24202299617360 24202299617360) (L 13237654558650424 17618540988472 13237654558650424 13237654558650424)) (N (L 8175442375036040 30115977312 8175442375036040 8175442375036040) (L 14116229701 8881875362824216 14116229701 14116229701) (L 16267921993 15348101308424 16267921993 16267921993) (lf 206083))) (N (N (L 9293627404848132 211273 9293627404848132 9293627404848132) (L 64057522 50364446 64057522 64057522) (L 28105874121 6556822717099048 28105874121 28105874121) (L 17075330607 15349186064434 17075330607 17075330607)) (N (L 40185479 205173 40185479 40185479) (L 8471737899 28502960186 8471737899 8471737899) (L 31769177 17344184225838 31769177 31769177) (L 64349875 26324531220 64349875 64349875)) (N (L 15829951401634 55617603 15829951401634 15829951401634) (L 50688689 6555858496933912 50688689 50688689) (L 124647 13769698218048 124647 124647) (L 33355379 17623375990852 33355379 33355379)) (N (L 31855040165 13426116558906 31855040165 31855040165) (L 29180138121 24472742942 29180138121 29180138121) (L 33483510501 29967808526 33483510501 33483510501) (lf 211225)))) (N (N (N (L 71303 202023 71303 71303) (L 8468059663 17344202864712 8468059663 8468059663) (L 14651005509 12806265531422 14651005509 14651005509) (L 28628523 15347303339044 28628523 28628523)) (N (L 73355 214359 73355 73355) (L 24878337687 32256352296 24878337687 24878337687) (L 109267 7895890450753576 109267 109267) (L 15195755089 67151420 15195755089 15195755089)) (N (L 15482395 215423 15482395 15482395) (L 21732014455354 33338486856 21732014455354 21732014455354) (L 42523 8879268049220662 42523 42523) (L 66450165 17618536269862 66450165 66450165)) (N (L 14103628297 26212318232 14103628297 14103628297) (L 28641168005 7190139271932952 28641168005 28641168005) (L 61196997 8882981316911176 61196997 61196997) (lf 34022746348))) (N (N (L 70277 208179 70277 70277) (L 32392960681 17347424090208 32392960681 32392960681) (L 6020685853485732934 13769684058142 6020685853485732934 6020685853485732934) (L 16806894157 15350793537574 16806894157 16806894157)) (N (L 10615537167 200035 10615537167 10615537167) (L 16255315497 88190 16255315497 16255315497) (L 61011 16521173721172 61011 61011) (L 34557255401 34420670056 34557255401 34557255401)) (N (L 85667 100012 85667 85667) (L 17062196791 30120394836 17062196791 17062196791) (L 32815693 15417623494710 32815693 32815693) (L 65400551 17624176057392 65400551 65400551)) (N (L 23800924809 26894700574 23800924809 23800924809) (L 52792967 7895063669542936 52792967 52792967) (L 31247911 8882984538136672 31247911 31247911) (lf 17694793523392))) (N (N (L 43848327 213313 43848327 43848327) (L 63794867 27688737816 63794867 63794867) (L 8389164117101710 17347405463582 8389164117101710 8389164117101710) (L 32408705709 34418283562 32408705709 32408705709)) (N (L 11415071251 203119 11415071251 11415071251) (L 33468804761 27428165686 33468804761 33468804761) (L 126687 13768878748718 126687 126687) (L 9023792654438608 6909211901459464 9023792654438608 9023792654438608)) (N (L 7394316839 52465699 7394316839 7394316839) (L 8740698673 23125310488 8740698673 8740698673) (L 17622443339984 8880642975636538 17622443339984 17622443339984) (L 34559355577 34409577532 34559355577 34559355577)) (N (L 10492233332311050 26862443555 10492233332311050 10492233332311050) (L 5911824443228325896 8883524630278168 5911824443228325896 5911824443228325896) (L 16267907625 15349980363784 16267907625 16267907625) (lf 222127))) (N (N (L 22722974343 211277 22722974343 22722974343) (L 8470687283 55617566 8470687283 8470687283) (L 32401366729 12529526402088 32401366729 32401366729) (L 17074789935 34418287666 17074789935 17074789935)) (N (L 12527385519238 213369 12527385519238 12527385519238) (L 8471209515 33871689786 8471209515 8471209515) (L 31765017 17344721098798 31765017 31765017) (L 125557 34421659668 125557 125557)) (N (L 86569 58769475 86569 86569) (L 99907 7470652178059288 99907 99907) (L 120483 8880506341988416 120483 120483) (L 66451179 17623916009552 66451179 66451179)) (N (L 62218925 14594341644352 62218925 62218925) (L 7614145052117128 32257400862 7614145052117128 7614145052117128) (L 33481411241 15972886433806 33481411241 33481411241) (lf 218393))))) (N (N (N (N (L 5637 217375 5637 5637) (L 6589011471 17068653080640 6589011471 6589011471) (L 104011 24979725342 104011 104011) (L 33481396905 29974088724 33481396905 33481396905)) (N (L 27022144137 221517 27022144137 27022144137) (L 8470154775 64542 8470154775 8470154775) (L 32405562057 7050091124785192 32405562057 32405562057) (L 32409243343 14527775154232 32409243343 32409243343)) (N (L 9857674860046344 199555 9857674860046344 9857674860046344) (L 25684698795 28504533056 25684698795 25684698795) (L 59093705 15421642156078 59093705 59093705) (L 16807938645 13491047004196 16807938645 16807938645)) (N (L 7663276583 63014512 7663276583 7663276583) (L 102083 15416288133144 102083 102083) (L 30724709 15418965672000 30724709 30724709) (L 129661 17624997095532 129661 129661))) (N (N (L 83595 203051 83595 83595) (L 14910508559 27431599180 14910508559 14910508559) (L 11688645605233732 16517131430942 11688645605233732 11688645605233732) (L 62248651 15352403632164 62248651 62248651)) (N (L 53302923 218459 53302923 53302923) (L 6697699689188502 47798326 6697699689188502 6697699689188502) (L 15725791765 28499290158 15725791765 15725791765) (L 15195218481 15352410447934 15195218481 15195218481)) (N (L 10069198377856014 33337176099 10069198377856014 10069198377856014) (L 8740697647 30118297676 8740697647 8740697647) (L 114379 7472305472045110 114379 114379) (L 64342741 17623369175082 64342741 64342741)) (N (L 23800925861 17343520503832 23800925861 23800925861) (L 8036082504795268 12527378918424 8036082504795268 8036082504795268) (L 64342725 15420576284748 64342725 64342725) (lf 13449173914926142))) (N (N (L 51726981 201017 51726981 51726981) (L 32262677164 17350645315704 32262677164 32262677164) (L 32132931275 16519547359262 32132931275 32132931275) (L 12815647716460620 34418281510 12815647716460620 12815647716460620)) (N (L 27686409350 201065 27686409350 27686409350) (L 16255308313 53516334 16255308313 16255308313) (L 60951 30109924448 60951 60951) (L 32409232049 34395400200 32409232049 32409232049)) (N (L 20079519484450 47793718 20079519484450 20079519484450) (L 17062194735 32271032416 17062194735 17062194735) (L 48671 7050093540704314 48671 48671) (L 127609 13081412925496 127609 127609)) (N (L 31321318057 33865660446 31321318057 31321318057) (L 14112034373 8880500973279256 14112034373 14112034373) (L 61197991 17349553485936 61197991 61197991) (lf 197891))) (N (N (L 43855495 198981 43855495 43855495) (L 8527424342803602 33862776856 8527424342803602 8527424342803602) (L 13040393801 17350626701342 13040393801 13040393801) (L 8882986311862444 15349990849584 8882986311862444 8882986311862444)) (N (L 77335 218023 77335 77335) (L 65368745 33333768246 65368745 65368745) (L 8670640303869078 24997557294 8670640303869078 8670640303869078) (L 9023792384942256 6696457205206030 9023792384942256 9023792384942256)) (N (L 5299825683971458054 53516355 5299825683971458054 5299825683971458054) (L 21998972989488 14039194287128 21998972989488 21998972989488) (L 58987 8881879926227002 58987 58987) (L 9024343486083256 34421659708 9024343486083256 9024343486083256)) (N (L 16103487915146 32263430190 16103487915146 16103487915146) (L 28104298121 12804386476062 28104298121 28104298121) (L 6489413298764681256 34418266120 6489413298764681256 6489413298764681256) (lf 208137)))) (N (N (N (L 9739 199973 9739 9739) (L 14911036967 14045667956808 14911036967 14911036967) (L 54368971 27669322782 54368971 54368971) (L 8741766846058664 29980392468 8741766846058664 8741766846058664)) (N (L 7048439726935172 211285 7048439726935172 7048439726935172) (L 5588619149531696150 25008567336 5588619149531696150 5588619149531696150) (L 16522794081484 13216721174568 16522794081484 16522794081484) (L 32275027150 29980392508 32275027150 32275027150)) (N (L 48575113 213919 48575113 48575113) (L 25550480554 33873262656 25550480554 25550480554) (L 56988313 30097850414 56988313 56988313) (L 34022484723 17624172911652 34022484723 34022484723)) (N (L 14107824679 66143868 14107824679 14107824679) (L 11428727301 12802238995480 11428727301 11428727301) (L 28625477 7895894745720904 28625477 28625477) (lf 13378667733375068))) (N (N (L 68101 201009 68101 68101) (L 15183667759 17070927179860 15183667759 15183667759) (L 62233291 13768878748702 62233291 62233291) (L 62772907 34418280484 62772907 62772907)) (N (L 105093 213345 105093 105093) (L 8668436978551958 53565516 8668436978551958 8668436978551958) (L 16796599297220 15418172424250 16796599297220 16796599297220) (L 12955629021863984 16797532743742 12955629021863984 12955629021863984)) (N (L 115393 83486 115393 115393) (L 8740695583 53541964 8740695583 8740695583) (L 128715 8880230121902134 128715 128715) (L 31780407 8386548592046128 31780407 31780407)) (N (L 24876765863 51141662 24876765863 24876765863) (L 20746823 7894101596861464 20746823 20746823) (L 118375 8458845508642894 118375 118375) (lf 34560406241))) (N (N (L 10228231 219451 10228231 10228231) (L 10770410849977362 45166616 10770410849977362 10770410849977362) (L 32132404935 16520084232222 32132404935 32132404935) (L 34019333837 15349989276714 34019333837 34019333837)) (N (L 27686409350 199021 27686409350 27686409350) (L 48590505 62971950 48590505 48590505) (L 111303 13218583964718 111303 111303) (L 34557254353 6203875186985992 34557254353 34557254353)) (N (L 30781297317 48842298 30781297317 30781297317) (L 25819968694 33348972656 25819968694 25819968694) (L 12391577405141072 13219137093690 12391577405141072 12391577405141072) (L 13237654830239800 8386961982651448 13237654830239800 13237654830239800)) (N (L 8175442375036068 16518890971176 8175442375036068 8175442375036068) (L 14112034313 14588963235864 14112034313 14112034313) (L 8671741968485542 15346490689544 8671741968485542 8671741968485542) (lf 203659))) (N (N (L 5509485063 206149 5509485063 5509485063) (L 64320165 23582 64320165 64320165) (L 15187876425 14041341778984 15187876425 15187876425) (L 8882986310277292 16385212210224 8882986310277292 8882986310277292)) (N (L 8138247 199029 8138247 8138247) (L 8738943295639704 26892341306 8738943295639704 8738943295639704) (L 31765077 17068231524398 31765077 31765077) (L 6669628066400871474 8386956345506830 6669628066400871474 6669628066400871474)) (N (L 31048683143 54101582 31048683143 31048683143) (L 50691761 17337741753368 50691761 50691761) (L 124645 7472856570040384 124645 124645) (L 128635 17623911290942 128635 128635)) (N (L 46488235 24470420534 46488235 46488235) (L 31329718981 15415736553502 31329718981 31329718981) (L 33481412297 15348102881294 33481412297 33481412297) (lf 202005)))) (N (N (N (L 75397 208165 75397 75397) (L 8468059687 15420057501768 8468059687 8468059687) (L 8247326714725514 33317477406 8247326714725514 8247326714725514) (L 29153899 67216916 29153899 29153899)) (N (L 11279883 218453 11279883 11279883) (L 25684176551 27692932136 25684176551 25684176551) (L 42563 8880228242853928 42563 42563) (L 15195757161 31733897276 15195757161 15195757161)) (N (L 14868143221896 210303 14868143221896 14868143221896) (L 16794286651 28506630216 16794286651 16794286651) (L 63069 33855961134 63069 63069) (L 64349909 17615851905062 64349909 64349909)) (N (L 14105727525 83582 14105727525 14105727525) (L 28642218693 15413589072920 28642218693 28642218693) (L 26511909 14595405686856 26511909 26511909) (lf 17626208790764))) (N (N (L 9710085 199987 9710085 9710085) (L 20905766181928 28505341012 20905766181928 20905766181928) (L 16245767640260 17067426214942 16245767640260 16245767640260) (L 121453 15349182918694 121453 121453)) (N (L 10611334667 220075 10611334667 10611334667) (L 8739122713 63002736 8739122713 8739122713) (L 45639 15420588343372 45639 45639) (L 34557255405 16247781644368 34557255405 34557255405)) (N (L 22051 44074536 22051 22051) (L 17062723103 33340059726 17062723103 17062723103) (L 32817757 8740317266225206 32817757 32817757) (L 33353271 17618538891312 33353271 33353271)) (N (L 31321313959 26220194846 31321313959 31321313959) (L 5876288089845695494 7472301445513240 5876288089845695494 5876288089845695494) (L 27577895 15421650026580 27577895 27577895) (lf 34559353569))) (N (N (L 18632199 208189 18632199 18632199) (L 5516420955310408722 25809682456 5516420955310408722 5516420955310408722) (L 7825252091006094 17070110579742 7825252091006094 7825252091006094) (L 32408717997 16247771682858 32408717997 32408717997)) (N (L 13380115 207213 13380115 13380115) (L 33470902967 25012237366 33470902967 33470902967) (L 126675 17341768297518 126675 126675) (L 34557252273 6908799584595976 34557252273 34557252273)) (N (L 60119717 50415168 60119717 60119717) (L 50164918 65076344 50164918 50164918) (L 59093713 7895343110854714 59093713 59093713) (L 34559356649 17623372845112 34559356649 34559356649)) (N (L 8175442375035016 33331168888 8175442375035016 8175442375035016) (L 14112033289 15413596962840 14112033289 14112033289) (L 16270021193 15348369744904 16270021193 16270021193) (lf 207763))) (N (N (L 4758337233296296964 213321 4758337233296296964 4758337233296296964) (L 64054436 52465694 64054436 64054436) (L 30253883085 6767928951204904 30253883085 30253883085) (L 15195741743 15349991373874 15195741743 15195741743)) (N (L 48050839 207221 48050839 48050839) (L 8471737883 30113579066 8471737883 8471737883) (L 25473561 26876612654 25473561 25473561) (L 64874163 67139604 64874163 64874163)) (N (L 15828072088710 55674452 15828072088710 15828072088710) (L 67470009 6766964731039768 67470009 67470009) (L 118467 7473131447949376 118467 118467) (L 33355371 17624986609732 33355371 33355371)) (N (L 62216875 13769707917376 62216875 62216875) (L 31327621769 25009615902 31327621769 31327621769) (L 32407669449 15349981936654 32407669449 32407669449) (lf 213273)))) (N (N (N (L 75399 207143 75399 75399) (L 14914706987 26894728264 14914706987 14914706987) (L 5984586550283113540 13218583964702 5984586550283113540 5984586550283113540) (L 29152811 15348108648484 29152811 29152811)) (N (L 87691 218455 87691 87691) (L 33200369319 33330098216 33200369319 33200369319) (L 108227 8881877510307880 108227 108227) (L 15195755057 67216956 15195755057 15195755057)) (N (L 15480339 217471 15480339 15480339) (L 42445339194 33875359816 42445339194 42445339194) (L 63051 12806283359286 63051 63051) (L 65399525 6486041923969066 65399525 65399525)) (N (L 7663276553 26212326424 7663276553 7663276553) (L 30791801541 7893826718952472 30791801541 30791801541) (L 61196965 17344184776776 61196965 61196965) (lf 34426185964))) (N (N (L 43324037 210231 43324037 43324037) (L 32397157037 30115953760 32397157037 32397157037) (L 6020121941324106766 15418957791262 6020121941324106766 6020121941324106766) (L 16805841485 15352404156454 16805841485 16805841485)) (N (L 9502945590383622 202083 9502945590383622 9502945590383622) (L 16255315481 47737902 16255315481 16255315481) (L 42519 17345807448148 42519 42519) (L 32409244369 16386969361516 32409244369 32409244369)) (N (L 87715 23587 87715 87715) (L 8471207455 32267886676 8471207455 8471207455) (L 114271 16517135130678 114271 114271) (L 65400503 17624981366832 65400503 65400503)) (N (L 31319216805 28505319454 31319216805 31319216805) (L 60661447 8880226095370264 60661447 60661447) (L 27037223 16522772275296 27037223 27037223) (lf 17694793515200))) (N (N (L 52236935 215361 52236935 52236935) (L 49112723 28494047256 49112723 49112723) (L 107089 30097850398 107089 107089) (L 34019330765 15348380230704 34019330765 34019330765)) (N (L 11415071237 205711 11415071237 11415071237) (L 50688681 27696602166 50688681 50688681) (L 114327 15418152481838 114327 114327) (L 9023792654438576 17617723096072 9023792654438576 9023792654438576)) (N (L 13838868007 52512328 13838868007 13838868007) (L 8740696625 20413168664 8740696625 8740696625) (L 52837 14181209775162 52837 52837) (L 34559349433 14319978842172 34559349433 34559349433)) (N (L 10492234942923786 26894700590 10492234942923786 10492234942923786) (L 5912387943877872648 17062864416792 5912387943877872648 5912387943877872648) (L 6489413298765219880 15352396292104 6489413298765219880 6489413298765219880) (lf 198921))) (N (N (L 27017941639 212301 27017941639 27017941639) (L 8470687271 58769438 8470687271 8470687271) (L 32405562063 6768203829113896 32405562063 32405562063) (L 6597710796861000782 29978818616 6597710796861000782 6597710796861000782)) (N (L 78361 214393 78361 78361) (L 5658706694147429402 48823354 5658706694147429402 5658706694147429402) (L 59093717 15420836846638 59093717 59093717) (L 16808995443 34423760916 16808995443 16808995443)) (N (L 6587436581 58820192 6587436581 6587436581) (L 35395 7892864646271000 35395 35395) (L 124611 14044576127040 124611 124611) (L 66451131 17624989755472 66451131 66451131)) (N (L 62216869 14594751899712 62216869 62216869) (L 8177095005538440 33331146782 8177095005538440 8177095005538440) (L 31332864681 16247764342798 31332864681 31332864681) (lf 220441))))) (N (N (N (N (L 9733 218399 9733 9733) (L 14911036971 17343530989632 14911036971 14911036971) (L 20748875 25786604574 20748875 20748875) (L 8742248285587656 29975139348 8742248285587656 8742248285587656)) (N (L 11565309168772 210255 11565309168772 11565309168772) (L 5586648824694721558 45174824 5586648824694721558 5586648824694721558) (L 8459670569720008 8457466018824232 8459670569720008 8459670569720008) (L 16524813913294 15972897443896 16524813913294 16524813913294)) (N (L 9857679021583380 201607 9857679021583380 9857679021583380) (L 33738815155 30115151936 33738815155 33738815155) (L 65389273 28487231534 65389273 65389273) (L 13096848487663700 34402760740 13096848487663700 13096848487663700)) (N (L 6587436553 65095288 6587436553 6587436553) (L 104131 17065555587096 104131 104131) (L 27576901 8742242753765440 27576901 27576901) (lf 16809519725))) (N (N (L 99979 204075 99979 99979) (L 14914706959 15420862808142 14914706959 14914706959) (L 11688645606021700 17341768297502 11688645606021700 11688645606021700) (L 62248619 15972892200996 62248619 62248619)) (N (L 88715 221531 88715 88715) (L 8668436978558118 48846906 8668436978558118 8668436978558118) (L 6128983214411523140 14180684962870 6128983214411523140 6128983214411523140) (L 15194169905 15972899016766 15194169905 15194169905)) (N (L 5155429569463331854 42807320 5155429569463331854 5155429569463331854) (L 8740697631 32265789516 8740697631 8740697631) (L 128735 8457467897872438 128735 128735) (L 8883537143515348 17624979793962 8883537143515348 8883537143515348)) (N (L 24874667685 26212367384 24874667685 24874667685) (L 8036632260609156 7049676660438040 8036632260609156 8036632260609156) (L 64342693 8742244364378188 64342693 64342693) (lf 13449173378055230))) (N (N (L 69127 205113 69127 69127) (L 32262677160 33874050172 32262677160 32262677160) (L 28105873039 17069305270302 28105873039 28105873039) (L 34020383467 15348110221354 34020383467 34020383467)) (N (L 27686409350 202089 27686409350 27686409350) (L 10981929802813464 54041646 10981929802813464 10981929802813464) (L 6165082517612825622 17074687635568 6165082517612825622 6165082517612825622) (L 34557254377 5851894024521736 34557254377 34557254377)) (N (L 10280713976038404 47744566 10280713976038404 10280713976038404) (L 17062194719 33344778336 17062194719 17062194719) (L 115423 7190831030108218 115423 115423) (L 16271600233 34408003640 16271600233 16271600233)) (N (L 31319216777 33874049054 31319216777 31319216777) (L 9816541705 14039207417880 9816541705 9816541705) (L 62770855 17350627227768 62770855 62770855) (lf 199555))) (N (N (L 52252295 200005 52252295 52252295) (L 48588453 39910424 48588453 48588453) (L 15187877449 33319088158 15187877449 15187877449) (L 8460567284127916 14527773057072 8460567284127916 8460567284127916)) (N (L 8139287 219505 8139287 8139287) (L 65368729 33870641206 65368729 65368729) (L 111193 13769684058158 111193 111193) (L 30729779 6696732083115022 30729779 30729779)) (N (L 5299825684776764422 53577292 5299825684776764422 5299825684776764422) (L 25954185905 14588952198168 25954185905 25954185905) (L 6381115388755739682 15418160365626 6381115388755739682 6381115388755739682) (L 8777846451450040 34422185020 8777846451450040 8777846451450040)) (N (L 8245948021818506 33337176110 8245948021818506 8245948021818506) (L 31325523593 13216704909342 31325523593 31325523593) (L 33483510503 15346492262414 33483510503 33483510503) (lf 203023)))) (N (N (N (L 4650039322884967428 202021 4650039322884967428 4650039322884967428) (L 8468585999 14183106911304 8468585999 8468585999) (L 61709003 28476202014 61709003 61709003) (L 8742248285573288 29981968404 8742248285573288 8742248285573288)) (N (L 13766483841670 212309 13766483841670 13766483841670) (L 5588619561984085014 25813876776 5588619561984085014 5588619561984085014) (L 16522794081480 7472853348814888 16522794081480 16522794081480) (L 32275025102 28371355708 32275025102 32275025102)) (N (L 56963721 215421 56963721 56963721) (L 33604335282 50396224 33604335282 33604335282) (L 65385113 17349552955438 65385113 65385113) (L 65399539 17624978221092 65399539 65399539)) (N (L 14103629321 66123843 14103629321 14103629321) (L 5840188786643076100 13214557428760 5840188786643076100 5840188786643076100) (L 28625445 8458844703336520 28625445 28625445) (lf 13378667733366844))) (N (N (L 5509637 203057 5509637 5509637) (L 15183667753 17070935568468 15183667753 15183667753) (L 54893253 14593515615262 54893253 54893253) (L 65918635 15347303863334 65918635 65918635)) (N (L 105133 215393 105133 105133) (L 8668436843023510 54089806 8668436843023510 8668436843023510) (L 29046973636 16517684060218 29046973636 29046973636) (L 12955629020815408 34415148094 12955629020815408 12955629020815408)) (N (L 58818712 34334 58818712 58818712) (L 17062723127 28508203086 17062723127 17062723127) (L 33612735690 7895342573983798 33612735690 33612735690) (L 33353331 17616928272432 33353331 33353331)) (N (L 23800925833 24441800222 23800925833 23800925833) (L 19172871 8879264022688792 19172871 19172871) (L 29151847 8740320487450702 29151847 29151847) (lf 34560406209))) (N (N (L 18616839 198973 18616839 18616839) (L 10774259678340642 39869464 10774259678340642 10774259678340642) (L 27836386959 17069842143262 27836386959 27836386959) (L 34019333805 15350794586154 34019333805 34019333805)) (N (L 75283 200045 75283 75283) (L 48590489 65073198 48590489 48590489) (L 126681 14180660309038 126681 126681) (L 34557254321 8174200038640648 34557254321 34557254321)) (N (L 44386949 48793146 44386949 44386949) (L 25819968694 33885845616 25819968694 25819968694) (L 24202299619416 7472855764734010 24202299619416 24202299619416) (L 13237654830231608 17617735679032 13237654830231608 13237654830231608)) (N (L 8174891678910600 17068646789160 8174891678910600 8174891678910600) (L 14114132549 8459662894612504 14114132549 14114132549) (L 119401 15346759126024 119401 119401) (lf 204035))) (N (N (L 9804452357 209221 9804452357 9804452357) (L 48325796 47737886 48325796 48325796) (L 15192072781 15415736556584 15192072781 15192072781) (L 122479 16797529073712 122479 122479)) (N (L 14433815 200053 14433815 14433815) (L 95803 27429214266 95803 95803) (L 23374361 25802866734 23374361 23374361) (L 64875251 17618529978382 64875251 64875251)) (N (L 31052353159 55617571 31052353159 31052353159) (L 34544647857 20434140184 34544647857 34544647857) (L 117443 8458018995867712 117443 117443) (L 33356411 8177094309748804 33356411 33356411)) (N (L 31856089771 26220231734 31856089771 31856089771) (L 31325522569 22581628958 31325522569 31325522569) (L 33481412265 15348371317774 33481412265 33481412265) (lf 205077)))) (N (N (N (L 83589 197927 83589 83589) (L 6319525391 16519569137736 6319525391 6319525391) (L 105037 33855396894 105037 105037) (L 32299627 67223060 32299627 32299627)) (N (L 11286027 221525 11286027 11286027) (L 25684176535 28498241576 25684176535 25684176535) (L 58963 13766476992552 58963 58963) (L 15195757137 32002333756 15195757137 15195757137)) (N (L 8140307 211867 8140307 8140307) (L 42429610554 30117249096 42429610554 42429610554) (L 47643 6768205708162102 47643 47643) (L 34022484709 16377544472614 34022484709 34022484709)) (N (L 7661177353 64579 7661177353 7661177353) (L 30789702341 17062862806040 30789702341 30789702341) (L 62247653 8881881805275208 62247653 62247653) (lf 34426189044))) (N (N (L 18098693 202035 18098693 18098693) (L 20905770115624 16522790363232 20905770115624 20905770115624) (L 106063 17342305170462 106063 106063) (L 16806894187 29974100006 16806894187 16806894187)) (N (L 6316367367 221537 6316367367 6316367367) (L 16257413687 65099896 16257413687 16257413687) (L 61017 17070124232782 61017 61017) (L 32409246417 16385220598864 32409246417 32409246417)) (N (L 26147 88099 26147 26147) (L 8471211567 33876932686 8471211567 8471211567) (L 24422989 8459666921144374 24422989 24422989) (L 31247927 17623370747952 31247927 31247927)) (N (L 31317118601 26221245470 31317118601 31317118601) (L 54366919 8738938850148376 54366919 54366919) (L 29150791 8742245438120020 29150791 29150791) (lf 34559353537))) (N (N (L 37556871 209815 37556871 37556871) (L 49114803 26883428376 49114803 49114803) (L 8389164252632206 16522768597022 8389164252632206 8389164252632206) (L 34020383437 16385210637354 34020383437 34020383437)) (N (L 13381139 209261 13381139 13381139) (L 24878338713 25817546806 24878338713 24878338713) (L 108183 24460684334 108183 108183) (L 32407659185 17616917786632 32407659185 32407659185)) (N (L 8033879178167428 50366016 8033879178167428 8033879178167428) (L 98881 66124924 98881 98881) (L 67486425 8880505536682042 67486425 67486425) (L 33485083321 17623909718072 33485083321 33485083321)) (N (L 10488934797427722 33337202808 10488934797427722 10488934797427722) (L 14114132489 8882974874460184 14114132489 14114132489) (L 16270021161 15349175054344 16270021161 16270021161) (lf 208131))) (N (N (L 9293627408781830 214345 9293627408781830 9293627408781830) (L 64057508 53516318 64057508 64057508) (L 32401366733 7893828866436136 32401366733 32401366733) (L 17074804303 15972895871026 17074804303 17074804303)) (N (L 48049811 203659 48049811 48049811) (L 8202774059 32261070906 8202774059 8202774059) (L 31765065 15420568410158 31765065 31765065) (L 65922739 34411153428 65922739 65922739)) (N (L 8104935117636742 58769443 8104935117636742 8104935117636742) (L 67470001 7048439709847576 67470001 67470001) (L 124651 7895343916161088 124651 124651) (L 33355323 8389851421921360 33355323 33355323)) (N (L 46488229 13770118172736 46488229 46488229) (L 31329718921 28499290142 31329718921 31329718921) (L 32407669417 15350787246094 32407669417 32407669417) (lf 214297)))) (N (N (N (L 83591 208167 83591 83591) (L 14910510607 14183643782220 14910510607 14910510607) (L 11687544482993220 13768341875742 11687544482993220 11687544482993220) (L 28087851 15349182394404 28087851 28087851)) (N (L 104075 210267 104075 104075) (L 25683650215 33866971176 25683650215 25683650215) (L 124627 15415744446504 124627 124627) (L 15195742769 67157564 15195742769 15195742769)) (N (L 10069194215795726 219519 10069194215795726 10069194215795726) (L 42445340733 52493384 42445340733 42445340733) (L 38427 7050093003833398 38427 38427) (L 65399509 17615852953642 65399509 65399509)) (N (L 14107828777 13770107686936 14107828777 14107828777) (L 28642216581 8456776676568088 28642216581 28642216581) (L 64346853 8739907902151756 64346853 64346853) (lf 17076903487))) (N (N (L 51712645 214327 51712645 51712645) (L 32397157033 17074693664880 32397157033 32397157033) (L 6020685853485732878 17343110479902 6020685853485732878 6020685853485732878) (L 12815647716463716 15972892725286 12815647716463716 12815647716463716)) (N (L 9505146761122822 207203 9505146761122822 9505146761122822) (L 8739115545 48788526 8739115545 8739115545) (L 48663 28499311700 48663 48663) (L 32409244337 34421718636 32409244337 32409244337)) (N (L 91811 34350 91811 91811) (L 17062196783 33341632596 17062196783 17062196783) (L 49759 8883528656810038 49759 49759) (L 64874167 34406430770 64874167 64874167)) (N (L 24874666633 30115938334 24874666633 24874666633) (L 54365831 13764329508888 54365831 54365831) (L 62771943 17072528093280 62771943 62771943) (lf 17694791418048))) (N (N (L 39657095 219457 39657095 39657095) (L 63796915 30104666136 63796915 63796915) (L 10892384841 17074673999902 10892384841 10892384841) (L 34019330733 14524551819312 34019330733 34019330733)) (N (L 18969802318852 209263 18969802318852 18969802318852) (L 50688665 28501911606 50688665 50688665) (L 126663 16517668303918 126663 126663) (L 8495820645179568 17618528405512 8495820645179568 8495820645179568)) (N (L 5298136284355380230 52465731 5298136284355380230 5298136284355380230) (L 8740172337 12527360031768 8740172337 8740172337) (L 54885 7895892866672698 54885 54885) (L 33481405113 34411153468 33481405113 33481405113)) (N (L 25144153739 27431573550 25144153739 25144153739) (L 5912387943877871624 17337742325784 5912387943877871624 5912387943877871624) (L 6489131342348980264 15972884860936 6489131342348980264 6489131342348980264) (lf 200969))) (N (N (L 27022135943 215373 27022135943 27022135943) (L 7664848407 62971934 7664848407 7664848407) (L 30253882057 7471891276133416 30253882057 30253882057) (L 6597710796861000750 14525359225912 6597710796861000750 6597710796861000750)) (N (L 3361483273 215971 3361483273 3361483273) (L 5660817894048293930 26893914176 5660817894048293930 5660817894048293930) (L 56994505 17070110579758 56994505 56994505) (L 16807945813 6203878945082404 16807945813 16807945813)) (N (L 7661178405 62971939 7661178405 7661178405) (L 36419 8737289582694424 36419 36419) (L 8530729332999330 7473268886903872 8530729332999330 8530729332999330) (L 65922747 17623922301032 65922747 65922747)) (N (L 16241464267940 15418975371328 16241464267940 16241464267940) (L 8177644761352328 33868019742 8177644761352328 8177644761352328) (L 33483510473 16385203297294 33483510473 33483510473) (lf 210207))))) (N (N (N (N (L 5639 220447 5639 5639) (L 8468586023 25812597824 8468586023 8468586023) (L 28088907 26862443550 28088907 28088907) (L 8742248285587624 29976715284 8742248285587624 8742248285587624)) (N (L 13764332424324 216399 13764332424324 13764332424324) (L 5588619561984091174 44063784 5588619561984091174 5588619561984091174) (L 15421268400328 8738940997632040 15421268400328 15421268400328) (L 32275027174 16385214307384 32275027174 32275027174)) (N (L 9857679021583368 211325 9857679021583368 9857679021583368) (L 33738815147 32262643776 33738815147 33738815147) (L 59093657 17072526508078 59093657 59093657) (L 13097123365570644 17623367602212 13097123365570644 13097123365570644)) (N (L 14105727527 65073219 14105727527 14105727527) (L 100933 23125359640 100933 100933) (L 27576869 8880507415730248 27576869 27576869) (lf 16809519677))) (N (N (L 99987 208171 99987 99987) (L 90673 15421668114516 90673 90673) (L 28105348805 24460684318 28105348805 28105348805) (L 65920747 16247770109988 65920747 65920747)) (N (L 105099 207763 105099 105099) (L 8668436978558102 50419776 8668436978558102 8668436978558102) (L 6128138514200037396 14593001826358 6128138514200037396 6128138514200037396) (L 12955629021876304 16247776925758 12955629021876304 12955629021876304)) (N (L 98969 39880216 98969 98969) (L 17062723131 33339535436 17062723131 17062723131) (L 108235 13218600222774 108235 108235) (L 126583 17616122962992 126583 126583)) (N (L 22726658697 45106718 22726658697 22726658697) (L 8036632797480068 7190414149841944 8036632797480068 8036632797480068) (L 60132005 8883531609600076 60132005 60132005) (lf 6885977045520137278))) (N (N (L 3936775 210235 3936775 3936775) (L 16518490708136 39861272 16518490708136 16518490708136) (L 28105870991 17344184225822 28105870991 28105870991) (L 32408721101 15349183967274 32408721101 32408721101)) (N (L 54075018 207209 54075018 54075018) (L 10985779033828392 55617582 10985779033828392 10985779033828392) (L 111315 32257408112 111315 111315) (L 32408720081 6203737748031496 32408720081 32408720081)) (N (L 20079518696452 51211318 20079518696452 20079518696452) (L 17062190623 33881651296 17062190623 17062190623) (L 114383 7261199774810170 114383 114383) (L 16271069753 7331430812122168 16271069753 16271069753)) (N (L 31321313929 51182622 31321313929 31321313929) (L 14114132551 7895888303269912 14114132551 14114132551) (L 64868007 15343537888264 64868007 64868007) (lf 199939))) (N (N (L 6977933276680327 202053 6977933276680327 6977933276680327) (L 64320179 44060702 64320179 64320179) (L 15192072783 12804386479144 15192072783 15192072783) (L 8882986311850156 15972895346736 8882986311850156 8882986311850156)) (N (L 14430743 210291 14430743 14430743) (L 33470902953 47774774 33470902953 33470902953) (L 25473621 15418957791278 25473621 25473621) (L 31254067 6697144399978510 31254067 31254067)) (N (L 24606232199 54041635 24606232199 24606232199) (L 50691769 15413589064728 50691769 50691769) (L 118501 8742241948459066 118501 118501) (L 9024343482937528 34423760956 9024343482937528 9024343482937528)) (N (L 16105366963338 51182638 16105366963338 16105366963338) (L 31327621829 13766462820382 31327621829 31327621829) (L 32407670473 15346760698894 32407670473 32407670473) (lf 206095)))) (N (N (N (L 69253 204069 69253 69253) (L 14914708015 14595415386184 14914708015 14914708015) (L 61710027 30089960478 61710027 61710027) (L 8742248285049000 31197024276 8742248285049000 8742248285049000)) (N (L 13766483841668 214357 13766483841668 13766483841668) (L 25684176563 26887622696 25684176563 25684176563) (L 16522794080456 7895065817026600 16522794080456 16522794080456) (L 32139496654 28374507580 32139496654 32139496654)) (N (L 56980121 219517 56980121 56980121) (L 33604335274 27432884296 33604335274 33604335274) (L 47699 32245342254 47699 47699) (L 34021435093 6486041387098150 34021435093 34021435093)) (N (L 7663276581 66160252 7663276581 7663276581) (L 5840189336398889988 13764315339800 5840189336398889988 5840189336398889988) (L 30722629 8740319682144328 30722629 30722629) (lf 13378667731269692))) (N (N (L 9703941 208177 9703941 9703941) (L 20899323730984 17345813477460 20899323730984 20899323730984) (L 62235341 15418152481822 62235341 62235341) (L 61707947 15348109172774 61707947 61707947)) (N (L 27425576068 217441 27425576068 27425576068) (L 94777 55662676 94777 94777) (L 32805858002 17067439878202 32805858002 32805858002) (L 12955628752379952 34418293822 12955628752379952 12955628752379952)) (N (L 18979 99870 18979 18979) (L 8740691487 30118821966 8740691487 8740691487) (L 25475669 14043233949750 25475669 25475669) (L 31254071 13080339183664 31254071 31254071)) (N (L 31319216807 24470383646 31319216807 31319216807) (L 27041351 12802256827416 27041351 27041351) (L 31248999 17344990083150 31248999 31248999) (lf 34560402145))) (N (N (L 10231303 203069 10231303 10231303) (L 10774259140674578 24467500056 10774259140674578 10774259140674578) (L 32132404879 17344721098782 32132404879 32132404879) (L 34020383461 15352405205034 34020383461 34020383461)) (N (L 6040083 203117 6040083 6040083) (L 65368759 66123822 65368759 65368759) (L 111255 15417615608878 111255 111255) (L 32408707761 17614501858312 32408707761 32408707761)) (N (L 60117669 51213370 60117669 60117669) (L 50429626 62979184 50429626 50429626) (L 24202299619408 7895068232945722 24202299619408 24202299619408) (L 13237654827085880 7331843128985656 13237654827085880 13237654827085880)) (N (L 8175441434724488 26216561704 8175441434724488 8175441434724488) (L 10890807817 8741137873420312 10890807817 10890807817) (L 15194181193 15347295998984 15194181193 15194181193) (lf 205711))) (N (N (L 9808654857 197959 9808654857 9808654857) (L 32797451428 48788510 32797451428 32797451428) (L 15192072777 22581632040 15192072777 15192072777) (L 17075330639 34418286640 17075330639 17075330639)) (N (L 40185491 202101 40185491 40185491) (L 8471737907 27697650746 8471737907 8471737907) (L 25473609 14595394670638 25473609 25473609) (L 65923827 22027454484 65923827 65923827)) (N (L 12529537205382 55658068 12529537205382 12529537205382) (L 67470015 6415121007530008 67470015 67470015) (L 120551 8880231464079424 120551 120551) (L 32831035 17620154753092 32831035 32831035)) (N (L 45438629 13219146793018 45438629 45438629) (L 31329723081 45112350 31329723081 31329723081) (L 31333388969 15349176627214 31333388969 31333388969) (lf 206101)))) (N (N (N (L 99973 200999 99973 99973) (L 14910510631 17069324955720 14910510631 14910510631) (L 14649955909 33053726 14649955909 14649955909) (L 28628555 15346766466084 28628555 28628555)) (N (L 19682827 210263 19682827 19682827) (L 33201943223 30108860456 33201943223 33201943223) (L 42515 14178793856040 42515 42515) (L 15195757105 32804497468 15195757105 15195757105)) (N (L 8140299 213375 8140299 8140299) (L 21732014455354 32264740936 21732014455354 21732014455354) (L 63059 8457055581008950 63059 63059) (L 34022484693 34403285030 34022484693 34022484693)) (N (L 14107824677 99966 14107824677 14107824677) (L 30791799493 6556820569615384 30791799493 30791799493) (L 64344805 15420039413832 64344805 64344805) (lf 34426189036))) (N (N (L 18106885 207155 18106885 18106885) (L 25950509737 17072546181216 25950509737 25950509737) (L 14919441935 24997557278 14919441935 14919441935) (L 16805844557 15349988228134 16805844557 16805844557)) (N (L 10611334663 197987 10611334663 10611334663) (L 7664849433 66148476 7664849433 7664849433) (L 45591 15421662085204 45591 45591) (L 32409246385 16386432490600 32409246385 32409246385)) (N (L 84643 88227 84643 84643) (L 8471211551 54066254 8471211551 8471211551) (L 32815701 8741141899952182 32815701 32815701) (L 65400563 17623907620912 65400563 65400563)) (N (L 24876765861 26222821406 24876765861 24876765861) (L 60658375 7472851201331224 60658375 60658375) (L 29150759 8883532683341908 29150759 29150759) (lf 17694793523424))) (N (N (L 39654023 211265 39654023 39654023) (L 48064147 27420301336 48064147 48064147) (L 8389164252630158 17072526508062 8389164252630158 8389164252630158) (L 34020383405 16797527500842 34020383405 34020383405)) (N (L 28232461459 197999 28232461459 28232461459) (L 33468804777 26891292726 33468804777 33468804777) (L 114375 13219120837678 114375 114375) (L 34557239985 34395420680 34557239985 34557239985)) (N (L 85543 51216448 85543 85543) (L 8740698681 11565283687448 8740698681 8740698681) (L 67486417 14043770820666 67486417 67486417) (L 34559355625 17624178154552 34559355625 34559355625)) (N (L 10492234943714850 25812566062 10492234943714850 10492234943714850) (L 5912387943877872708 16513108598808 5912387943877872708 5912387943877872708) (L 15194165801 29966235656 15194165801 15194165801) (lf 209815))) (N (N (L 9293627408781828 216393 9293627408781828 9293627408781828) (L 93751 54041630 93751 93751) (L 30253883081 8738253802859560 30253883081 30253883081) (L 17074804271 16385212734514 17074804271 17074804271)) (N (L 48049799 211321 48049799 48049799) (L 16524801579 33334816826 16524801579 16524801579) (L 23368217 17069842143278 23368217 23368217) (L 8813030826419378 34420609044 8813030826419378 8813030826419378)) (N (L 15829951136902 58803808 15829951136902 15829951136902) (L 17618139967664 7189177199251480 17618139967664 17618139967664) (L 120515 8458293873776704 120515 120515) (L 66451187 17623379136592 66451187 66451187)) (N (L 31856089765 14044996081728 31856089765 31856089765) (L 8177645701663940 30109909022 8177645701663940 8177645701663940) (L 33481411273 15352397864974 33481411273 33481411273) (lf 217369)))) (N (N (N (L 99975 197931 99975 99975) (L 8468057615 16520106008652 8468057615 8468057615) (L 11688643994620996 14180660309022 11688643994620996 11688643994620996) (L 62773995 29973575716 62773995 62773995)) (N (L 44899979 212315 44899979 44899979) (L 25683644055 44104744 25683644055 25683644055) (L 108179 26888671278 108179 108179) (L 15195230801 67223100 15195230801 15195230801)) (N (L 10069198377858070 221567 10069198377858070 10069198377858070) (L 97855 27702369356 97855 97855) (L 63003 7190830493237302 63003 63003) (L 66448101 34404333610 66448101 66448101)) (N (L 14105727497 16518886776856 14105727497 14105727497) (L 8036632798268098 8738251655375896 8036632798268098 8036632798268098) (L 62245573 8459669873934412 62245573 62245573) (lf 13449173917031518))) (N (N (L 84613 219447 84613 84613) (L 25816291496 17349571573872 25816291496 25816291496) (L 6020685853485730830 25802866718 6020685853485730830 6020685853485730830) (L 12814822679300172 16385209588774 12814822679300172 12814822679300172)) (N (L 4866635143709463558 209251 4866635143709463558 4866635143709463558) (L 16257413673 50364462 16257413673 16257413673) (L 60999 16522784333920 60999 60999) (L 34557255377 34422242926 34557255377 34557255377)) (N (L 84517 99886 84517 84517) (L 17062196767 33878505556 17062196767 17062196767) (L 48719 17066890948662 48719 48719) (L 64868023 17623371272242 64868023 64868023)) (N (L 31317117577 32263430174 31317117577 31317117577) (L 8106588688450694 7895338547451928 8106588688450694 8106588688450694) (L 64869095 17347406002272 64869095 64869095) (lf 17694254547136))) (N (N (L 43851399 220481 43851399 43851399) (L 32664022707 32252157976 32664022707 32664022707) (L 13040393805 17349552955422 13040393805 13040393805) (L 34019318445 15349185540144 34019318445 34019318445)) (N (L 18977855382532 211313 18977855382532 18977855382532) (L 65372857 30112530486 65372857 65372857) (L 102039 17067426214958 102039 102039) (L 9023792654426288 17620139024392 9023792654426288 9023792654426288)) (N (L 5299825684777029154 52528712 5299825684777029154 5299825684777029154) (L 21998972991544 12802238987288 21998972991544 21998972991544) (L 54887 8459667458015290 54887 54887) (L 9024343486091480 34414305340 9024343486091480 9024343486091480)) (N (L 31590275755 28505319470 31590275755 31590275755) (L 28104298181 22560657438 28104298181 28104298181) (L 6489412817325690920 16385201724424 6489412817325690920 6489412817325690920) (lf 201993))) (N (N (L 22722974341 216397 22722974341 22722974341) (L 15986880039 65073182 15986880039 15986880039) (L 32401365705 7894103744345128 32401365705 32401365705) (L 6597218146260130862 15349992946744 6597218146260130862 6597218146260130862)) (N (L 7656975893 219513 7656975893 7656975893) (L 5660817894048293914 27430787136 5660817894048293914 5660817894048293914) (L 65385173 17344989535278 65385173 65385173) (L 16808995429 8174203796737060 16808995429 16808995429)) (N (L 5513169417 62998128 5513169417 5513169417) (L 38467 12804947997720 38467 38467) (L 117349 14182015081536 117349 117349) (L 65918651 17624190737512 65918651 65918651)) (N (L 6589011495 15419385626688 6589011495 6589011495) (L 8177645701663880 45153310 8177645701663880 8177645701663880) (L 33483510441 16797520160782 33483510441 33483510441) (lf 213279))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (packedGroup 6 0x86cc93a29661af2e18c1186adf120144f272f28f263bb8f29869ce763b161a33b6a0fd867c9022ac4f272f88afa3228ef23c9617f3b6a17e7c5614b42b90ba48a91663fe9162852823d866c64e2a09152458922a459908e48990ba1808f4610286c1865e0fa072916a08f900f430900d864c51241ed1fa41e618f456a18b47e8fe9861cc727c1618339c8e6e2be60cb1af8eea08c90ae48aa0c985fdf3e83f60b782d823d85ed2164848f1d85dcef63ca617342b90ba48a91663fe916208f8a2a2a6616f48a907614460af82b9225477d1ea477612f84b8ff9847c892344500b402a11e1b049571c9895585ac9322576167076a0e1858ca6629e90ae454920e1b08a9e3518f1d857c932255615b4599161855c59e3b161537d28209047c1ca838411b046801e047614f15986c580acb7a2caa029852c96e2a661473868e362be614311586c584fc4aa185613b3b786263c6613712a861984ccce23d1612b2a0a12984bd22a45460cb2a0a0c984aca9a454922a832cffa489a0c983bca8283b4fe727689223f95fcb7f284d9420d0c242061277c686be848d162847d16642e60cf2848bfa3b3511b8339119846ceda7c6a0fe845d152844d22a489610f32a8f2d842c4aa167854d841ca82399865a3d061034549f1983fca82399868a3d060fb2798a9983dcf42489a0f348a90ae1af60ef299a0aa834921225a92164558a9983ac76a1ff60e74859211838ca86192823208f60df4469216439511f47e911d836c9222738952835df767c660d32a08eda82a8f42484a0cf485922d3f9c952082911a4858fe5832c23e2618f41831cf1a2a69f737dc9211830c4aa1534e2b3858e2a2be60bf459900982ed16245991fd82dc6be82ccffa82bd22a42b60ab3b68f190a2c06e0a260a727e8959828c726256609f16089f2083609b04d9fad2e3cb922e389c5825cc563434ed309c8b923b460932bc8ade02c82e5823d1fe3fcd1663fc608b4189011821cb2a303428f2ca8cc9002c25e125800a0a351ab46a9015815c4f62dba05540fcb8640f608314e869581fca12271607b270822581dc27a14e8b860d782e181cc5da18a606f30d843a04983b1410cb860d79ffd40ac09e10a825e40a82c22ad8abe0a1a04e819502b097902a40b9206482901241082862aea06581ac18202e89c5428d1b64286067049842a0ec606336086da122605f3f691b6407605b2848c063b2605709782fa11082bd814c13e0f1604f7f19011435d14e435604b40c9011811c25e0a360432158a59214c85229646cb1b2848980dcd2680d603f1dc805180ec6f6251871d80cc406049a0317c3cc367c360373098c7980cc25e0ea602f27e89c580acd6230460272c68c793b4c0ca0ba4ec33b0899a3b46023416918b47a918940fc0be0bb4f8b2de8c3e3588d0d18ed03e3e2909a18e601f4118f967ea5fdf7f7903d3e1cf860064f8f3e38019806cb423316017477a01347a919d476d1da4829185803dff2334474f1c088621d351e71bd8b1e2518721418d2064184ff70838fb33ec8ff53e9ce0e06f8fa6479600b41a91ea41160071c0874d468c0ca2714f9f4688f9e4288639478d0d246d91e1800d1aa4665fff02f82e546ad20a4154faf3eb91a940cd20640a4f973e5903145fcaca3eb917d7fecc320eb5ff73309ff33108c462965fef40a92064145feb2be80520b68afa0148e7e07b85557f9d20a4105fc30d1826e7f982aa2b38ad27f05fe700780220b98ade0f15fe34189fdf3e2909a18a5fdb31283c57f5c1a61255fd37f190993f7c7020218b4e1d14fa73e98fdd7f3c26e2cd9fcb01f82a97f1d20640f506740b920a4195fc30b980320f15fbf27e895d7eed1ea4335fb709b80862d382a9406d1ea4065fb32c680660a343cb31781460f251773e591762b25faf31583c5335d03e4819195333ccce2b48cd57eac266027842a0b0419348a8ff9063c18e00c81917e8dfaa7e888d622e96617eadfa258b88c25885fa715f856a16096dd7bfdefe3a39ead7e8d63e59288ca5875f9f0258b660b05f9b0a884e97e5c1462965f933788b2e39250ef2e28c3e3474c1f47190ed306cc1e2b38c197e3cdae1225d930c382f67645f8b2a288e620588a57d8ca8e7d84c5b31683c57e1c6a27105f833138d09314c622200cefe3be8af91fdc80226587f5313cc523138a597dfc81e2968c4e22c5f7b28582257ddd1562f1d2164464bc32f18ab62f05f7348591557dbc80a20e497b261897a3d05f6b2a3876a20588e22295f672a288ee7d8c76a22b5f5f1da8a8a23b88a57d6ca8a23e8ab17d5cef63cc5f532058865346cc560f34d173468ade3455f4f2a189f20728582091820e7d2cffa48a8fe17d1ca8608c8eea0909f433d09f3f402916648e5f3b0f18c5a3178a597cdcc3231e5f332d68c3633f5f2f3258cb62be5f2b3268cba2be5f2727c85763a65f231959f157c7c5c20895f1b29e89ce2978a997c5c1da08f5f1304e8a597c3c26610d85e20eb5f0b0978289) (packedGroup 6 0x2028871836c7963a760b712a8545819cce21a18f4980dccde21c5ffb3b6a1317f5cb321cf5fb33f784e93e3c05a06c80e23e38fb97e7c76a1fb5f7f01e895902dc0b62715f4707a80517cec56e8875d9329fa2d93c9cf523c9522b29ea171485ca7a852520b09d9f39481c23282d51fb08ca27d47dce6688951eb297a0d9474ca8e7df51cf19f9f450a2cb260a251c72c0a03546ec26281951b70c29d9146bc26a7f5519b0c69f9d464c2667fe517b0979fb1459ca027c742432a182410aec2620ae4aa329e8aa1129c26a129449f09a849d126c26a12644a309a84a1125c26a12542c309882c10b2c2620b242bf09882bd0ecc2660ec43ab09983a90edc2660ed43af09983ad1c6c6f61c6471f1bd871d1c8c6f61c84287097828521dca7e21d49532488951252c9222524a9f29e8a9d3d0ca823d0424b2a1824908eca8608e42472a182453d1ca823d14f3f2a08f3d3d3ca823d3488329f888121fca7e21f487329f887121eca7e21e4283097828144dd16644d4fab4598fa93e4d1ea3e44fd747a8fd53efd1ea3ef513f482913d3e3d20a3e350cb48290c9405d20a4055173482919943fd1c643f498b47e898945bd1fa47d51474859145437d21643750f748590f5375d22a375513348a9131423d22a42350ab42a91b9453d0aa46450db42a90d93f3d14e3f34fc34538fc1422d1b64224fdb46d8fd92b2d2062b2476748187653e1d2063e1514b48191ad375d1ce37551474748dd52b2d16e2b2514345e8ac944fd1722b24a434528a4144ed14229051374518a4144cd13a29050df44f8a41262d1322624fab44d89891d9d0de1d9401b3ea80193e6cf9a0064f933e480198bbce52885ceea08ca2150b1c2620b162eb076823f2a1823d2a5ca7a2a5495727e89553d2ca823d25f273959f257c8ca867c86287286a285829c93282951e701a91e540fc27240f606f099a06d814c2768145fff09c9ffd826c2768264c5b09d8c59346c276346473f1c0873d1d2c7021d24def24e8ded06bc93e06b42ab09b82a90bac2720ba42ef09c82ed0f0c2760f04ab32a28ab10b9c2720b942e309c82e10b7c2720b7496324c8961256c93225648271c288251d0c7021d047471c08745229ca8e229477f1c1877d0f3c2760f343c709d83c522aca8e22a48a32a388a122bca8e22b48b32a388b1131c27a131504309c90410f2c2760f25fc30f49fc17d6ca067d662e72848bfa3b24f2738c8f263b0495f27f893225762e312a84e18b7c76e27162db08e8a3a21d495f38e895d3fdc9e67c68ff645a62d73d48e323af8f2a8b0a2a18b4e1d63a662c724ca2c58b3c07204262cb2cb8e4a2b88c0d8b1cdf225762c33278e3e3cd62bf2a3876a271619f034870e1fc60131f289c5433e0124335103459910183ed12648751632a2a19d3faca7a83e9162456916647e91fe3faa26f27c85860378bb289b4a9b29e8a9982dc1ca82d62bb20588e621962b747c8e918acca86072823d8abce323b162ab82b86c58a9d0ae1b062a33bc8eee2be50eb47e90e9322cc9e322629f27b820d8a6c0de554626f89b820d322cc8a2be61f72a08eea87d62973a791ee489d22a2a092263d0506b47a90698a4e0ba3a7615739d8e32855628f3ba8a8219c8e663d0612b84aa28b25b896a7d0628739d85b23b3628338c85ca3b0627f2788eea19fa12989ec57289dce563a76273280a255253c92225361f32a1a1f189bc9863a7626b15f86c5899c7127b862631d587b53fecffa48a91ee3a7623727fa235897c56211686c5896c26e137622b1c487ad880c666394857e2a181ca27ca22a8804fa3006914e3e861972a1a195895ce4285a5faf09d9fad894c1ca0825f172a1868a7c551274599125442d22a442624f3bd8e323ca624b1169565890ca82394a2417f6c2767f662473d7a1c9889c68688962433388d5a3d2a11246f623724ca235255c93225560a324ca0a1470d1c6470623f26789c23b14ebf39c8bca3af623b11486621b1623738b895d88cd0ae1b1622f3d4a10d88ad22a42b91ee3f886c63a7833e08362270ac8519888c8f27d8621f07385160c6820d82dcede394a215484ca8682d454b152921182cc64a07286be82ca0e1886e0e642c621719f9f432a09f41884e1e23a660f72a0a0f5883c9be26e854d882c81629662073bda13586fca7a2998eda86f62033fe922608f8a3e3d05fcb7f284e22d284d9152d21647c454715189c21525f437d0823d87fc922380895187ec6261af61f7394864e83d61f308fa0b21b161ef224818d87ae0ae1b061e712a859a138619b3baa199878cbc647c61df394a0d1831ca7a2788a668315fbf24c9fbd424d21642461db2488712252507748a9075875e11247b512f48a912e26250c319590c285961d328fa0fd873c932280895d872ca8a2418a062ac60f334d8e9d430cffa189a0f142fd0c242f61c748d910f471910d870ce423ca617f2a1868a85f61bf3d0a1162a661bb27a8ba63a761332a0868e84c61b72a48259)) (q (packedGroup 6 0x4da499938ca2a2899f41937c3be2be5083420923d8fbc9d63808a6e8fb64db7c9a4b7875a28d864ce668649231928dfe641564971da88f21ff648b19581da48a86bd829e47e2a647331cca0a54d4d3521fb64873eb8c7d91bc5a639d998d91ad226454635b2f28ec18b6e12e93562cf32a886582ee29a542601b3808e9976dca122fe87ed661c56e7a659831a38ce2933a2b1655e0e63ff57ef169a1a5006d0da006570f3388f495c2c0fa01457072b290c55c0cc4a8065147553825645156b38f3887d451e49655396b245156ff3ba867a3d056b376d96fe5ac97065fb998666081ca65556b392297025ac970e5c28a5e47ea4a176de486558597b04d83c55fedf1a5fde1d245457f341d8fe15fac8ea22a56ff5bf95655f8c0b28b356ff16f926e49c8f254d4c07a801534f1c28a59451e46a925954e5fc97e245197025c196b25c38a5e929997a5bf51475588a7a76d97ea5fe934e4d497f65ff89222978e028cf8e523b69f1a831a1be4549156456a1122f1a0e645b8f3e2548f163a68e922c58c2616181fe2d6a0ba44b97e61e185de2ee91468d65db75578a5e76da0bb553997b1a4859212a861a13899731368efa65bcb4a39245a3168847a1bb595b8569f19654e2da653e0ba7c657f352594d2925a46a5fc994e553a46e65d996e65e9972299995a929995191bd54e925a46a5fc994e5588a5e559995a76dd5729299549656cf6a16986921bb847a542811a554957255080de1a39db5653d94e53457f3553a4965f885a639d998e65c997e65697f1663cf6a833595b39d85a6297a46e663a0ce656598f3da995b663a4a6656646f39d85a6284869291b8ece83386ee301848191bcf6a55957e391aa46e5fb97fa5f897fe399a4b686f646f91a994f91b997665b994e65e8e661a2a1bd91bd56255ba46e55164d72978a95934e12e7c66497553825692564cf7cf8f49925e4965585957394a49265564bb2f6a2a1925e4ba553a48692597025c38a5e5aca4a69286497553a49692e64cb3d6a24d92ee4ba55864c72e68d59930c19290164bb5579f1a454a11292e64bf19ea3c192ed4d255b95727fe954192dc6865f75957885995592ccc5e05183c5830c99e266869283064af41f907a82fa4ab48c9f15929c23219f8eea84a64a392496fd927ce523a6649b2b483c5925e48a9214bf72f78bf62be648b5579f1a4548192922a4931a4a205921d55e921a101923c4ce186648b53495728fa9549921e11206494d25519f1655c64832ce8c3e2be647f82e9f2591edfc218564773b68e523c58e923498f3d91ccc063b343a3456a18a4549076073820e03484e20e884920ab85158fac2328fa646f846957191ae46a5c089e665b646b27689ce5c16467811a4634369025917cbfe3b0645b2cf87451dfc77e2716303076a301878c94a8788e91915c0aa06264533ea91fd913c1da8688e66912c98a48c517745d909d911d1fe910e15a2a6643f1da88a190eca36210627f45b90ea89f641303c81e29046437202913190cc0821d0642f1d08b51852c756852642b2868bfe1748ecd8caca5e27388d21c4a3298cce332254642702f82ed908cbb289e5f5323a9f51907c99626f8225906ce668c764172fc8af98dbc1568db641328685d2089640f2d3a0057e4c4da7e484e9902d10e457640719b82328ba64032e68e918ffccde21f887a2608a3a08e63fb30f8cc98fdc0b20e563f344392363d263ef88489518fac67e8ac63e7020874583ee0fa3c563e323ca3758f7c84228d8f153e6d0a23e64b970b48e7e2e563db3bda3c58c0c2328c063d702a810d8f4d23207389898f3d10e40163cb8a88a598f1cf2e3ca8a5a2ce8c4633263c33388f458efccaa843a2c2295886602087498edd10a844a3b58eece7a12c8ded8edc8728ecca363cf63af28f8f418eadf1205761d3064a1127c5e1d27c563a727da2558e8c9f62ac639f2bea39b2078d0222863973408af98e4cc262c08bba31f9172461638f3b6a38b3948f3d8c4e0fe8759f25837c7ba837894907ac1ea8c4638704f9fad823e36a8239f258d5c68a8d5a0fd8e0c0720578032043637f3baa37b3948f41227cc4e227882589dc57689d63771da88a58dcc9fa8954ebf3afa2a23ca636f05380518dac1ce15d820d8d9ce5286f63631d588758d7cbb68d6d13e4615f4707b9f458d5d23a8d4e0be091634f2828f662ac634b2828f562ac6347020a0062cf8b463cc634337c8f318cfca5e380a33b7c69f777dd89498cde1162a663332f191562a6632f25f87b18cac94e2f1a3274558a9544dd13648e6323394a31f3b68f418c6c0d21ec63172e68ec98c4c4ae06b630f2d187458c2e1e2252630720588a18c0ceea19b9f4146adf0a46a84698bfca5e3808a967dd89517ecdfb225851433e891418bec79644b62f72cc874589fe27e3a4622737c9f2585cd16e85ca2261c38df225862f33e18fd18b6ce027c9627f25f87ad889cba63a8621f3bd861985cd0ea45b8ba61eb897e3a7614b) (packedGroup 6 0x30c8b1a0a190127f183ae978843271f90426fe66632a3a66199acf960b0666335e8d157fbcb6e0b05c4f2a38d623455c476449c4670c8a8e713a66a0639fee6f2846e568840670d5fef70c8a8e0639bca56884327109f867f4e6661a75c4f6449c467139c322a3824e70f818e7f49bca999869e71085e210c9579713ca8a71382597f4ca4a7e186a21879831713dc3e1aa9c322a3818e6f281267fb9c367138406176862a7f483a97fbc6ea7155c4f2a3818e6f29c36101957a1789c421b79c55711d9120f59c360f99c4e04d8a8e998a66e7148d2e7119c2e1058b6e99c9bca065808a7fb6673027a619711e66e71483d670da6326f284220f99c4e34b8a8e562959621b9c463689c55998c3d60f9a66298c9bca9979c4a7148b5a70d84227138c262c08d422a38a8a1199596416905636e918a45c8bba31f878220a890d997ca8e99766630f99c4e0f59c367128d422a3a66270b9c4a9879c35997cc56997666f2a38c562de8d1d99aca8e5f6992e6378172998c18e6f259130f79911991c5921555cdb04f8d1932cca8e2a2952654ba6462338cb254c59130fd83ea9989cd273099120a48a4a99a84d23cc9cda3c4953999adcc2292862272d85ea54566630a4a66299a94ce54fa66e544a67239491ce545a667292a66599cc29299b951254f94ce0568a8e29289b22a2899254d9522991859e298a67224389162fe8eca134a4a6188951599cca8e0639bed99bd53e5338a8e076868a0919006064910e454815a54995229918a622028a96259887599ac2922a2952d935c9ce935666712a8621998d9120a4a659997cb8a347665b101950d644d912990664f134854d644e64e72483f60a4824e6449c8e1ae9519644dc927298a4a13284d6166862272b8f321a68f1272586b2644664f0fd9ca60a482a22a38a8a702815a09686aa9919c9e245890e34887829939b9e016a6526f4808e11aa6570388fbe41666532a3818d993ca8a2a3890e1e08916348810a98987e602280b202a9c9a7289c5a6f48b162d984120b08bba992d14e40e66472a38a8a54b952622f9521990c3de0fa9c8998fca8e3488d1598ecb8a7ff66332a3a63198dca8e100841a72a9bfa98cc13e98bc0be065450f1439d0a72f832670e662b2868ecd143c50e733832e70d450f0c7833a712450b143898614260530179f09312cc4a0f6a051847cc3e2e28d6a84766271f48fdd988cc36102846692883b1987c09e2d9a61b1049fef1199fee0b066172ad8abe31f661303890da3f1660f3d6a2ad981ccf23d15b431d588c621d5b2b9819b4223688d66ca660b30f8cc1981c8da2379b0d980c9fe38ba15d97fcd061dd88a197ec81623a8ca21cd886597dc7da2cc807a1d265f327788c62a5658f277a58d92fc9de2a863b727787562318cf22a8a3b6454640b3baa4bd84bc9662608a9684b823d89fc9ea2e9a27d21cc8ce337a5f23cf896a25f8a96902887197cd23648e910e85688722598a9597bc9de237a46997ac1360f365e72fc8ec97dbc07a2cc87da1d15dfb3128b420f88cc9647cbaa2e9991d765cb3e2d18f35763c8d27db5d8b76383260c3833e7625d8f76383320c09d95763ddfa76365e310983ad977cd6282165db0939145975c29e38f84dd974d46e2e99425973c85e245544b2d082a9232c8ca512942a2369415512c8de234943d232d46a50988ca51262db273a2d98a4c5728a465cb298a291971c8e62ac65c303c805177ec31a77e62932788baa8a48a99909cb8a9094e832df8e8196fd4be23694ad96ec9e22a665b721ea5b32888a9596bca622a565ab29888da2a565a7243a5a3371889236d659f2b98aee344659b1a0817209164e30768e56278868a938a5975fd8a998bcc05a8ac824628c822e08a808e26281be1bea2f18b1d16e8b16593098826a145658f2998a95962cfda06f658727c82098b1e2c67c9658345b90f995fceda3a6a1d63cf657b208805195dce822df87fd828c9fa828657327e87fd95bc1ae014656b0208959959c13206265632798a998c9cbba45390257dbc7122979f6e43da325957ceea91a655b26789be1fe64d3934a2e9653d94e7c965573d8a10d954ce6686f6333297a331953ce66144654b9188719951e05218765432ee80e294fcfc2463653b224891594dc80a21e653332b8f2d80dc8d6202875680d652f27589ea5db6213380a21194acc723b78f1d884e21225265272098a595acd6b209261530729f416a0c1da854a2e9664ce563949a8160ce526664868e19e9831664d80219f9991949e52219c868a60165231a0866a1a1986d944c9e2944651f32b83f9946ca262a665178458a95944c9d627c978d2e0cb822df89c56d8ca5e25457935e489e66d8650f0998289942ccaa32b815d91ae46a2a565070348b9a0e665033948e5657364ff0738209760dd7a3c49d81253c71225362d33b6a2d23d064fb3948e565d164f73948e5669c64f31868c5a18564ef3bd8f2e939862193ac12610183a9939c3e67f6649b))) (q (q (packedGroup 6 0x1069c7e7549c2211a8d226fa5c231aa86ba1a885267435bdb04d8a8e9979bda6e684120639b8d6f6cd1a1768c562a38d1e2d58d16348a65e7079bda6f3841a71b86067189c2246b9c05708c4ee1a886aa18a5bdb17684121039be61819bda70882c60048495708c4ee1a886aa11a5c1f2a3a4556fbca8e74a9bae9979c6a104a4566f845ef2a38a8a17b8462348a63e6ef9d766facd423519d6e75a87e62465bb771ea6826fc45ef2a386aa17b9bb67499d2a7458b1a315a65e34786a20a19c6a2d584ee40490320af5bb72a386aa1ae8afe1a897be64bd08a34557bf2a2905a74345ef1aa8a8a1ac8a7617b9bad416c59a0964aff2a29bb217b9cfd2aec2820a180662c69c2117bc216096405706a9c4617b805529dc6b21ad9cf517bc3e62ae8a8e17b8416108841e29d818e6fd8d2e11a4a771aaa6526f89bce6f986ba1a885266f745ef0f98aba17b846634e8d2e75945ef2ae815a2a38a8a4228915015dc4606a8aba11399120fe9bea015901240890327f190d63f08afe4168b2601b85ee29d992e1e79bb621797bd6edca8e7278c3681b83b26fb81220039fee98b9c7564bdbea1c6882a5ef84660388d3a0039c9e60fcc360ec57bf2a38a8a242908b348846529dc0d22a389ae2a289921fc87fa2178d8e24545ef416806e2c98c662ae8a761e09c1e17b4a776fa97be34e908a2178a755efdbea1194a772a38a75422dbea2a38a8a3488d3a2428a777279bb630da06e0ec9bee048a45517bd05a1e0871e1c6892229a9bea2a38a764228c3681b83ae0ec812204b812a1198d3a21090f244c85ee6f8a4566eb508b6e79ca21f9983d416d08a30d9c992bfc05602088622cf87461e097be7078afd015c28201582852bfdbea2cf8082218874664b8c36404901e7f18fda0ec80062bf90595efdbea1e09c1e64b8c3601797be8138281707cb0e34d8b5a8c982855efc7826fa805e0a090224098fc245397be2c39c1b34d9c0b2d68bb96faca8e10284161089c5a6f49b9302fa5655efd7be64bdca21f3983f7278d3a11957bf1e083b200380e1422ca8e726840a81b83b26fa81220039fee98b9c712bfc082218874e1d18942422840a2bf508b6e787da7284aff0ec801606f40572c38b262bf8056017806670688621d1905b6e487da7074abb41690524069fc60a0828600180662ae8b1a70883e6702840a0ec44af2a28f6e16f8f7906ac1aa0f584ad373c09e1119fed12bdc4606aa6764049fc612b8a8e3739c964229d5281b818e6f9508b2a38dd33458d827574dcf1b5858b7f486a106adc466448a8e06a83fa722a66240490327f1858a735a06e6f5813206580be0229c5e10b9fed162ca8e43b9c5e40a9cb106ac4ae71199120f99cd22c68286404906273181aa16297be73786de61497ca81c86a1162c6aa1a8869e13b85da1819cb646b9c0d06ac58a7348b1a0a1901241890327318a8e42286aa1a8869e13b85da1819cb612684962b08dce374801206a822a0b19c5e98c9bd67d0817281c992d422dcd22c6828640790a2731908a5efc5da99e508b18a9cc1162dcc616284ee85486a1162dcd22c682864098fae407908a04d9cc62a38a8a60f980260b981660797be81c85961a7a5ea346980672f86aa3089cd63ba858a1638cde27c8e5231f8c7a29c88be91a583f731983e66a98de81ca67b1a7a1531b79cdd81cc59618184d960fdcd22c682864049062731983e1aa869e176860672d849a1258dce37481aa08a9f4160fdcd22c6828640790a24229cc6730983e81c869e1649cbe162858e394862a3ba8232854583f731a0721a944af7119912292863e12b85da187861a12a83d673083e67348b1a0a1901e428983e99e99aa600866618a667b99e868a568667b730982e196862960fd83e1a1868219497da61f85b672f84f6717a6329979bd61129cd560fca8e99e97c260f984e33c8662735983699ba65e16d839599eca8e1a39a6205c9cb30639bd512bdcb20f584ad7c3c66e67144af72c9c4673083e67348b1a0a19012407903242284ad633c67219f97c112bc13609d83ce3468ade2ba8aee7359f0e717a6326f5844a63384ae00d82ce131983272d85de67144af18f89b226d82ee13b85961539cbe12b86ae162805201c9ba20809c0d7c3ca8e2db84420b0808a02781966f55cb371199122a39cb273083fa722a6624049fc67c39cd63458d6673766630a080667035cb37118a8e998a676404902640c9fc63eb914e99e9cb27c3a06e0639be172ccb1a2a2a67e7288d262d691c62ed8f063a19cb23dd84763db667f99f98ce0e1835e723a056716667f110844a71690426f458cf63398de19f97bd99ee67e7c383f272966770a082860198b1a0fc9c2163dd8f65f1866664066637118a8e998a67699e8d163609cb19a0c09e0b0667b99e84322a38d1611c950d99fc3f2749667b2a38d16360818e70066772a39caa75b9d2a0fc8b0e1789d760a18c324049fc60eb84320639bf9998dc469989caa74a83f21789d76) (packedGroup 6 0xea9c2a72999be6719d2772b982e66a86566765caf665980a1969801665c6661a29995671d5a2671868a55d59c72a3847634599c65685ca72a39806422847655e95a2345867e671d8166088cde66bc6ea75f580766b99c6199980566bc64a193982d12bca8e11d957a5688d1619f98166088cde74a85e272a43ab70a805629299ae1879d2612b9cc67309c8a43b85e2049971a0ea8a767f744af70a99ae7498a4a187805626c89b612b90ee5c6850e15385566eb84d255e85e272b8f120fd9ca55c6cf062a285921678f765c650ef60c982e7c399a912bdc2a3c1805674590ee71b83060bd830e73f9c4275284d67558f127579d4e36284ad43bdc2a66b9c967459d263c1805643b9d5281b9046413906a42a9d7a7558f127579d4e75184ae0fd850d751cd223628d967529d4621b9f3175ec2f275e850e71084ce0c983227059ce675981a617a84ee1255d7b26c89b613584d21539c7543bdd1601582f22a389b226d9c4643b8b8a75382e23c49d56135a64d749dd2610684067255d27731843272259af01599ae0f7850d6eac33a0cf9ba971dc2f27319cfe0c183360ce9cf166bd9ae3c18a8a71d86e63dd5cf37599c6d71dc5be17299d72a2825966bdc2a058805671c850e7118d0a5c69d26737571b164859a16799be5c699ad66fca4a84d571b66f980a676971a48199d566fc62674f59af66b99c660199be880971570acf060158a8a71d86a2162a08216785263dd9c7270a9c8673782f67155c3f70f9cc20bd9c6970adc7616286a28208f062a2859e3dd9c721a784aa17684ee0f69c5673c9d7a70a917a82291ad854dc86715830275c608371d86a21a784aa162a0730f784d97f4c53a75958f72e198f5760ca8e35c8d1571dc6de71d450f1439fd281c9cbe0be832a7605fd314382f28209c3571dc0560bc9c761b39fd2113850e81ca08370e83060cd9c2e7269b9581cc2f20bd831e0c89c667269ba97f4c6ce71da0727f486d670d60731b59cbd7f4c0560be832a1b59d830bc850e7179c9a6e85d6b02c82e5759c2e20b78b8602c9bb9749c2f271582f60c89c866f19d2302c82dd71dca4a71c9c7616484ca18886a573bc30671a5c770159c760fb9c9f0bc9cde74483360ce83066f19d727269c8571ddc720158a4a26c89b671d84d218886a61549d1272786d67375c7301583e20f49c727219c761359cde7449c9f0bc83360ce9bc602c82e62e19d716ebc2f27309cf60cd833a6eb9d22726c0b22e182e571ddd8274f5c7374f9cde0c19d821359d11711dc460fea66e9979c21711ca8e71390ee708dc227119c2e0c99c79711c30e0bd9c49708dc3673383027175bef292a5316fadc2e1059c516f6c08e0385bb7399a30129dca7673086ae72f5b93181869d342db9232cccb21078d0932cccb27315b936fe9d521069cd564bd832061991760b865666a449b4188499644c9de96558f70b9803e2be42db0b6855161bca5e92957cb63d986e5f2867e645586f192864e5f657bf1a28672614508b66b980a19f99d940ac0967fb4eaf19b9a95342c44a1109bd698c9c5d32cc4221059be698c9c6d308ceca3dd4abb19d867a61f45ef0d6846b02c845f2e282e506ad0164158465061c662197864661b405706a805617b9c460178282404903240590566449fc606183e611780d21138a8e2ae8c569978d16347a66e3488b560e6846a1aa8cb23089d5e1a884ee72182c702582c5308cc562a38d1e2d58d16348a66e04d8d1a997805e0a0902645380d226b899235f87fe3088a8e2a2952e54f95265478e528ed4c230f989b226d8c221a88606154859e54d4cb3198865e5f64c237539d4a2c68bb52aec1aa01585ee711805e0a0901240c901641599127f181860f990263eb901e4288a4a74a9d762c68aba11a8d223508d4675b9d6a75f8c223cc84ae13a4c2375d9d2a2a38a8a3ab8f6e3c1862e176a5ea3088c8220a89150ebca4a2a283ad2aec6aa1ac86ba75497be1a8445f2928a8a11784661aa8d2298f9d7e0ebcf7a3df8e323cc4187034844e09783fa40a8aba42283ae713839a0618c3e7138a8e2a284663488d0a2d59bb64668d4a9739c75061c4663488cb22a38132061808a30f8a8a3428b560b09c76217a5390ebdd2a71f80960ae82c213b8abe0eb85da1789d521a686aa117508b2a39b924229d2a6fea03211785da17a85e21aa9cee8209d51422ca8e30f8b8a4228d092aeca8e72a9c4e728919a43b9c5917bc05606a844e711991217b83fa2ae902b9948a8e40a90ee64b9bd20ff9bcd64bc4061049c5940adcaa1019bf92aecaba72a9d2a6efa6526fe902a71f80722a38a8a64b9d6e2c3828640490167f1905680c85da17a85e273b9d5214e869a1aa84623488d4a9739d6964bc0b20da81121f98cb275a4abb2a39c4e2ae9ca264b818e6fc592f7138a8e40a90ee71e4abb2c3828640590562a3992d17bc3e601581aa7118a8e2a281362ae9012407901640c9062428905617b9bee6f69bbe75d9c1e6fe8412)) (q (packedGroup 6 0x2aecaba16699d52aec9b226d85561549b92162450f015827e113850e2ae859a16499d52aec05609f844e2ae9c3e711850e0ea8f9e0bd9c7e2bf86a271b86b24164aff09f80562ae8f9e0bd844e7119c7e70f850e0ea86aa2bf905b2929c6e10790ee176861a18b84ce4279c82701901a2c880668114f9f015827e2ae844e70f9c4614383aa2929bea70b8f9e2bf9c4243b82ca18684ce1b98f293e7c6a27009f852bfc44e1b3850d2aec2f22ae82e20b78b8602c8afe7128cb30cf9b952bfc2f20c983227594abb113850e0bc859214999be1b69c420c983223e7427f09f8afe16283de09f8afe1628aba6e484d9125c496822a0452bfcafe2ae827e01582f226c89b666f8cb215586da73f9c420cb832a3e7dd4a7269bb12bfcaba09f805629286a22bf8cb23e786da0f5861d3e7c2f273f9c420be832e0ca9cf132cc3ea2bfcaba09f8056730850e0f79bf52aec27e0158a4a2ae9cc22bf86a27319bf61b6861a1329c467358cb272b99164224aff09f8aba0ea80562928a8a1678afe3df8f763488cae3cc9cd21359c4670d9c0e7358b1a45e8c264098fae31e4aff09f9cde2aec3aa0158a8e2928aba3458d6e35e8d823cb8afe1a8858a14983d28544aff2a2905a2a3818e15782f229284ae2bf86da3e7861a6fc9bce13283026f24aff7529c6e0c68afd3e7dca60b24abb2a3818e3e79bfa2ae9d521b69ca666f9d252aecf9e2ae91c63699d6e01586a216285260f49c7e0c09c51471dd7e3e7ca4a3e783d6162861e1b69d5d3e7ca8e2ae818e34883aa3668da60f58a4a162861e1b69d4e7259d4a6f98b027cd8dd3335a06d2aec0560bc84891b6c1866018aba42244af2e282e10b2da2660a868a669427f09f86e21b99cdd09fc27e73086ea74f427f99486aa0ea80560bc82ca09f9bd61439cbe12b9cd63749cce0d09ba202c82de1b69c8a0f89cd23e791c5374c27e12b9cd6015850e9949bd60b286aa0ea82f22e182e299086db81b904a428862e17885ea731853a72d44af09f9cbe9949bd60b283aa01582f22a38d169978b8a72282e20b9a66602c9ba20d09cce7609bee1bb853a72d85ea6ac99c205c986909fc2ca9948a8e11d8d1609f84ae0fa9c5112be6520b2827e01583aa0f586aa0fa84ad18ec6ea3cb44af70c863a1b6427f01583aa0f58a8e11d8d161aa82f209f86da374971a605832e0ca9ca2759843a99984ae55e9d4a17a9fd273a5817723863b18ea06d5c6c0562a384763458dd20bc8b860b882e699980b25c6832a723843a12b957a73f85ea81d9ce15c6db9e10e84ae55e9bb217aa0766e94dd30bc9d0e0cb832a75b8d0b7269bbd1b6c2f26f79bca0cb832a6fc9c9a6e342cb99483aa0158a8e0b2847634586da37483d25c68d09374c0562a3847634586da0ea8dd25c6ca8e26c8a8a26d89925689596337981667d99fe98399fa938999a1b58555374c6aa6fe9c7e72a8d0a0fb9d7630c91ba41290a218b85e21b59d511b6c6da3749bfa71f842a72a4dd3374844610b9bd1374dbce10e9c591b6c3d23428dd26f3844a71b86da7214dd31119bde0be9bc9342dc7e74382fa71442cb99480566f59cbe717831673382ca111842a735a66e72242cb72f8056717831673383aa2a382ca7358d167609bee56742cb9949bd6717809e72f805614386aa0ea8b6e0b2a06e0f79c890b2d0464128f9642882ca18b84ee13d85da1a99cc51b4c9b226da6450eacd0a37483aa0159be27309bae1b49b9a7459c1e71c97196ebdcc26eb9cee73d46d33749cc20ea9be201582f21649c1e1b49c3e724c0be0b75c1f0158a4a7459c7243b861a18783ba132a6327078eb171cc40e1009c6a98c9c91342cdd20ea80562928d0a6ff9cb29949bce0c182f66f79bca16484ca1b49be6186840e43b46d3132859229286d21a99c721885cb337483aa9949bd56ffca8e72c82f29949bfe6fc8b860b882e616480b26f783366e35bff0bc833a0cf9bde6e385927485bab6ff9baa6ee5c2b6ec833e7525c031ac840e4225bff0cf83367425bf77318a4a722861e17898076fd818706198056fdd08a614868e6a55b9b3748f0601589b22a289b61a8869e1629b920eea63270785521678f7671c99af3ac9c5e6e882fe70d4eb33ac82f60c29b953acdb9a0c89c2d342cdd20ea8a8e0638d0a1a8858a6e483aa2a3818e3c18a8a7008f76167a071342dbd66f986b23ac908a1038d0a9979bcd422d9da42299be72b4eb36f98a4a6f4861e1009089374c3aa3c180560bc8a8e26c8a8a26d8dd211d818e6f883f26fd8f126ff9c023dd8da63ac9bf26f783420cb83166e39bca6f380b20f484d20b7858a1534dd30ea80560bc848a2a3818e1ba9c010eadc2a0ea99ae37486ea7574dd33749c2a66b9d160ea8a4a0f5861e55e862655f4dd370a99ae0ea8a8e0f59c9610e8dd275459c73098c7d66bc3aa70a8a8e671844a729847634599ad729dca6198867a1a3868661499be60d5ca7729987e061865266f984d729ca8e19781726bf59c7) (packedGroup 6 0x42d92023d2a0f21b15b8f3b6866684a509717f9096424a0be48b9b8d466c8ae22a877a95e429f12a829e4665bd724ca02d25dc1922a18ede838823225d91316f4ca5a227c1422275bcf1c089596f2c62694a5bc738c8f356efc9e6276944d6eed22e6ece0e63c55baf19fa3216eace027c05ba71c099bd6e8cf022964eb73808eb56e7ca8e6755b9b34388b16e5c3720aa53434d08ba64ce53cf3398cde4f35b939749469669dd8a66991b677f83227665b8f08c9ab319f9a273d099ff261823d67ee5ea0fe59f73bd8f2d675c70a24d8ef6296543b23a99c1506c8b666699c250e88be234941950ed43a2319415670c7021c2a2cd66fca0225659af32b8f35669dd8a7689e020bf9e21666c7021c19db565dca1a85559630dd9fcd645ca1a24d870639d81e627158338b6823d605c6d218857cb51194361c494655efc582961519b15182d245ec8021864f9f0a484dd3adca6e83e895117ec8f27e745f717e8a3e17d4eb32f6a415368c9e28bf4abb845a28d29dca2628fa1951d3d00e48f8f451b6c9f292da275162c0822cf874d14ed5f619b95cd143c056066954d0ebc6d2187419b0668da20eb86aa14e8a761438fa61b6450f162850e2bb819a0158a4a2ae83c70f186212aec3ae14e8a7606686aa3e9458b0eb853a29d86aa04d8589143c19a36883ae1438ab9368ca4a308c27a09d86211b4c136939453b06683ae1aa899226d8a8a096822614e837213684aa09e850e0158a4a1a8861e04d83c62bb8ab918bc262466450f26d84b606b43af0eb85c214343af0eb853b1aa805611f43af0eb85ca143c6aa67543af0eb8c223e7819a1aa8da213384aa17582161aa8a4a14e8b8618b8f2a143462f2928a8a3dd862e3cc453b1b48539368ca4a5ef8619308c19a0158a4a01f84ca0aaa49a18843af01583ae01c807e66b95090ebc0563e78c220eb8f9e167819a1aa8a4a3ad9c221329179366c6c682b8f49327d22a1b14aff04da4ed0ebc056542819a17686aa2928a462a28c9e3df8f763c18afe7089c3e3628da218d8f3242984ce3908fae18883ae04d8eb297d88660574aff13284d62bf43af3489c2270d83ae3629cd67348c268094c9f015950a308dc8673782f60c2830e7159bc64169d71066c6aa1a781992bfc0562928f321398c9e0aa4abb1aa8a8a26d8992096822601ca5c11b6c0567f245e3298a4a5066c6aa06697ca17886da29d8aba0bc86aa01589b62649cfe675848e0898da636680723089d4a0cb8afe5f9cb4a0aa45e35f2819a0bc86aa01597e667582166ec9c161789c420c883327319d4a1aa848e3699d5d178c056292899201f9fb613582aa8579d427558b422518f321789975512c07e51257e71aa86d95f2c0565f99d15066c6aa2a2819a3e785c20964f9f0159509066c6aa26c8a8a26d899229d825a07d8226066841e5f2835a155419b29d805626c89b6542835a0e2855675283727059c4213a84da0198de21318b0e0669f0a81781b929dca763e7580701f82a95f9d7e65ff864a65857e7199864e5f957bf14986a15c6cb860b851c737284a145ec6a218650ef2e185260b850a308ca2b1422c9ea763505b2cd837e4124c2329289b22a289923cc8c21412c0760aa42cb0da82c93e9c4aa1a84f9f7319cfe1ae9d152aecaba7574d0b3f0902132ccade3324aff71086ae70e4abb74486ae74f46d31b49bba0c89c491b4c32632c462f362a08517ac7e604445e37558f1275343af7138d720eb453b70d9ba20cc9ccd143c50e2a28f76737450f71582160c89bc5134d50612cc64a57d441f64b841e5ef8eae61f441f64b9836693840f19f9a290eae04e81142cb2e180b20ba427f30c83b1015c0560bc827e12c82ca0ea840e0b882de1348b8602c85e270a440f14383aa13282ca12c827e01585e2292861a1039c6e0c384160ff9d4a754a66e725440f103a52260c9c6a71885de68d43ab0b284b209f844e01582f20ea9c76107840e10084d27199c7e716833a99b9c79134c41e12ba6350eac4b21a886de015827e1139c9d0b2c4b20b286a201583aa09f850e14e8afd0b2c0560ea827e14384b214e844e2929c7643b82ca186861e13483e23cc453b14e8a4a26484ca135a16a178861a43b9c6e7559c16739830a0c38dca0699bb2752a5f6750806a2518b1e3e9453b0bc82e20b78b8602c9baa132853a178c6ce1a8453b292861a43b9c2912cc50e0f7805609f84b216486d20ea8aba4168d0a1139bae6ff8f9e1aa850e0a8917a42283367238c3604983b241290a218b85e217a9cfe14e9ce145ec2f202c8109422db9e30d81260ec904a428862e17885ea6ec853a6e9505b164844e0bc8b8a0b980b26ea9d827274f9f0bc84221018d0a9978b8a72382e60cd80b26e74d0b0bc9d0e3e7833634246d3015827e12c85921b48aff1138afd3e7dd6e0ce9d0d2bfc6de7274abb09384b314382a609b827e0158aba675859a12c83de16244b30bc89b226d99be15386da12c9cfe0ce83367529bb282498f5)))) (q (q (q (packedGroup 6 0x7c9820e16d8df20c69d0e64d5f8715d81da395882a5a4868a8688eda48ca31241e8df2380851212484e659c96d37ef96d17ddcb3a3925f4b1a09a15788de225795f0f400a4a9788dbb65a45e0315d8e5645b907a7c9851277fcdf276dc49213858df5bf94f65bf98de52e5da33949cd5766ca8e1da9bd5637d6fe63759af66b8949637d8de56f5d8f76395e5637d8de763c1ca8bb9691637c82a75595e5628c2ce014467719d9a155bfd6fe0eb98a2637948e2789d8e96b88d25395d8f456916e7c98df26ff8b9a15d8e562789d8e5398bb253358df76d97ae456916e7c99bfe45481929018a62278a59657d8df215d81da278915a862820e3958a7a74398de2488e0226287966cd58df2788e5615d8b9a76381da456a18a083a2524549076964819229e882a8bc9d9a1a089623f784e61249f3a63758a35bf83ae768948e07385762788a6277f9e026ff9f262e68df27ef95023d88f36319858a2a6915645690f68628dd696180d21fd88b623c884a210894620298a1780ca629115dff2788a628298df23809fbe53c5da37689db793894c95d7e4065d75da32788a625eba596456916e7c98df27ef8df245481929019d9a38095f674396a9763c47a7635d9b2788576456a18a8948dd639581da4549076964819229ea2f21a0958d763c5b60e85d7375c83a5762c6764285823608920d759c67e7595d831a3971575fc4761bb5d7b42895f575dcc922be5d738fd810d753dd4e57d5d6f13686120fe59af37c99ad745c8d256b56ff5bf9d15759ce528dea3227428eea5d65d5319fa37d750c8be59656ff29889e22a69152844882a7559d4254194de39496fe5355d4329889e22a691528449d52394a4a675094a1754d4ca75495f5755c592752c69274a9d49754ca622788a9a4548192753d0a219d95a1752c5921a49d25751d4ca92994a1750dd0a1a3957974ac4aa81c8615749c4aa18584da04d807e0575d179408a622788a9a454a112536949e5739d0a744c68e55d5d0f3d8a1750ebc3ae5835cf7221891569dc63e8815a6b8dc9a2f16287f50ebc24e0eb5a1f1da9c61686c0b2044482f8398bc629c89d6380894a20b80ed62fc8d21c49f762a543af53e83ae5a1586322a88b21da891d608e1128c843af60883ae52f8a722788a9a45481923c18e863db984657aa4a668757ab5eaa169611c5921a484aa1bb854691e84d920bc82e3c558230eb8a722788a9a456a18a45481922a194be57092fa07299523758e5615da2528bc868256557ab27e9fb15cec0b20bb43af0eb98be5ce824e5ea573b6dc97ae454a1126dc9b863949d0a1a39a195b4cfde25843af09383ad47ec26e1364aff234962d0ebcafe62a8a625b489f22a69152456a11245b83ae61898c239498210ebc3ae92498450ebcef67c98df285d8f321b783ad2bfd1fa2bf9739668c8062294aff47e8afe5e69b752bfda2e3bd81ca39499a269a857692b868a1448492188861a1b78afd668ce525eba4e2454a112742868e66851fb92494be0729cf629897ae45481928449a7639491fa742868e66e5a776b49a1f428867668758235bf982168bda2e6af9a6a6ed9b7568bca625eb91520649a2e6b4a40669d5a2f47ea4e268b5d0b29d8f415ebca62958579b5a7a4e2570573b5e697ae938973973ddb768bb9abd73cc67e9575cef894a18e9585ceb319a341739ca3e0905ce3115959d737ce027165cd7072a215734c6561929a35733cf3277e84dd731c62682c4d9b1158e5233886623665cc3339a53572fe21a1b05cb700780220605cb328188ee83a5caf8f3887572ac45a5425c8f064a1127235ca7199921228fa0f5728c2920738e5645b907a7c9851237c84921395a83073820a6a08fe228fa11283f5c9f08c864a87c5c97289a439489ce5219986c687c90ae28f92255c2ca0623b876a1fb87fe01e9709723c666722e37a28fa2b1721c64a07290a27d2a09d720c192844824228fa379472c9f21608e9d357c84a3579102472454b1528f1571fc8d657e5c7b3958e526935c771c189362714043010893e9495367275936571cd9be2809c6f8c3a16971ac4b606bc1de06b5c6709e82721545c331929c31718c7fe1fc8b328014ea302a807204440ef2488a6a43740eb03a800203b4e973a5896a3a85c5f3378f4a871a535716ca6a2758ba61c493678c28ea13adc9d63ad535f4d7936601453874e1938a0145c5319386267145c5739486668345c533948a6a380a0d1713ca721c4a211712cdf27105c4737c8e025a09c4327da16970fd5ca8c895cd70eccde2308d5570dca6a2535c33190864e61358f709c98f570bc30e9875c2b395a291708ce5295f5c1f29ca529705c9f28235c0f076a355665c68e6655c07399a0655e4e5125e45c03273a33d6ffc9f289d4dd727ca36924ac92a37547671be87656feceda84157e30d697e16fdcb7a9775bf327ca52d6fbc13e0f0428b164a0c1097c25e0a25beb27d89596f9ceea193a3796f8cef68705bdf3f8a18a3eca112) (packedGroup 6 0x83608327c916e8628e9e083a0772e680d272c5ce37389699731dcc657c81ca81ce2ee5aa5cc77319fc9819d0b61b15bb319784561b1a1f242c8a3e6ec5cfb16089f2394866673e605f0529f45731c58273195f64a49e95813c1623369f6580bce0287660276b8a3e26bf5fd34378ffd7f2c1ca574a2ee5865fb31659ea17e7ce525865f9732b9f557e1df964825f77395856a3a65eff160916e862907a6ff9f265efa09e144851a37281a67bf5f4b00982597bfc4a2419862d7bed1ee124a16d7bbce023c65ed71af921242c8a3e85e5e931999e917abc2921365eab37c9f561b48fa71888fa61875e9b0a4954d391ce4685a5ce73e89035480c66639491ee480819284490be3d2a37a1b184227395e9716081ca27c8a8639486663b68f426c1923248e91ee3f8a0be3a6a09e0828e028bc5e931979a15722ce5227c9b0647b8e9a37c98de3cc5b07064a11272259cf6c1868e67351373ba91366f95cc323081727305e8f2308172092a3ce7305e831609cc5009c24e0095ba32e382e940fcaf62bb870a6e84c0b2b68ae630243930e4903e0e95b9b2b987062bb870a6e64d7f22c8d7e2295e6f04c9d8d796df4a69c5df70dc80356a7c7126a75d8f02a8181009c2560095cf7532a24252657a71c495d5021c08690357a32e9a2655d5c7421cf8fde01e8b320e956f71c480de76e513b26291390f6cbb275742e3765873d009c2e200986aa5bfa5120f6855e16d9cf65e896f65cd8baa5d597a6757ce523ba867e8a55cf70f68026763968e5cdcef61b986ce923a17518ec77a01443db52e9e5a5a49cf677d86aa5bf8d2220a9e463bd97361b5861e75783da18e5d5f3bd86ea7579d5a8f157379249735796d69273d9df67919e5a1b586ea7a65e5b924991d73dd4ba796a02677d9d8e79682e21aa96fe9449cf579ae4ae1a2851173de4f65a4991e73d86de85d8df273ece9a47b8192844a3ae8ac5cf73bd882a1879cfa1b49cf5796ddf69249d8d794c7e63065e4776895e5786c29213a5d0f04c81810b8c2e237c9c420b88df220a9d0e77d8f361b997a977dc0265a35d0f0b88df220a98df2589fbe7e7a3e503edd7203e83a50b8c25663742df0b782e20318b8d73fc9f685aa30e6fa5be305183cd6b1c7726f558df009882a637968e6b186e66f8591f1a3868a667483f20f8a2221258df0099cfe1aa96fe3488e8663785b6390a3726478c1a1b99f0173fc02620a9ac65a35cf73489e9273f9e522968d4634b9e8e73d9e956eecba67bb5ac739097a9637d7a26379ac5681e1d68de4c473118b3e2968efe33047cf1f3a2f564cc9d687f4c472cf8c4633058a301b8b261c7982343590227c24dff267899a1549c666284027095802514ec53a19f868a5694ad702a810915cce523b68f3d0a0ceda6ee40572b48aea39240372d283ea60140270159d0e29c8f061aa882a5bf8c7237f857215786e616d86e27a09f0679d8cce2b585920fd9ece77d9e1a139806600985da18a909e40682820c89f8652e40271318036009810a77083225bd98ea3959fc915ccdfe1aa96fe31c80567438a723c1882a7f4857213a98227c19eaa3808e8e5e39efa161837664c58230fb8ccd15cc6ee13a85727a09f0515ccf063a18cce0f88b420a48cc29828ade8219e5a15c9d566088e023a39efe6819e6a1029e4537fc6aa5bf8c72015a5127438f0620a8e8637c8dfe7ab855e1b985b61b8a2ca79b9efa2ea8d3670899397abce860158f0620a9d0e37f8df21aa96fe31c8a727f49eaa7dd86d67b59eae75597357abce8620a8f0637f8df27ab5f771bb9822755a02d5cec3965ce83a57a0ce0259c5e130f58eb577ccb46020a00537fcad67dd4057095894274386aa20a96fe31c9fd27ec805677c9ec67a085da1b89e6e16496d2784806618a909e4068fd60a0a046070832237f9f8770595bd7a0c6aa5bf8c727f4882a7439fb20159ec63a186ce7b585b67a09fbe6478c1a7be5e831339f867a040573c19f9e3308c423118cce24c805629656d313596d17ecdfd21aa96fe31c9d0e20a97aa37c8e467ec9eae611a02d5cde04e5e9868a5cd604f15d9a721a3999d80bdeaa52ea02715d95bd7abcc7229c982219d9ed5608c63e7ab8a3e08c8f166089ac97ecc9323c18cce33080567fc5eaf7ab920e7ec8f157abc192844a2b28c897a5796de5a7ab8d367a95bbb6eea3217f7c3f23335fd33a18f067438f6d7e1c5de57945737e1973615c96f57f2c9f23cf9fb33b795e57e7cb3a2cf89612b5cad62ba8cc17e1c57616198e9743c6aa34882565bf5b1727589ea6c55b7f22fa5ad6a0c68a6a0593792494c53cfc54a3a64eb704d815d31bceda3948a7207289f22a18922380a1fe8fb8eb64458bc6447858631d8c6e844912e47c921a8c88f3e2da8e9282a868e18a909e426918a4528bba1d58cfd637c1ca8bb9b7d19dc67619f868e66d467719d9ac95bfd6fe53d98de5bf83ae78894ba7e1857627c81da39596921a2a4ae7c3851a45ba18a7809bfe)) (q (packedGroup 6 0x52f8c725328a727129129446c732494924a2818a722a28d225328e521998eda472911a48c923e528916e41e90be7108e4637c8e26486526b44481663578e8623ba3a23dc8732494924a2818a722a28d225328e521998eda472922e48c923e839916e41e90be7108e4637c8e2684e94a2486d49605287ba527856a0769c0e14686c670b8e95472c6668c8512b1998281446c9764839c4a84e511329c8d5e05991126fc94b653294aa1c48e02199a3224468949444c82a73f4d5f05994a51dcc0d247246b32e99bfd059c16666b882a1ac87724448d5e3bd9eaa20a911244a95a1472ca061da88ee1fc512b16081ca19784561b190ae42d910a45ba18a7308e96827a07659b51133bd85820728e521999cfa7239c8a37c91ee3f8a1763cc91ca8278aae2e680d268b4d5f1aca08e1dcc6b2281816616099ae07289f23a187723488f722ac88b64448e52199a2024899cfa7239bde37c91ee43c97be3579c42472884a3508d362538f4a48c883e728894656e511316081ca5aa8a7231c9c466ec95a11dcc6b2059877266b50fb0a485d5439c70680f477316081ca1dc8e528809cfa37c9fbe212894e3578292139849279a95ca4a09e95357d56e49a9e95253c4aa439484b54a8e0254e477328185820728a8a2a1882a5aa932e4c9969e29c8906711884a5a0894e393a50207a957205281527d180521dc95a22719c621978a4e03480aa8f89f4e05c966d212dc464c9932e281858207289f22a28a861cc9c423918e2655c814a1ee95ce94086568b19f26705900242d91ee08f82461b1907628c808e146912e0c28b7698647bb12a81ea7d180526b18e7e2be83be31446b344499ae1ee8ef6059858207289f220a86b239486664899cfa7239bde7228df247b90f25ef8f3286e91ca3199626352894620f46b344499ae1ee8ef6059858217681ca20a9cfe58e96822358a6a1c49c5a37ca1763cc8aae319911e90c9eb62128d5e573a5021ac90fa1159efd357d63a5a08ba62358a6a1c48d5d444d9ae1ee8166072882a73f91123949cfa7238df247b8fe243c9f5685d91ca8278c663d7967658b8a6a1c487aa21251133bd95725a78f3f3d7a5311eec1661ee8f3d3ecdefe7c34f3f07289f22a1882a73f8f3e66496aa72391ee3f891ca827967e57296362489f0e1e589893cfc82a73f858227c8f3e73e968258ea50271347bb05999ae12a87ba37c8f3e5aaa20243995393cfc82a73f8e0271192da7a547bb0729cfa5aa882a73f858227c8a725a0963a1c493662528bb244a953e3eca432165a09e7a887aa2ab9e9d1d6c65e568457343da0e68f741670598576161855e48699ad059cf3e15c99ae27c87ba586875a394878207289f22a192aa4a8960624893e645ba18a820898a3a7820a08396021d88baa3e388c205991114f9d2327c395aa881863e5c3957d1d6ce523488a063a18f722ac88b6581875a58551f31a099d93cfd9ae3cf857656a858615791f1486d5aa47cc4aa1369e9a5464f3f15c87ba3cfa24658350e716584e13cfca065818a6a5868f3e241960d3cfce520728a862538e02585494f24889f28218e9a1d4a4511eedc4237c89f25868e523a691ee7319b051d6ca6a31c8e023a68f3e47c90f6725457320a99ae73f875a15c921a5819c7e57e8a6a15d89f22e9871225382021eea0de4398df243d9f56319883d486c57271f960657e87127168df25869f563948c6686ea58220f45733a18d223dc882a90c8572157858615d960629a921a6b793ea4f99ae26419a3a31c8e020a084aa18f93d30a784d9486c55e3488e865e887123069f9277a8292416820276e457327c960629a921a6b79ae231c8e0215c521b7379615447cef612a98151d6d9ae6b6858615d911e1d6494f29a89f2253911658695aa69d9b05447cef6157882a4478f5e3cb8cae48682027099fc9486c82a3bd8f5e3cb8cae8e09bc27f2511f6429a4a31bc4aa13686220a4829a3ad475b57e99ae20a9cfe6b6855e15d8c6e58181b206d961a5858e521c48a6a24885da07289f22a18e023b6894a44591222f1911e6c1912e43f91f2486863e1be875a3a48f1a1e3954e18a883a74a909e20493d23e44c6f17696065858c6e5865adb66b882a73f89f283096067e79ada6b88f5e394a17637c8e9a47b916e6c19f0e18fa20668e5f9f29a87127e78df285d8f5e5835f9f27c894a2f191f27e78e99830c82a73f961658195fa27c9f9e7135fcb2a29f863e95cff27da56a73f5cc71a3957d66bdcc67f299ae830858257d8d9a55e60c3830a24657a60c38e98582072882a57d8e52199a2026c191ee3f891ca82795ea57595163d787a60b89ea28309ed183cce5272960c3165869966bdfca16081ca727a2ee66ba0a711595a166bc1ca8bb9cc666ba08f891969d66bdfca072a0e23ff8bc68bb9cc627ca3a65a7968258e95723d78a6a1c499ad444ccde94d9112443900e48da08b08e8a3e8e2535323b876a281935272c608727c8e9a47c91fe2f18ff2252a19e) (packedGroup 6 0x7d460832be880286c60774018192443915296d604f39098de3cd5cf32f387f55c5c9e23948f4a73c8ce25c55f935d19cf25cb5b0f7f39f91695db0e6499b326958a6270a603f26a81e286a60371dd89c580bcb9a3534bab2eaa2796bfdafe8bb9a8d3abcb3e801440f1038eae6935aeb0099ae9806cdf27dd600b2378aa16b6d1ee6b691fd71bd0aa40e495b71b8959444c8d24445fcb91090b97e7ce528a55f7f8ee9f2e3cc5f4f197866666a5eb72789eb5642c19241d916e6425f4b07686560915eb742b90ba6b6e1128569ad97aac7164505e9b11486c5734c6667345e970c2902977ac27a09d8615769c65e850571f115971d357ce523575d0b2a48025740c1627e24f8f0238f8d672dae21a399c96d5ce521a39d096c6c66e73b5b136c488de2319b556c4db1a2339b1173dd23245b8e9115cca6627896fe31c88da2a585724555cef299a195737ca6673b5ccf6a2a2ee6bd5cbf275a019713c9ea7135cab27aa421728d67e58d87125945adb946a379664d68e93895c9476c656076a1f1475caca475506738391da2ee4df725d89e2676916a42f915a45b915241d8192395856a19581da1449a767c8851a3a786c60918df608a809e2d9830e10484a241982c125ddada27899da45a90be455a0e6454908e0648a6608c864a1898ede84e8976838860209086c217f8f1e37d8c2e074812610199921275c8f655a139722e24a72a953171fc3ba1885c5f00994ad716c4aa13684860a48489715cb268115a0b1979a09711c0be060500b402823d709c8ba8525c17526845652f5bf3278866639481ca7238a7668bd15268b9f416f7c9e2676593329b99311c9c72666f5bb32688a596b7ca6e84e5adb15a90c16b1c6263b79cbe3c65a4b84899d9144ce56076851241fa15a82f9a496a1ca2a7c85a777dd91ee47f81928569a4b7c89a2f28a8a99676ca662a659af42a9025668c66686f599380283b1642ce5615a8656076851a3a786c670b824503bc9e215aa489009c0ee0948025103c68a10358177549a85480c71245951b71709e19459c9d629a894944dc1e26b1512b37ca1e537fce7e8b74c6f0f78eb5254c10203da5791d8ca0271c9f7e07543db2cf873d075c1e616a822503fe09a187402703b802607587625a4a27259c892229a80fe28583da579895215a857e56f87ba54b495359c89d624896923948a863a189523a68e9e37c8b9a7d5a176162911e3df95be36581da7c387ee1d489890f6c6663949be644d91ce6ed923e201880a05895be42f965e8f887ba5a1952e116a26903fc1d61d880ee89c967229a969220a962a1c483da5798ef690c80fe157856a15f95be31b952d03fdc6a3bda27259c89d62488e5206689523a68e9e86e8df22ec96867d5952e32b85c237f9d0203fa3a937fce524bd8a861709d027699f1237f95be0769f0e262916e8364dff17081e612a8226136807e37f43db2759be66ed922e56f8bc6166894a37c84ea558829254b857e0f6495348095911eec1e604185aa7de47333198841075c1d61d887325a3969259c968629c8e0231c91291d8c02658241d700980ee07d8a86642960a1cc962a285968e4ba92f25a4967229c8e523b691ca2758e0248b923248d923a44a8bc620b916e443a0be252895208a822e3a4870e01a883206e8b9a3f485fa3e1965e075876205b9d911ccc02603b8e86582882a66f8a0285a9ba660587322d18df20668e265a396924bb8a7239486664729c5648c923e189907a42f95e65589c6a05280521ee81e203d95be7de9ac6459856a076851a5b48e8254b91b61b1590b00980ee1e0960a605968e27a8a725a486668c8922e2f1a02e59c590729ca139605c82a5e8ca0295a9c714f9c1e616682254d9ce3e3888af9486cdf23199f55444c9ea29a87122528e8e1eb50ff23da3a1357c9d687840ef0099f4a357816603b94b244494ca394866643f94aa89194be2309c5e448c17252650ff1998e5252c90fe52f8cde8fca03543fd4b222e89ea2028f5e8e994b62488a6a1c491365288ef685d8df22528f2e4488c6643f883544dca8608c913503bd112059936652f80ee5288ef620a94ca39486664f994b627597a252a981647b921a157856a15f949e52484aa97586224d49cce2e68df23a4521b1da88ee28194b62758e9a3a78df22e6921a7d55817394a112720a04e3d257a353286662e988d6526845673d53e78e9911103bd4ca08c8a863948eea6f9922e48c90ea88591ce25b8982058a3a652d80ee2019f5e52a8ba6235a2294d9d1120598f5e23d94ca8e88ab252d898e265892229a93665288ef63cf9fc94d9ce522a18232473913605899a1357c0263579f49444c16644494c54a8ca0623b8ab149acc5e209511b2008a59444d11229c8d5e059911a52d8e0249a94be31c912a532526b38089d64928a0629c89065328e52472922e48c94962f1916e2528e9a3a4870e15a8b9a52787ee054814a07a90e5486d3522cf87ed446d112357816649a94b2202911a))) (q (q (packedGroup 6 0x5c4ca5e25256ff2a486663df8f2e81086a275653d393891df0569571473d5ce569986e56e515f454990a456485324c885266f51231d4a31a90747ff0419f79185c0d208943a32a486aa09383a234896fe18594ae18587fe39483a2093915e3d8a10e3bd925249294a283091ce44894b1457c24e1ff861639489e2531a1be1a3949918ce1be1a39711185c3a209387fe18581ca2a486aa34896fe68d8a921aa8d225bf9d5618c4feb74a9d2518ce4e256c46171ff81ca8bb83a21858f6232aa10e3bd8ef23bb814e05586323fa929e4a5a19e7c6a2c216481ea4549fea18f9b053fac7fe18583a23d8a10e3bd81ca8bb8e0f93895a518cce423cd46171ff861618c47ef30087ed18ce4e239489e22a49992744a1bd185c24e0e887fe18c81ca3948a921aa8d225bf89e22a1915e86f8fea1a3958e1a484aa0a286166f38276383515f4c793161ff8632383c6921648e0e32350a720597e918cc1ca39489e281c99da86f91521a386313fac9e2676915a45b91562f191523808e923a6858685247ff09387fe5324f6f24c8a8e20588ea97fa085353ca8e8824c8f12a9d2a13684e205597e5288ca8e20588ea97f9f523288c8e82048ff12a861609d861a3be8e0e2b6804a6f38c5a3928f9d1ffca9209386aa0e88d225bf89e259593264cb87fe3d88caa843a0c23cd8a563bd966e37c8a2222d88c6219963a1c3a0a25a08a5e8ce47ff56889e25aa99da456a18a45481924c881ca2a187fe573a50235347ff27896aa676915284481920e88a9209386aa34896fe59595a285b915a8628a664cb93260728e86164869212a828a8838e0e54f85863fa820e58e80d223fa0a20569b0e1ff4e0f12a93d1353c5766548dd61a0a2f273743a309383a252f83a25e68a920e889e23a18d4e3c199da3db9152844969e4819b5661199b9353c3a2353969a072a2ee92495e9353c3a25a747378108f3118cc192854453b278a00a237a17245643a30938e862a4853a0e886323c18f6e611979518cc53a09383a264d979515ce4e25ee43a309386aa2788a921cd86320e88a666769152455915a844a0e645b90a6353a4767c985726974d4f3a18a923c18f6e37c98de7ef891e5c591dd0e8c7362a483a23538e4266496a9353c3a218c873614e8e862a497aa6379fbe1b985b67d5891e6ca8c1a6ee9a550e8c7360e88d4e5cd43a337c873614e83a2353cd4e9389f1a454a11245746331cd89e23a18a9218c8f066768f6e456916e429a0a25c58e0e37c8962218885a477571723795ae9389639477debe3c49ef1429c9e2676915a45b915683991528448a66429a4767c995cd429ce02353d5ba938968118cc73614e86aa353a0a22648632237963518ce0a22788e862a48aa218c915a45b8e0f7c98e0d264cef6390a256264a0fd383e50256b8ba63a44633250882a1768df225888622169f563db9ebe7bc86322c4909e42991de3eb8e0e2b18c81353c736072853a35388de233971637c973693895ba56b95b67c688e27da91523368162064a11282257375a0994e57357172a483a2938999256b95b63bda1767d59f6a1b78cbe325a5450e8c9e25a083a27c64d4f1cd8d4e2788aa2456916e7c9915284495ce457db5655d4d4f1cd853a37c89e22a8915e470915a86291520728a922a1a5020e8a4e266495ba7d597362488d4e44b8cda337875256d885e21588a10e8e502456916e5aa95ce85d85762ea9bfe1ba83a254f473714e8e862a4a4923db984514ec24e278853a1cda5be2a89152064975e5c5a4fa5cc8a627e45717278853a093873696f8aa2454a1125d4975a29997155d4c53a759824e14e8736278a5be2a89152844975175ec2920fe5d67390a0dd1cdc1ca14e9a36236873568dd5da8bb96551cdc9e285e8aa114ec24e14e8a66751853a278a17a676453b093853a1cd97955d7e4e25d75797532a4e2527473714e87355d4d75229797155d4d75275497955c5c9e22a8915284494ca5c5a4a6760575b5ee9d665d6473709394ca52894c69298a5e1cd94b5255c1926c190a268d453b072a0727df895614e8e4275ea1028675f7f072a19686787373908735255c1ca278a50214e8a7675e91522a69f1a8028a2a8679f42255963975ec1926c19d791cdc9621cda16a267899a16484e209e84ea7df85561b7a1ab2188f357dfc7027dfa2a2056a1a97dfc7023cc9f7e32fa1ab0b49fb581ce07257c619f5a0a2ee57861977c6a17b4548192844a15285bdb5676295f5854d5a28fa9579353cc663538e8e8948946217858a7a7614b29989e2248a1fe700912e01a8b0a2d887862ee871a84dd0ca46143a316d83a1848c15a55160ff24c885225860df16497a90e8cb9a0e860db0a99fe9238c816238a43d830ccaa20588ea7d4a5fe8439d968a848774018192443915296c8875823ca8e97fa081288c1ca57d82322788a2205c95a1288c23a401819244391522a5a4d628896826d0a0a258e608797e91191cac8ea205a5fe2a3876a8e6a082328872a) (packedGroup 6 0x7e5954525dc5c20418c0225d4dff2788a622a6915643d9d1656e95ae1c498be37dd21a20f4cb703b95b12f9ce426379f551d2da5e6fc973108ec74a0e8861614381d22788e862a4973689c8f022988a9a454a11247e8df6457892232d81ea079859a2f98a523b58a563bc8eee08e87822859f7a01c80f6014813237fa2a238f908a13a8b423cd8f7e8f89065422ca86202913208c95d1419e0269299a8d08ee2723c08a6232d859a2788a9a454a1124578df647e915a43a915643d81923a18a92419a43223498be1c4908a37c883e20e84ea3198a3a01f8f363df823a24391124488d7d444c07e0588132090815e18fa0d908ece862a48f7e1c48a6227898be2348a9a454a11237d91fa45690ea4558bc60649e9e4448e8e2609eda08e9afe35c81624664be789c8f022988cb616681e607a89e22a691528448df647e8be67de807203d8052052954d32dc9e22a691520648cb6938a4a668a4be745789e23a18be64194f036a29af661b9ae537dd3e275494112f9ca622a498be37c8f2a3df8f3232b954d2f3cbe62f34cb76a5a406693474b18597363bd81d20e8874a2e8c4aa1668fa6136878f01f8c6d1d2c6165cda27271a8ef630883a214399d607489e271e8ba232d9f1a455915a2f1916e3e986a21b481361868f321338df277c92023a4874a2e68976040878d25dca169568225156c99e15647631659ead185c1d20e88a92096861625d959e19789e25948a622a6916a42f929254e91562f185c203b95ca1ee96361d8967e4808df2786956d25dc61627899da25d915284491ca568865e37d89e2676916a42f859a3c095f54a4c57e7a64f0312a84da3c086c615f8ee53c0c4523b9d53e0a4957137dc9e2676915284491ca37d95cd185d6162788616454a1123b9961a6eb95d13b9cee61668fea18fa3225864ee72789c7a586999686f4bcf2f38af932dda469389b012e8daf69389a3d1d2da3a9389ae1185d9da2a68a626bc4513285a2bd0f1c9364d3423f072858272741d72998f1d074d1de0f186165cd975214483a21d28e862a48f7e1998e52278819a16681d60748df23ca8f36138815a13a8ed62958cb609e8f4248e8156217a15a82f82aa2a69f1a2a887ba28a9b12090816222992e61dda2a1074c666394882a27881d22a69f1a2898f4248c916e3a6857e59d952a80287ba58941d31998e522789152455915a064a1122f1916e8de9be63a68e9228f857e08f81d23c08ba657a474b5d483c6185973614483a232a866639489e2066859a0758ba237c8f3213a815a3b58a563d0923a055a15a2a888b62199fb62d387ba1d24ba307a866639489e22e88a9a7c68aa228a8a2622d8f42670923248e916e82f8e9a090857e0588ee61e088c68ef965a4b7881635f877a8db4ee758987ba54a4ba31998e5207d882a2789152455915a064a1122f1916e8de9be63d28e9a3a48a3e3b88ee615f8b5a08f81d23c08ba257891ea5c486f601a81ba3f492922b24f0307d8f0247a971201a8b0a5c54f036a687ba63e41d716681ea3bda1e612a99d6308815a053815638f8fa6136805248282aa26381d50f1c61614497525cd83c63a180565aa897657d4057166805687984aa65c4af365b84d90f1c9e2394866686f88521998e86454a1128de9be63b595f2015e1e612a8056053815a0f148537c6967d185c5125cd9752185a2728738df21c989e22148af23c099da8029b853c0c7268738df266f870e214915a3c09b8625d873a6b44f03237a27d1cec59a07a99be1ce870228084aa053815a1369fb609b93d12bcc7268738df258e88532788e52199a1be21496368029699214c9e2394866686f9152456a11245b8f4a3a488522e99699214db3233899e1185d73689c97365d4851227893de18599da5aa46175d6915a43a97525cd872687399be1c085124f7963a1ce89e2053885a185975e2a3885207a8e263c08af218ea3995d7dab625d9b5d5d6d15a43a97525cd872666f870214493de58e89e2185966e3db827a09b940f16684d9185d9be1c38a0207988c61d587b216686154f7d9be1c387028738b4637c8a0207989e2394866686f93de5038a9a2a88a2a28988b62318f424c5966a48e881697fa0be09081624298e268e5540f2788e5286f915245681928449c8245b90ea8de8f4a0588e9a28f8cda157823e429822626080d21ec88c659a53df2788e52199a1be1c9963524fc98e24f93d3075805147ed40e75493dd155c69e15541d703c81d5457db027549a91419d8166b840ff05680fd3fec27a47e4a1f03d9f791e3c0f6014463720588a9144d3d284840ef144856a27881da195922a1b180ee37d8e56769845a18d8a9a2a88a2a3528ffa7c8463739581da454915a064907645ba406091851a3a786360278b6699a909d144c9e269d856a195851237281da48a86c637d8e562a1915e2a69f1a2a88a2a2879f22400916e41e898a3a7851a1e38b062d8830e41957530e8815a55357370e8a1b55c5c71a06e90d33f690d1)) (q (packedGroup 6 0x18e96b25634c975a7966259d959626cc6667c68cf25e9473b1ce8a1a3bd8c221728e320568f321388eca13a8c9612e8eb27f3473b3bd8c2226989b239c8e6e29699d67cb881a1ce496f88d8ef688b961a58396065808cde7c6915273197991c9cef62a496a658493121c996662a388723df8f2e44796fd1c9d6a658486661c991525e68cf256647277c6967a1c9971692f963121cc8163bd8c2221c48eb2e2a09521cccaa23a8f022888f32214cb46823473b38a8f31168c1da168463b1999a09055c6661979a0103fc13e71140570a781d209380fe477863a015873a055895e214473b055873a199895e21ca11a84848733b68a6656e96765968e66703a5ee0589f6a589473b25795aa84696051cae1d25d7463b2a48f7a21a805618e872a0798e7616ca28658584aa1548d16738873a79c8cde5a6473b0d784891cad6165a69412572463b2998eda4d3957e6e38a3a21c9595015d6a2015911103fc63a07496a20a78a1a18e80fe42281e61ca463b0a780fe18e81e60158a1a1cace7616ca28690a8bca12a85520b980b208940571ce805518ed1de0a7824e07491223db895e1ca815a1998eda3e39f1a676896e25a89de3d0923a82f824605886393e3c6663b69152064a1128748f4625e8cda091816242999493dbd1223db93a67c699da51694566d689de3e353a7454a1d25714f6f6e9815a65a93a63db5123444895e605511329995c6846a596277967a1c9963103fc29e0938a923dd80fe42281560a7508b25788525aa4ca3090824628f8979214cca24548851328e1d2572463b59688164fc40ff0a7824e2a48f7603f815728681e616c82260568e7687984aa38d815613685520d382a903fc29e0938a923dd80fe3b58a563bf895e42291224448ca207686565a09f1a4548192091816271a85ca3fe814e055966e35f870618e4ca34f693d669888ea97fa08e172a14632884ea2d39f51444ca66444a11a9659c0e27781624fcd65a8f89625444c66656e89ce7c699a24548986064a1120918f460588cda4299111448d61a1caca665fa95aa84693f24fd872a5f9508b0a7824e2a48f76257981647740ff0a7824e2a48f7625786a203f912260596824229f19611c65619799a9605d34e563a11a55d40ff03f89555fad7ea6be508b422915147cd99647c9a4d5fae11a69057e769199126b5487745488764429d9112fc4be3ac57bb2ff8ecd5e9d1525e6c1928448f463d28a3e67f579719990ae42e922a844a15a94689795d7d1522a7575b2f58ecd5d4ceda3c7534f1a3934d5cdcef6955572f6e28c8e69e5717231967a82896315accce205c88ce5ac923648e910e82fa3fd5accf463d28a3e261897e5ac5413399866633788ce3d2923a856a0be6a18a9d4f7c5621b1429f2a4829e4f4c6aa096534f3b6a606480923a25b921b85699d9480e60648e81728d451fb3b68f4532dcfe286281924568cb5473c56e47d51672998a5e6db515f1a38ce229d8f4648e8e3f856a0be32de56228aa2b1323c9e6072868a399a59629d8a2a7d0429f0a789920748a92096a49293296a653081ca2798c8e96595c5323ca2a2898a5e699868a168ce667d0429f1688a9209681d232d869212a861a3b5829e52694be53294c284c895e48e995a52d429f2a4825a1a484aa1868ed607489e638f895e23f9152844829e457932d0a7ca92096869216484aa1868efe0a78c8d457d30684c927d38fd69656696a25a999da845a1310a7c4aa15182d277a829e85184dd32dc1d232d895e38f40db03681b60814e3f056914523fd9da21445a338f8a920968692164828a12a861a1518efe3be85a223f8c8d168c5923da8e765fb85a23b38e3663d4e3f2a4825a0748cb63da85be2578e3e4549f1a59f8ba252d4e3f064a112422915e20588ea3c08ee638f92867c59325457d66a448d66e444d5b68469659422e112064908a0769f1696695a1422d5ca57395763b690671a3a6053e3c72a3db9b1d3c0cefe34089553b9c03e012870606088a538fe5fe823a1462f8cbe23b04dff072824532dd4c25a889775a989765714ba327999d925dca66279a595255ca8e20588ea6eca3051ffc9e26b647af29d81ca2788e526c19a2d1d2c22e3e343a3160857e5bb423b17087fd074c3a208e8616074874a07a973689c81e61668ffa1eb9f7a03d810225d8a62255932e014814a55c4957929929e014814a55247af166a27227889762988a9a454915a06490ea255968257da0e2260963a62f8df213a88d21c487ae2ec8ee5255c9e22988a9a4558bc643d915292995e225588d25754957199a1128de8ed628d97a625549775959642297a4a657649574599cea20d474b0e8823a18581d21d2a27203b91cd1d2dcd227880ee1d28a622a6915284489565cb9be65d143a308e83a218581d25cd8ef62e88be63bda3462788e862a48cb62988a9a454915603ba11243d8dfe25d8f7e3cb8c667d395ce570a37a2369c9525dc9e22988a9a456916e25da502544857e3a68df2) (packedGroup 3 0x56a4f14e9c23219282412f9c6662f951df0798e7616c9c65328c2323baa28a2a84be784481923284967401a076443896621f403b00e804606049932648be5448c9ce6d851132739711422c9e26c54f8f2749c35317cc5e6f84c972999b8d25bca82913473b29c9bc91c9c9fe3d68e2e5fb463b28aa0a90a7c23284481923ba9ab1055c1d255a405701581d20a7824e1c981562a399d61ce415701581d20a7824e1c9a2363bda22e25b8c9618e966e59681565629f1a33897a518ec29e0158ef6074824e1c9a22e88d896e325863a7c6815a45495723dbc666337979918ed682))))) (packedGroup 0 0x53c14e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5522686660297909797),(6,5857004023020260356),(9,16265550367),(13,32929829029),(14,83599),(16,8812203230206099),(21,27563704863),(33,28507736741),(45,4439367835568378503),(54,5047133658358754309),(58,18151616032777),(59,8328092872223),(62,2143143165961183497860),(63,44912271),(70,26887663753),(71,19662509981209),(83,27564537522),(85,33331135007),(89,4060005525695512089),(97,48792127),(99,105615),(100,211743),(102,114241),(106,20149851937832),(107,46740115),(116,31769119),(117,13378667731272252),(122,93843),(142,27022144150),(143,4261783720181273),(144,19662099985422),(145,19662099983374),(146,10066995192540174),(151,39209685029),(159,20493045880330),(160,2292234987869616190),(161,39217811493),(162,29175936695),(163,8460567285438636),(167,55465244191),(170,15691170269828),(174,10347922430381574),(175,10351222040580135),(176,10351220965264902),(177,10351222039006729),(178,31320526473),(182,4439682292277390471),(183,7825802244214951),(184,9024613790093509),(185,30914203270),(186,15829951401606),(187,30917873286),(228,3321064998818619016),(232,3680858732066013753),(234,40157334020),(235,8459658733853248),(236,20492643227146),(237,20492646372874),(240,25009673866),(241,65649859),(242,27295045803),(243,31455794826),(246,16315023724741),(259,6768205708164639),(263,25818655807),(279,32122162822),(282,32122162825),(293,1803484262235907076),(294,26747192503347),(295,21043474884114),(296,21043475932690),(297,10774259678340626),(299,32125833383),(300,12798751178271),(303,1178031727484661721289378),(305,16655125669522),(308,24997560895),(322,10911423485731878),(323,114368),(324,8669814459806358),(334,7502601503674936),(337,13081444705446),(338,13273114617108572),(341,4438310239340416150),(342,8670293209736358),(348,2327032313051074018840),(354,62236869),(360,4476807367376410),(376,8740412880415),(378,8212343651896452),(379,32124522121),(381,11052161512006698),(382,8495405637407428),(389,33854636575),(395,20217631100425),(396,440767971669328133428362776),(397,16383207119502),(398,13378805574957083),(413,15418152484383),(428,13237654147853849),(434,16518358590120),(436,121515),(438,4476744286105113),(454,11406618723912196),(455,11406619797654020),(456,11406619798702596),(457,17419503764151),(458,4475093413555743),(460,11697510418520650),(461,8918858815087821),(462,13378666515169851),(463,15696548434117),(464,14595962014340),(465,15695473642116),(466,105399300703018162962002353673),(467,19739567512638),(470,16928505375),(472,24608594601),(473,13693740617076230),(476,15489718126601),(479,1163827537165161588665478),(483,53565093),(491,4476743347355161),(494,27025822361),(499,16039743163012),(507,4349084185837275305),(509,15970888681608),(511,25924320150078),(512,8847113526539938),(521,16108059989642),(523,3848402240003217070618),(527,22829382801988),(530,8881052875811368),(532,593513903956888466940851874),(540,8918235369276603),(541,1667891623627816517250062),(542,11759150178276366),(543,11759150178274318),(544,11759150042745870),(551,8424348892370575),(552,16383207118022),(553,14321487285390),(554,16383207117966),(555,16383207115918),(556,16383071587470),(562,4331351125268727377),(568,31998188233),(570,32274994855),(575,24223134302808),(586,14539545317008946),(591,1949632743462664475780),(594,11970670340647492),(595,32798240425),(596,1912902019938515231881),(597,17212278152909),(598,14872048930948),(599,127701),(600,64072388),(601,10105486972067342),(603,2292232715553500703),(605,4473982992137862681),(606,26267917777943),(610,7588219999861902358),(612,66431675),(620,2291247346572615199),(647,13837351070855),(648,4348767319657903778),(656,7786519121491432474),(669,8465531026969),(677,24202299093072),(678,47270115416),(679,47270115408),(680,47270113360),(684,34418831568),(686,47412180535),(690,7011619336587609122),(693,11565310743172),(700,4548371017475649714),(703,8458008254521933),(736,8213862748890262),(739,8142874722520726),(741,8389854532038313),(744,47277457945),(746,13237654151786025),(752,12674635349135400),(753,213845),(755,4367979984651125922),(760,9024343216868024),(761,28398206598670),(765,4367733621030212258),(770,17074703667395),(774,17074703667368),(775,217929),(776,65631907),(785,2328621562909827369659),(786,31856088719),(787,32139754706),(788,4151347050741060770),(790,33733826186),(791,53310635),(795,27425327748),(802,4566174034208326818),(803,8740407098905),(805,4477018226048538),(807,896254645896069791254),(808,6345543367135884831),(812,8460566881474732),(813,19323208351257),(819,17349582624940),(821,187179),(834,150281),(837,63037134),(838,32126883466),(851,33609588429),(855,2292093905169066564),(863,9058972856847502),(870,4476745495638063),(872,4406374609231892),(883,20218434833935),(884,49018590735),(885,19257708261896),(891,17212950832818),(893,5989694817553128004),(895,19662099984910),(899,3357090422123164703),(906,4566420599288202402),(911,29493690908185),(913,60141781),(928,17075645567670),(933,25854794059832),(936,26887659145),(939,16315023723140),(940,4494115958587740834),(941,27425592964),(943,1211263826926761135932578),(944,17625670340792),(948,26757124263),(953,27971654851),(960,16592989428411),(969,8918789685604514),(975,17419645338285),(976,26267917806654),(977,26267917802558),(978,26267916753982),(979,13449173917031486),(987,14539888233579039),(993,7009925527627107332),(994,62773993),(995,23376050819604),(996,7154040715702963204),(997,203559),(998,5712888834944404484),(999,16792295135913),(1000,7298155903778819076),(1001,33604859562),(1002,7732335187937758230),(1003,208749),(1004,157511502877473133373085725206),(1007,203529),(1008,207625),(1011,207631),(1013,203541),(1014,204565),(1015,27432946341),(1017,2092913038010362900),(1018,14044323737783),(1020,219929),(1021,3418732770896904),(1022,94371),(1026,1173121463805031446),(1027,221983),(1029,201509),(1030,203557),(1034,10351839440555529),(1036,199463),(1039,17347159623354),(1040,31319215759),(1042,15691170269833),(1046,31317904009),(1048,199475),(1049,13449173906775583),(1050,203571),(1053,211767),(1054,215863),(1056,196407),(1058,15421669438041),(1059,211771),(1060,213819),(1061,1173568190860883410458),(1064,19662107328025),(1065,16593392081550),(1066,208751),(1071,222017),(1072,4402521210646047),(1074,201541),(1075,187205),(1076,166677),(1077,207685),(1078,208709),(1079,7516303143849202714),(1081,7085755747341444),(1082,215881),(1083,16037322248359),(1085,213837),(1086,4474338967368845976),(1087,17624591608527),(1088,219981),(1090,211791),(1091,217935),(1092,23380216818244),(1094,2125490676725617096354),(1095,34019309239),(1096,23380216818196),(1097,219989),(1098,25146765941),(1099,7444104811786046486),(1100,7444245549811274778),(1101,8670639898833543),(1102,295536007888346133676176406),(1103,7083676930625537058),(1104,276136600307031751799606276),(1105,28499324992),(1106,199535),(1107,208745),(1111,4476193587609113),(1112,17624591610061),(1113,8883532682281565),(1115,215929),(1116,201581),(1117,5714582643904906274),(1118,4151347051146077346),(1119,7335878509758284834),(1122,203625),(1124,20493049027627),(1126,2198916836179791387780),(1128,4439367835572841607),(1130,2021135474904549892),(1131,21035958691349),(1133,32794563225),(1134,20492642438671),(1136,217969),(1137,21043878585874),(1138,13449174320448031),(1139,5588935739084911126),(1140,16177317121166),(1141,6723388960435897378),(1142,2290839871045146),(1143,33468270233),(1144,191301),(1145,22280833894933),(1146,15594727956),(1148,13218583969311),(1149,5588935808879710742),(1150,26267918588990),(1152,2292126541271547414),(1153,4477021445701145),(1154,15283954734730),(1156,1173121464878773270),(1157,11300861594058266),(1158,57612223064),(1161,2292090394021740054),(1162,11300861057187350),(1178,14183645927050),(1188,11267322865540649),(1192,34418826953),(1232,4474621125498032664),(1235,4477018229726751),(1236,4187377981426866377),(1239,3283766948358286366),(1241,8918513877615778),(1249,4544774844022061086),(1257,19662509981198),(1267,26202136143),(1268,58798145),(1271,11263474170355753),(1273,29039080072),(1283,24608589977),(1286,4566420320642974289),(1294,17418428455619),(1298,31854776485),(1460,28641948325),(1469,2364718854468794602009),(1472,8882986295580325),(1473,5858697831980762146),(1474,1097668018799954570585226),(1475,13449173378825263),(1478,31320527015),(1479,3608235501435511320),(1483,2328763736210821889561),(1485,17418427925179),(1486,4187445528637821604),(1492,13378805572876348),(1493,3826243866300866729),(1494,4620463863129805496),(1508,8741145934869076),(1509,11302923856282143),(1510,28398218411039),(1512,28641955993),(1514,32805066936),(1515,47270107673),(1518,4620463864471974057),(1519,9859947972275220),(1522,7473132550814789),(1528,23800393865),(1531,9024343210295991),(1532,159513),(1533,47412178463),(1534,8740414975519),(1537,30646816933),(1544,22347262216708),(1548,1750392832935080982),(1551,20493314315786),(1553,12523873271327),(1560,4331844943832257678),(1563,8740414977567),(1576,5782117830693),(1583,2093089445217868361),(1587,6415117654455848),(1601,13378666917823035),(1605,17140997254809),(1607,7893823363513887),(1611,25012240959),(1612,23381431069204),(1620,4406374609219097),(1621,195359),(1624,31319218341),(1629,17626208497305),(1630,61429931),(1632,2291988138227938329),(1633,4618383701843923481),(1635,8777846040658616),(1637,13218600484383),(1638,17143550808771),(1640,2292234779155792415),(1641,8174891275718697),(1643,188197),(1647,55937177),(1648,17418428717763),(1649,12814822948522060),(1650,7050078237785631),(1651,7894506389143071),(1653,34015381179),(1654,47277458008),(1661,34426181819),(1662,8319617181244068),(1665,25924320424510),(1670,13766487773828),(1671,1996074745046401093764),(1673,6891571704803900954),(1682,43116708440),(1690,8917963847602824),(1696,2290928691128840724),(1703,2069644766859073194554),(1713,2255887531779847728),(1719,13378666919920187),(1722,4042416088435163167),(1734,2255216759617106969),(1744,11758256689549838),(1759,24202298039885),(1764,4476030499710358112),(1765,8034223312409220),(1766,32266618510),(1767,34011449019),(1768,2051487103507484191878),(1769,55936665),(1770,4620286964944654421),(1773,17061146143),(1775,15421668110873),(1777,34426188524),(1779,56732355),(1780,8812546828638351),(1781,8670639898856598),(1782,9293627406422532),(1783,47277470305),(1785,26267917517371),(1786,59091652),(1787,25009673871),(1788,4476743348141593),(1789,17074570515112),(1790,26267918565943),(1791,25854790888985),(1792,8606200408644),(1793,26267915415087),(1794,6489131755068493864),(1795,8743762542094),(1797,16513092575768),(1798,6489096157701104168),(1799,13378666515167291),(1800,2292234987870138424),(1801,22967089928777),(1802,4265087366884905),(1803,7710687120911),(1804,24444698171),(1806,6633774846561786416),(1807,13457771905449014),(1808,64078549),(1809,43851402),(1810,59091573),(1811,2256065243034980920),(1812,2292234983700726331),(1813,39209683460),(1814,8457468587896497),(1815,7188073532112408),(1816,1996074744839839223940),(1818,49099411),(1819,188199),(1820,14664681468548),(1821,16934844335766),(1823,17205014649483),(1825,4261783715721736),(1826,16515803939377),(1827,10106520317493819),(1828,24471752335),(1830,31316856457),(1831,2291046163693078),(1832,8881057728362565),(1833,2291984841444441622),(1834,25854782762537),(1835,10103422970268686),(1836,15973171958408),(1837,73349),(1839,13237930111314488),(1840,11759356201950751),(1841,13211201994271),(1843,1885033212650677354006),(1845,8743226719769),(1846,32126883471),(1848,17349552931377),(1849,5316572067735800836),(1851,4404720629986329),(1852,8495335842613384),(1853,13483945434861656),(1854,4476745898278425),(1855,30254930120),(1856,15489719176207),(1858,30230747679),(1859,73350),(1864,24471752329),(1872,7473256136221261),(1873,6554751612239384),(1874,14044726390967),(1875,19678767889945),(1879,2292093078379196447),(1882,30914203273),(1883,4529930412977380004),(1884,2143431678294022500484),(1885,2236405857491958192802),(1886,16241464267945),(1887,9023786602557613),(1890,19661701529113),(1891,37557385),(1893,34426178245),(1894,16933634019990),(1896,8743629372953),(1897,11266773108153887),(1901,64057395),(1914,49903267),(1917,32929827465),(1918,16524537583269),(1919,48294451),(1920,7590544020348875286),(1924,27426903684),(1926,32797448873),(1928,15418152480287),(1937,4041778302971559449),(1940,8742248280051849),(1942,7893823229296159),(1946,2291984222296489494),(1947,73353),(1952,4406370307423769),(1955,1043666891110413513750),(1956,15406064762399),(1957,10351839844781577),(1958,11263474170617385),(1962,72387552951062552029847165080582),(1963,24742812329),(1965,22076029452862),(1973,591293594154601700933142),(1979,6849877880154925628),(1982,6797734357913071126),(1983,1018488035990966668346536470),(1986,20079519484420),(1987,56404766239),(1988,33612735627),(1989,26289259703839),(1990,92324437),(1991,14866129955976),(1993,25854794034713),(1994,4566173758381447842),(1996,6597218146119605291),(1997,12815647716460587),(1998,1466518283259347250729497),(1999,196383),(2001,6838365632402564),(2002,19662508932622),(2003,12515685461023),(2005,34021169339),(2006,34418825929),(2007,15489718391438),(2008,16383207117454),(2009,16385488818830),(2010,27836912270),(2011,31326309001),(2012,195425),(2013,13237654554444343),(2016,8460704184640718),(2017,17209720658091),(2018,15489719176334),(2019,17689007448744),(2022,32797448837),(2023,2292129433137478712),(2024,16520376848465),(2025,6415121025106489),(2026,10351220562611727),(2027,32123213450),(2028,9020692878362680),(2029,26486067365),(2030,203589),(2031,64072393),(2032,23801450149),(2033,199467),(2034,43109365848),(2035,31317905573),(2036,5174431337616544794),(2037,16040145817797),(2038,31854777994),(2039,17349582624945),(2040,41221651002),(2041,201515),(2043,10351839440555526),(2044,31871319250),(2045,4548088990866711756),(2046,13449174318341663),(2047,30914203279),(2048,187185),(2049,15696548432516),(2051,4547982818466699436),(2052,2273154701721233337481),(2053,191341),(2054,13246176440648247),(2055,10527142423055887),(2056,185137),(2058,16455825723560),(2059,12963875762264144),(2060,10488935200082447),(2061,4439684908055109270),(2062,5840788570236004868),(2063,2309849042604114388100),(2065,39217809924),(2066,151333),(2067,34426170060),(2068,20079519484425),(2069,10351841726713381),(2070,8777846443307177),(2071,6838367111687812),(2072,17693033718440),(2073,28870920663088),(2074,4439367835580964490),(2075,40026002959),(2078,17002750096008),(2079,4494255868357217430),(2083,1140252706043670165026466),(2084,31585291913),(2085,32275025067),(2086,62740651),(2087,9859947972275208),(2088,55941833),(2089,16941089329),(2091,196417),(2092,2291115287920153),(2093,13081847623334),(2094,13767024849417),(2095,219935),(2097,4406446558069308),(2098,2290119863566102559),(2099,9024343485289144),(2100,2292234781706976316),(2101,89440853),(2104,19662509981206),(2105,213885),(2106,8177645703238280),(2107,4477020784589884),(2108,2292090394560708118),(2109,2292129221737740344),(2110,12006477221910620),(2112,108053077),(2113,26267917779511),(2114,8777839191879318),(2116,211839),(2117,196449),(2118,4477018231303711),(2119,16455819415183),(2121,3418733988575288),(2122,2292127782252592666),(2123,1750639124755791386),(2124,13449173915688479),(2125,185157),(2126,13378666921755195),(2127,25550483114),(2128,11266773109731375),(2129,8777776389260450),(2131,11263474170355737),(2133,17626208514231),(2134,220001),(2135,32805857988),(2136,3802285379269584780348),(2137,19662509993503),(2138,64073941),(2141,34426185915),(2143,8744165195290),(2144,8777913827689634),(2145,4620287239821255245),(2146,215833),(2147,181017),(2148,6903987312525075478),(2150,6363555563936964122),(2152,26267918560799),(2153,9024343210291383),(2154,17626207197893),(2155,8460291593556135),(2157,50409569),(2159,4477021053038654),(2161,196431),(2162,34423030473),(2163,64072345),(2164,55465242143),(2165,196473),(2166,6128983214411520585),(2167,2292234987865406524),(2169,32798240409),(2170,26328300025904),(2171,62759567),(2173,4476739051877944),(2174,11267597743453752),(2176,4476739046882841),(2177,34006988471),(2181,8743226719766),(2183,34006988466),(2184,16593392079502),(2185,25871438343705),(2186,3027142627610009571910),(2188,28321164849200),(2189,66450133),(2190,11267735180828201),(2191,17625670316183),(2193,34020377289),(2195,34426188475),(2198,32797451427),(2199,11266773109730857),(2200,5912387943879447048),(2203,13248581618389529),(2204,66431641),(2208,17626208522393),(2209,17625667169945),(2211,51304494647),(2214,13766991557129),(2215,9856648229432328),(2216,8918925657080994),(2217,28321164851248),(2218,26328300023856),(2219,9024618767167672),(2220,19662099985433),(2221,14645029713793112),(2222,16248049867460),(2223,8670227180917398),(2224,34426184421),(2228,1173624313927755136056),(2229,8918789691376802),(2232,32798240951),(2233,8777846453801656),(2234,19662106279450),(2235,8743629372950),(2236,136803731430649322674380170646268425),(2238,1951427610150745147714569),(2243,16863704746628),(2245,8777846447239273),(2247,26267918593086),(2248,26267918594622),(2250,6677217972756),(2251,5912915709459204104),(2252,7984501533204),(2253,51430864984),(2258,34022474448),(2259,33483506384),(2262,9024343216869048),(2263,290681581417453893118873634),(2264,11757088458445326),(2265,4477021455691838),(2267,14113573512326),(2268,66431689),(2269,14321487286926),(2270,26267917808190),(2271,26267917515835),(2272,14045661966473),(2273,32123213455),(2275,26267918594670),(2276,1035021108688100298792),(2278,16592989691590),(2279,1145039672863351646028962),(2280,34418830032),(2281,66437845),(2282,8811376985331844),(2283,26267916729371),(2284,26267916753995),(2286,33618519735),(2287,4620604254468545224),(2288,13449173915696175),(2290,2337664474302238000290),(2292,3534680502528812543513),(2293,13764333998724),(2294,2365749343790986000044),(2296,16589230019214),(2297,30655221957),(2298,19670831480345),(2302,8460705125734572),(2304,13245351814817880),(2305,38401764895),(2306,26267915417135),(2308,33464595079),(2310,26267918564407),(2313,32125832847),(2314,9024343485272729),(2315,1154438325033162529392772),(2316,28507738309),(2317,3811453721503374023194),(2319,16383207118025),(2322,6903672856501586966),(2326,16313948932740),(2327,9024343216844969),(2328,166693),(2329,43646994948),(2330,1173570163732780195902),(2331,17143548969655),(2332,4620463861112598697),(2335,24274246069785),(2336,4422058708693517474),(2337,14327750679119948),(2339,17212802430649),(2340,34007774903),(2341,8495405637407368),(2343,13238067549745208),(2344,156459),(2345,8740416812575),(2347,41775033887),(2348,53303467),(2350,2338043516301079040674),(2351,47270109257),(2352,55447416351),(2353,12963875762249776),(2354,34022458043),(2355,19739566464062),(2356,3418733584072218),(2357,47270111824),(2358,4476745896717849),(2359,2236207379969595496098),(2362,20486201562639),(2366,12527377640984),(2367,9857679029449236),(2369,6204085402391049),(2370,17418436285572),(2371,20075359522853),(2372,15421656855129),(2373,26332602871888),(2374,47276933720),(2375,8918231200126116),(2380,17626208789165),(2382,8460703375923343),(2383,185097),(2384,529875341137308364835844),(2386,10315903189158404),(2387,5588936221332890646),(2388,4477018232093751),(2392,47270115353),(2393,54075014),(2395,3501067281795452036),(2396,8177439543233672),(2397,1173429427743359489371272),(2401,9859946764315668),(2402,27430351021060),(2403,24206058496073),(2405,4475093415652895),(2407,32275012803),(2408,4620181701090173071),(2409,620110290868098563024445583),(2410,24204447887437),(2414,47276409436),(2417,17622441762509),(2418,2183901753894006825),(2422,28504840256),(2424,10492235617949223),(2425,4494257382739767465),(2426,61437099),(2428,24202299088457),(2429,31328406153),(2431,16592452820682),(2432,34022468292),(2433,13449173906783279),(2434,8882986581084364),(2436,11439874102266884),(2437,25028950543948),(2440,3948284123828234),(2441,14389802781321),(2442,9024343482921113),(2443,27692703370),(2446,32122162831),(2450,185127),(2453,10736186660490244),(2454,11551460053007),(2460,3947665647750671)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31350,get4 s31350 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31350 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x8129f094b7c41633f52db279a1bd23fd4f2254967a23f96060749a9145ec3ba014495325488fe58192e64b796824b686926b8a4ca07994f259f94b65049152844958e0a2c69216fa0b639d84aa0a297ee3b38e362e191794b6d5ba4b6955e52d55e32368a9d557d55e59c968232394f1563cf6a59d9ffa5635413557941259c49532549672557c8fe0959605504d7ae69e49535a095e253c895292950973ba823219f90954b8ce3e48ea4094b6c8fe093960533bceda8f04cab32b8f526f148ff5a09a6233b88fe32a97965fd95e133bccaa59c89532989a7923fccaa59c92da4b8967e5a0958e19889525789412189952a33b967a52d85b223f552b278a36523fccaa59c967e5a0958e198a0ee37c92e24b68cee52d88fe59d8a6639d8a1a3b28bfe2fe952a589845227791d77f286c133bc6623b68a662799a8e2a6a1be45491563988e5a844a0e63d18f1e3c68cee2c491d6382495353c967e25495ba12a955e5a0958e1988caa23f967659c8a661aa934e596815a5908a9a66891523938e522f9979a59e8162336a222096859e0798a1a136822615482920a89a19590c9ca27889e6277967a52d96268798bfa17ea49638d8102801495359f955e5a0958e1988caa23f96763b6967229992e64b78e666fea1be48e89ca27889e6277a15a59e94b65898a9e71a8bfa05694f25909c0e750816292589528f851cb18986461af4cab472967e32a94f22a496826ed95ba6ad96420099ab259e51cb5a08caa53c864a472967a3b7825252d90a2403923e6c1958d472ccaa53c9e826b94cab53c8a864b695e232a967e5a086666c3967a39491ca094923248e94b6862a0be27c81ca827a2f25ef5b0f5788caa59f96823b694f2199958e6c1923e42f9b0e59d825276994b6557855e159857a56e952a0a484aa1365b0f8d3825223d94b659681ca4805b0784ca60659d965a6c0c8f68d35aff035914132ad68232a967a6bccf568934cab32a96766bc958d6bed79a42b5af336685826b9c25252d463723986356b8ce768425adb03282e566ec36a044541356e8642189967229999ba52d9ada6b994121b0856a158967a54a9af258989de2a69ae24545af31138c0604183a60a4955d6b9d0ae6b8c19290194f166eca662799fca66e5adb59c95ba157941242ea15a6769bde279967a17294b56b5c45619186c16a1c5d281648ff59f88fe56e865a6a1487b21e915123fd67269894f223f861659e5a8759c8a6656ea41a48ea15a2a788da69ed55e056964123fce761aa8d223de967e4b992de69e95e223f81e616ca2865e98b2e12a85525578b8631483be85148ff59f8eda59c94b627988fe454a1126b58f4569ed6723b6862669ea1615fdd6726a5967a6ad97f65909ada59d88da6a18a9d6b6d2e64b78f271678f256a5c9e28cd9be55e5d7f659c92e64b79a9652d94f26b696761668f260749679485d0ae5e59216844896a8eb5adb6ad964229888da2a791525e69ad7338958d6a5d6726ad964229889e62a691528449ad659d967253c8a766a55ad759c94f26fc967a6b4cf5289357f759c9ab65908a6256e8e666b496765fd94b627981ce1598a9a454916a41da11242f851a3d286c6105958d5fdd5ba6ad964229897f653c9d4223480ee6eda596589967a57889ca3d48bfa3bd8f2e92585fa0408ead6b4d5ba59c9ab659088da29897f72a797f653c5ab7056955d6acca0a6a6cf568555a9784c958d2dfcf2a3b08ec62dfa2a16a4c25659c5a8f394858283d5a874549a7b844a40a5634ca3328829e4544cab3d799f632a96422a492e64b794f2009967a69dca0a8b55a67199979a8a95a63198958d697c9aa2639f1d695ce362ca8ec1693e01e46e5a472e19ffd384cb1e38451e320c879e1c64e13251a03a4788e110bac99e14c82e9690cc320ed4ed31faa0110baced20ba80c62715a3f2db82f699c402300c80220445a3b00c80220425a3734b99c534acd2a6715a2f68b806601b9de168bddde01a9e05379cdda37984e568ac5360b25a0b08887ea0464ebb962901d1f7ceba1f78c19127cdca1274b232c880667c24d0b0188d0a0385a0340e904e67fc2c200383b166ec56650459ab159a4fd664c172076824565cc172197824284b9cad65bce6679a596b76b87a67ae4047012802e057402b011802a057595b2d1a3e5653ca12282891d565d596116957d652cd4a1ea962d342cd0a09743cf0fe8f327d58ef20f359372c08b661ea8d3e2ee59132c2862e1c690ca40b590b0e098fb085810963dd8f68459be563dc9e22a8487b442a11221e58df1998eda3d19f3e8ac58173809cf93a6c9f21608e992f8ce7239b8afa38a8be15faca0a2ac57e722888aa1de81815e9ca1a3b1575f02784120b0571702c834e045477f2e3877d5c4ce6614656ff29f8a6290d4f4f198970d21fc652850487b21f887a25fa3b1261c24609089822618a3a28f88828718f4d5acc7a61c654571818d19504c64287e4af32bc84e14fcce0283153d73d89d7d) (packedGroup 6 0x240d33a2a285da24d934a240903d4d5c252494534b06693124b28a92009925d4cec19a4ce942e50981d24dc533b4bd93364b58a6220288c64ab819a4ce938208c99724f2533b2779b7e454a1126f997ee4e353374b293330569271042c10a1fc52e327d9bcd3c6cf1a839a2b51fbc7021c18a0624187ed07cc9ce62f419b4cb927e49781f24bd819a494867a08c92e20729cee4d5931d066c24e06692ad382c3360c49e2507cc19a09592ad066c1f2494825206692f52a7c9d2262424329b9751066d2d60908a9e1c0819a4e2a6024dd9f1a454a112382937e4e38cdf1938cdd382c02e013804a00f8f524e3a28e65d935d066d2d60908a9e066864a4b582422a78ca292988ce4f08a5e4e8419b08c864a2a48702522a6020669a992a7ce863b78a66497864a08ca12a2a781da06693d92a7ca661898ede19282328388ffe0649092839915285885fe1808f1e84e9f1a2a78dca30c8b1222f8e0a8058c7d090c1f24b593324d28a66090a5f24ce8a9d090c2321929152064824205c93354d2c1f24cc864a5068ca24d2533b4ce88b6233999a4cf541b4b588ce4cf93c34b588c622d941a66694314e8c702514a60251f53571c0a6024c188fe506983107cd2d607c932e1938ede4e8935607282324809cee4f053573b7864e4de89e64d599d94e8c93607c8f061768a8a40f51632828f6645841f307c925d4d5d152844a6064d541f34b5864a0478192403915248f895e07c93a233794767c69465337ceea3378f454e8c11e064915225781f26ef93a27c68aa2517941a51453a351c946a32a93a16a6d476519a4d24f641f34cb8a0a2a2811e403923e07d8eea6ed9fea07c9a9a4c75feb3938e764f6864e3d05f9708ca4d16b5dad64ef43c72a283c571dce7671d5f931c49db9670c5823949cbd240c9026705f878399add066c19a64559d72a299d56c4c9e26c44a03280a15d71dca8a2829c757dfc6869545f7b2948a4a2715f5319798c975dcca675d5f4342a904d2c1cb061e99c357cbc3d24345f1f3ba9f1d7c8e15a96e5f1f8dea11696e4ebf3af8702980496b676896a8c74ebf27f8ebd7bfc9e69545da778b84ae7b25d671159d6569dd2364439c25451c256534914655b8a920949efe559a2463d79a767c79da569dd26e49c9a757c7d16224089f68ef4fb339586560769bb63ec5eff7c795465538e5619581da52595726ed9f0e79c9efd7c7d56a5518f5689395726ed954969eda7a083514745195716cace226ca51474519ef17c4c7127995ef30949495451d54255b91467bc9e725598f5e53481ca73ea2ee37ca1765525ef355b9ab255a514755b81f68e991455eece7616b97b97a0ce762ff85ae3b35e731608d9979ac2565535bff0738e566ffa2fa3755e076eea10177cc1da92b9711778c65a874856688c57bb2828f665ee5ddf0a7a2a5769d1a25555d93189a1f5760c4565505d7f1989541759e1ea3d15d5b812a051468c02655a439709c826e0e5477f468877d755d5562349551754c7e62475d4304c97e574ac36a726414390f81427634bcb39c8bca3b35d2739c8e6e371a48237051cf07391cd5acc0625ac41f300f804e07c9c75664c6826645d17037a29d744c52612b4ebf9808e2e7658ebd73ac8f290f4ae32cb8e4a2b88c15721c0d27215cdf86399a905dc42a0279faa05d8fce40d5cd330f8d6e33247cf21687cd72bc8a63475c972cca3e5722cd3e3a387aa0d08bc1080c20201680e5720c9c614d9ba1719cb667195c7b2d9831a719cbba9929fa93f1d14a33f42c740c918e3f182c62ef85760395c3701aa039084c0ae08481096e5c35e86b51c706991c51d1c0821d19fbe801428f364828d434c0766e5407b01ea459070d0d20705be33338cca3bc9f116f2c94623f5bc732b99f5185cf061855bbb19997996ecdc721d05baf48b8ffe3ba897a8385b8f2848e7616ba4716e2e4620975b87199979a88c5b6f3d8a5316d8c6660a786268a95b5f3ba8f4521eccf221ea4d56a5ca5e6a55a4b1899a4a1b05b5b2759b573808e528b45b333948f4d6caceee8ee5b1f390896286aa04d6c5e47e96e5b13380a3316c3df2a6f15b0728685ca0895afb39397a538ece3a8735ae71a382416adcdf24445a9338c8f363ca9a5692e8ec1489c1ca16092256a3d16e72f5a7b862a065698c23273b594f65388a5151c27a09c85455accb0a5ac59ff2db8c3610b99fd686d0327f19faa2af91b926bc9ae26589be2688b820e287ca30459a33948f495fdcce26be9da55fbc1d200957bf2ca8cc15e5deca78f842e78b56831899ad559fca6e380a1dd0f2c3ca296567b38c9677171a45d59cc456566565b722954d590d4e200995fd589c1e202d4c4f0798695077c1de80f4827313888620956071839f8556ecc123038e7681f558f85f9a110bede8a78282fa78b555f07784c553cdece3a39ec152de4661c64497340a43d0edccbe7d5401728685d291c400b00290460ed80060058495002d01a41a8009504c05e0b192e7)) (q (packedGroup 6 0x16a8a224a3421f1b586a2079869e0638a8e11c8ea20878226288c98e26692ca296421f1b586a2079869e147852e08780c1214c6d6459885209697ea58486d6459869e1a88a2253886d6214825a2ac89ca267899a263a3a2459961a58586d61a786a2063863e058a32248e97ee82f824607297665d89b56353855e4b2485318f86d642291661a786a28a19612094885261f987654a987a288c4aa48048531b5869e1a8a1e609491661b5818e422869e1a8a28658481d24fe89026ba881605684863c0885228852d790fa0ea2089d8d49aca16041a0e9246c1322468a59491d61e2369629459c6d61a786a2459926a0968ab2266899e12a92454b2c60a491526b1b586a21a784aa1b586a2459926a4afc1e64a3de6e089526b079899a491c552486c13271151671b586a21a7851e14a852e459825a08785aa030847d485c13e06040c30569cb604c9e1206086220309f79459cab22819165480cef667d8c4a18851671b586a2459859612251671b582522ac899626397ea1a7855e1a8908a0638a8e113863e165847e05692023369bd23b59216459965658e86c65fb90b65b697da45ba18a89b521747296a5480cdb22288c4a43b51cb1b1a0ae3d151678aa99a1422c18e1b5908a36a8d7a4599cb64728a561a791e37848fa5472d08a36a8d7a750818d459c81675050ef2958fa5422c6d612283861a7893e1a8503f39d86a13c6c60e2964ee756484565a14ebf1e688cd3aed5023a3c6665fd4e434869239384ca66278a5168e34dfb0a49739347db9e0424cef4ab9306115927d1c7c7a61c74ce7451956631c955532fc132224a62d328cd8694e4c6b1999215270c06a38442eb27082e9316c0626444c0b1928ca1233c06e2334baf04f9d8d2e7cf523af4b1f2c591e107cca6207c48fb2c988f929fc3e25c044972078495280c38e68249eb2c79c3526cc0765c543670d990ed240c70a24049676e68109227ca4e22749630fa9961254c3f65124147051926924fc69271649370739e01246c93624f487350e887103ec01e03e40db27680d9242c1da65b49033b9810923ec06e1c848cf2c9a54a09748cb020858a218a572916487b2c69f09219c406049827d1fbc8be59846f32c6a0510f1c66233b42ef30d8f45071c68e480410b071925e04280264cd42b33bd8f3d071d25e0748109066ce02708419739581ce44b410b497819604292ad065c2561bc410b4cb86661bc93120659c76071810a4b5929e675931e3b6920249f41974a3927e4b5817219586aa00f8ae60bb804a06586f24b58aee34786a20669dd677193ce105842e0ac83c65209dce772939e11c8c591bcd2f61bc87ed1fcc65285347ef4b292d622f932e497927e05c8cf21a3896626146f34c4927e1c087f24c7a602254925e1fb92d605c88664ab97364cb86f221e486749792d61c087f24c7a60225489b24cb47f349792d649f934e4cb47ef042929d1ecc1726b9419b33c8686775410b066925e074810a4bd41fb5198e02522410b095810a06681fa4ab925e1c0870600992f628192ca23e82521fc9c86494410b042819a4ab92d61bc98f64cb46f32339305042c19a4ab810a1bc870266f88fe6a5932d1bcd2524ab819a042925e6fc932d042c6f207e810a4bd46f309492f5190ce023c6410b1c0802e1c1803e28187ee241810914ec6427e5419b066931107ec53a07e8702390896107ec9ea2408866232890a4ab86f2422819a30292d629f8702246942a51a945250f8756248a4d6297a32a1c498be454915a7b68e8a3a390ea2ec912e7a787b24e581fa170933d246c9ea2408866232890a4ab86f20668c0a4b5891a33993b61c08ba67b693ba1c493bd246c19a232890a302891a2e9a59e7ba491b23294265089416935915244292d64ed9cc24dc486724089ea14e87021c2891a2198cbe49c46f306692d651b947a51688ce935915206493824e981724f2453b27a819a2408c0a4ab92d61bc8f8214e8a0240f946e491942e459948651688ce9638ede1899156839a13a3c78e0637e8c6a4ea8eba2eb8b9e349939a2b2829240482869679e1540fcaf62b689ea06692ae2408f8214e8e4a302903e6e494726ea944d40fcaf62b689ea4b5819a4ab89023e0853a2808e4a302870240f94325178ba67b89f022519ded40fd2d606692ae24089ea3e0853a28088ce42286262998a96455916a83990be84e8e026b54a0350a947a51a947e51488c69358e027e1915514ec19a4b5870214e942a51e946a51f88c6299a58e455916a83990be84e8df2280933e16091ca4f1453b06692d61c0870a14e946e50b9486233a58e3b786262999156839873a3c79442319891a219453b14e819a3029ba64d093463aec6267b0453b250819a3028702160853a3b786262588df240f8eba7a9503f8319b9114ec58251c853a50c4ebb40f87027b884ce1359dee79f9e0e01a81a63aea04540fc7027b88b1e2c99f021359e0d27ac9024c1819a4c4925e4ab92be27a8ba64d58582757932d) (packedGroup 6 0x5cfc68a77c541350a96114b7cb6e4b7538b0bf9411209ca4e209519b37b9199246ce3624652d73d493894afcb024b549ab1aa92bd1c7cb0a1c742eb26a82e94cfc31a64d526b01792692c7cefa4cf4a470188b1d1f3c0821f3449723c8495227ca46227573727c9bfd5c5c14a6f857031989f5126dc5c66a441df26d81dd059c1f6059419727c819505dc12605d52cb19f9bad39fcb5a4b24c6326e8e7a8e7480b44388090efcd020ef8c6122eca8e39fa035202c80a22e53b71c1870a4ed56fb19290090b3c1ee0b385515bcc66253554333b6942e53548bb22ea361194d432196865260b56ef1a6992e7ac477f196877d59ecf5259e56eb19896e733c9a76981567339d859e3b2566323d96650b6c3be0ee8afa0148e7e0b6548b19386666195487180840a3d154831999ddd51fc2a2136547b234a22951dc662199981d518c6625184dfb11c8df951ccbfa17e546f15ea23951acbfa28485f9519c5ae91754631aa865a6659801516d44e1544e173bd8e6e12e8e15514c8b6931544f2718b8e6b6544b2689f89510df1a454943f8449c065674abb2ae9f19304cb323044b9307984aa71a85520149d6a0ee8b927de862150edc7e7d154336138662600542f338866275953df19484524f7542b59c96951addeb21ad9e89509d59a1149535505c47250554231159575506cc7235454173298bea37142b33c182b245153fb3f0906d4f6d20e5d44c632078c614f3cdf28c54dfb2ff8df94f2ca5618646eb1ba9e621b59eb11bac6de1ba53c716c8e765e953c3519946201453bf19e9f1d1bac6ea79753bb2cd8b4a3b253b722c81093b0dd263b053ab1a38ce25e653432899fc91dfe106159a2a9150d3425ba41470518f1914fc53e150877d4e9c53614c877d23edb8a23e53a36fa885a8e8433376b9e0a0cc9ec14e7c05e4e6c0962d9a541388cef61884def1c1870a228810912dc4b61864a6b3bd84ba3888de637b452f29a852d4e5cdbe2de8dc53bbceee3878f294dcc7fe92746774dc8676607867a62d538b38ca3594dfcb362d0a5a12f8ca1a2f28e2a2f897a54dcc676617483f235871220f535f2e08c15345cd1614793514d5c93648c534f54c952231c95394d2d8da5f5868e64e534754c88da54853435bb87125bc4a1f0788a1d4cfc4ba37b533b471862e145496b844a15a25a52bf4af9fa615e85625cf533786290b621f95a14c7ca1a172a2ad062c0aa22481894b5cd2667152cb349a391062c13e06252bf4af96e67e996f94afd2be639857664352bf1599fa663b528f4a38662199980d4a3d9e6197989149acb0e0cc9f0932ccace32c4e173858ded486cb360dd8c11303cb360dd8c0d480c2fe34251e30d4a63946bc406219a4a211951a75e4a51227389da5e751672d99a4d17cdeb279e85f278f508b0378ff53abc2326c64c5b7dc8f15313c44678b4a23619864660949a79099e2d255c42a10e9e29246c5c697942bf10582bd223c422119460b0c386090d2c34a74448730d39d690afcb6e0af4853102983d205c0760de98f91fed0d6469918e9858bb9177e1362ee44f313c85de7f891ad1b2c2165f8460b2d9975d16acb0e0c08b662ee452b35da539121c4167a5439f1e98c59086c35a72641072db8dce71b8cfd02fc0be06386d608681062388d820e74107063821a42286d6041825a087de6e72c4107063821a1da80be4229cb62a386d60948a161218dae7e3821e04187fa14a9bd67dea0063ab8b466a18f323e0452b40f8f7d121ca1649aa0624b5421f07986a1086c21e02f818e1b5821a121869e3df88723dd4487063881602f86d6239839e3609d41086c6d608691620e7421b1b5825a286821a1a58c4e16c928d086c6d6096903e08685b247781e64b286d6096818e20580be72d8a8e121891a81844871b5818e255839f0568485087c6d61a880be063852a0e78aae08785aa36091662959d4116ac0be1b58f723bd9165087dcb6094a3d602f908a1b58f6640f848612285ae16a853e08745ab4b29165147cace2b48d0d0e7c0be1b5825a0e78f7628685b24af439f72d86d614a8ef6478421f0a4839d086c6d61a840c359194f65fb968902fc6d61a89d0e086818e2a38852222821e1b5908a1a788f6121848a29689a626a8aa602f80aa03083ea147839d087c21e1b5825a16a8a221b2421f1b58852086825a079818e2228a8e296898e4a3421b063885222286d6086847e12288f623c821e096452b1b5869d086c6d6086836e0d1852a266899e154860a1a7452b1b5869e086836e09b908a214a1ee063888e2e588ee1b588020a5848623d825a079852923bc03e012818114ad28e096421b0638852223908a08688ee14a839e14f85427de48ef086908a21486d62a9825a16a921a0e7421b2149cb61b5818e02a88ee086818e1b59cb621480aa23b81e6642928d23bc25a23b810d459c6d672d91e114bc9d2876452b14a852e7de4f032f99151288c6d61a8818e21488f609681e61a788f22228a8e087847e))) (q (q (packedGroup 6 0x97800a4048ac612645a70dc837619e444b13b831224f443f0e0839110cd2a20e5c18e27f9dd10e4c6a27ac91f260d980a1a1987d0e0c6aa1a89eb2518984619443571e0890d0c4c3820db83860d59dae7829ec278b8b0e2d993890c1cb7602982c10a2c60a78b4017061801674d9d3e0a2825a0e494f61a881e610c996d0a2c28a53d83061a49eb21bb85a61a5868e0e543070a294f609383127ac86ee10f85ce0c1443f19d86820e5d9ea0099a0d0c4c28a53d824e79886ce65b83062ffa45e0e58df20c489a678f843e774818e2eba5a204f83a60f89fd910fc42205c9eca4bd965e3418d028514313685999e874920e893958e18e9a110c1d3da2fe8a120c19dd272d818e2b5a4950a2c44e74d9d3e0a2825a0e480be774831207994f610f996e5a4960a40f8a1a699a42a5138c4d10fd4f60a2825a0e483120799d3674f99ea0099a0e10cd03e16c8a1a90a84aa516428b113847a09386e21b586ea4f69e8a77a828a10ca46e4d2843e1a3869510fd6ce16198ad10cd4f61a3868269c428b49f98da0a2972615b999d0c4c6a20e4401706183120059e623b99609005c31200583937ac839251d99cd0e4d47661d40170c4848a09694f665b968640f8016247866a7af43131a7824e0c49e6253d996e10c85ce1bb869210f9dd256489a678f8bae0e483e27b199f663d443f798959210489a61089e2e78f88ea7b2443379893da28483067749cb62b59dae10c9eb21bb934a169830a7249e2d10cc63e1a486de7248e0a54b430779883067ac86ee169843d0c1dd3674f863e1a486de0b79e2e10483066364313093869e113846e1b886ea7a2843272d8ad676b934a0c4834278b90427b044331b59dea1b8844e1ba869e11b9dd2259934a10f828a10c844a78f9eca0f498f90a2d81e67a80260a29a0d10fc9b2112843e76949b3607991e685469f74d9d3e8f6956d19ed96a7b0466b59188d649144472359645107c2f20e183820db83567b09dae7829e2e2c3939d0bbdaca69c866a685418706182ee6248252872841e111867a1a78a0a5ee8e760469dae26c948257580de545548382c811e157857a3ff8ec6548a0e637c8e32641953926cd4a2532949226c94811a7d89210784461a78679288c1ca009858283c96551a7c69e7ac98aa199865e0099a2119ee1ca094867a5ee987919ec2525224447094a1ca19e869e7ac8a2223d8445288e34e288976a523548756080de543444752384465ee811a76b94e603794cd111c18e774948e53a94ee53f94de53994d616086467a29eb21af852642b9e2e442844670949ff538957e05c960126cce761679e8a83383360c1831e26c46976d180266de4677696802669b42ef061948665882563a18d2219d9eb21a9a46e1699e8a09386ea1b586960bc94666178bfe37c89fe7b097567ae964665582322c286f65bb90960a78eea09a91165caa3ea7358ffe4038e5a398909248fa35e0bb86015cad77214b978d5bbdb661c49b2d521c25619d94f65e7823209386ea5df99724289b7a6838ffe4038eea424923e52153db0469dae52e962a037952d1a5c11a76b833654b440f561817258f4187061972a62486964f696ee6ac869a1039eb15bbd4e24f6dab25bb46971a5972a4f6948a614999667195ee82c9096157857a55a84927ab95355bec2325be5853009965639499960728582729548b5d881ca584802673353db19e93da632948a64353db4f6976b160950687d94dd4f6d6be5b6864e6f9a0ae4f6467b61f98521a7980a19e9eb15d8d7620099769665dc5e530579f6a980266b0577f5e7977d5cac25666557235c880265ca59c75a9999b0099655665c69665fc67653d968652e969257990a2403923e902959165cd7ee6d19aa6768977d269c3fe101840a2694697094824e624441f107869565bd68a659d7ee591596309594f555bccce55b9ec5655da9e6ae473b1ce995604752e72c392e54f6c6be53f858252349137e889127af41874f6990e061996112cc66612c59636439937538961a644c67e574587b0469dae61e94a562ad8aa6bd864a6ab590f1a79eb163bd64e1c4963162ac66619f9a8926cddae78289b278b53db095990e31993da57996925a394f663b96454f6db766cf9abe62a9b7229c829e4f6590f63d9ec5642c2327f458fb7a29e0a0be832a17b9dad63dd68e5918c725a1556f63d956d5e7c0265e758f765f8c7265958931a79891190ce523b6864163bdc1e0a7920d639c07275c58671a387b233ca4cd563d58e66746df1b786ce61946df7a286de7a145a31a285a162fdffa55f589319d9eb161ed51a03795f9619c6e67ac461f200861d47dd23241e91f5617cf6a7a0583f844a40a55f4c6323c8c6276657ff11d8f6a1bb57df5f786625ff5833535845653e54777a4947662d49a77b289a67745803395856a3a757f73058db95e9cc360258b6e10b82c271b8cf91a5c6967ac579379c94d55d9e0a65a75753198864e55e55971149595202c80a401461f937861d) (packedGroup 6 0x2199dd204c815d106c1367989ec67b08d4274d9d3e247890e36da5a22218d1a7748f1a7ac841a11943670029e0a79883227b186f240890d640590560ba8a920d99e3e2478d2235d9eca10284650d9c13679883221bc9016415901240c800a2a4891e3488d767b2848678b888e7119dd10bade627b19ebe2919eba7259ec23719949024dec67828b1a76b8a9274d841e7af82de1bc809240490261f380824528fae4539ec27849e3e0ba87821ef809a7b28d8632889167749a1a78b8b8a4748d0d0bacc327af8a928c3891e2439ece3488d8621a9f367b28a663c28b5a0269f322ed8cf627784363a2a4690b7de0a76b9d3674f82f20cc82fe0ca8daa78b9e8a245891e2e187de0ba876a0b789c5026cd2670240937ae9ebe2a49dae2c6825e409914e1a5891e1e098a293591522739d3274e83667b08d0a024808e0269dd244b8ca22d79eca3498bb90d9cd0a02380960d946973488daa3619ec27b287a6702441f7829dae74d9d3e22d86967ae808210782f20cc82fe0ca9c961f587c278b9e8a7188b860ba9bd60b7c5360b7441f22d9dae01786f240890263f0914e1a78ace2cc8b467b09ece1ea8d3e4cf9c8a0389e2e7a2808a10782e51a7c08276ba3e6801878227e80e2022808e0259dd278b904283aa5651a5de0a2c69dae017a466291467b10183fe7749e2e0d3a63919dcb420fb90d119acd6a94e43ab77483aa81b465332885ee7749e2e0c09a1a404825d18ec33e4628fbe70680e26f69eca0259dd28479e2d173dffe77445431e6871912fc07602aa5a20df811111ac34e11a449b12688da2bf449b59288de58743837af9ec637188320e044332cfa3e50e5c7aa1e79ec20e0dc967ae4367774904278b418776b9e0a0cc82fe2ca9b9678b40171e0838a0d687d27b09e2e7af8d3e16a400b005825200281860e0a1ca0469dae0d9839679884325424397095847d0d9c016094800a0618382872811a76b85da0d99e6210c839632983e6254a1ca094811a76b9e6218e843374d9d3e0c8830a0cd833e7829e2e7a29ec25c68b862cd853214d8c16282944d0e5dec6061801600283820d99e6234883960f79e3e46b9dd2063a1ca23da5a24df97ea4e58c150e5dec67988252872811a76b9e0a0fe86f240890d6094a1ca0469dae74d9d3e73fa4327ae8a461509ebe23d818e0519dd27ac841a52143670fc8252872811a0e583d60fa9dae78283320bf832a78b9e8a5c6836684f43970f583ea7b19e3e30c8252872811a76b85da78286f205290127f19a420499dd202f9c467aca5e278b43830e084827988256596438309485da74d9d3e0e09e620e59e3e12f9ff21268432046891276b85ce3bd8d1e85d8cba3888c223788afa2d5865240489527828322782825e6569eb9194dd3674f8a5a21a9fc6452a4ea7749bd22229eca7af840a30d8d3a33f45cf76b9d3674f9ff25ef8c467b0996a0cf951d126c25210f849a4a8818e9969dd1126c43e705811a1269dad12fc38279882527b199f612f84320469dae4d3833e0c283367b09e2e7a28c1a167971912fd34e10fc6aa56543970e09e62094843e77e9e0a095839610c98790e5c25270583960469dae0c8849b54c8456521443f094843e10c825661e4433095843110fd9f67b18382798825270583960469dae4d38452521439774d9d3e4a8814660c9eb219997650e0c256122400b00581860e080090e4c13277443830e49e6a0e4843e7989d3674f839658183810e5c39210f9e6278f954226994d255597ba468439310f85ce09584be0e59dea23d83922408ab250589968e6849a82344bf798a1ca34882f217682560e588f612fa3a250583da7ae86520f89e0a2c9806e46a44bf09584bd173c43e79885ce0e0c6b61658381173c2f217685ce32983e6194c29218ede3e798a1ca0949e0a05281528f99a2e7aea50e40490227f18fc280c9dd2063a3d606088f676b808a7af879e03845cf1aa84bf75e86061d886a110fc47211e954e11c843e7ac954219797dd10fc4721769d3674f80be5819dd278f843e7b18d9e35b9ebe2ac9eca265886e10e88ae562443f04982f25509a4210a904678b901a0d783460d69ec27829dae2c0a0510c4de2e3098105002c01609583127988016094800a4a8818e77489fe705983210f9b8e288942910fd2a20639dd20e089fd002c3127988cee06180160949d3674f891210f800a18e9dea53885ce2828e7616b8ec63b38b2e2f68802296861a20784bd18ec91233b825274d9d3e18e8a0a5fa8e7616b8ec63b38b2e2f68652774803a2229119194cb2e74d9d3e1948a5a3c68efe2009e3e343827225593ad194dd3e295881e20888263088e2a7b297be1089ec634b99d1002de625d998321999eb2798825270584ee33b82f21769d3674f859612a9cfe7a2975679e85827ae94122828e762468ece2f69eae5819e3e314800a09b9e0918ed4e2173d4125d8816657f444b67298710c4c186005825610f844a13b83123fa449b12a93c9002cb26)) (q (packedGroup 6 0x78b82125f880b2088859a6e840e72a49e0a0269ebe0bc8b1a7db9eba01b8832039878252d40e77db9eba20c80727849e3e30c849a3a88d2235e9dd231f8dd27b2409b0bc807274d9d3e0459ec20cb83027a29e2e08497e202c82220449ba21f1853627140177b18b1a2a4809a7af80e67b08d3e0678782005934636c85ee78b828a16a40170269ebe1e0817e7ae8b1a005828b46190160a1419f7b09ebe7b180727849e3e30c9d56126847236c8ea217b833677440e70e29f6e4d19eba348817e1e080e5026c0727849e3e2c68c320459ec206787821f49eba194825e7b290264538099067c1167b080727849e3e2478d867b28b5a0678ea20449dd202c9a4e78b419f01c9e1278f835a11c9e2e0579a4e0e4411736a9d51024c01a7b1800a2a49e6202481160bc819e7af828a7b0830e0ce9e2e7a280b2205428b3519f6e4169eba0f78b1620c9e3e30c8c7e465919e7f19fba2199dd23a88782069c71a01a9de5067c2f201c9d3674f8c6e78f819e7b0830e0ce9e2e7a280b208481121f187e2720419f30c87e603a891e2438ea202c8d2235d886a7749e2e7b288667d092dd045dec67988a920459ebe351807231b9e3e30c819e1e081a67b08dc62c0841a4d1834e78b41a77af9e627b19f6e0df9eba4d1883236f867a635419f2a481167af849a37183820df9521045de6201c9ec69899eba2c58c6e78f81161e087e61079ec27748d422199c664119e2e4628bba2d58871045c07231b9e3e7989ec6247890e21a84be77481162199ec236d90463418f9621c8289045cd220df905a03a8d760f780b27b297960c44093798801a74d9d3e78280920bc831e0c982f67a29ec278b80b20b29a2a14c8ed201c859a04540eb01c85e9024dec67989e0a006800a024878203a9ebe351817e7ae9f6e37195667b19e0a79880921e09ebe05f9eba7db8dc67b08d460fe9e6e7749c2e14a9e2e23a9f6105fc83223340eb1e08b1a74c9d3a22d87d21f99eba7b0806e09798a2350901e40989ce9358fda3eb914e454915a2ee8bc245b8abe2d78b6231e912e3689cbe07f819e06e40937b19e6278280927af8d460398dc612640e72c68b9a7db9eba097883240988ce23e8fae2778a5e32195221268bfe593864259540937b19e6278280722a4891e243886a02482ea77480e63ada38278f9bb266f84067ae994664f871265040e72a4891e2439ec601c9e62782886a0248db6340888634182ea67e80e67ae9bb20469d7216d8259039ddd27b09e62782825e40490321829e2e75a836274d9d3e75b8a59024cd227db8d767ae9eca0978c26404914a4b79e2e02c99b9006c00a76b809201f80e60fa89627b080ea0bc831a0d080367ed82aa78b9e8a7b39eba2b39fc213286f60189ffe78f9e7a7799dd209981260698b06023801903addae2a49ec603a87822589ec22c083ea01f9e120579e3e04c9dd2023836678b8b6671e842a7ea8d2240d903a3f3914e2ef817e34f9ebd05fc07e05781222a4891621a81d205f43670fa807e05780320d182aa2b382e50cdd16678b40eb3f79eba2589ec22c083ea01f9e120579e3e04c8c32774808e0cd80ea7af4337247890e3488d861a5886a7b291822d6843a3f140e70249dae0029e62039833e0cd9ec27a28b3613596d27799ece1d19bca7ae40eb3f783967ae80629848a45039de6276b9ec62a480e67b08d420d99ebe37180ea1fd808627ea0ea14ac7ee59243677b19ec22c09e6235083661e0841e77491ae78f81360f79fae7b29c1a808888d107dec67b08b027988d4201f813205783de78f8c321069e2e32f9eca36d9c1a2d6840a245918221a8fc5106c3fe2d98bba4539a010d9de627b1841e0bae5a624740e7798807e76b9ec60399ebe35180ea0ba841a77442eb04c9ebe01f815e0f79e3e0ba82924d142eb7988dbe30091e278b83fe54340eb3f783967ae883258740e7798807e76b8a921f39eba01880ea1e080e67749bda3ed9fc62198365039ca9276b80ea1e087ce7ae80622c586f601f813214a815e7b283de78f82ea10282663098d2e02584862db97a640b903640e903245f91727f98fc24148e5a31e9192039846219392d903ac0ea107ddd201f891e348841b46b836731b9e3d03ac91e243852a348886a7b28c2603a82eb78b8b860d49ffd03ac48671b92dd024ddae7b1800a2a49e0a0178b1a0249e620c886f2404902240990164188fc23eb914e41582ea1e09bda77480ea7b08d427068bba2f085aa7b28ac29859e2e98ea42632f83a613b8dc614885260eb9e7a7ac80e2119864600484a503ac05e0c886f24088fc21e08b1a2a483667af8d4603a91aa07d93d10d9c05e0c886f24088fc21e09bda77481322a4852a7b2805e0c886f24088fc21e09bda774901240c84867119e2d0baddae7b19e0a002809279883221bc902645390223f090d62c6805e2a482ea0d99ec2350841a65a9bda70685aa7749eca32f9e2d106dec67829e620c886f240590564049fc6020841a78f83fa) (packedGroup 6 0x1c88c8213f84fa04a812e29b8ede44e406b2169eba2c5882a68d919646790327f19fba12196b278b9ec22e183527f383de78f8866173402b76b800a00a9e627828322010c82a21788627af9eba1e788cd00ac00a20a9e627b19e0a2c69dae017832221e90263eb9a367b2802a7af8d4631f8c3278f815a826402b002882a7989ec67828b1a76b805e0c8887a4098fae68d9eca4049fc6006802a77488668269e3d00ade628e18cbe78f9e2e008c3fe550401b0568009005cf060dd921a3039fb61e08e8638c9eba7b389c2779400b0028016006802a0088676782402374f9d3600a83f20068072057806a7b0813a04c9e1278f80427af802235b849a32ca3767e040232c39ebe7749eca34c886e30d843a7cc91b246280220bc832e68e82167a240232d681062ee9e2e1e0835a008406b3648b2a5c5404300a83f200680720578132774813a7849e3e2a49d3674f8d9e045809a0109fde2459ec276598627ae85ee01b9e2e2d992e67ea402b006802a0fd905a7b089520d39e2e2d982f22d09e6201c8a9274d9d3e31b815e78f812204c97160ff9dd2348860a027903640e8fce42a806a7af817605e886a22f840d01ad05a7b08b42989806a7ae9eca2c29f32719886a0d5402b006802a7af807201e815e04c813a755955622f88da556a3e2559407b006802a7af9e0a79880722a483e60529e3e0249ec235283262c3812630f807a1e080e67ae87021628b3e05f9e2e09c8b8a0679fbe2be8e1e330417f0c983fe05f419f09c80b22e2805275d9fbe3789de606b806609686aa46a417f2c38b6616a9182461903240582c20009f09039de62039840679b9dd101ec3263528072126807a9429eba1e6a50e62880e64098942100914e7288bc259f9639049dec22c39e620c99ebe7b28dc2126878270691824619fc640588520019f09024c3e678f807274d9d3e7db9eba0249eca358849a1f287ea05f82f20c79bf67a28eaa049417f12687827db9eba2339346236836a03983fe78b409301c9d3674f8d3a10280921f287ea03982f20c782f67a29e2e68a812708489c5039c1aa943409301c80820bc82f604480b278b4083943901240c9fc667fa06e78b9dd20da8ea100ade0a79880723198a9222d802a7b083260398eb60579e3e04881320209dd27b2840635aa3fa2478cce765878202440e72a4802a7b0832622d8c660f99e3e0209eca35aa53a2479dd21e087d21018126024deba94398a22339012297a4d67f191560ec90f630e8841020c02a7b08b0e0c980821e087d27069eba46190169434083102802a7b08d360c9890e01e886a7ae9f3266ba50d00acd8e754401b74d9d3e00683f200a807e25489622d082f20d19ec27349eca0109ebe34c9eca78b807e31b815e78f979604c8c36774886e04140430fc8d9e5c5815d00ade0a0109ec22c383320249ebe76b805e00683f274d9d3e011802a03987f60208b3e232a3aa1db8c428a88cd1039c7aa1138a9212684324918d6e7ae9eca2d68bba46190ca5ac871e29889ce547847a1b4958257e9e3e10d91d5010c0420064093782801a2a48d9e0b79dae7f780427b080922ce9d967b39eba7798b229188b05024c3f274d9d3e7fc8cc9010c3f274d9d3e7fc828d006ca92010801901acd6a8fe404325482f22d0807e0fd9e6276b9d3674f8c6e0579e3e04c971677484060109ebe01a9ec237087aa30f8cd269a958101ade6201f8c6e78f83f6057813277484062548c020e59581010c40676b8d222d09d3674f8d6a3639eca7b080421e0806a7ae80868dca00d01ac0622c29bda94f9c19010ddae3f7890e7ae996a21a80622c2863a46c9f31006ddae7989e0a0c8805e74d9d3e0069ebe01a9ec235287aa2c3939a78b827202487f61c080821628b3e232876e1da9ff22be8eee334814a4399fbe3778041024dec27989dae7af9e0a0178d4a0c88b0e1ea939a78b951e0e986d25609e3e26984021499eb101ade62782806a1e08b2a7af832202493462f780e68fea60a054817e7ae87028018eee7ca92c223692fd05fdd3674f88ce34288da02392fe4c19dd28a89bd1039debe0c880924d18c061e08b2a2e69d3674f9eca37b8d3a4bf852a59295665a5a43e29883e6295881e78f9ff62fda6223ca8eee003969e37c88fe3428d5d024c7820c8805e3488d623009eca54283e678f840a9888466003a65501ade627af9e0a1269c960e58d627ae9eca2c983228148d0a554901200383e67f1885278f401b76b9e627828a920069ec201a878249a8b0e0c8805e40890263f0914e6f69c1a774866a7b2406b7828b0e76b9e620c8891e35a9eca10c9eba65a9c1a4619016097401b7829e621f39eba2c98a92363891e1e088b60c8805e319a05262888ce4049022297a4d67f18fc24559bda43d9dd2210866a2049eca21486d278f4017002801a01c809200583720fa9df60579fb67b3802268e9eba1e081f6779894627a806a070401701c9ec674d9d3e78280160bc80e67b0832e0c09e8a)))) (q (q (q (packedGroup 6 0x78f8b1a2de8d7a0179dd268690121bc825e76b9eba0e2806b1f68c11017c02278f89627828d7a01a9e8a0179e6e76b405f814901240c805d01ac3861b88489017c09602f9eb210984f60ae40233158021003c0062de800235e9d3674f835e12b82e603280c614795b9001c0020029eca003800619d9dae0179ec201a9e2e0c68b5a76b882a21788627af9eba65a8d322c285de5ac406b000800e0018346254405f0008962001402b2c3882a21788627af9eba01b8541001de0a003800a0019ec200a9e2e0c0882a217886201e9ebd00ac00e0179dae00a80020d6950a0cb86ca7a2405f002882a49a902243596b22189eb9001de0a00a800e000800a364800601782f2120405f7b2950a0e2835e76b9e2e5e5902a40b8862405825e7ae4007000800e364802a001821a0e2950a01782f9019d01a715405f1b8848d001de0a76b80020038c4a774808e002885e21880067af9eba78b879e480402b00383f2000401b0c59e8a132801a779400f7b29ec63098002002882a0039ec22d68d264af91964679fc64529fba00a805e76b806601a9e3e5e5a06e33f9dd221a80aa959406b7cb8b4a2d39ece7ae91e6779406701d837274d9d3e7f080b278fa06e7749ffe2b5811274881e62858b8d017c02a7b2800a20a92be4679fba462919640c800274d9d3e5ac9eba0179e2e0c6933e18b8dce7af97961109dd221383d201a9eb1017c0020d183ea7ed402b7b2800a20a92be467901a4659fc640c8002782926a76b802a78fa06e774805e78b830267f405f0d680aa95988e23a8402b002882a4af919e4069e0a00a9e2e0c0887a0199de500ade0a49a9dae000835a82480230f59979003c002258800d006de7a4798dca5c1400f7b19eca000800a0039dae0e29e0a2c68c2620a9d3674f801a78f802278b8b6e00a9dd281b9a4e41382fa3eb8a0234a8c7e7af8d221f980ea794811a3aa962500acb1a02a8ea203a87821f69ebe7ae8d2a01b90ce1c64023410802a7749ebe81b8cd634a401b74d9d3e0f58136482400f7828b1a7b280020039e3e0069e2e5e580960bf8b6e75682c1006c05e2c690420ea400f2c6800274d9d3e0f5800678b82fe814950a404838640c9e8a373a0567749eb292c8069001c13600083d6002835e54283c25c6832a7a28526148814d000c01a7af80927b080820038006008800a7988d4a20a88622549eba0bc834e2c2879a78b80e62d99e3e2ee867a460918640c90ca0b080021c640837829e620249ec20c9801a7af8006002882a02040930038f8a001400f0069ebe7989eca34e8006008800a003809a7b0809278f8c3621889527ae82f20d3879a2c2841a78b40930069eca003809a37080062d0802201d826e7af9e6234e8dee0029d3674f83e229f82aa26d837a6629e8a02494f23c883ca2158f19026c00600883f6416400f0069ebe0019e62002882a782800e7b08326020c86201ecebe7ae400f782801a7af9e627b28d3a0039dd201e9a3e78b400f7989eca0018022002882a0039e2e0bd88621b49eba78f88ce1e08081003c00e008401b0268005003c36a69140077b180060068dc67989ec2350809d001c00a00880060069ec67b0882a21680a22c09e62350882a11a9e2e0c38b660039e3e039c3de82640a37ae9ec67b09e6274c9d3a7b280e678b84160c382622d68c261bd8b023508e7e4af87a21e191964678fae40c914a2b2918a41782be0b08cfa3978ee22ed846219680a2912a379039c0767b180b20d381121e08b024af919e7ee81a5006c022001801a416400f30c83fe9219a01001c0060038dc67b19e627af8d4602740077b19e620039ebe351800a7828b1a20a807a78b82f60399eca0439dd20459e3e30c83fe31f91964679fc6406827e0018879045c01a8e1410f351841299c8466800a615039c2f62c68d2a105919646790324069fee0008879027c00a056956501edd2a008400f7b19e627828b1a008800a20a9d3274e80722169eba01b800e7b08d420c9887a23388fa404901e409878240c8fda3eb914e4afa6163218c7e7b28bb629b8c3230a8c2e78f9eee062920e4879dd244c9126182993278b81a206e80b207d810d003de0a01b9ec67988b1a74c9d3a2e6802a78b82f621e88ce23e901240989d240c9fc63eb9a367b2809e78f83fa0ff950a09f83060e3800e01e9e89027c8b60349d3274e81360629dd2104809e5d783060ae8b721ed90e244b85061409eb25159e7900ac0b20da80e9008c02200a80e679841077da8d11039ddae0269ebe002882a21883f62549eba1e780e61fd9551039c0620bc835278b80960388fb63ee903243284861c69eca2ada09a0b083fe78f409b217800901acf1a6fb40237b19e6201a9ebe351801a5598dbe371802a0089e6101adec600a9dae798800a20a885a7ae8b16006806a7b08d420cf996a1fe96b101ade627b1806a7b280237f3835278ba09a0089e3d024de621ad86ee553407b30c8b16404902240990327f190d63eb82ba09f9192) (packedGroup 6 0x456916e455a0e62f18a663b68a8224893f238091227009cbe1798f163a481fe20b898a1e18e7d0ced49254f95365339da254543374d5a3790cccdf213842ef39c8a125d642b70bb82b619c99b50bdc2f61a1868a60742f779698b50b2c68a0c440c33948e0273da321000c2ca0309b6e3d88ef211d800232b82f63cd40c316f85b6095855e05680c253d950653394fe53e94ea394a5c9030c256000815a03085920cc81d20cb433357d8e0e57b432f5a985e2593432b65994f50c7e28e54142cb16f85b60b2831e54e42cb0c7800216d85ba16482560b296ae5f097c65f697d627998ce95442cb0b298ea64e9bb663f42cb299832e92982ca0ca866e63c432f63896e232399010cac2326f79cee454a4c25b7431f16f831d0c9d4a257d9efe569431f0c796a20c795020958323074968d0c7c2560c7832a095824e0c881d20c9432b53f968a299a4a65a9432315785920c843275a4920652e4323536948e541a4da19c86da6d68df22ec88fe85a89fa539431f000825657995ee0c6c1d2537430709596890bdc4d667e42b71a182ed084c8a622a877682540031b382120008ef6923421300086e685d419b2758199000c25600040ab02a97b506fddc276e89467614003164800216d952e06f8002564968e5a482fa56f41bf000801309394b9000c59200095ca0048002540805627982f23238a626d440130008011068c5725ec401316e94c5000c5be0008011065dbde074915a6a39841004d5c66f7915284495ce0c49c3d000c5b60c185da15786e6000953615785da16d83061b980020bd96a5000c1ce2798a7a1aa8e5607499526f79152456907645ba18a7c98e9e961820e016815a000862a3c3909e426906a3f5821247181be7ce851624b801206897d20ad81965cd96fe1d9431765488fd0c4d5761a394d90bdd59a0bd94fd0c1c5ba53081d252343033948eda380854a72f42ff076868a864a1a10bed1ce1a1908290642f707691f686842f35aaa59657242eb536802656c42e766695050b7d72e5ec42db23b89650b2d7b63ab9a7d0b1d97638c931e39b84ea39ca23e09c84e26c184c6416804e6c342bf37c8f1280b8ec90a5c8f20a542bb4ea959d0aac07613a42973da998e2fe8ec10a3d5c2965969d05dc69205d40d744f914242180d6163428b5b696ba7df96b50a1d3be535427f4ea9579097dd7606b825d09cc27a89642673a9a011097c2962be422313990fa138421b2b482a632999f9084d06a3e59339080c29a13a41c337c84e9027d75202741af3bf83bd06ac2760b641a71718df9067cf522f8418b1ab84f1061cb1e3ac8ec9040ca16040412f199812d05fe3368a3414f37c814d05dc1e66b8414f3da967504ed20e25a921d04bd0ae31a81928448a2a2899a2504ac95e23f412715b9089048ce1a8ee41172488a6e437410f5409d0a5a8410316681e60408225041dfd60f68dc503ac56e03791ce5fc820d039dda26aa40cb39d81e616c8551031ca6e23f408302097b102fcf463d28eda3ba8e6668c40b73ba860102bc12e98840ab5b680265e240a35909611027d912538409b2488a9d025dcba516409371296c9022e40a56640835e180265b5407b07296f901cc72e318406f2a08e668f49bf901ae1d63a640677129859018d63203794c1017d99652340435439532338953d00dc14a95b402b90aa0ce003402302b80b5006d53210f960d005dcda3158c5e72b400f63983a5002c1120468a1a589400774b9d1a2519c11000c002001800e35b8c3e00686760fb8b4276b8cc60059ec200282f20c682aa78b801e117400b000800e006802200240172de8015008c67676b882a21889622549eba7b083460db85a62c280625ac9e2e7a290c643590da0258b660b1401b00180020038d6e0029d3674f9e0a00682f263e802276b85ee78b83027b08b2a26ba02a6fd87ea3aa89c601c8211008de0a30f8d6e03482fe0cc818678b8b7a4108105006c00e0018002002801a76b9e0a2189eba2c9806e0fc8d6e120838a7b0982200a401b782800e0108009003c006000800a7b1800e7b08b0220a802278f826630c805e78283ea01982f200d9fb67b39eba1bd806a76b85ee78b8b66006406b0bc9fb67ae831a0d096b278b9e8a431834a13290627799e7a17c91c5019c05e78283ea01f802278f8b020199dae17b837278b9fb67ae847e1208d223619ebe1e69c66774824e2b540670179e0a0fa882a0199e2e01e9ebe4cf806a4619e8a432836e5ac9fb67ae407b0089e3e20a885a7ae839e10aa1ee774406b025933e1ea918e3f0820277940670348b8a0d182e67ed808a7ae996a5ac8062984405f0089e3e30c882a0179dae17b9e2e0c085ee78b8b660089e3e30c8b026939dd202aa5662249ebe34f8c7e467901a0a1405f2c0882a49a902240990d63eb96b231f9eba34f885a7af400f00180020039e2e2de8d7a7b18962782802278f8c3201782f20bf9dae79b9dd246e9046019806a7ae406701b8065017c9627828022)) (q (packedGroup 6 0x948f66458a1ca0929e82542811a525a0ba15e859e76a424b525954607291463b68a82159a1060bf85a28748e661df923a09a8a323f89cfe23f89da0838faa8a686fa02d418b55c821a1609562451818a75f9b59086def255841ff13a905a59c41ef542857a07b40b73b689da24885665cf806e6a0a17e70380a62dd81b206d822e739975d01ec62601e40af3b6866629b892208c92ca6d886260d198de42480ae02d41ef3a39541070c77631441bf15e86c5061c5c606141a34199f3e261418b06288fd065dc4a73e418b094825653494965539c4237c9cfa55c41771d588c627781ca21da4bd045c27693740eb06a8e21036cc7283e852d00ac49a58a84465a1401356f9e2253d400f2948a4a2e0a2a1000c256045800e03a80021c988fe32a824e65f9f1a454a11200494de53594fa9029505004df1a454819229781fe00a9d4d000c24e003811603a8f5a00080da1a986ee11b8176004812905dd4ba05d95bd004df1a454a11200494de0c794d9004df1a454819229789ce0a381fe0049d4d05dc2b6661952d045c00e93280eb09580ea5a280ea53f8116003a49257b815a0cb40eb093800e0458176045800e074a49205680ea29894e905de4925a494ba79194f5045c17604594d905dc25604594fe000811605d94f653595061a1893648c915a8de8a2696e41770b7811705d81160c141770458256065411707495c609381d25308c8e5a940db00093d66f186a500ac01292995e9004e1020a7827d003c2560049502003801253d400f0568a66000800e0458012036a46e5ff8f6a18f824e257802a52389e62a6915a43a89e653a950653988fe533a1be2348712037a32d045c01253d8116036801227994fa535950607094de390a409045c0120b740db004818a53f402b003847639d80022ff829200a401305d80125a340d7054a05d004c17607b95e608c80125a48eda07281f6003818a5a28e764bc92ea2a184ee00086aa564815a5918a7204584763daa46e58a829e8faa2163f8911640389723988e5a2908812203895e08688fe1cf80da14b8f8e1c48df238181b27a89466035811a06f41175918a7219f82323b68a865a1a40a31c9e8e48b923648e965e83991c282f9c1e3c5824a058895e23f811620181a222d88d68dd924507bc17606281c25a24013004817706281765a896aa07b95f29298a5e04a41ef003828a5aa80021a480565ff96525a697ae0ae9151070c00e000869215181ed05dc17607041a36188cda0af89966534177299895e23f800205da5623fe81ee454a112064800e7538eda929957a7fe868e57a8f4637f84763daa46e086842205695d61cf9f1206841ef00381ea00086925ff9ae284f82da07b417707f800e0a181ea1a481766b8a13e49481ef07b815245e4287477924907fc24e75141c3299818a00380025a9a4a657b86920158fe9068d5da7629585062c18a5a3818a0749501062c15a0ca8a6607480ea056800e0009d4903ad5060a194dd003c25600340c70b996a5003c00e572800e56f800e06280021aa80c607f80ea57084763da97fe1a989e618fa1be39685da2998a9a454a1123b68f4606494da55d9cee37f842208a843a7989e3a1819e4e7f884a503aca662798a9a454a1123b680e9049c1b606c8f9103ad4da84c9575031d5ce003c1265a381a2049818a031800211d895e07d969200394f623f952e27680e9003c0023da847637e8bfe0a482ee00340eb56492ee4bd81ce47380ea41f962a82f82960b240c704994f606281260689692056895e0318eda00095925a196467fe82fa31c922e54ba0e60a481c23c542cb564999259741a30048127068812654041a30b281260b789e606842df093948d0b2c12654141a30b2a551053c1c214b4127062895e23f8a5e27382f206881f6062895e23fa11a0d095a20498eae0c9412725788fe84685da015965684693264ca93224cb8a5e00086aa9588e3e29d9cee45491564878a3a08a822e06490f62f18dfe664816a59b82de5a784760a5963a049852e053953d0b7ca5e2368c723c7883618a87163e641a3068828b09394c5068c18a25788fe846824e53241270738125062c18a5a2824e06282de530897653f418b06295be0628002068828a62d98b20bd93568c8428b062968e068818a00096923b6868a0cd41a3004818b0a2818a06881d25408002299815a5ea8df26c541a3278824e068428b07494d907fc24e527418b062968a062819753d80260569645062c18a09395c60b788fe5a9a11a53f418b29e824e46986aa0a281d20c5984e61298424d8935a394a1be3b68a6667681962489b127008e024fc9152455858607f818a844912e839833e24aa38e3c5862a2da8b1630991750c5c316540428b09391a693e828a5d096ba18c97450a2c24e46981a306881d20a241a306896d50b7c2de631434b31c8c5a96a43472a1990a4284313200805218684c218742cb0b294d61a183110d0d5ce5418682568433f27999da454a1128e38e52) (packedGroup 6 0x3df41a709381a607eca9200641a707e8f7e0a3827a069428f0cb81fa3df8a1a0698e32172812613a82a60e7828e3b2836e37a955e003428f39b8e720af828e3cc439f38c85ca13a8a1a0799672003836f2548f310cbc1fa3df82c71728e327d5836e13a41fb09482c65a1815a0cb839e85d99f60e9911e07495c2630856a2788df207ea49e62591fe2989f210e9c39e6e099f662e9b1e4479b6a5fe95c10e7c15a0e79b826b39b4a298a4a662e439f07494f90cbdaee0eb9b090b1e24e8a085ca0b141270cb81250e5c76204941170458125035c0d604940eb03a81250c4c312049425f0978125088c222049403700d812506bc1ae049439351f81250e3d1b604941ab06a81250c9c326049431f0c781250e2d416049438778681250c1c30604943830f381250dfcf3e049437b3e781250dddf9a049428f0a381250dccc9a049436f0fd81250a8c2a2049415305481250dac3e204943670f58125052c14a04942930a481250d8cc92049435f11c81250d4cca604942a70a981250d0c3ba049430b0379db1013ce2e710401b0d09686006804d02dc27a09b85ca136401b09483525a7960e4be930252f895e23f9af25a694fa025801a57040970728eda2768566874973e1df80b63f88309006d4be4bf960e2828a8a39d84aa16784da055835e006848a54c980615e80d6025435f12a835b7ab81250d4d5ea0d4835709494bd0d4d60e5a783525a6895e23f94fa02bc62682c857a02b435353e9bb66ac95c1013c3420d4960e5a796965a1825253e94be0099cfa768964a37c804e57a43530d096865a6960e5a7969609494be53e834b605819623f434309596850cfda5638c82be3ca430b0c2820d0cdc65a953432f38c91b505ec4aa13740030008179061c002061400f000800d045c00204540d700080d503ac00203a43130008311097c0020974073000807100dc00200d41ab00081a90c9c0022e4431f0009439067c0020674317000a1810c1c00275d42fb0008c890bdc00226d42f30009365077c00207742ef0008f250b9c0022f342df000a08d0b6c0025c242d30009f450b2c0023ac42c3000a3c90afc0028a842bb000a2d50adc002851429b00088010a5c002314428f0009f290a2c0022be405300080510a1cb8e15442832868ec9098d28e112424b32b812507ec9e2199937107be51e049415f0fe8125042cef6308404f0ed8125012c9e61fc93421df40470169f4900fc0023cd9a562828b7d00bc9e607286561598cb6083400306280021c099be4b88259000c2da00080460424003000815e042870a06292f6056802e50294064fd93ee38081f24fa803e73a927e3dd8cda07b403f000818a00b940a05794064fd8e0205693ee2bd8ada3928aee3308f82861940100bd27e4bd80020988286098815a4bd802e27899da454a1120a2944500bc2da4bd8262278824a042870a0a08dee73a88b62a59152844828a4bd800200b804e012803e4f081fa07c94350a2c6628c842830b682624bd818a000815e3368f7618581ee380937507bc15a4bd815e0008af62b68e4a04287027b981ee7bd8e1223c97c907bc70205780022bd8ada3929ee64bd824a20c9f061b481ee79284020a0932d0a1c02e013804a00f81d24e142630579311092c0022978a6651741ef05780020628af62b68e4a09281ee79d424b0578f75000c10a00082da011c8f624040030008d1e05780464e0936e4dd936a4e39a964de40474cb800234780464fd93e261b93fd011c0464bd8d1e302929d011c8b624040034cc8002011421b198a379056c15a049415f05782da0429b024bd415f057818a4cb92ae49789e61998e3e29d923a3d18cda37b93b622d81623c08aa107fccaa049415f057925107bcd9e35b8ded069c5ca38c84e1057ca1a0428a8e645870200b870a1c1804a2b9803e17282da06089024cc947235f88b20578d76069a62a044a079062c002049417b71aa36d055ce364ee84e9049c15655c408f098826a142405b02381b2016907624881ce0498fa23f2906e05e8412062851905ed036023907605e81fe44b851a1d781ed07fd06e40d8e5e39a84a214281ef0c282c1062c50a39784a1055c1ee23f818a257815653441ef08681ee0628a5e53481d2929859a55a81fe5528e3612a824a13641ff079a1e6166995e28681fe6c1424b16684aa0798e766c1855241282d221c421b06289ce297954696594d1084c57a2738a5e2a6916a42f915241d865a07397121b1830a3fd41ef062a1b625086aa97641c32738a5e0d2418b5589e6a062956a086956255c94d209281ca070954255988b64518eda4ea8ce211581c646f955a35588e633941c3534956255c824a5599d825589572534824a559927249b81ca28286664518eda6d8877e552954639d81ee16b81ea12a891a0b395420f181c648e955a136a0be0a682460148162208821207088a507bd56255c94d209281ee559418722a88ae20789ba1dda146061427f7da88e20588cda1d38dfd092ca0a))) (q (q (packedGroup 6 0x394834a16094d653a94e619896e671394ee43f88fd005c032094815a2a4805e3b6a1ca1aa8d22566811659394fe4c2866201988f6005a3a22ac88fe26580ae8e695ee0218fa605491162958efa1d0852e0b788a297f8df202483520a98d7a2d440333d980320058a9201f806a009803a3b6815a094806501ac03a3b680320058f6601f806a62981665ba982501ac03a3b6803200594ee03d94d500ecf663d7810e01f40331aa80323e98f663d7803201f815a3b58a563be806a02e80fe23da5fe0948082039a37a48f90be4a4813200e830602a815d04cc15a3d98f5e01f80323b580ba03f88f609480e6020a37a48f90be4a48a5697f806a3be88aa359815e09b80ab09780a903fca9201f80ba0098ed63d98f5e00c815a53b80f609480e72a480260209a0603940f73948a9201f80263d98f5e056821a33c923245b825201785823a69c4a0f340e73948a920ed982a6708e9a712981902ec2523b58f660568a9202e88f601940bb3d98a920568ed6019803201a8efa3bf8a5697f80e622a8d66057826e02e40e797f803a02ec2de024c3060a9815d01ac03201a808318fa13e518406b094844e3b58f660568a9201aa37a48f90be1b18582017406b36b8ed60948d823d9815a2a4806629597e604c88a9019c05e59994fe041959900cc25201f8f5e3d9815a5d4803257b80660568f663d7807e094975200c829e483806a18999060c7909637c855e76d406b3d78f665a840670568f663d7807e094975253f80332a48026394803202096be29c8626714809283440332a480261608032764950100cc5822a4802661a806a6d68065007c01e00c895a43980f644d93e695d4087064979a37f8cda05890ee22a406b394806a8c8407f094815a01f88fe3d78f6602e989a62796c61609b5a198808502ec15a01f88fe3d78f662a480ba06080fe06580e60204197199981659f86265d3418319996526059b5a15a973103fc66612a96526d6855e0d683a102ec15a3d9964d01fcf6605680ba09480fe5e0989a0728f5e6d38eda021807e0719b3903fc15a53a82523d9815a2a4819601740bb0569cfd021ca920ed99ee67c834a604407f005815a281a1ca1258182208807e17e9cb2763a2223608d66341815e09b8b4e0218746389828901fe1ca0608a4e1da84960568da63628d72057a2227439e6e09b807e02e80fd060c76a23d88a62288d72087416704589068d394fd045c25258c9b0204594e504fc57a76a41173b694aa58881ca0719581041c1ca07140370629611005c01623d815a00d889e0d986d236f8aaa23d8a8a005813e0568036293889a317818202e889e0d986d236e878e6c0a06a2e08de60458e822cb84aa13940ff23d8a06718a2be0b98dda71040370d980362a288f6005813e0569b0209486aa09d86d279b878e03f97e63159cda0ac8f1a0b78a5a18481068e892a22ac838a96883b22b88221041db0235c839a66980ab09483bd00dc8f6005813e0569b0209486aa26389a22948ab2228837e76380fe3608d721e3839a66983c1005c3661b4801626588f62ac87761de86aa09d803635c88aa2088c5e02a81522fa919a0c481ea1a840ab00580361da88f62658ab235c82526c0877626889be1aa8a8a09d83a60b48152466836a13a403723d877a26889be36e88963158a8a296a5ea09d81521848035005c01623d9f8a22988ae3368d060418ab23608d6635c819a23da34e59582522a480aa54186aa059419b23d8822317a34e0668a5629386aa09d81520f483d60a483961a8973a4f284b612e84ce0b6a42e04543d719882520f583de0f690ae84499a23d18eda63143db1aa83d90f7c6aa6ee90ae0f6e23a0f043d70948a8a15789aa12a80d65168e7a2bc419b094819a0f4dc423918e26045419b2a48199041caaa041419b06683b50f2d656541816705996a5041ca0e27d8a0623da34e22b8cda7e280161aa8a920f281060f483d619899a248c916e01788fe16099c20f3816659443d728389f62a480aa595858200983cd0f4d70223f964e58c871290c9ed10f2ca9228383b627d819b56686aa160819a05999f2595981623f419b60b982a06698190edd7225ad410723d9f8a8d38a0e2a4805e23d80167e288ae8d38cda0d986aa1a889f62818a9204183b60f294fe0f3c8fe541819a54043cb23f83ca009965606696510f2c8fe0f2964e58c94261c49fb10edc5820f286ba0ed9eb90f2de660edd8ee23f401723d8f5e2ac83b62658d060ac80150dac1ea17542d30b4836a5fd43c354683bf52494ce54d953e065884a73e43bb1dd8bd22e542d32d082d10edc8ae2658ab10ecc99a15643af3bd87350e5c4aa0e543ab12a940d0a0ce760a043a72cb935d0e7c5d20a0436f23f95fa1c495fd0d0de5678d842e78743373d49e810c7c64a83242c32b7881a0b042d32cd8db906ae0d6444412339d859e0b484aa18381220c781a90cbd3ba38d84dd0b4c4aa153a13e0d082d10a3d23241e833509ece327d5424f6c7895e) (packedGroup 6 0x5318d221aa9f1a01cc0aa23f401f04f80722998082929861600795ee03295a5020d4da196a55254a89ce04a94fd007c15a1aa86661858c9608a822e00795c625788fe7c69e064548be656c95c625788fe7c6915a43a91562f189ce86f8e62396897e39385ca286813a299808204095ae07c93ce02e41030588cda4a08eda046a2e68888df256d8f162528cea05b8c767aa401f185815a71a86aa1438a66846a5961ca88fe27288b6257a1ce389930a00780df054810d020cf062a48f7a02095c25a580cb8468129020c13a2998eda31c80de2368f16454872a37ca112571a31e1729af901cc07201d895e23f9f1a4558bc616c803a04e80820dd81020a88df26b795d605380b305695d9020c07201d81e66c185b239d81ea1aa91de045855501dca1a39d81e66c191de12a83aa032834e01d80b2020407300e952a04e81e62998eda3c194fe4c2a4a616695ee0eaa1e601584aa2d28df25938f1631c959a0e4969601f966601c88fe39281f224e8dda144963101cc1e601c9c71046c11a4ca925a04c86f6051930e25788fe29789ce7c6a59692991564a2929a2f19ab6879414749681d2046413304c932904fca924f44133493927a04f92d2496811a2798a7a24986fa1a3915e1eb8e3e29d930e48e8f46336814604c91527c699da23fa2364c641474c0811a1bd86fe058a22242992ba4b188d229897ae45590f620e413f496814a046925a2798a7a24986fa1bf81764ae813e4428132220413f04691525eb9f1a4b1a0a223f4133072819244b8f3a37f411b49692f204f930e28281324aa92421bd815e4c68f5688d825249381464b492a297192ba0b89ab20bd9af264b869a499811a0c241474bc81324aa825249381464c081664a6811e403923e3379329059d2f204f930e0579af24c6415f04c92aa4ca8eda199815e4b4807e49e415f05193024bc81324aa813e4c3932a094924e059929a05692c605788d64ae8a0a25788fe019928a39d859e12a927a0cb8e8e4d4857a3019265059c1324bc92aa094924e4ca86663b6813e4c389261bf834629b8129057c1464ca93021bd86fe4b18a7231c883643c93aa49e414b05c9279051d2f204c92aa00c932904fd2f205192f204c92aa4ca80324c08a8204f928a39589261be81ce27c898a48c8f4e49e413f4ca92f204f8147094924d04fc1324aa925a3949cfa8808df27359266253929904cc2564bc411702c810f0528051033c99626780cd041c5b201340ff19686c642b90ba844a15a946a10503dc9e67378ba1013ca1a3d4819e2f28ad22ba804d039c57a7454073125893227e9d9a22e8e7a01c82e617e40df29895e101ac1da01a40bb277947902bcad20b040ab8e9824d00fcf5600f409b29b8301025c36206b40931708201021ce323d48f364b582720cf40831668325019c9da01985660bf86fa09a809501fc17233c81a101bc1722028dfd018cd060ee404f0be82be3cb4033018801600ca1ca0568a92013806e594950258d802607289ee5a89b025ee966a572875601ac06a28c8a2e168406f00c8062872815a2a4806e539961e009967a58c406f00c806e6c788fd01bc06e00c8016018804e872815a01f80821c498ee73e9da237ca176576408300c8016018804e01b8922872815a25082e201f80822a49eba02185827ec82e9021d5c61659ea21ae835e799408307289ee00c85667c3806a45ba18a1d5820e1e287961e498025989edd01fc032872815a25082e201b8016018804e1aa8a9253a94fe1c485827a885960ba865a1a89ed101bd67a018406b2a08e662629f0d013e1ca0948a820568a92531805e52a948e6c08a0a0cd804e52c949e23f875639981da0269f0d018c016094815a2a48062531805e492807d018c0320058062094a1ca046815a54094ea53994ce037a2c26c7873e7e488fd018c06201a8032094a1ca04680160568a9201b953a5489262009953601fca0a0ae406f07286660058032872815a15ea20201b8dfe047a2b228a8a3a28f807e1b191ca42c90b621b90f68629d1658d961e575873267d407f00ca1ca0058666880806e0478dfe15e81ca2a2844e01f89ee0379d166f09daa3f88fee6eea1d23078cda21b9dbe8988aa62e6830e36d9d9e09293a6572407f58c96366b495d501bc57a07290028629d1658c81fe58d406300c8252872801605688f66c0a3a201b811a23f807e54d96a263b82e20189db901fe2025fb952101bc03223da3a2094a1ca0468016056950253a94e623f94ce0b896f501ac06a59994ee880952501ac0320058a0a01a966a53b95b66b49bb6577406b8559669019e17e28c806d005c0166c08eda094815a019958653a94ae041963d019c0320059b02063a1ca3a181162828eda094815a3488a8a00e80665b994ee52c92ce4b4895e23fa43202b87120259dda7b49d6257795b614f814678c842a790406752694d649e927625788fe02595767a0859e543811a521813d00ec6665bc40173b6803287282520568a920178016)) (q (packedGroup 6 0x3988e5a58d86266b781d62c48c26560917e866840a41c823612785f502dd62e050803e115958101bcd2e09088fd012c14201294e602d825201b962a5758c0a056802902dc03e01281425c794bd012c13a050803258a895e01894e6012974a61b976d012d4e6050803204e8062257962a28680b60ae814900fd58200f813a050804a041814601b806252f41070128106045c2520054107012803e050806e58a8ce204e895e5db9e065b0404f701a0ae1fc404b00f813a050804a58a80326bc962e01396363b6877e56b404f58d8ce205086623b691ca15e8396547404b04e814200f8a92018804a0139886570812e51b8396648404f050813a257915e620983a7c6916a42f946e0e597cd00fc13a257814200f825258a8106045804e052c01e6a8986e6c8404f23f813a02d855e01381a6050825258a986e7818ce266c410700f825258a985605298827c681064549886844a40a603414b2578139041c142193825258a813a02d89ce2979a4a05f988e041983900fc18a050803e615815e0529885057ceea5b0813a050877e60e895e620980e902942e48e8626856988e7c69ab258a403f57581426d8866604e829e42b86c6157814e58a963638c827200f414f062a1b5052c032096414700c835504ec14604e825252a4147539814658c9da257541470518a925399632009815a5874147062814201b8259050c18a57e40fb38c85c600f406f58a806e05189ce7c69152064a112052814260e866603e4143050807658c414723f815a5e8406f01b809726488fd01bc146042814258a8a5e273809605385ca38c827a38584ea0dc89522d0806d053d88a9659a51025c18a01d911e3df99f5018c14658a895e053807605780620079775018c062623812e0e5992651b99e1018c59e12a8eda2e8916a42f8166620941e67780a251b9622646809601882b60de416716784aa0cc818a2e8916a42f915683991528448eda29989e647a81aa3c581b206d86f62c58396098a1be25e91fa3988e5a30981665f3946e60341672e8916a42f91523258be608b8166634939205a9141059c57a51b8ff64ec9afd057db366c9977a0e5992a15e818a29989ce2a6916a42f839664a82627a699e5053d62a051963a25788fe7c69152064a11256b814b6fe9f1662341470509ad258c41433a1813b5399632074962904dc5c60d641336fe8566073828d04ac1da27985663274117199812e1b140fb58e963658aa55256b406f0b283160e7406b095825203e8252005815a2a4a1ca01a803258e965654180c66c0966e568865e01b40fb3d980f9043c18a01a4103541801e54040c389c88fd008c1e20088225029c5b20a04073171838501ac06a23f895e584813a01c406b01a960a2738a5e58680a656aa59653840a701a825a01a960a29780a604d95d1029c07604f406b03080a601a9615029c0c20409b025838a0a029810e56a40a704a88fe03081026c0960e05695fe31c8a725868eda53882520298df23c58116483412b25780c1040d60204a961a040825204c406b0948069043c25200594e25868eda85f868a7038a32058810e09f9f8a57e875227b896d043d4e2586a17e28e8a2a874920e43c8fe209480160728eda57f8c723c58df285a884623f89da1c389460db877208141035858eda53880a255f40c30948071029c0c257480a65858a6e58680721678016538a4a658280e23d9960e8fa900e48f98bd030c072167a2e1029c07201ac06a04a40a31a3807d01cd61202880a601c40a35869616005961253880a6583810e3dc8a920289f5a57e8ba673189f203093a223f4073584813a01a8071038ca0a86940a700594e25868e8603e960a73187ad01ad61a04c961239480162768a8224894e209681020729cd603e95fe574960e01a95aa881863e55f99825c38a3e48c923a071898a82f96021d49d02091406b3949cd627685766a0890a5cfa1d201a81b602991ee3f88baa7c986b237580e24fe91c504fd61204ec2520434137586960a92994e104cc1325748136538961a6ed9ab256a413704c95d204d960e5828a5e00589da5868a9a60f915104dd60a2978132574801627692a6586817e0bb95a904cdaf209641174ea957d043d60a07494e1040d4e25fb9611027c09e134993503ec15a2a4801602880320f240cb005857a1599511020c01607281ce53640534438881005c052531949a5328eda06294a600794ba00594be7058ce20f1922e48da0e6470815a52b8a725068c722e68d563c59c3a22d88d637c94b252a9c423459cb20509f61017c18a0964053532818a5298052527948e1a89bb6528a21e0968492242856a6bc94c1014c05207f805239d818a52994ca526866252f9c16338948e5e69b8646f808215794ba2828f568d294523b3405306294a6532949a530805252f9b328448082056805d014d4ca5308e5206294a65268662492803252e89e27ad87fe4a49492092835e05485960a481ea07b81360e0805237ca40203e4083454801e) (packedGroup 6 0xf807a046802e5a481521598a6e20a8c7201b805901ec566476845a01c953d01bd65628288fe27688b623088d659b803268780d28299a79016c22e28e932215989da0728a86046933666a820e21090f2441819242f9f4a01686c5018c10e012811a018806600b969201a969d018c006011c15e570402f15986562768a869349f1a04a8e3e03d802e08b915241f8192023804500fc10e15989da07d800601280363808e567dd9efa051403b05682e9002c8fe07d8006043800a00e803e15995c201a805d00fc042001810e84986be00690ae01a95be874969100ec042072804a29b8006043803a40286c228f90ae42ca0e63c78c7205695b2874965500ec04200e803d010c00604386567d3403f27681ca0128a6e2a18006043811a1af92127b590ae42d822e34b8192862979a37f820a08395ce4c8805900ec10e0018566508400b001810e01285da70c811e01ea0b26988ffe403856656fa0e648f95ce01a81fa01b80bd001c10e0128006045800a00e85da3b78626027803e047a0b208c8ffe157909276d85fd00fc00601a81fa043804a00e862650c950500ec00a0438006045806a07e804a00f95065378eda00e94d660c8ce2472894e15e94cd00fc10e02580a20018116002806a07e8a0a39d810e00f932657d81ea16796720dd84aa25395a2829812e0cb953e048806215e8b862de834100fc0a20018116072806a07e810e0028a0a16796720dd82720388aae01f90ae3f891be05680b601080323018bd6018803e545406307a84aa0488295010c0a20018a0a00296722e6810e045806a07e80e6018894e54380424d384563544063018951502dc59e0a98bf22fb817a03f951501fc1ea0649bba3db93aa37f8cda058919a562400b0288006002809e01280b63b6811625788fe2768a6e37c806a07e80d655e94de01f93aa57791164838f162528c6631c870e8ae95d9035c0a2001800a027804a25788fe29b8df2043811601a9ac60359831002c0a20018e3616781ea2828a8a39d84aa0548ffa00240b705680b5035dc8e04740b7028800654193260458e3616781ea043806a07e8a0a2a28e7601296561ce95f612a8152002c122188829629480d60a14007028805e043804a257807623f800a00780b6001862657d40b7043804a028895e23f9f1a455a0e6007807637c9ade57d400b01280a225788fe017807604394f657986260018df26b7920e0a79691001c1e66c1813a16c8a1a39d80a64f182aa97d838e001826600240a300d80a2005825202c803604381d204040a3043803607d805e2a4806a05680c60069e72535810e0d28049026c8fe013c1f613b895e00da226051404b03a88fe012968e01a81fa04195ca02696aa02d959e738804d012c09a5aa810657280b602880360128212171953903ac0a203a41070288036167804903fc0e600c40a3012855e5aa80b6028968e01a969a366959d028c09a07d814d026c04a02d801609480a200d809a16695c9028c016094968e01285b217495ca03f9539012c04a00d96aa02d959e0288a9201a82520069e7200540a3540804a0c88035012d59e5aa804a57c81065a6a40a48ea15a82f895e23f9f1a5a38252005a3ea540404b041969a5aa80b6012953a5678ce2050857a3ae404b01295ca041969a5aa895e23f80a2510968d028d6aa094801650f80b615990ae21f959d012c1065a696aa4c580b639d807612a80160b395025679ce245793aa338968e44591be0128a0a59a891a0288b9a2f68d5a0a5a09622d921606140a356796aa540804a59a8a0a02d803a01d8016257967237c8166028921605a944a353416b23f96524d4852e00c416723f89da07296aa4c58ed6295829a3d1877648ea0be8ac824628a81622529f5e7e29ca1050d6aa02d8016050825223f968e7819501041d6aa01a968e04195ca057801605088fe540986e01d95f1057c06a05240ff02d85625aa814223f89ce03f8452567414338e8015041d6aa01a968e25788fe29789ce965950103ac95e00d40c3074803502cc15a0ca409b54080ee5a340971998759022c8fe094801601a803653e810616095060268c7205694e9009c02602c40375a994fe02295ee0258252005803601a81fa050959a7788e8e571857a0e59535022c0360258252005806a07e811e403923e02240975a9809657b814a00594fe5a28036007986e03096a1025c14a005968a00d9c6a02581e616683aa12a96a60e482a600796a26ca80e9025c15e53f968a00d95c65a9801e96596a22738095057d68a298815a593414b07d805d04fc18a04f409f062809d02ac18a02a41470628221050c18a504413b062850d04bc18a122410706294e102dc18a58540a30628fa5018c29216584e9014c18a07a80de096859a287404b0288a3e05c80a21ec986628d900625f805100cc03258e403f11681bd00cc04a05080b600c962a279813a018895e00f92b657588fe4ac811a3ba864e7c68a5e454915605f908e844a0e656b9b5e3d082ee))))) (q (q (packedGroup 5 0x2e6803202e9655004c10e5a49326001a16603b819200d91527c688fe2e780a9002c10e0018a9201a8252006801600284b2004932657d811e06490ae00795ce897953e03e815a031401f09480160438a9201a801a0019ab200da0a608f40130028a92007801200a802600d402b6ac8005004c25200581ca001a2ee004401f094801600281ca0438a9201a801a001801e00d802a6ed928603e80ca544845a727402b0438a9201a801a0948016002801e00d80065699296778845a03e9515007c1ca79ca2ee3ec95a5002c2520058a9201a801a0438006541809e49594de3ba800a5368082159a28e1df9232113845a02aa18a41e94ce23f971203e829227682ae00d9f9e941820d002c00600280136ac8035002d50609480162a4806a00697920434007001804a00794da00280361858039002c006007801200b8046001801e56f810e5369f4e01280122e891568398a6600a800600794da29d805656c8c723c58df2002402f001801e536801207d8082043804a2a4806a00695ce0108eda257800a23f8df229b802e0649bba3db824633695b60589f6618d803203695b100bc04a29b801e001920e3c58c7205695b100ac00600794da004810e01295a6047819242b91522e895be01a801a5a09575007c012043804a0078eda1969bfa39981321df92324b6849245b802a53d806a013801a022845a04d94cd00ac012043801e0129bfa48c916e04c84920198099007c10e0048566012950643080424c8800607d8082046800a37c801e23f8a6e00b8fe65a4806a056801a5958c7200a8f1628fa0a6476402b2768566483921e48881923fc910242f9f4a8ba820e20fa25e1d2401f257815a00d97ee595400b00481f60029c420174013001810e0128016004802a00795ce54181da03b865600d895e01588fe59589ce7c6a4d248a915228f822a08b81927d2803e37c838e54f93de568403f25788fe4c8811a07081aa47a81f25a7870e1c5803206e946a3f4966e05b8f8500ac006005825256f804a04396926fe922e2f1803e00d92ee53d801271a815a59180de25788fe17282529048a1e54b8032158852e77f8909004c01609480060048016001810e012801e573950657d80ee14e803638e88fd008c022287891e00a9cca74786ba741403f09480b1002c1f623f8006043804a0028626018803e573805a1578386032405b04380063a3957500fc8fe043804a019803e056965500fc10e23f804a0028042189806201981ca) (packedGroup 4 0x8e87ba07794da8068091003ce8604f800689c88fe7c6915a45b81d227894ce15f800e37ca49e541400f07494ce001a27223f8a5e002810a85d9f56879895216294da13a8a6a70a821653e8d9673c82f9000c1d23a1805e04f800a001803289c800223f94ce7c6857e2ec915a45b9caa3a5912a5364003001800a3bd810a04ea27217088fe7c69152455910a43d800e53a800207880f269782262968d4e0eb80ae20194ee0bc9b420b58162033400f23481f21c48df5002c006002803638c8072003400b007831a004810e193a37e48ea15a007800a0019f1a23fa272017401f00280b1003c00e00d800a00794de07495e5007c09e004800e00d800a8df923a856801e23f9f1a02c401f004809e00380368df923e42f8e52043801e005833a735946e535401f89c8005003c012002800e25788fe007802253797fa57940236ed8aba53d401f004800a53695a661b95bd003c01e39d800a043800604e859e021827200981e628680a6055800e4f984ea05680520dd8f3204486760084027002805d007ce320014013541800a5a480c200295f6052801600495ce0439692001a23623f9f1a454915a06490ea8388982001a23623f8a1a5a4932638c9672014815a)) (q (packedGroup 2 0x6800200d80060029af25a494f6564800200d800a01793aa42b800e01d95bd003d592017800200d80064f7812654b400305680023a18a9201a801a094801604380c60039e7260c97ee561400f4899791000c0b2017800207489e23a1813e001800a3bd810a89c88fe7c6915a45b800e) (packedGroup 1 0x10e0038a92017800200d80060b18009003c00200d80060029ad2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s13017 : Store4 := (N (N (N (N (L 3589 14918915599 34560143600 25008567336) (L 5298136284355380230 47691 214359 55639124) (L 8527424342803602 64868007 32263430174 15972892725286) (L 8471211567 16808995443 44060696 8471211567)) (N (L 10235399 43603 217369 48788526) (L 7663276581 32815701 201065 25198638) (L 25684176551 29153899 52512328 15972899016766) (L 8740172337 65400503 12806265531416 8740172337)) (N (L 18977855382532 45591 197931 33333768246) (L 10492234942923786 6381115388755739682 211325 24997576762) (L 10985779033828392 17349582640356 51157038 25522371592) (L 30654171842 9024343214502072 27681922072 30654171842)) (N (L 10069198377858062 102039 212283 66123840) (L 14914706959 64346853 51150872 58499080) (L 33604335274 32139496654 27700010060 12666416427044) (L 5911824443228325896 13378667731269692 62971934 5911824443228325896))) (N (N (L 4650039322884967428 6020685853485732878 201607 27692932136) (L 24606232199 63051 211297 64608) (L 64320165 16267907625 51182622 58488880) (L 17062196783 65399539 47737880 17062196783)) (N (L 9804452357 108179 213279 49198) (L 14107828777 48671 218023 12806283359286) (L 8668436978558102 62773995 49187 28371361860) (L 99907 16271069753 17341768297496 99907)) (N (L 8138247 36375 198961 27697650746) (L 31455794850 118467 211867 16521157978188) (L 65368745 122479 51182638 31972696072) (L 20746823 33355379 12804386476062 20746823)) (N (L 22051 25473621 208189 52493384) (L 15183667753 64342693 33865660440 58482702) (L 21732014455354 15195230769 33337176140 16792278835256) (L 29043821764 34426189036 24441805854 29043821764))) (N (N (L 26080781446 32002121414 209815 33330098216) (L 15828072088710 128735 218465 66124924) (L 64057508 33483510501 26216561704 31733897264) (L 17062194719 65399509 38936 17062194719)) (N (L 19682827 6128138514200037396 220447 64558) (L 31321313959 24202299619416 203659 24460695606) (L 16257413687 62772907 62971971 20981768) (L 104131 13237654827085880 14181197181976 104131)) (N (L 7656974857 114393 197939 48823354) (L 14911036971 28627557 219519 33855961184) (L 8471737899 17074804303 51167296 20996116) (L 60661447 66451179 47737886 60661447)) (N (L 87715 25473609 222127 54050894) (L 20905770115624 27577927 83486 15346766466084) (L 8740697647 34557255405 17070935568468 8740697647) (L 31195239108 13449173917023294 12806265531422 31195239108))) (N (N (L 3936775 13040393801 198933 12804396446760) (L 14103629349 25475669 200035 24460684334) (L 5588619561984085014 32407655081 32803 14525359225912) (L 97974 31780407 66123800 97974)) (N (L 13380115 32805858002 197927 27696602166) (L 87595 54885 217465 13768892911674) (L 16257413673 16806894157 83582 20996104) (L 13578312261 9024343486091448 28476217368 13578312261)) (N (L 8140299 108231 214327 55617600) (L 14914708015 30722597 51133464 29980392456) (L 5660817894048289818 32409243343 14183106911304 31703736340) (L 14114132551 129661 38942 14114132551)) (N (L 10280713976038404 56994505 210255 54066254) (L 49114803 27037223 26894700574 15972892200996) (L 17062723127 34423036136 51182688 17062723127) (L 11687544482993220 34560406257 33062942 11687544482993220)))) (N (N (N (L 5639 14918913551 197891 44073000) (L 5299825684777029154 63069 210267 62972000) (L 48588453 60657319 33337176094 34418281510) (L 8471211551 16808995429 12529507520536 8471211551)) (N (L 18632199 42515 218393 32814) (L 6587435529 49759 199021 33062958) (L 25683650215 28628555 54101582 16247776925758) (L 21998972991544 127609 13768341875736 21998972991544)) (N (L 8139287 42519 199979 33870641206) (L 48846498 118501 212349 28476217408) (L 48590505 17349582640356 51167278 26327681032) (L 15696547384002 128635 28487231512 15696547384002)) (N (L 10069198377856014 126615 198973 64576) (L 5444222897855681550 62245573 51167256 31197024264) (L 33603544234 123505 28496930892 17616928796722) (L 5912387942937561096 34560404205 65073182 5912387942937561096))) (N (N (L 75399 6020685853485730830 203659 28498241576) (L 31052354215 38427 213345 62979184) (L 48325796 6489413298765219880 44123688 29980392496) (L 17062196767 34022484693 48788504 17062196767)) (N (L 9808654857 109141 215327 62971950) (L 14105727497 114383 219505 24460689462) (L 8668024526163094 62248619 83552 34421718636) (L 36419 13237654830239832 24460684312 36419)) (N (L 14433815 60951 201009 28502960186) (L 6589011495 124651 213375 17070915889228) (L 33334586536 17075330639 24452820003 32779575304) (L 27038279 33355371 22565376030 27038279)) (N (L 26147 23374409 211265 49228) (L 20899323730984 60132005 33874049048 29980392462) (L 42445339194 15194169905 51182668 34408013880) (L 31191305412 34022746348 24979725342 31191305412))) (N (N (L 5509637 16385086166214 215971 33866971176) (L 15829951136902 108235 220075 12806265531438) (L 93751 33481411273 47737891 32002333744) (L 17062190623 66448085 55617560 17062190623)) (N (L 10611334667 6128983214411523092 198949 47743030) (L 31321313957 24202299619408 211321 14592989767734) (L 7664849433 65918635 65095288 22032697352) (L 100933 13237654558650424 14593515615256 100933)) (N (L 9857679021583380 111303 199987 52465728) (L 6589009423 30724709 221567 29973563400) (L 8202774059 17074802255 33337176128 24717062164) (L 54365831 66451131 48788510 54365831)) (N (L 91811 31769177 214345 32266313806) (L 10774259678340642 27577895 99870 29973569572) (L 8740697631 34557255401 28505341012 8740697631) (L 104011 13449173914926142 24444431390 104011))) (N (N (L 10228231 15192072783 206101 12804404311080) (L 6587436553 25475661 207203 24981304366) (L 5588619561848556566 33481396905 83520 15349992946744) (L 8740698681 33353331 64536 8740698681)) (N (L 28232461459 32805070020 200999 28501911606) (L 10488934797427722 54887 219513 24997566522) (L 16257413657 12815647716463716 99966 23911752712) (L 11428727301 9024343486083256 33855412248 11428727301)) (N (L 15482395 114375 219447 49216) (L 14911036943 64344805 51141656 21798920) (L 25684698795 32275027174 26894712904 31972696084) (L 14112034313 16807942717 54041630 14112034313)) (N (L 60117669 65385173 216399 55623764) (L 48064147 62771943 51157022 34418280484) (L 8740691487 30729779 17349571573872 8740691487) (L 11688643994620996 67500280 28476217374 11688643994620996)))) (N (N (N (L 9735 6020685853485732934 199555 26887622696) (L 5299825134215644166 47643 212315 65073248) (L 64320179 119401 33865660446 15349989276714) (L 17062196791 16808995413 22573764632 17062196791)) (N (L 52252295 109267 220441 52465710) (L 14105727525 48719 203117 28476217390) (L 6697699689188502 28628523 55658068 16385215880254) (L 21998972991536 16271600233 24447577112 21998972991536)) (N (L 14430743 48663 203051 47774774) (L 31455794850 120549 213919 14596199980108) (L 65368759 33885903594 32263430190 31165816840) (L 30657317570 33356411 33855961112 30657317570)) (N (L 18979 8670640303869078 199997 27701320776) (L 8737021481 62245541 32263430168 67223048) (L 16794286651 15195757105 28505319500 17617735679032) (L 5912387943877872648 17626208790764 66123806 5912387943877872648))) (N (N (L 99975 6020685853350202382 206083 44089384) (L 12529537205382 63003 215393 33887942776) (L 64057522 6489131342348980264 13770111881256 21798960) (L 8470158879 66450165 32792 8470158879)) (N (L 9293627404848132 15725791765 217375 65073198) (L 24874667685 12391577405141072 199029 13768356040758) (L 94777 65920747 49219 34423815796) (L 101059 13237654830239800 13768878748696 101059)) (N (L 48049811 6165082517612825622 207153 48807994) (L 8468586027 120515 215423 17345794844748) (L 95803 17075330607 24989692963 67149832) (L 54366919 33355323 22581628958 54366919)) (N (L 84643 31765077 219457 65073228) (L 10703754299202600 118375 51182616 32002333710) (L 42445340733 12955628752379952 28505325652 15969252581444) (L 15971962424516 34426185964 16800798 15971962424516))) (N (N (L 18092549 13040393805 222127 44104744) (L 86569 128715 221537 24444431406) (L 7664854567 33483510473 47744566 67223088) (L 50164918 126583 49176 50164918)) (N (L 10611334663 16796599297220 199973 26891292726) (L 31186834086 24202299617360 214393 24989696058) (L 16255315481 61707947 66143868 22301133832) (L 11428729413 34559355625 24997557272 11428729413)) (N (L 9857679021583368 126681 202035 38976) (L 14911036967 27576901 26216517667 29974088712) (L 16524801579 17074789935 51182656 21002260) (L 102985 65922747 32798 102985)) (N (L 20071465632772 25473561 216393 33340059726) (L 10774259140674578 29150759 51141662 29973575716) (L 17062723131 34557254377 33337176160 17062723131) (L 20748875 13449173378055230 24981304350 20748875))) (N (N (L 18616839 13040392777 211225 22573776936) (L 14105727527 32817757 209251 24989692974) (L 25684176563 8741766846058664 34368 29980392508) (L 8740698673 33353271 33855396888 8740698673)) (N (L 11415071251 45639 202023 47759414) (L 10492234943714850 58983 199555 14593526638650) (L 16255308313 34020383467 51150894 24717062152) (L 15696547384002 8777846451450040 33069080 15696547384002)) (N (L 10069194215795726 114327 198969 62971968) (L 6319525391 61196997 24979719704 55353352) (L 25550480554 32275027150 17069324955720 32779575316) (L 14112033289 13378667733375068 55617566 14112033289)) (N (L 30645766818 65385161 212309 33341632596) (L 49112723 61197991 28505319454 29974093862) (L 17062723119 64349875 32263437424 17062723119) (L 11688645606021706 67500272 44063784 11688645606021706)))) (N (N (N (L 9739 6020121941324106766 199939 44079144) (L 5299825683971458054 42523 207763 66123872) (L 64317093 16270021193 33874049054 29978816560) (L 8471207455 13097123365570644 23576 8471207455)) (N (L 26618702983 108227 210207 55617582) (L 14103628297 65119 209261 12806267106358) (L 8668436978558118 29152811 55674452 34418293822) (L 21998972989488 16271600185 14592978742296 21998972989488)) (N (L 8138259 60999 216367 48791610) (L 61429410 120551 210303 28479367244) (L 33468804777 33885903588 33337176110 31703736328) (L 101959 32831035 44060702 101959)) (N (L 20003 111193 203069 52478024) (L 15183667759 64342725 33337176088 29975139342) (L 42429610554 15195755057 32263430220 13493734508600) (L 15971962424516 34426189044 64542 15971962424516))) (N (N (L 99987 29850703046 207763 32256352296) (L 15829951401634 6237280849675981850 217441 65076344) (L 64054436 33483510503 26216536104 31197024304) (L 17062194735 65399525 52465688 17062194735)) (N (L 11279883 6128983214411523140 218399 66123822) (L 31317118629 12391577405141072 200053 14592978753590) (L 8739122713 62772939 99936 20978696) (L 102083 13237654830231608 24984450072 102083)) (N (L 48049799 111315 208177 33334816826) (L 6589011471 8530729332999330 217471 28487231564) (L 8471737907 15195741743 26221264954 22301133844) (L 52792967 66451187 23582 52792967)) (N (L 85667 23374361 220481 64588) (L 20905766181928 29151847 26216517662 21798932) (L 97855 32409246441 16521179750484 17623912863812) (L 31195239110 13449173917031518 33053726 31195239110))) (N (N (L 9710085 15187877453 200969 12804388058152) (L 6587436581 33612735690 197987 24452820014) (L 5588619561984091158 33483510441 48842298 29978818616) (L 97978 33354359 65073176 97978)) (N (L 10615537167 29046973636 202021 47749174) (L 31186834084 52837 215971 24997560378) (L 8739115545 121453 66160252 22838006792) (L 13576213061 34559349433 26876612632 13576213061)) (N (L 8140307 111255 210231 54041664) (L 8468585999 28625445 51141667 58482696) (L 5660817894048293914 32409245391 26894702664 31165816852) (L 9816541705 65918651 52465694 9816541705)) (N (L 20079519484450 31765017 212301 33876932686) (L 10774259677545490 31247911 51150878 15349987703844) (L 8740695583 32408983784 33874049120 8740695583) (L 5984586550283113540 6885977045520137278 24997557278 5984586550283113540))) (N (N (L 10231303 15192072781 214297 22581641256) (L 14103629321 24422989 199017 24997557294) (L 24878343847 120427 99904 67223100) (L 8740696625 65400551 33053720 8740696625)) (N (L 11415071237 61017 207143 32260022326) (L 10492233332311050 58987 201607 17342305189946) (L 10981929802813464 34020383461 26894700590 21002248) (L 28506688194 9024343482937528 17344989535256 28506688194)) (N (L 10069198377858070 126663 210235 65073216) (L 14910510607 61196965 24982090776 24944648) (L 33604335282 32275025102 26894728264 67149844) (L 5912387943877872708 13378667733366844 49182 5912387943877872708)) (N (L 7394316839 47699 210263 33878505556) (L 63792787 62770855 51167262 29974100006) (L 17062723103 125557 15384 17062723103) (L 11688645606021700 67498224 24471694376 11688645606021700)))))
set_option maxRecDepth 524288 in
private def p13017 : Prog := (q (q (q (packedGroup 6 0x3a38f4600140ef0028e6639b80ca060805e39740eb19381be017817d00bc00a39980ca00b401700f81ba03280ea042856e15d80ee005810103ac0ca21c887625e897e219888603b8572040402f00b80e9040c05e06e817d03cc4fa18d8779005cf2a21940071ec868216186b5000ce720028e66000812e39a812a08f80e605285f9000ce72000829a0028e663978e7e001886621b897a2588882233818a39b819e0178159000c00208f8e72039800a39980ca03c81520648e6e00586fa3a585b2397805e03b8e7e219897a22081020564017039823e03c82020058e7e046812605885fe3a28e921b3810605a4153039858e16581260058201041c0060ce886a3d381d903cc0e603c812600582023978596067815103cc58e17f81923a481a239b400339c8e6a24b800225e8866001c00a39980060828e9500bc00a399802e398400703285b203b400339a8e72039800a39980ca000820a3988e7e3a5800603c8e6e05d81030a8816903cc00a39980ca39f802e03a886e258894a16c819219886562018e8e3a48ee21908675001c00a39980ca39c8e6200b80ea21b89622338e6a0a681760628e6d000c88221c800a39980ca089810608e8102176856e15d85ea3a080020018e9203c817e21a8e6e25f86622258e7e0ce8f420764177220887205e817615d8006042418b0a682b63a0833a0b3416b0ca8e81059c86e25888ce0b3415b0328175054c19239b41070028e66032822608f8e6a04b8105010c5ae19d400f1dc84aa1e0400b39f8152002815a39e8e720d08c460628e6e39c819e397400b002820639d800e222881622a800a06281961b4829a251400f39a815200281663a285e6062819639b812a003829a1b4400f034817a05d857e001800e0428f2607b400b062819639a8e6e034815204a8e7a002804239d822a041887620488862298e7e0a981e615f8179010ce7a39c880e002818a0658e6a39b815204a8e7e0838e960108e8e19287b623181fd010c15205a804217d86521b786b5010c00a0548e7a062819639a8e6e04a8e723a4864e010829e07fc0d221c8882042800605f40432038e71002ce7e39a85ee15d818a0658e6e034800a05e817e3cd805e3188f022e7400b39c8e7a0d081fe054816a16f8e6a17a8e9217b85f215e857615b818a0658e6e034812a36f8db62208886202881222e88760a0827e04084ee0018042126800a2408e76209820e2668e623a586863cd82aa1f98cc507fc0da054816a16f8e6a17a8e921768e7a36e8dc208a8e76212801e07f865a16748c720288c60b6484b062819639e815205a85be15b857615e8e6a17a8e920368e6208a8e7639f820e3a586860a682260808596172468739c83420628e6e034817a220880a231893e25682d2201815204a865221286861c3400b062819639a8e6e034815204a857615e85e605f8e8a221888a05988122058e7a21d88aa08a800a04048071ed8e8d1eac80600446d30628e6e0818e7e1ea8e75062ce720628e7a1b4880f0d08e7d1b4c80e39a815205780da1b4818e19586621bb8cb9203ce72036818e1988e9206a8c451b4c1520578e8a39c80da1b48f323a345cb3a685f61b986b5079c0ce08a81e50a7c97a22481d5062c29e19881890a7c1520568e6a03381663a28e723a486ce084820639f8e9639d85a61bd818a1958e8e1bb87b6298829d062c5ca0a680da062468f2038011172c5ca1a38947054815a39a80ce0848e9639886f601c81ed1a3c1520568e6a39c868e24bc1a6397468f054815a39a88a62048876033812a0598e8a179810a00f8e5d1a1c7b21a18e9a1b186e21ba8e923a287521a348a3257897e250484b115845a0e28e8520ac0aa20a8849172c20639d415305480da17280f9177c8aa25888890a7c6421778676160894625e892d054cf4a3a58e7e3a387b6398815239e8e720818e7603586f601c8f563a0829e0ce81ee0b48f522284f573d5829a0cb4f5701c8f4a3a586f60358e7e1ed81ee228880a23182d50e2c35a0e24f5325e88c5054ce7239f834203680fa16f8e8a0548c053d3c97e22545fb04785fa3a24f4b174894f03680f9208c8222534f471b88e9921ec81621e493b160882224e4f431b186b53cfc87225e88913cec97e2214f370a88e7d3ccc65606348370d685d60e043870d685d60e1481f20788353cbc0da16f80f93cac97a2204f2721d897e229400b00281e93c8c4f211c4f1f03685d603e4f1b198818d1a3c5de185468b1a2858a1a34f0b264884d2c1c27209882762c147af00d85e604247ab0a98c41065ce6a39c819639b46671558f09197c66606343e31eb87aa16743d70f884a60f5465b197865a14b4f172458f1326288f93c3c3ea0fc448b125848a1f84f0b0e684211afc7a61f546bb1af858e1ae4f07213899220e4f0315480b61e680c23bfc7e23bec85e24989a13bdc18e199866a14b4ef313b826a1d74eef0bb8ee53bac54613485321584ee702580bd3b8ce923a386ca39c455b13a8559) (packedGroup 6 0x1be849612380aa2108846254892623a89760f187660d986fe11a467b13b827a015861219e471315185611bec44a13b827a18480061d8849225c895223a83c60d9846d001c4ee09e805618480aa00187611b6c55202180bd0f2c4320f240eb03a834d1b4c8d60d2459f1e8879e16746cf25b88e519ec67a02a46b71e6854e0c2873a1f8411b0468687120847e0ca46831cc8761118c44211845fb17e80c9149c526132467b12587610f2c3920f246770e68cad198c84e26489661d845ff13d85fd176c2fe1cb8272154808613b85da0934013004890e20645871548585196c7260a7465702180a5194c5520c88ee518fcc46154831a3b9462326488f1187c7a61c687cd181c0e23cc40ff0c780fd17fc44a17f460307282fa0d345ff1c5847117ec1d20728c5517dc2fa2e745db26488d6259883a0d3876205580a903fc0fe08c44cf254888d05cc1720b140ef0b980860d180ee05044c70c5832b15385d9059c54e059417b0f9852d032c0ca3088c1a30184e61518c2a1cb817a300879a0ba87e20ca898d05ecc2a1318c1a301817a0328c221cb84e613381da30985ef1e98125131c4c630a423b08e821d131c4c630641db151853a1e281d9131cb8e0328c221cb82de13985462c08086093832b2648329093c84e26380be14687e103ec0fa08685d2085424b09284c609345db3bf80bd041c79a04145cb1128f2116cc98a23045af110836a117459726488ad0a0c99223f8499056c2ee0568281133cbfe2e38c060bb8c1a1518c2a1338992213898e3b9851a06444cf0328c2213985460cac9120ca8561128c51a060415b21382ca05642b723888dd0aac99e0a9c95223d42a3154832213341db1f881ba15840cb0328c1905dc54e0c981d9041c31602d8105032cc2a1538c0603284a212984f62c08c163ba8912264884e2638176309878a2e382fe02187e603186921088c1201b8bf905dc17603284f63058eea2448992263884e2c084a61288c0630a854e1fc8c1e2e382fe02180be14687e61a485b1032c2b62ff874230181760aa8c2a15380ca1de8b8e0bf8b0213a82a630987fa1e2853a18786e60a8811a24480b62648c0226387e62fe85961aa855630445971d082aa30a8a162fe86aa304842213083a604881f209542a70aa80ca0ad8bfe1d0877a05d87f23078b0213a8c062fe81ce16582a6303459705d87f23078c0630a82aa03282b62ff87421de8b8e0bf860a153856a248892625586da19b87d61e9859630042b73018c2a0bc82b62e3459730a879a02d811a0cac53630342d318785961e787cd05dcc1a30180ca0aa8c2a15385ae30082d2309878a0ca853a2ff82a21d089121dd899212884a62638b8e0bf81761f945b31a5842230441771a4842205d8c1116bc2aa30a80ca1e682ea2e382b602d8bfe0418742264877624484f63ba8c15165c622167867a1e887c9133c78a1338ee5161c16a021892a02f857f238886115ec96e22c4577246857325b883d0aacc062e382aa30a82fe30682b730a854e03282b6060898e2688992249891221782a21428ee515bc99204144cf3be81810cacc2a032878a14e819206e82a10b4c7a61f342cf23588da2648926213892202f850a15842b730a854e032851a1418ee606f82a1058c2f2058819103ac0ea26342ab0a28bfd0a9c43e10e8c1e18a8c0906fc1be21342a31518eea1588c16133829f11284710a0c096050427f1128469091c926248422b3c180a5089c086050420f1c4871e1674203073834d032c0ca30a41ff07c82b9079c78e0b287bd049c1f20af40cb0328125076c69a1f9411b153811906fc99224441071538105032c1be30086fe1c88c160328c05046c5622448992041c84e2638105032c5420ba82ca032811a261849626288520508b8d06fc1261c88c162e381da1c781be2ff81f228580fb03e8215076cb8e1c88c161c6828a3098bfe06fc1be30641d713e862a1df41bf1e28eea06081bb2448197264898d064c54e1ce82f21f8418b2448ee9060c54e1ce83221f8417b0be8bf905dc6aa2fe416b13a8561059c7e2058c98e056c9922358345054c98a261414315482e602d80bd049c71a309411f11084d21198f163ba411b153878a03287e2261898a265410702f84961f84103249885d03bc84e03ac99223540cb1e287bd00bc27613b80a9005c60618084c9001c9762498845000ce5e0018e6a00b886625e88720008e7a0028e6639c814203281a6005803e39b810a17a85e63a48e8a19885c9001c00600b886625e888200080e60028e6603280ee3a0824605481923978e6e03a8e9217f811e172816d03bc00239e8e720cf800a399814203b8e7206b8e5d001c00239e8e720a680063a0833e39f816600b40ef00b886a25f8896075402f0008e7a0028e6639c814200b40070a6800239e800a3998e7205080ca0ad8e6e00b886625e88820018e92068864e05e40070008e7a0028e6639f8e7239b8342050802e21b896223382d2219897a22080ee18f864a)) (q (packedGroup 6 0x1548cb602e8cbe13b800609680a209a83b6244803a1c987f63af403b3778cbe04a8eba0a7874e1d484f20a08eae3af8ca600e839607887b23aa82220b6815e2338e9e21e810d078ccbe04a8a3a28c8cc220087061c086c61ba86e63a88eb23ad81e2190893a227425b00a800a2c68baa021855232d80ba32f84ee00183b609687261fd8ed5096c91a1b38ea6115829e3b4841e13c836632983ae123874a0ef402b2c68baa0218cb602e8cbe13b825a11180aa00a80a5111cb1a32f84ee15c891a07b43bb24481ed00ac00a00a8ca609684562c68baa021855232d80ba32f84ee001828631987320eb83b713b81ed0ebc91224686761d8802604a860e0ed82821118e1a02081e2207889900accb62c680ba32f84ee13c829e32a86fe14d8472246867600a405b0fa840900ac0062c682861148c65002cb1a2ea80861548cb602e8cbe13b800604a8cb2002844214c847224489162468f1219d857211d83ba1188466029802a1c2874e0a0803a0eb805a20b867a0b68ea90eeccb214c8b1a13b8006028863e1bf845e0d9868e32983ba1d9468f0f5860a1d9463f32c8ed21168ece0ea822111dcb1a02e8cbe13b8cb632c853211c891a15c86762448f0a110800a2ea8086154800609680a60a18c661cc828200e84760ed876111dcb1a001812a28e8a3215280b218f43ab03d838902ec0ba093800b2c68cb62ea808632c853211a825a000c002002821502eccb62ea824e2c684ea0018cb214c847624489163c286223c480ba3298caa0da846211780a21bf82923b3838f20d822102ecb1a021800604a8a3a28c83aa13e863615683de0f58cae0e3836602e8462019806a152c02601e805a1a3882d151c09a00840bb15280b9003c7f200342cf15182cd15ac0e23bd411f14c811d04fc13e1eb40c315480c107bc54615a41eb03581e905fc0d607b410b0338109034c0d205f440f152840d119c442119445f110845d159c546159473f15387e1031c552031472315387e51c7c54e1f746fb15387ed106c54a10644171528415102c54a1024413152841115dc97e15d468f25f868d19ec97e232449b25b849919dc96e25a45632628561197c98a23b451f264851d189c99222f459f25e87a9160c936160457724c8581147c9061474563242851d126c902126455f1cb84c71e680b6131410f033810d12fc09602fc55202f447713a8473151855d11bc54e1fa44531cc8ef1109c5523bb44230388f190dec0e219741870d6837901dc45201d41230388185037c0de048441f11284750e0c44a11b437f0d6837d0b4c35a0e04267155841d063c0e20634107155842103fc556109400703f80060418b19003c71a0b4800d041ccb60418ca611c80ca01584ea3ba8912246899225b883e15882663198baa21384be32380b61b6830e31145631dc80a912fca3607c80f911cccb2093c4f611c410713e810618a824e1df84be0f7424f18a84fa1fc8cc615d8cb6330853a2ea844213a8546158891626288fa244899213e80860938c661d083d61de83661bf845d041c4fa32d810615d8a3628f867633084fa1c6877600387ce1cf862616746773ba89122648cba2ea898e331878a05d8c45041c4fa041857732c84731128471041cbaa32d8eea2448992151808615d8cc23318106323824e31986131c681f2086424f1ce832209345771ec87f909ec36a0f040ff32d800609e8b1a13a8cc20a28c66022825a03280fe33140bb02e8516103455b0e683dd03fc53a1518562244899222b80fd11cc72211c446b13a854602a8576156439f13a83c63ba427b09e84f632c8b1a032839e329805609684ea0a28c663ba808a0f1c82a24a439f13e827b2c680ca096828a1968c6632c8eea244899233188ae02280ff1ce80fd001ccb62c680ca32f83c60018cc214e867a11a853a09e84ea1518a3628f8562184892232c892611289761be84721d9820a18283de130839e01d802111ac4f21848cb1001ccbe2c680ca11a8006329446b32d867632f8b1a196846919dccb619d8cbd11accb23ba8912264854611a8cc50f1c3c61c78b1a0328ca632f8007331872e00187730218ba919dc4f219d8cb11c7c4f232c8cbe32d8b1a032871e1848cc11c7ccbe19dccc63ba89122648b1a151846b1cb8baa02181060938c8e0b7832217b8c650f1c0ca2c68cbe32d83c611a8cc214e861232c844a1be844a032827a13a85461588922246892625b897620f875e1d9849618280aa053846e32a8f1e3b083de10a8675184c44214e84ea3ba8916248898a24988fa25d861111ac46a0f18cbe331872e32d85320328b1a09e84ea1518562248892625d87621828cb614c8b1a13a8546158891226488fe1108b1a32d84ea1518baa021849a0e383dd1bec6fe11c461309e870a11787660d9860a0f5446b1968cb10f1c0ca2c68cbe32d8ca6184846a0f18cb111acca632f8b1a032846a3ba40ff03f8c4519ecca605ac54605a846b248891a249896e25d883e19e43c7112805613b827a) (packedGroup 6 0x32422b3c281960f7418302280a608a883a146819606043fb141863d0f7c2fe0f4c54614686d90eacf0a06580c2146854505bc3aa05b410f043829d0e2c3de0f485ba0e243e31d6847e1d943cf2828a0e00843a704e879d0e5c4e20e5425b025825909ac4ee09a43431e281910cfc79a0ba8545045c1060e9802103dc1f203d81150cdc4320e484090c1cf0a154878e05080b6121851d0c0c35a0e0429b13a84de2b6424b0c5873e08dc49602f42130d8844e081c7a614b41fb06c81df077842a10e8ab1077cac210c8aad070c53610a83ea0fe874906cc35a0d783cd06bc2761f2411709281160f882bd066c06e0304157141851a161414f16d876a18e414b1718389051ccea1aa8d1d04fc30e2f34123010800103ec06e1aa8dd901dcd221aa8ced010c12204f804205580760c480f901dc0761668122148814606382c5051c0420558312048407701d8042055812204f802212d84ba01381120cc407701d812104fc52204cc0e603882c504bc73a08d4127033813d01dc4ba07e8075010c12201082860a485220cc82be0b0820a10886061f587f606b81c23174043032812604b804204c876e38a412f010812604b8df61db814904bc14604c876e3724043010812204b81f20a54133052814d04bc5220d082bd049c1221488206253868e0b14043032819a01080ca0a28122148876e04c82060cf404303281220a681b21ff87f61ec81260cd82d6234882204b8041049c2060848125010c6c604c8de60c186ea3898e22190804106cc0ca066ce0638a813637241230cb8121049c5221f5821e19f894d048c122049812a36c8e1617a81463cb8ded048c15606c80ca0a48dd63858e4e1ff86c6048819a38281de01788920688f2a39280d21b8864a39141b30c082861e0415706c8155155c2fe0b98b690dec04e008434309083310cfc3320af433b02d86d90c4c1f20cc41573858e360d08e39052c14a371814637c414b05281550c2c3ea1e286150c1c5561b9833d053cde636b814e38743030c083120c283062fc43130c08be6355831635341570558da5049c33a0de831204945eb36c8156390437b0de833b1f783390dec1262fa832635b412f0de812e04d8da50decdaa0518de1049cd4617a81260de8bda0bc8bd10dec2fe0c88d290cec33a34f82fe2f5433b0b982ea2f7412714881250cdcdea384812e37f41c30de8e3d04cc1320708de20528e01070c13a04b8df104ccde6387813237e40bb1ce80b906cc33a384833638341af06b87d206c81c11f4c7d238541af3768e4a06b8e250c0c3021f78bde0bb8d311e0c7821f88b960c58c3d1f8c2e60ba8b990c2c3220c28be917acd362f68316351403700d85e90c1c30635b41c30708dd11f4c1b637543130c383122fc419b0cb87d206681ae37347df0be82f60b88bed1f4ce0a0678dd50cfc5221fe87fe1c687d50cec33a0cf8e2d1e0cc2e2e486df0bf8c351aec87a04245eb17a8109155c5561b786b91d2c4d21d2423702583221c18235193c3120c98ba5068c64e06881de1e080d11e7c03e17981a60778f3e04247171aa872109fc4f61c5827d1c7c4e207b45831e6858106fc47a124847206f80bd185c4361a5874e1c7847e123847218584091d3c99e26882a6091840a11e8471104c4121408471143c53611c435714d843e11c4083025873213983221e780271d38711002c0261b680c614380b202b803212680820d580090fec3fa24547cb13b80a51efc4ea1c447b70e98265076c73a07644bf0fa84110c7c66e1f0422b025822a12f431b18c83d50c0c3020c683260c48be10c6cbd20c58d250c0c3020c283222f543030c683020c78bed1ebc5061c443fb19783f91eac08a029437b39587b639642bb0af837a0ae47a31e987d218182c51e7c50a14183291e0cf3a22547770bb80960b383450f3c4fa18a83cd1dcc60e328474f12889111d2c53211c45830c4858119ac66a063470722d857a040815f266815d046c0b60c5879a046468f162818d1a0c36a3b740bb02580b9194c2461c4463f14483f907dc532134843a0da81f5175c5d60e246170a9891d016c42a016460f0c180b612f40bb02d80b9173c99a0228499167c2a621645831a68721128cf0a065815f1288651026c09a057425b0c8825a06045771e685471cb873d09ac26a1a044770e68265119c4f219643970da8395118c72e0764447185857625042830278545096c9a2001c10203140030008cb632a843a32980060a0863210a8cae0968cbe2c684ea0f5836615684f232c8396330839a099852a0edc38a17185ce1f543af1bf87d50e5c5321c28eea0b6cf16117428332d80020a08cb9096ccb609682da32b41bb06e87110e3c4fa18d85590b6c00200182da32e862e0e38ca610e8ca90e3c4fa15642db000828310f8ca9096c00210a8ca907dc4623c4891611c41e31cb878a1cf415f07d8075043c5ce0b440bb1e683060ca403b0e3841d00ac012160400b1678831000c02a000802a0028b1a2ea8086))) (q (q (packedGroup 6 0xbf855607a8d7a09d816a10e836a0c3837e0a18ecd03bc4e603985361c4891619789120658f0a03b812604b813210e836a0a786fe1f5866e0fb814b14586da2cd41332db833a35c412f13985361c489123c2819604989163c4865e08a811a1518b5a144843a0da83ee19b817d049c3a208a833a35e40ef13980e614d87122458f121d182e60bf855607a8d7a10e836a0a7816a1bf830e1f387d60a187fe05786ea05240e703b85323ba89123c280e60498d760ce8b79049c22a0468b5d039c2e60bf8d75020c09a119865a1c9852212984ae15d841e087835a039823e0de403b013800209a84e600e815a14d871224481960e28b420cf8b55013c0421e98122020804e08e40ef2dc822a367404f07c85ee02687a604c82120a0856a008818e12c804e1628242044894e0854083139800200e815a14d87122468676245865e01087a604880d60ed808203b817a0f5860a04b831a0498c8904bc60a1d18f2e0a58b0604b822103bc53603b417b356822a2d14083359822a020415b358822a2d2414b0618ece1d48ed903bc43a0da83f23948179035c2d21c984aa1af405f0bd80c5010c04200084e600e805e27589d22dd8b8a0358b3a2d485361cb831202687122df8912065846e029c692045405f08a8d21010c04200084e6078891206580ee24a82b601787461fd81ae2da8276029832e34f8eca07382860cc404300084e6078891206580ee1d187f62cd815a07c809a13981e2244819603b8cde3c28086010827613981e2244819603b892a0ad8c6234082f607981ce0e58d16032814a3344043010844a15a82ba08e82de14a80c63188a7629c806e00887b633c415b05684e6078891206580ee32241cf09c82ad06bc4e6078815a2448d5206580ed05fc4e608a83a21f586fe0e9413b039852d049c7461cb87fe049403b00e826213980960bb82ce0d381ae056873207981d204e871207b850a1b58662109413b1cc8096244891a3c2859619d860e03182321d882d600f85e61ae88cd00ec4e600e82620bb822e1bd80960b3834e056873215481ce1c48eea07b850a13f8426215867615e849a1d882320ec85a6178813a05f43a714c845d073c9120738919020cb4e0208b850e8cb6611c8b850e2cf0a0f4833a354438319e8875071c0c207184ce216434b2168f0a0a9891210441070e881050cdc5120cd42d31c982d21f6414b18c831a05286f10cccf0a0f4833a30d431314d859d049c1261f3430f0b986dd043c10e0e043070e4871e244862201642c30b980a50afc65223641cf3c2859619d81cd0abc1ca0d3426b0bf84b507ac2e60bf8d7100dc13600d40bf0658f0a0508b6a0bf854614680bd079c2f6080416f18c816e0c6419f14e858505fc70e2288619056c05e13981e224a82b6246867624485963c2873209882ee025822e00e842608c87620d380c61c080ae00f85e604e81a605f8f26042405f05684e6078892a0ad891605489121898f0a14e80b60b982ca01740d319c8d15017c78e079830605082b2030834a0ab87c21c08646023805e06780d207a422b13982fe1cb808608a8156082c9120828329056c262056422f1cc809608b88b6091810209a403b00e896625d8f0a091826b109820b1428711078c53a1c440d317780d1073c73209882ee02582321d8834e0e980c506bc4e60988775061c4da14f845d057c5c6061414f0e6838904bc6fe0f841271bf8755035c2fe03540ef0bf81e1035c2f62cf40cf07c80cd00bc02e05740cf0a18219029c2fe0bd8d3d01cc562214403b1cc82621d7400b0028b2900bc27619d857215e826a11481ae00b822e08c86f601c80cd002c00a000803a16d80a609d833203540e334181ce31440d71e982be0b086060ff820a1af403b002800216d80421d187a607c82c6038821217b809a00e828218184221e8818e15a80221af87fe163849e12c804e1bb838a044814d033c17e3c98125002c00203b8d1200280ce035812e2a540ef00080ee0c38d1217680c90c3c7461fd81f209d82863b180d6002cd0e0028d1103bc0020c3827602187461fd832e3b2828603b83122a68d7e0028d810c4c2ca15740ef09d80ee14085da360423b0b183120b0403b1c9803a15d8239029c2f60bb8d2d004c01221f400b09d808613b85521cb82fe1e2873e0f4899a268896620e81021d7802e029870a00243d33c281960f4442f10b806e113430f0c382f60b98d390c3cd6a0c38d41140cc3a2c280ee30c43ff38c8e3615a82c10fdc3f614083fd16dcc9a2ca84ba344403b1c9803912ac7c60b4c5b60b4425312a84ae09445b717085c6107459f0fa842a1aa874e11b450f10a850d060c322060455f1578da115dc5ca167415f215815d0b4c5ca0b4841d12ec72e12e44730c585750b6c14a0f5429f10e836a0b6847100ec29e13c8039167c836107452f0368215148c72600e44c7055873d12fc5361ef43af19b83ad12ec08613144b70bb82e635444870b280ed113c69e12f440f167840d0f7c1d2) (packedGroup 6 0x3e8d5e3638aca2b180e636681be00e8d95039c0fa357809a3638d9e2b28ac635280e636280fe0788912029812503fc4ea2dc40fb3638d9e0238b7103ac19209780e903dc6b2041401b0d7836203f8019037c66a099409314f8091036c45a1ee40c3015839d02bc79a0ba834605981d22364097193813e328403706a8035024c4d616b406b0bf80dd019c536067405b0a180d9014c4ea19540070c98005006c052279800a0064053279803a006401f1aa82fa11b401b0068af20068aa200689fe0078a9e291859a164805a2bb8052084405b0bf878a05e89c5014ca861b080f900ac6aa0be83361c5401b030802a00680522a08a462b3843603d8ad5014c0c200a8a4610a801a0148afa03d8a89014ca46006842a14d8566244862210b80520568a91014c42a14d8566244862210b8a79006ca0229189f627b842a284818a1a5801a1d28912188805a123821e27a402b0308a4606c81de072802a06d8a1100aca4603081b207781ca06c86c60d481fa13a8086080802a04a806603d86a61a882fe05581ee02f8092244891624689a205f814a19786ce131806a101840214280ae1cd8a7e26b8a82025819a01483be0db8131019cad614389123c2805e2a4402b021802a2b58abe2888536015826e11a402b02184ea0d480f61a986a20bf815607b80be0248912245891a268817e052865e1b384c601a8066101840214280ae1cd820a2878a1a26a819a025805200a836e0ef420b09b80aa0158a7d080caaa03d8a7907ec9da03d89b5072c1fa08083060728ad5080c1b22af80f629f41fb06c89f60c189f1072c0f62a041b71aa89e9066c44616a85a20fb40f701b86aa0c980f6061418b14d8309030cad22918aea27384ea1438aa628189120218f0a0178a8d007c22e00784e606d80c200e89b209d8a0227d835624a82b627a82e208040c300780c206d8a4608b835a0c6803a26c89f6139850e062892a0ad89123c28276089834e27781ca27a401f00781b62ba80c227381fa2b88eea2448f0a0898a05030c01e0308aba2ad803a27c40c308b819a29185360fa843206d801e0828a0602d80c22a3420b138850e24481960cf820a284419b291822e06d84321388a820ee82e23c289f602d819908bc01e2ba800a27f41b72a8801e06d41fb13c830106dcaa600e89ed067c4d20a7417b02180062a1401f007817a2aa401f05e89ee05e89c22a8831602d84ea06786da3c2857e24489a6291822e3ba81ee07e8231006c35a007801a27e827e0f3417b05e81b6271417b06d89b20b9823605e89d908dca4610d81fa27242330d68ade09f8af506dca4606d82320ba878e08d808602d80060678a8508dc78e0ba89fe13a8236078423328482e602d819e2bc41b706d8a0e08c82ea1e681b6291835a09f89fa27f8eea08dc912065871627a40970e4843202580aa0f085aa09b844508cca1206dca460b982263c2857e24489a609381b608b8af23ba8ae508bc79a1a5872106dc2263c28912093829a2978eea07b81fa2b7418b0b889e903bc98204286ca03b409713883c900bc7320bb809602e802d01dcd0e2cc800201d8d1a00e8bc904bc12606241030258706063407701d8c5e3488d0e13a82fa2f2810205580be0d3824e2688cfe1c88eea06d812e24440772f28a6a29b825e3218d2234382fe05580be268809a1c88692317811601d41270bf812508ac996214879a1228141088c2fe05782ca1b441cf14481cd087c2fa0c441e71cb846d037c69a03781e5082c03a00241eb1a686aa33941d71398461074c47e19441cf1238419037c126235404b01280dd06fc28a00341bb13981ba0cf4163097816105ec17a057891106bc25e1ea40c301b82f603081be103410b0bf878a1c88efa1b6403f00f81a6042418f1ce8231061c0c603084921258516146841a0aa86f905fc2fe04b417b02d879a1a181ed04bc1963c2812d05ac7f207540f7216834a0a9847a10540db03680f5057c0b60658f0a1e68249056c2fe1a58125052c2fe15b412f03080c61468489049cf0a065872211b851a08d41030bf88d623682ce06582461eb848903bc78a1f040e70c980e5017c06e01740e71e2871600189a2120824607840071c589a201b8005024c83a15c8f0a246809102fc24604080931ef850a1b6408f13a80860c8873a00981561428329020c62a0f5404f0558086139872e0f48209010c28605b403b00e804e0008042139855202080e614d87122448f0a06580ee0b08126110808e1e1854632880b60ce8092147408f000804e010803a02084e603985361c489123c2819603b82c2049808e328833a2cd40930f983ea11d8b81023c4e614d87122458f121978912065822a1cb811a151846e0ea87921e580be26e89be1448692024808e1998b6210a812e0dd837204cc0661a9802904bc1860eb83ed03bc4e6000804e010803a02080e614d8712245865e24481963c280ee1e1812e049854604c843a0da814a0fc412f0108002013803a02080e614d82e6)) (q (packedGroup 6 0x19789123c284fa093808e0538cf210a81c23c3866e0d9808200380761c686be1dc8bcd004c00a001803a2f3400f001853a0028d16034843e0fd83fa036400b002808e001800e000824e2f1801201d85f60754013003800a023824e2f1800200180d62e981ba14d8bb1003c006004801e01d853a046800e0058c9d007c012002808e00185fe00e8c9e04685363364017001801600484ba025804d005c006005803a2cb4017004800a023800617f807614e811a2c54013002808e001803a004824e2cb4013002808e03580020bf800605580be26887221a484ea00e807614e800e29981760268021003c03e002c0061348532002800e2c480262bf400f001800200384d214c871224a82b62468572244819616582f21ce803611b400f003812a002800613485321c4891a1b389120658f0a0008a2a2898ba200e82fe05f817613186da31b872a123851602c82920048016028801e31a843a09e401f00184d214c87122448002115802a05b8c720568c7d005c00604781f61bf80f231a401313485321c4891a15c8916197805205e8032152843a0da83f1003c00a00184d214c871224a82b60008456032826e0038ba200e82fe04b8176021834e1a4801a0f78c6a31f862a0b686ed003c26e13485321c4892a0ad891216582f2022818e0d381360e7400b00184d214c871224581522448196000800a046879a0cf82ea27989e22bf87222f18692004828e2e785822f0800e18b80761bb82ca0c74013001800214c811a134871224481960cf8bc627889e60ba892a0ad80ca09b80ae0d382ca0f7807606f8bc1002c00a2e98b160268c42000800613485321c4891204b86920218a2e3c2805e0458c91002c00613485321c489120658012002801e005402b00a812d007c1f20ae82de007802b1a48665007c0461c84017001801200284d214c8712244819618880020058bb62e7802a00786aa144878a1ca848e1cb840a01d8bc610d828a05a8bc1005c006004800a00b82de07c84d214c871224a82b6000845600e812e05181660a28216175801618a863617e81ea032834e09b8b0d005c28a13e874204883da1df84c212c87fa010801500bc1f20ae402b2ed81062e74013004802a2ed89e2279809a029802d011c1221e1878a08e807619a820612c80dd00bc0022e782fa00184d214c8712244819607987222f1878a064402b00184d214c87122448196188800200a8b9d004c1f2001803a0048b2e2c8828a0628065004c006000812e1a4809a021801a0328286004813a008c116051401b09b80c1004c00613481f214c87120a2813a24480020bf8196131872a04b8692006809a008400b026800613485321c489123c280022908b1e2eb812e0218692312805e0458cc9001cbbe000800a344800601d802e0048c9900bc2fe2ca8a5629784ba05780ba34288d631e81be341809e02e802d004cb2a18787f2341801201a825e00bc06231e4013032826e01a40070008bbe2ca8a52296878a001812a0118c7a097810209680ea069801200b808e0938d09011c062001403f093808d001cbbe0008b2a02180ca176826e3428486326803e31e824e038800633880e613e862a156403f1768d0a09b878a021810212880ea20e813609380aa137808d004c78a1378442097810204f81820a8825a01185f201e807e02c801200f406301880f6342406334480fa01d824e02385420008b2a2ef812a0388ce20e3807232680b605782220b280ee018407309380e5018c78a0bf854211080b604482220b2807204285b2018814903ecbbe03e800b0028d0903ecb2a2ef80860008a56297824e06f8d1234180060bf8c9a0ce857e269816103dc00a2ef40e30008bbe0bf8c5201b86aa061885a15f82a626980f9001c1f20008bbe03d8ce234186960bf8c52038800601b851a1e1817207140f704887422958a5e03d84fa11d839a0a0852503dc08e333816633581321a2837e1fe8681039c08e3148cce02187b21e28006338828a07c80e61fe82160e18cd604c8125039c1f20a2809a2958a5e03d81161ab820e086406b01a8c51027c0ca0f7826e0d3404b2448eea023403713a81da022825e012818e1ad834e02a82d60e08035023ccf62ee8d020278c760238b25027c03a33e80e602781930598075027c0022c984ea07880e600e8cfa1d08d022938a4a07c809a0a2819203280230278021064c92a0ad826e1808c4d039cd0232580e604641470518c5901cc55201c8339062c6fe08640e714d8532039417b13a80860f187bd05dcc820098d1d025c09631041670a28611058c582314414b1e682b1018c062068413f153873a173834101cc0b601c413301d8d0619c8cd5049c68a1a041030c88101045c01a04541130c58229027c09e044825503ac2f203a41070be871503ec2fa1aa801e0738715005c016095404b09780f9005c4ca005804903fc5be174877903ec2f213a834605885060af40e73618bf62dc80e63648d8e36782fe02f8156268817635240e7) (q (packedGroup 3 0x3800a0018bce347808633784be24489163c28f12093808e00781f207f82c60b7852a031801a000401f002800e0058bce0018cde12f89123c287420218a7607c828a085801e094805a03f894d007c00a2f382de031812219a856a318806e12c826633c401b318806e33c8476334801a02480ca1bf80cd005c002005800a0018bce021814200e8f0a347824e01240170028ca1003c0020028c8a0048d1e097800e005808e13d810d005c00613a808a0028cde14d8712246857202a8cd201580ca10e84560da837e0a48ecd003c00613a800a33785361c4891a15c81ae2458152) (packedGroup 0 0x800a2cd40030048016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13017 : (runProg 5 (evenMask 217) (s13017,get4 s13017 0) p13017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h22 h64 h70 h78 h79 h80 h87 h90 h94 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 30 0 [28,26,22] (by decide)
  have Xab:=zu 31 0 [29,27,23] (by decide)
  have Xac:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xad:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xae:=zu 30 0 [28,22,62] (by decide)
  have Xaf:=zs 32 (by decide)
  have Xah:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xai:=zu 30 0 [26,14,62] (by decide)
  have Xal:=zu 30 0 [31,28,22] (by decide)
  have Xam:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xan:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xao:=zu 35 0 [34,39,51] (by decide)
  have Xap:=zu 30 0 [31,26,62] (by decide)
  have Xaq:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xar:=zu 30 0 [28,26,14] (by decide)
  have Xas:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xat:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xau:=zu 30 0 [28,14,62] (by decide)
  have Xaw:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xax:=zu 30 0 [22,14,62] (by decide)
  have Xay:=zs 33 (by decide)
  have XaA:=zu 30 0 [31,28,14] (by decide)
  have XaB:=zs 36 (by decide)
  have XaC:=zu 31 0 [30,29,27] (by decide)
  have XaD:=zu 33 0 [37,41,1] (by decide)
  have XaE:=zu 35 0 [34,51,3] (by decide)
  have XaF:=zu 30 0 [31,22,14] (by decide)
  have XaG:=zl 37 0 [36,39,33,53,5] (by decide)
  have XaH:=zu 30 0 [28,26,62] (by decide)
  have XaI:=zl 31 0 [30,29,23,15,63] (by decide)
  have XaJ:=zl 33 1 [32,37,41,49,1] (by decide)
  have XaK:=zl 35 0 [34,39,43,51,3] (by decide)
  have XaL:=zu 30 0 [26,22,14] (by decide)
  have XaO:=zl 35 1 [34,33,43,51,3] (by decide)
  have XaP:=zu 33 0 [35,37,41] (by decide)
  have XaQ:=zs 35 (by decide)
  have XaR:=zu 30 0 [31,28,62] (by decide)
  have XaT:=zu 31 0 [30,29,23] (by decide)
  have XaU:=zl 33 1 [32,35,37,41,49] (by decide)
  have XaV:=zu 35 0 [33,51,3] (by decide)
  have XaW:=zu 30 0 [31,22,62] (by decide)
  have XaX:=zl 37 0 [36,39,45,53,5] (by decide)
  have XaY:=zu 30 0 [28,22,14] (by decide)
  have XaZ:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xba:=zs 34 (by decide)
  have Xbb:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xbc:=zu 30 0 [26,22,62] (by decide)
  have Xbf:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xbg:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xbh:=zu 35 0 [34,33,3] (by decide)
  have Xbi:=zu 30 0 [31,26,14] (by decide)
  have Xbj:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xbk:=zu 31 0 [30,27,23] (by decide)
  have Xbl:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xbm:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xbn:=zu 30 0 [31,14,62] (by decide)
  have Xbo:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xbq:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xbs:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xbu:=zu 57 0 [56,59,61] (by decide)
  have Xbx:=zu 19 0 [17,23,27] (by decide)
  have Xbz:=zu 26 1 [27,30,18] (by decide)
  have XbC:=zl 9 0 [8,13,1,25,41] (by decide)
  have XbE:=zl 20 0 [21,16,28,4,52] (by decide)
  have XbF:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XbG:=zl 27 0 [26,25,31,19,59] (by decide)
  have XbH:=zl 53 1 [52,55,49,61,37] (by decide)
  have XbI:=zl 59 1 [57,63,51,43,27] (by decide)
  have XbJ:=zl 14 0 [15,12,6,30,46] (by decide)
  have XbL:=zu 22 0 [30,6,54] (by decide)
  have XbN:=zl 28 1 [29,30,20,12,60] (by decide)
  have XbO:=zl 54 1 [52,50,62,38,22] (by decide)
  have XbP:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XbQ:=zl 38 0 [39,36,46,54,6] (by decide)
  have XbR:=zu 18 1 [19,26,2] (by decide)
  have XbT:=zu 25 1 [27,17,57] (by decide)
  have XbU:=zu 51 0 [59,35,19] (by decide)
  have XbV:=zu 57 1 [56,59,25] (by decide)
  have XbW:=zu 3 0 [1,11,35] (by decide)
  have XbY:=zu 19 0 [23,27,51] (by decide)
  have Xca:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xcc:=zu 59 0 [57,51,27] (by decide)
  have Xcf:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xch:=zu 27 1 [25,19,59] (by decide)
  have Xci:=zs 54 (by decide)
  have Xcm:=zu 23 0 [19,31,55] (by decide)
  have Xco:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xcp:=zu 55 0 [53,51,23] (by decide)
  have Xcq:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xcr:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xcs:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xcu:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xcv:=zu 51 1 [49,55,59] (by decide)
  have Xcw:=zu 57 1 [59,41,25] (by decide)
  have Xcy:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xcz:=zu 19 1 [18,27,51] (by decide)
  have XcA:=zl 47 0 [46,45,43,63,15] (by decide)
  have XcB:=zc 2 (by decide)
  have XcC:=zu 27 0 [26,31,59] (by decide)
  have XcE:=zl 59 0 [58,63,51,43,27] (by decide)
  have XcF:=zu 11 0 [9,3,27] (by decide)
  have XcH:=zu 22 0 [23,20,54] (by decide)
  have XcJ:=zu 28 0 [29,30,20] (by decide)
  have XcK:=zu 54 0 [52,62,38] (by decide)
  have XcO:=zc 11 (by decide)
  have XcP:=zl 23 0 [21,19,31,7,55] (by decide)
  have XcR:=zu 55 1 [54,53,63] (by decide)
  have XcT:=zu 39 0 [38,35,47] (by decide)
  have XcU:=zu 19 0 [18,17,51] (by decide)
  have XcW:=zl 26 0 [27,30,18,10,58] (by decide)
  have XcX:=zu 51 1 [55,35,19] (by decide)
  have Xda:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xdc:=zu 27 0 [31,19,59] (by decide)
  have Xdd:=zu 53 0 [55,61,37] (by decide)
  have Xde:=zl 59 1 [58,57,63,51,27] (by decide)
  have Xdh:=zu 22 0 [23,30,54] (by decide)
  have Xdj:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xdk:=zu 54 1 [55,50,38] (by decide)
  have Xdl:=zs 61 (by decide)
  have Xdm:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xdo:=zu 24 1 [25,26,28] (by decide)
  have Xdq:=zl 55 1 [53,51,63,39,23] (by decide)
  have Xds:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xdu:=zu 25 1 [24,27,17] (by decide)
  have Xdw:=zu 57 0 [59,61,49] (by decide)
  have Xdz:=zu 19 0 [17,23,3] (by decide)
  have XdB:=zu 26 1 [24,30,18] (by decide)
  have XdD:=zs 59 (by decide)
  have XdG:=zl 20 1 [21,22,16,28,4] (by decide)
  have XdI:=zu 27 1 [26,25,19] (by decide)
  have XdJ:=zl 53 1 [52,55,49,61,21] (by decide)
  have XdK:=zs 60 (by decide)
  have XdL:=zl 14 0 [15,10,6,30,46] (by decide)
  have XdO:=zl 28 1 [29,24,20,12,60] (by decide)
  have XdP:=zs 55 (by decide)
  have XdR:=zl 38 0 [39,34,46,54,6] (by decide)
  have XdS:=zu 18 1 [19,26,50] (by decide)
  have XdU:=zl 25 1 [24,27,29,17,9] (by decide)
  have XdV:=zl 51 0 [50,49,55,59,19] (by decide)
  have XdW:=zu 57 1 [59,61,41] (by decide)
  have XdX:=zu 3 0 [11,19,35] (by decide)
  have XdY:=zs 41 (by decide)
  have XdZ:=zu 19 0 [23,3,51] (by decide)
  have Xeb:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xed:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xeg:=zu 22 0 [23,20,18] (by decide)
  have Xei:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xej:=zu 54 0 [55,62,38] (by decide)
  have Xen:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xep:=zl 29 0 [28,25,21,13,61] (by decide)
  have Xeq:=zu 55 0 [51,39,23] (by decide)
  have Xes:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xet:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xev:=zs 26 (by decide)
  have Xew:=zu 51 1 [49,59,35] (by decide)
  have Xex:=zu 57 1 [61,41,25] (by decide)
  have Xey:=zu 6 0 [4,14,38] (by decide)
  have Xez:=zl 41 0 [40,43,45,57,9] (by decide)
  have XeA:=zl 47 0 [46,45,39,63,15] (by decide)
  have XeB:=zu 27 0 [26,19,11] (by decide)
  have XeD:=zl 59 0 [57,63,51,43,27] (by decide)
  have XeE:=zl 11 0 [10,9,15,27,43] (by decide)
  have XeG:=zu 22 0 [23,18,6] (by decide)
  have XeI:=zu 28 0 [29,24,20] (by decide)
  have XeM:=zl 24 0 [25,26,28,16,56] (by decide)
  have XeO:=zu 55 1 [54,51,63] (by decide)
  have XeQ:=zu 39 0 [38,47,55] (by decide)
  have XeR:=zu 19 0 [18,23,3] (by decide)
  have XeT:=zu 51 1 [59,35,19] (by decide)
  have XeV:=zl 8 1 [9,10,12,24,40] (by decide)
  have XeW:=zl 41 1 [40,45,33,57,9] (by decide)
  have XeX:=zl 20 0 [21,22,16,28,4] (by decide)
  have XeZ:=zu 27 0 [31,11,59] (by decide)
  have Xfa:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xfb:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xfe:=zu 22 0 [23,6,54] (by decide)
  have Xfg:=zu 28 1 [30,24,20] (by decide)
  have Xfh:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xfi:=zu 17 1 [19,25,49] (by decide)
  have Xfk:=zu 24 1 [25,26,8] (by decide)
  have Xfo:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xfp:=zc 0 (by decide)
  have Xfq:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xfs:=zu 25 1 [24,27,57] (by decide)
  have Xft:=zs 51 (by decide)
  have Xfu:=zu 57 0 [59,61,41] (by decide)
  have Xfx:=zu 19 0 [17,23,51] (by decide)
  have Xfz:=zl 26 1 [27,24,30,18,10] (by decide)
  have XfB:=zu 59 0 [58,57,51] (by decide)
  have XfF:=zu 27 1 [26,25,59] (by decide)
  have XfG:=zl 53 1 [52,55,61,37,21] (by decide)
  have XfJ:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XfK:=zu 23 0 [22,19,31] (by decide)
  have XfM:=zu 29 0 [28,31,61] (by decide)
  have XfN:=zu 55 0 [54,53,23] (by decide)
  have XfP:=zl 38 0 [36,34,46,54,6] (by decide)
  have XfQ:=zl 18 1 [19,16,22,26,2] (by decide)
  have XfS:=zl 25 1 [24,27,29,9,57] (by decide)
  have XfT:=zl 51 0 [50,49,55,35,19] (by decide)
  have XfU:=zu 57 1 [59,61,25] (by decide)
  have XfV:=zl 3 0 [2,1,7,19,35] (by decide)
  have XfW:=zu 41 0 [33,57,9] (by decide)
  have XfX:=zu 19 1 [18,17,27] (by decide)
  have XfY:=zs 27 (by decide)
  have Xga:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xgc:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xgd:=zu 22 0 [23,20,30] (by decide)
  have Xgf:=zs 28 (by decide)
  have Xgg:=zu 54 0 [55,62,22] (by decide)
  have Xgk:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xgl:=zs 50 (by decide)
  have Xgm:=zl 29 0 [31,25,21,13,61] (by decide)
  have Xgn:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xgp:=zu 39 0 [38,37,47] (by decide)
  have Xgq:=zs 19 (by decide)
  have Xgs:=zu 51 1 [55,59,35] (by decide)
  have Xgt:=zs 58 (by decide)
  have Xgu:=zu 6 0 [2,14,38] (by decide)
  have Xgv:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xgw:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xgx:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xgy:=zu 27 0 [26,11,59] (by decide)
  have XgA:=zu 59 1 [57,63,51] (by decide)
  have XgB:=zl 11 0 [10,15,3,27,43] (by decide)
  have XgD:=zu 22 0 [23,18,54] (by decide)
  have XgF:=zu 28 0 [29,20,60] (by decide)
  have XgG:=zu 54 0 [62,38,22] (by decide)
  have XgI:=zl 17 0 [16,19,21,25,1] (by decide)
  have XgK:=zl 24 0 [25,26,16,8,56] (by decide)
  have XgM:=zu 55 1 [53,51,63] (by decide)
  have XgO:=zu 39 0 [37,35,47] (by decide)
  have XgP:=zu 19 0 [18,23,51] (by decide)
  have XgR:=zu 26 1 [27,24,30] (by decide)
  have XgS:=zl 51 1 [50,49,59,35,19] (by decide)
  have XgU:=zu 9 0 [8,11,41] (by decide)
  have XgW:=zl 20 0 [21,22,16,28,52] (by decide)
  have XgY:=zu 27 0 [19,11,59] (by decide)
  have XgZ:=zu 53 1 [52,55,61] (by decide)
  have Xha:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xhb:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xhd:=zu 22 0 [20,18,6] (by decide)
  have Xhf:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xhg:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xhh:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xhj:=zu 24 1 [25,28,8] (by decide)
  have Xhn:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xho:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xhq:=zc 4 (by decide)
  have Xhr:=zu 25 1 [24,17,57] (by decide)
  have Xhs:=zu 51 0 [55,59,35] (by decide)
  have Xht:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xhu:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xhw:=zu 19 0 [17,3,51] (by decide)
  have Xhy:=zl 26 1 [27,24,30,18,58] (by decide)
  have XhC:=zl 20 1 [21,22,16,4,52] (by decide)
  have XhE:=zu 27 1 [26,19,59] (by decide)
  have XhF:=zl 53 1 [55,49,61,37,21] (by decide)
  have XhI:=zs 43 (by decide)
  have XhJ:=zu 23 0 [22,31,55] (by decide)
  have XhL:=zl 29 0 [28,31,25,21,13] (by decide)
  have XhM:=zu 55 0 [54,51,23] (by decide)
  have XhO:=zl 38 1 [39,36,34,46,6] (by decide)
  have XhP:=zl 18 1 [19,16,22,26,50] (by decide)
  have XhQ:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XhR:=zl 25 1 [24,29,17,9,57] (by decide)
  have XhS:=zu 51 1 [50,55,59] (by decide)
  have XhT:=zu 57 1 [59,49,25] (by decide)
  have XhV:=zl 41 0 [40,43,45,33,57] (by decide)
  have XhW:=zu 19 1 [18,17,51] (by decide)
  have XhX:=zl 47 0 [46,45,43,39,15] (by decide)
  have XhY:=zu 27 0 [26,31,11] (by decide)
  have Xia:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xid:=zu 22 0 [23,20,6] (by decide)
  have Xie:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xif:=zu 28 0 [29,30,24] (by decide)
  have Xig:=zu 54 0 [55,38,22] (by decide)
  have Xik:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xim:=zs 30 (by decide)
  have Xin:=zu 55 1 [54,53,51] (by decide)
  have Xip:=zu 39 0 [38,37,55] (by decide)
  have Xiq:=zu 19 0 [18,17,23] (by decide)
  have Xir:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xis:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xit:=zu 51 1 [55,59,19] (by decide)
  have Xiv:=zu 6 0 [14,22,38] (by decide)
  have Xiw:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xix:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xiz:=zu 27 0 [31,19,11] (by decide)
  have XiA:=zs 53 (by decide)
  have XiB:=zu 59 1 [63,51,27] (by decide)
  have XiE:=zu 22 0 [23,30,6] (by decide)
  have XiG:=zl 28 0 [29,30,24,12,60] (by decide)
  have XiH:=zu 54 1 [55,52,38] (by decide)
  have XiJ:=zl 17 0 [16,19,21,25,49] (by decide)
  have XiL:=zl 24 0 [25,28,16,8,56] (by decide)
  have XiN:=zl 55 1 [54,53,51,39,23] (by decide)
  have XiP:=zu 39 0 [37,47,55] (by decide)
  have XiQ:=zu 19 0 [18,3,51] (by decide)
  have XiS:=zu 26 1 [27,24,18] (by decide)
  have XiT:=zs 52 (by decide)
  have XiV:=zu 9 0 [11,1,41] (by decide)
  have XiX:=zl 20 0 [21,22,16,4,52] (by decide)
  have XiZ:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xja:=zu 53 1 [55,49,61] (by decide)
  have Xjb:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xjc:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xje:=zu 22 0 [20,6,54] (by decide)
  have Xjg:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xjh:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xji:=zu 18 0 [19,22,26] (by decide)
  have Xjl:=zs 57 (by decide)
  have Xjm:=zc 1 (by decide)
  have Xjn:=zc 5 (by decide)
  have Xjo:=zc 8 (by decide)
  have Xjp:=zu 3 1 [1,11,35] (by decide)
  have Xjq:=zu 26 0 [24,18,10] (by decide)
  have Xjr:=zu 39 1 [37,47,55] (by decide)
  have Xjt:=zl 60 1 [61,62,56,52,28] (by decide)
  have Xjv:=zu 22 0 [18,30,54] (by decide)
  have Xjy:=zu 26 1 [30,18,58] (by decide)
  have Xjz:=zu 30 0 [31,28,26] (by decide)
  have XjA:=zu 19 0 [27,3,51] (by decide)
  have XjC:=zl 23 1 [22,21,19,7,55] (by decide)
  have XjD:=zl 53 0 [52,49,61,37,21] (by decide)
  have XjE:=zl 6 1 [7,4,2,14,22] (by decide)
  have XjF:=zu 55 1 [54,63,23] (by decide)
  have XjG:=zl 58 1 [59,56,62,50,26] (by decide)
  have XjH:=zu 19 1 [23,27,3] (by decide)
  have XjK:=zu 24 1 [28,8,56] (by decide)
  have XjL:=zl 9 0 [11,13,1,25,41] (by decide)
  have XjM:=zu 27 1 [25,19,11] (by decide)
  have XjN:=zl 55 1 [54,51,63,39,23] (by decide)
  have XjO:=zu 35 1 [34,33,51] (by decide)
  have XjP:=zl 51 0 [50,55,59,35,19] (by decide)
  have XjR:=zl 51 1 [50,49,55,35,19] (by decide)
  have XjS:=zl 3 1 [2,1,7,19,35] (by decide)
  have XjT:=zl 39 1 [38,37,35,55,7] (by decide)
  have XjU:=zl 54 1 [55,52,50,38,22] (by decide)
  have XjV:=zu 11 1 [10,3,27] (by decide)
  have XjW:=zu 28 1 [24,20,60] (by decide)
  have XjX:=zl 57 0 [59,61,49,41,25] (by decide)
  have XjY:=zu 19 0 [18,27,3] (by decide)
  have Xka:=zu 37 1 [36,33,5] (by decide)
  have Xkb:=zu 5 1 [1,13,21] (by decide)
  have Xkc:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xkd:=zu 15 1 [13,11,47] (by decide)
  have Xke:=zu 30 0 [31,26,22] (by decide)
  have Xkg:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xki:=zs 24 (by decide)
  have Xkj:=zu 38 1 [39,54,6] (by decide)
  have Xkk:=zu 53 1 [52,55,21] (by decide)
  have Xkl:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xkm:=zu 27 1 [26,25,31] (by decide)
  have Xkn:=zu 55 1 [53,51,23] (by decide)
  have Xko:=zu 17 1 [19,21,25] (by decide)
  have Xkp:=zu 30 1 [31,28,26] (by decide)
  have Xkq:=zs 47 (by decide)
  have Xkr:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xks:=zu 35 0 [34,39,3] (by decide)
  have Xkt:=zs 3 (by decide)
  have Xku:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xkv:=zu 27 1 [19,11,59] (by decide)
  have Xkx:=zu 31 1 [30,27,63] (by decide)
  have Xky:=zu 21 1 [20,23,17] (by decide)
  have Xkz:=zu 35 1 [33,39,3] (by decide)
  have XkA:=zu 51 1 [50,55,19] (by decide)
  have XkD:=zs 4 (by decide)
  have XkE:=zu 11 1 [3,27,43] (by decide)
  have XkF:=zu 57 1 [56,61,25] (by decide)
  have XkG:=zl 33 0 [32,37,41,49,1] (by decide)
  have XkH:=zu 37 1 [33,53,5] (by decide)
  have XkI:=zl 52 1 [53,54,60,36,20] (by decide)
  have XkJ:=zs 6 (by decide)
  have XkK:=zu 27 0 [26,31,19] (by decide)
  have XkM:=zu 19 1 [18,27,3] (by decide)
  have XkO:=zl 38 1 [39,36,34,46,54] (by decide)
  have XkP:=zu 53 1 [55,49,37] (by decide)
  have XkR:=zu 27 1 [26,31,19] (by decide)
  have XkS:=zu 55 1 [51,63,39] (by decide)
  have XkT:=zu 17 1 [21,25,1] (by decide)
  have XkU:=zu 35 0 [33,43,51] (by decide)
  have XkV:=zu 51 0 [49,59,35] (by decide)
  have XkW:=zu 39 1 [38,37,35] (by decide)
  have XkY:=zu 31 1 [27,23,15] (by decide)
  have Xla:=zu 21 1 [20,17,53] (by decide)
  have Xlb:=zu 35 1 [39,43,3] (by decide)
  have Xld:=zu 22 0 [20,30,6] (by decide)
  have Xle:=zu 37 0 [39,33,53] (by decide)
  have Xlg:=zu 26 1 [27,18,10] (by decide)
  have Xlh:=zu 55 0 [54,51,39] (by decide)
  have Xli:=zl 29 0 [28,31,25,13,61] (by decide)
  have Xlj:=zu 33 1 [35,41,1] (by decide)
  have Xll:=zu 23 1 [21,19,55] (by decide)
  have Xlm:=zu 27 0 [26,19,59] (by decide)
  have Xlp:=zu 19 1 [17,23,3] (by decide)
  have Xlr:=zu 24 1 [25,26,56] (by decide)
  have Xls:=zu 53 1 [55,37,21] (by decide)
  have Xlt:=zu 27 1 [26,11,59] (by decide)
  have Xlv:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xlw:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xlx:=zu 59 1 [57,63,27] (by decide)
  have Xly:=zu 3 1 [2,11,19] (by decide)
  have Xlz:=zu 26 0 [27,24,30] (by decide)
  have XlA:=zu 39 1 [38,35,55] (by decide)
  have XlB:=zl 10 1 [11,8,14,2,26] (by decide)
  have XlC:=zu 28 0 [30,24,20] (by decide)
  have XlE:=zu 21 1 [23,5,53] (by decide)
  have XlF:=zu 51 1 [49,59,19] (by decide)
  have XlH:=zu 3 1 [11,19,35] (by decide)
  have XlI:=zu 26 0 [30,18,10] (by decide)
  have XlJ:=zu 39 1 [35,47,55] (by decide)
  have XlK:=zl 11 0 [10,9,15,3,43] (by decide)
  have XlM:=zu 57 0 [61,49,41] (by decide)
  have XlN:=zu 19 0 [18,23,27] (by decide)
  have XlP:=zu 22 0 [18,6,54] (by decide)
  have XlQ:=zl 37 0 [36,33,45,53,5] (by decide)
  have XlT:=zu 55 0 [53,39,23] (by decide)
  have XlV:=zu 57 1 [49,41,25] (by decide)
  have XlW:=zu 19 1 [18,17,23] (by decide)
  have XlY:=zl 23 1 [22,21,31,7,55] (by decide)
  have XlZ:=zu 38 1 [39,36,54] (by decide)
  have Xma:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xmb:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xmc:=zu 55 1 [54,39,23] (by decide)
  have Xmd:=zu 19 1 [23,27,51] (by decide)
  have Xme:=zu 35 0 [34,33,51] (by decide)
  have Xmg:=zs 10 (by decide)
  have Xmh:=zu 35 1 [34,39,3] (by decide)
  have Xmi:=zl 51 0 [49,55,59,35,19] (by decide)
  have Xmk:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xml:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xmm:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xmn:=zu 11 1 [15,3,27] (by decide)
  have Xmp:=zu 57 1 [56,59,61] (by decide)
  have Xmq:=zu 19 0 [18,27,51] (by decide)
  have Xms:=zs 1 (by decide)
  have Xmt:=zu 37 1 [36,53,5] (by decide)
  have Xmu:=zu 5 1 [1,13,37] (by decide)
  have Xmv:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xmw:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xmx:=zu 15 1 [13,31,47] (by decide)
  have Xmy:=zu 19 1 [18,23,27] (by decide)
  have Xmz:=zl 24 0 [25,26,28,16,8] (by decide)
  have XmA:=zu 38 1 [36,34,54] (by decide)
  have XmB:=zu 53 1 [52,61,37] (by decide)
  have XmC:=zl 6 1 [4,2,14,22,38] (by decide)
  have XmD:=zu 55 1 [53,63,39] (by decide)
  have XmE:=zu 17 1 [19,21,49] (by decide)
  have XmF:=zl 30 1 [31,28,26,22,14] (by decide)
  have XmG:=zl 19 1 [18,17,23,27,51] (by decide)
  have XmH:=zl 50 1 [51,54,58,34,18] (by decide)
  have XmI:=zu 3 0 [2,11,19] (by decide)
  have XmJ:=zu 39 0 [37,35,55] (by decide)
  have XmK:=zl 56 0 [57,58,60,40,24] (by decide)
  have XmL:=zu 18 1 [19,2,50] (by decide)
  have XmM:=zu 31 1 [30,23,15] (by decide)
  have XmO:=zu 21 1 [20,23,5] (by decide)
  have XmP:=zu 35 1 [33,43,51] (by decide)
  have XmQ:=zu 51 1 [50,59,35] (by decide)
  have XmS:=zu 22 0 [20,18,30] (by decide)
  have XmT:=zl 36 1 [37,38,32,52,4] (by decide)
  have XmV:=zu 55 0 [54,53,51] (by decide)
  have XmW:=zl 11 1 [10,9,3,27,43] (by decide)
  have XmX:=zu 57 1 [56,41,25] (by decide)
  have XmY:=zu 33 1 [35,37,41] (by decide)
  have Xna:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xnb:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xnc:=zl 24 0 [26,28,16,8,56] (by decide)
  have Xnd:=zu 53 1 [55,49,21] (by decide)
  have Xne:=zu 27 1 [26,31,59] (by decide)
  have Xng:=zu 55 1 [51,63,23] (by decide)
  have Xnh:=zu 17 1 [21,25,49] (by decide)
  have Xni:=zl 30 1 [28,26,22,14,62] (by decide)
  have Xnj:=zu 47 1 [43,39,15] (by decide)
  have Xnk:=zu 59 1 [58,63,51] (by decide)
  have Xnl:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xnm:=zu 39 1 [38,37,47] (by decide)
  have Xno:=zu 28 0 [29,30,12] (by decide)
  have Xnq:=zu 31 1 [27,15,63] (by decide)
  have Xnr:=zu 21 1 [20,5,53] (by decide)
  have Xns:=zu 35 1 [39,51,3] (by decide)
  have Xnt:=zu 51 1 [49,55,35] (by decide)
  have Xnu:=zu 22 0 [20,30,54] (by decide)
  have Xnw:=zu 26 1 [27,18,58] (by decide)
  have Xny:=zu 19 0 [23,27,3] (by decide)
  have Xnz:=zu 33 1 [37,41,49] (by decide)
  have XnB:=zu 23 1 [21,31,55] (by decide)
  have XnC:=zu 53 0 [49,61,37] (by decide)
  have XnD:=zl 6 0 [7,4,2,14,22] (by decide)
  have XnE:=zu 55 1 [54,51,39] (by decide)
  have XnF:=zs 46 (by decide)
  have XnG:=zu 19 1 [17,23,51] (by decide)
  have XnI:=zs 39 (by decide)
  have XnJ:=zu 53 1 [49,61,37] (by decide)
  have XnK:=zu 27 1 [25,31,19] (by decide)
  have XnL:=zl 55 1 [54,53,51,63,23] (by decide)
  have XnM:=zu 18 0 [22,26,50] (by decide)
  have XnN:=zu 3 1 [2,11,35] (by decide)
  have XnO:=zu 26 0 [27,30,18] (by decide)
  have XnP:=zu 39 1 [38,47,55] (by decide)
  have XnQ:=zl 54 0 [55,52,50,62,38] (by decide)
  have XnR:=zs 11 (by decide)
  have XnS:=zl 28 0 [29,30,24,20,12] (by decide)
  have XnW:=zu 21 1 [17,5,53] (by decide)
  have XnX:=zu 51 1 [49,35,19] (by decide)
  have XnZ:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xoa:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xob:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xoc:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xod:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xoe:=zu 28 1 [30,24,60] (by decide)
  have Xog:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xoi:=zu 5 1 [4,13,21] (by decide)
  have Xoj:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xok:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xol:=zs 2 (by decide)
  have Xom:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xon:=zu 38 1 [39,36,6] (by decide)
  have Xoo:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xoq:=zu 19 1 [23,3,51] (by decide)
  have Xor:=zu 39 0 [38,35,55] (by decide)
  have Xos:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xot:=zu 27 1 [25,11,59] (by decide)
  have Xou:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xov:=zu 31 1 [30,27,23] (by decide)
  have Xow:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xox:=zu 35 1 [34,51,3] (by decide)
  have Xoz:=zl 51 1 [50,55,59,35,19] (by decide)
  have XoA:=zl 3 1 [2,7,11,19,35] (by decide)
  have XoB:=zl 39 1 [38,35,47,55,7] (by decide)
  have XoC:=zu 11 1 [15,3,43] (by decide)
  have XoE:=zl 33 0 [32,35,37,49,1] (by decide)
  have XoF:=zu 37 1 [39,33,5] (by decide)
  have XoG:=zu 5 1 [13,21,37] (by decide)
  have XoH:=zl 26 1 [24,30,18,10,58] (by decide)
  have XoI:=zl 55 0 [54,51,63,39,23] (by decide)
  have XoJ:=zl 15 1 [14,11,7,31,47] (by decide)
  have XoK:=zu 19 1 [18,23,3] (by decide)
  have XoM:=zu 38 1 [36,34,6] (by decide)
  have XoN:=zu 53 1 [52,61,21] (by decide)
  have XoO:=zs 8 (by decide)
  have XoP:=zu 27 1 [26,25,11] (by decide)
  have XoQ:=zu 55 1 [53,63,23] (by decide)
  have XoR:=zu 17 1 [19,25,1] (by decide)
  have XoS:=zl 30 1 [31,28,26,14,62] (by decide)
  have XoT:=zl 19 1 [18,17,23,3,51] (by decide)
  have XoU:=zu 35 0 [33,39,51] (by decide)
  have XoW:=zu 18 1 [26,2,50] (by decide)
  have XoX:=zu 31 1 [30,23,63] (by decide)
  have XoZ:=zu 21 1 [20,23,53] (by decide)
  have Xpa:=zu 35 1 [33,51,3] (by decide)
  have Xpb:=zu 51 1 [50,59,19] (by decide)
  have Xpd:=zs 37 (by decide)
  have Xpg:=zu 26 1 [27,30,10] (by decide)
  have Xpi:=zu 55 0 [54,53,39] (by decide)
  have Xpj:=zu 57 1 [59,61,49] (by decide)
  have Xpk:=zu 19 0 [17,27,3] (by decide)
  have Xpl:=zu 33 1 [35,37,49] (by decide)
  have Xpo:=zs 38 (by decide)
  have Xpp:=zu 53 0 [52,55,61] (by decide)
  have Xpq:=zu 6 0 [2,14,22] (by decide)
  have Xpr:=zu 55 1 [54,53,39] (by decide)
  have Xpt:=zu 19 1 [18,3,51] (by decide)
  have Xpw:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xpx:=zu 53 1 [55,61,37] (by decide)
  have Xpz:=zu 27 1 [26,19,11] (by decide)
  have XpB:=zu 55 1 [51,39,23] (by decide)
  have XpC:=zs 31 (by decide)
  have XpD:=zu 47 1 [43,63,15] (by decide)
  have XpE:=zu 59 1 [58,51,27] (by decide)
  have XpF:=zu 35 0 [39,51,3] (by decide)
  have XpG:=zu 51 0 [55,59,19] (by decide)
  have XpH:=zl 3 0 [2,7,11,19,35] (by decide)
  have XpI:=zu 39 1 [38,37,55] (by decide)
  have XpL:=zl 18 1 [19,16,26,2,50] (by decide)
  have XpM:=zu 31 1 [23,15,63] (by decide)
  have XpN:=zu 21 1 [23,17,5] (by decide)
  have XpO:=zu 35 1 [43,51,3] (by decide)
  have XpP:=zu 51 1 [49,55,19] (by decide)
  have XpU:=zu 55 0 [54,39,23] (by decide)
  have XpV:=zu 33 1 [37,41,1] (by decide)
  have XpX:=zu 23 1 [19,31,55] (by decide)
  have XpY:=zl 6 0 [7,4,2,22,38] (by decide)
  have XpZ:=zu 55 1 [54,51,23] (by decide)
  have Xqb:=zu 19 1 [17,27,3] (by decide)
  have Xqd:=zu 24 1 [25,28,56] (by decide)
  have Xqe:=zu 39 0 [38,37,35] (by decide)
  have Xqf:=zu 53 1 [49,61,21] (by decide)
  have Xqg:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xqh:=zu 27 1 [25,31,11] (by decide)
  have Xqi:=zu 59 1 [51,43,27] (by decide)
  have Xqj:=zu 20 1 [21,28,4] (by decide)
  have Xqk:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xql:=zu 3 1 [2,19,35] (by decide)
  have Xqm:=zu 26 0 [27,18,10] (by decide)
  have Xqn:=zu 39 1 [37,35,47] (by decide)
  have Xqo:=zl 54 0 [55,52,50,62,22] (by decide)
  have Xqp:=zu 11 0 [10,9,3] (by decide)
  have Xqq:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xqr:=zu 57 0 [56,61,41] (by decide)
  have Xqs:=zu 19 0 [18,17,27] (by decide)
  have Xqt:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xqu:=zu 22 0 [23,18,30] (by decide)
  have Xqw:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xqx:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xqy:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xqz:=zl 39 1 [38,37,35,47,7] (by decide)
  have XqA:=zu 28 1 [30,20,60] (by decide)
  have XqD:=zs 23 (by decide)
  have XqE:=zu 37 1 [36,39,33] (by decide)
  have XqF:=zu 5 1 [4,13,37] (by decide)
  have XqG:=zl 55 0 [54,53,51,63,39] (by decide)
  have XqH:=zu 15 1 [13,11,31] (by decide)
  have XqI:=zu 19 1 [18,17,3] (by decide)
  have XqJ:=zl 23 1 [21,19,31,7,55] (by decide)
  have XqK:=zu 38 1 [39,34,6] (by decide)
  have XqL:=zu 53 1 [52,55,37] (by decide)
  have XqM:=zl 6 1 [7,4,14,22,38] (by decide)
  have XqN:=zu 55 1 [53,51,39] (by decide)
  have XqO:=zl 17 0 [16,21,25,1,49] (by decide)
  have XqP:=zu 19 1 [27,3,51] (by decide)
  have XqQ:=zu 27 1 [31,19,59] (by decide)
  have XqS:=zu 31 1 [30,27,15] (by decide)
  have XqT:=zu 35 1 [33,39,51] (by decide)
  have XqU:=zu 51 1 [50,55,35] (by decide)
  have XqX:=zl 51 1 [49,55,59,35,19] (by decide)
  have XqY:=zl 3 1 [1,7,11,19,35] (by decide)
  have XqZ:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xra:=zu 11 1 [15,27,43] (by decide)
  have Xrb:=zu 57 1 [56,61,41] (by decide)
  have Xrc:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xrf:=zu 37 1 [39,53,5] (by decide)
  have Xrg:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xri:=zu 19 1 [18,23,51] (by decide)
  have Xrl:=zu 38 1 [36,54,6] (by decide)
  have Xrn:=zu 55 1 [53,39,23] (by decide)
  have Xro:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xrp:=zu 35 0 [33,39,3] (by decide)
  have Xrq:=zu 51 0 [50,55,35] (by decide)
  have Xrr:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xrs:=zu 39 0 [35,47,55] (by decide)
  have Xrv:=zu 31 1 [30,15,63] (by decide)
  have Xrw:=zu 21 1 [20,17,5] (by decide)
  have Xrx:=zu 35 1 [39,43,51] (by decide)
  have Xry:=zu 51 1 [50,35,19] (by decide)
  have XrA:=zu 22 0 [20,18,54] (by decide)
  have XrB:=zu 37 0 [36,33,53] (by decide)
  have XrC:=zu 26 1 [27,30,58] (by decide)
  have XrE:=zu 19 0 [17,27,51] (by decide)
  have XrF:=zu 33 1 [35,41,49] (by decide)
  have XrH:=zu 23 1 [21,19,31] (by decide)
  have XrI:=zu 38 0 [39,54,6] (by decide)
  have XrJ:=zu 53 0 [52,61,37] (by decide)
  have XrK:=zu 55 1 [54,53,23] (by decide)
  have XrM:=zu 19 1 [17,23,27] (by decide)
  have XrP:=zu 53 1 [55,61,21] (by decide)
  have XrQ:=zu 55 1 [63,39,23] (by decide)
  have XrR:=zs 18 (by decide)
  have XrS:=zu 47 1 [39,63,15] (by decide)
  have XrT:=zu 51 0 [55,35,19] (by decide)
  have XrU:=zl 3 0 [1,7,11,19,35] (by decide)
  have XrV:=zu 39 1 [38,35,47] (by decide)
  have XrW:=zu 54 0 [52,62,22] (by decide)
  have XrY:=zl 56 1 [57,58,60,40,24] (by decide)
  have XrZ:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xsa:=zu 21 1 [23,17,53] (by decide)
  have Xsb:=zu 22 0 [18,30,6] (by decide)
  have Xsd:=zu 26 1 [30,18,10] (by decide)
  have Xse:=zu 55 0 [53,51,39] (by decide)
  have Xsf:=zu 57 1 [61,49,25] (by decide)
  have Xsh:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xsi:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xsj:=zl 6 0 [4,2,14,22,38] (by decide)
  have Xsk:=zu 55 1 [54,63,39] (by decide)
  have Xsl:=zs 17 (by decide)
  have Xsn:=zu 19 1 [17,3,51] (by decide)
  have Xso:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xsr:=zu 24 1 [26,28,56] (by decide)
  have Xss:=zu 53 1 [61,37,21] (by decide)
  have Xst:=zu 27 1 [25,31,59] (by decide)
  have Xsu:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xsv:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xsw:=zu 20 1 [21,28,52] (by decide)
  have Xsx:=zu 35 1 [34,33,39] (by decide)
  have Xsy:=zl 51 0 [50,49,59,35,19] (by decide)
  have Xsz:=zu 3 1 [1,11,19] (by decide)
  have XsA:=zu 26 0 [27,18,58] (by decide)
  have XsB:=zu 39 1 [37,35,55] (by decide)
  have XsC:=zl 54 0 [55,52,50,38,22] (by decide)
  have XsD:=zu 11 0 [10,9,27] (by decide)
  have XsE:=zu 19 0 [18,17,3] (by decide)
  have XsG:=zs 49 (by decide)
  have XsH:=zl 63 1 [61,59,55,47,31] (by decide)
  have XsI:=zb 42 2 (by decide)
  have XsJ:=zp true [21,41,62] [] 0 0 (by decide)
  have XsK:=zp true [14,55] [32] 0 1 (by decide)
  have XsL:=zp false [18,51] [46] 0 1 (by decide)
  have XsM:=zb 11 3 (by decide)
  have XsN:=zb 51 1 (by decide)
  have XsO:=zp true [22,31,47] [] 0 0 (by decide)
  have XsP:=zp false [30,51] [46] 0 1 (by decide)
  have XsQ:=zp true [11,26,28] [] 0 0 (by decide)
  have XsR:=zb 20 0 (by decide)
  have XsS:=zb 61 0 (by decide)
  have XsT:=zp true [28,47,62] [] 0 0 (by decide)
  have XsU:=zp true [22,37] [32] 0 1 (by decide)
  have XsV:=zb 28 1 (by decide)
  have XsW:=zp false [3,39] [46] 0 1 (by decide)
  have XsX:=zp true [37,38] [32] 0 1 (by decide)
  have XsY:=zl 61 0 [60,63,53,45,29] (by decide)
  have XsZ:=zp true [14,21,55] [] 0 0 (by decide)
  have Xta:=zb 47 0 (by decide)
  have Xtb:=zp true [21,47,62] [] 0 0 (by decide)
  have Xtc:=zp true [14,62] [32] 0 1 (by decide)
  have Xtd:=zp false [23,29] [46] 0 1 (by decide)
  have Xte:=zb 14 1 (by decide)
  have Xtf:=zc 9 (by decide)
  have Xtg:=zp true [26,28,62] [] 0 0 (by decide)
  have Xth:=zp true [11,26,61] [] 0 0 (by decide)
  have Xti:=zb 23 0 (by decide)
  have Xtj:=zc 6 (by decide)
  have Xtk:=zp true [22,62] [32] 0 1 (by decide)
  have Xtl:=zp true [14,19,28] [] 0 0 (by decide)
  have Xtm:=zb 29 5 (by decide)
  have Xtn:=zp false [6,23] [46] 0 1 (by decide)
  have Xto:=zp true [37,59] [32] 0 1 (by decide)
  have Xtp:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xtq:=zp true [14,22,26] [] 0 0 (by decide)
  have Xtr:=zb 47 4 (by decide)
  have Xts:=zp true [19,62] [32] 0 1 (by decide)
  have Xtt:=zp false [23,53] [46] 0 1 (by decide)
  have Xtu:=zb 14 5 (by decide)
  have Xtv:=zp true [26,37,62] [] 0 0 (by decide)
  have Xtw:=zb 24 0 (by decide)
  have Xtx:=zp true [21,28,62] [] 0 0 (by decide)
  have Xty:=zb 62 4 (by decide)
  have Xtz:=zp true [47,61,62] [] 0 0 (by decide)
  have XtA:=zp true [31,47] [32] 0 1 (by decide)
  have XtB:=zp true [14,21,26] [] 0 0 (by decide)
  have XtC:=zp false [17,18] [46] 0 1 (by decide)
  have XtD:=zp true [41,59] [32] 0 1 (by decide)
  have XtE:=zl 62 0 [63,60,58,46,30] (by decide)
  have XtF:=zp true [14,26,28] [] 0 0 (by decide)
  have XtG:=zb 9 0 (by decide)
  have XtH:=zp true [19,28,47] [] 0 0 (by decide)
  have XtI:=zb 48 1 (by decide)
  have XtJ:=zp true [22,26,62] [] 0 0 (by decide)
  have XtK:=zp false [27,30] [40] 1 0 (by decide)
  have XtL:=zb 18 0 (by decide)
  have XtM:=zp true [21,26,38] [] 0 0 (by decide)
  have XtN:=zu 33 0 [37,41,49] (by decide)
  have XtO:=zb 26 2 (by decide)
  have XtP:=zp true [11,14] [32] 0 1 (by decide)
  have XtQ:=zp false [3,30] [46] 0 1 (by decide)
  have XtR:=zp true [35,38] [32] 0 1 (by decide)
  have XtS:=zb 38 0 (by decide)
  have XtT:=zp true [14,35] [32] 0 1 (by decide)
  have XtU:=zp false [17,51] [46] 0 1 (by decide)
  have XtV:=zp true [47,62] [32] 0 1 (by decide)
  have XtW:=zu 63 1 [61,59,55] (by decide)
  have XtX:=zp true [14,31,62] [] 0 0 (by decide)
  have XtY:=zb 0 0 (by decide)
  have XtZ:=zb 44 0 (by decide)
  have Xua:=zp true [21,47,55] [] 0 0 (by decide)
  have Xub:=zp true [14,59] [32] 0 1 (by decide)
  have Xuc:=zp false [18,63] [46] 0 1 (by decide)
  have Xud:=zp true [11,19,26] [] 0 0 (by decide)
  have Xue:=zb 11 4 (by decide)
  have Xuf:=zb 53 0 (by decide)
  have Xug:=zp true [22,31,62] [] 0 0 (by decide)
  have Xuh:=zp false [30,53] [46] 0 1 (by decide)
  have Xui:=zb 20 1 (by decide)
  have Xuj:=zb 61 1 (by decide)
  have Xuk:=zp true [31,37,41] [] 0 0 (by decide)
  have Xul:=zp true [22,47] [32] 0 1 (by decide)
  have Xum:=zp true [11,41,62] [] 0 0 (by decide)
  have Xun:=zb 29 0 (by decide)
  have Xuo:=zp false [3,51] [46] 0 1 (by decide)
  have Xup:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xuq:=zp true [14,21,59] [] 0 0 (by decide)
  have Xur:=zb 47 1 (by decide)
  have Xus:=zp true [21,55,62] [] 0 0 (by decide)
  have Xut:=zp false [23,30] [46] 0 1 (by decide)
  have Xuu:=zp true [11,21,28] [] 0 0 (by decide)
  have Xuv:=zb 14 2 (by decide)
  have Xuw:=zb 55 4 (by decide)
  have Xux:=zp true [26,31,62] [] 0 0 (by decide)
  have Xuy:=zp false [53,63] [46] 0 1 (by decide)
  have Xuz:=zp true [11,26,62] [] 0 0 (by decide)
  have XuA:=zb 23 1 (by decide)
  have XuB:=zp true [21,28,41] [] 0 0 (by decide)
  have XuC:=zb 62 1 (by decide)
  have XuE:=zp true [14,19,31] [] 0 0 (by decide)
  have XuF:=zb 31 0 (by decide)
  have XuG:=zp true [21,37,47] [] 0 0 (by decide)
  have XuH:=zp true [11,61] [32] 0 1 (by decide)
  have XuI:=zp false [6,30] [46] 0 1 (by decide)
  have XuJ:=zp true [37,62] [32] 0 1 (by decide)
  have XuK:=zl 61 1 [60,57,53,45,29] (by decide)
  have XuL:=zp true [14,22,28] [] 0 0 (by decide)
  have XuM:=zc 10 (by decide)
  have XuN:=zp true [22,26,28] [] 0 0 (by decide)
  have XuO:=zp false [23,54] [46] 0 1 (by decide)
  have XuP:=zp true [11,21,41] [] 0 0 (by decide)
  have XuQ:=zb 17 0 (by decide)
  have XuR:=zb 59 0 (by decide)
  have XuS:=zp true [21,59] [16] 1 0 (by decide)
  have XuT:=zp true [11,28,41] [] 0 0 (by decide)
  have XuU:=zb 24 1 (by decide)
  have XuV:=zb 62 5 (by decide)
  have XuW:=zp false [3,17] [46] 0 1 (by decide)
  have XuX:=zp true [31,59] [32] 0 1 (by decide)
  have XuY:=zp true [14,21,28] [] 0 0 (by decide)
  have XuZ:=zb 35 2 (by decide)
  have Xva:=zp false [17,23] [46] 0 1 (by decide)
  have Xvb:=zp true [41,62] [32] 0 1 (by decide)
  have Xvc:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xvd:=zp true [14,26,31] [] 0 0 (by decide)
  have Xve:=zb 9 4 (by decide)
  have Xvf:=zp true [19,28,62] [] 0 0 (by decide)
  have Xvg:=zb 48 4 (by decide)
  have Xvh:=zp true [22,28,31] [] 0 0 (by decide)
  have Xvi:=zp false [27,30] [46] 0 1 (by decide)
  have Xvj:=zp true [11,21,62] [] 0 0 (by decide)
  have Xvk:=zb 18 1 (by decide)
  have Xvl:=zp true [21,26,41] [] 0 0 (by decide)
  have Xvm:=zb 59 4 (by decide)
  have Xvn:=zp true [28,37,62] [] 0 0 (by decide)
  have Xvo:=zp true [11,37,61] [] 0 0 (by decide)
  have Xvp:=zb 26 4 (by decide)
  have Xvq:=zp true [11,22] [32] 0 1 (by decide)
  have Xvr:=zp true [35,47] [32] 0 1 (by decide)
  have Xvs:=zu 61 0 [57,53,29] (by decide)
  have Xvt:=zb 38 3 (by decide)
  have Xvu:=zp true [21,41,47] [] 0 0 (by decide)
  have Xvv:=zp false [17,63] [46] 0 1 (by decide)
  have Xvw:=zp true [55,61] [32] 0 1 (by decide)
  have Xvx:=zl 63 1 [62,61,59,47,31] (by decide)
  have Xvy:=zb 44 1 (by decide)
  have Xvz:=zp true [21,47,59] [] 0 0 (by decide)
  have XvA:=zp true [14,61] [16] 1 0 (by decide)
  have XvB:=zp false [20,30] [46] 0 1 (by decide)
  have XvC:=zp true [11,19,47] [] 0 0 (by decide)
  have XvD:=zb 11 5 (by decide)
  have XvE:=zp true [21,22,35] [] 0 0 (by decide)
  have XvF:=zb 53 2 (by decide)
  have XvG:=zp false [30,54] [46] 0 1 (by decide)
  have XvH:=zp true [11,26,37] [] 0 0 (by decide)
  have XvI:=zb 20 2 (by decide)
  have XvJ:=zc 7 (by decide)
  have XvK:=zp true [22,55] [32] 0 1 (by decide)
  have XvL:=zp true [11,61,62] [] 0 0 (by decide)
  have XvM:=zp true [11,55] [32] 0 1 (by decide)
  have XvN:=zp false [3,63] [46] 0 1 (by decide)
  have XvO:=zp false [27,30,63] [] 0 0 (by decide)
  have XvP:=zl 61 1 [60,63,57,53,45] (by decide)
  have XvQ:=zp true [14,21,61] [] 0 0 (by decide)
  have XvR:=zb 0 4 (by decide)
  have XvS:=zb 47 2 (by decide)
  have XvT:=zb 14 3 (by decide)
  have XvU:=zb 57 0 (by decide)
  have XvV:=zp false [57,63] [46] 0 1 (by decide)
  have XvW:=zp true [11,28,35] [] 0 0 (by decide)
  have XvX:=zp true [21,28,47] [] 0 0 (by decide)
  have XvY:=zb 62 2 (by decide)
  have XvZ:=zp false [3,39,63] [] 0 0 (by decide)
  have Xwa:=zp true [14,19,62] [] 0 0 (by decide)
  have Xwb:=zb 31 4 (by decide)
  have Xwc:=zp true [11,62] [32] 0 1 (by decide)
  have Xwd:=zp false [6,54] [46] 0 1 (by decide)
  have Xwe:=zp true [41,47] [32] 0 1 (by decide)
  have Xwf:=zp false [33,39,51] [] 0 0 (by decide)
  have Xwg:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xwh:=zp true [14,22,31] [] 0 0 (by decide)
  have Xwi:=zb 47 5 (by decide)
  have Xwj:=zp true [22,26,31] [] 0 0 (by decide)
  have Xwk:=zp false [23,63] [46] 0 1 (by decide)
  have Xwl:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xwm:=zp true [11,21,47] [] 0 0 (by decide)
  have Xwn:=zb 17 1 (by decide)
  have Xwo:=zb 59 2 (by decide)
  have Xwp:=zp true [11,28,62] [] 0 0 (by decide)
  have Xwq:=zb 24 2 (by decide)
  have Xwr:=zp false [3,18] [46] 0 1 (by decide)
  have Xws:=zp true [31,62] [32] 0 1 (by decide)
  have Xwt:=zb 35 3 (by decide)
  have Xwu:=zp true [21,38,59] [] 0 0 (by decide)
  have Xwv:=zp true [14,22] [32] 0 1 (by decide)
  have Xww:=zp false [17,29] [46] 0 1 (by decide)
  have Xwx:=zp true [47,59] [32] 0 1 (by decide)
  have Xwy:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xwz:=zp true [14,28,31] [] 0 0 (by decide)
  have XwA:=zb 11 0 (by decide)
  have XwB:=zb 48 5 (by decide)
  have XwC:=zp true [22,28,47] [] 0 0 (by decide)
  have XwD:=zp false [29,30] [46] 0 1 (by decide)
  have XwE:=zb 18 2 (by decide)
  have XwF:=zp true [11,37,62] [] 0 0 (by decide)
  have XwG:=zp true [35,59] [32] 0 1 (by decide)
  have XwH:=zl 61 0 [60,63,57,53,45] (by decide)
  have XwI:=zp true [14,21,41] [] 0 0 (by decide)
  have XwJ:=zb 41 1 (by decide)
  have XwK:=zp true [14,41] [32] 0 1 (by decide)
  have XwL:=zp false [18,23] [46] 0 1 (by decide)
  have XwM:=zp true [55,62] [32] 0 1 (by decide)
  have XwN:=zl 63 1 [62,61,55,47,31] (by decide)
  have XwO:=zb 0 1 (by decide)
  have XwP:=zp true [14,61] [32] 0 1 (by decide)
  have XwQ:=zp false [23,27] [46] 0 1 (by decide)
  have XwR:=zb 14 0 (by decide)
  have XwS:=zp true [21,22,41] [] 0 0 (by decide)
  have XwT:=zb 53 5 (by decide)
  have XwU:=zp true [26,28,31] [] 0 0 (by decide)
  have XwV:=zp false [30,63] [46] 0 1 (by decide)
  have XwW:=zb 62 0 (by decide)
  have XwX:=zp true [22,59] [32] 0 1 (by decide)
  have XwY:=zb 29 2 (by decide)
  have XwZ:=zp true [11,59] [32] 0 1 (by decide)
  have Xxa:=zp false [6,20] [46] 0 1 (by decide)
  have Xxb:=zp true [37,55] [32] 0 1 (by decide)
  have Xxc:=zp false [27,33,39] [] 0 0 (by decide)
  have Xxd:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xxe:=zp true [14,21,62] [] 0 0 (by decide)
  have Xxf:=zb 47 3 (by decide)
  have Xxg:=zp false [23,51] [46] 0 1 (by decide)
  have Xxh:=zb 14 4 (by decide)
  have Xxi:=zb 57 1 (by decide)
  have Xxj:=zp true [21,47] [32] 0 1 (by decide)
  have Xxk:=zp true [11,28,37] [] 0 0 (by decide)
  have Xxl:=zb 23 5 (by decide)
  have Xxm:=zp true [21,28,59] [] 0 0 (by decide)
  have Xxn:=zb 62 3 (by decide)
  have Xxo:=zp true [14,21,22] [] 0 0 (by decide)
  have Xxp:=zb 31 5 (by decide)
  have Xxq:=zp true [41,55] [32] 0 1 (by decide)
  have Xxr:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xxs:=zp true [14,22,62] [] 0 0 (by decide)
  have Xxt:=zb 3 1 (by decide)
  have Xxu:=zp true [19,28,31] [] 0 0 (by decide)
  have Xxv:=zb 48 0 (by decide)
  have Xxw:=zp true [22,26,47] [] 0 0 (by decide)
  have Xxx:=zp false [27,29] [46] 0 1 (by decide)
  have Xxy:=zp true [11,21,59] [] 0 0 (by decide)
  have Xxz:=zb 17 2 (by decide)
  have XxA:=zp true [28,31,62] [] 0 0 (by decide)
  have XxB:=zu 33 0 [35,37,49] (by decide)
  have XxC:=zp true [11,35,62] [] 0 0 (by decide)
  have XxD:=zb 26 0 (by decide)
  have XxE:=zp false [3,23] [46] 0 1 (by decide)
  have XxF:=zp true [35,37] [32] 0 1 (by decide)
  have XxG:=zb 37 1 (by decide)
  have XxH:=zp true [14,31] [32] 0 1 (by decide)
  have XxI:=zp false [17,30] [46] 0 1 (by decide)
  have XxJ:=zp true [47,61] [32] 0 1 (by decide)
  have XxK:=zl 62 0 [60,58,54,46,30] (by decide)
  have XxL:=zp true [14,28,62] [] 0 0 (by decide)
  have XxM:=zb 11 2 (by decide)
  have XxN:=zp true [19,31,62] [] 0 0 (by decide)
  have XxO:=zb 51 0 (by decide)
  have XxP:=zp true [22,28,62] [] 0 0 (by decide)
  have XxQ:=zp false [29,63] [46] 0 1 (by decide)
  have XxR:=zb 18 4 (by decide)
  have XxS:=zp true [28,47,61] [] 0 0 (by decide)
  have XxT:=zp true [22,35] [32] 0 1 (by decide)
  have XxU:=zb 28 0 (by decide)
  have XxV:=zp true [35,62] [32] 0 1 (by decide)
  have XxW:=zl 61 0 [60,63,57,45,29] (by decide)
  have XxX:=zp true [14,21,47] [] 0 0 (by decide)
  have XxY:=zb 42 0 (by decide)
  have XxZ:=zp true [21,41,61] [] 0 0 (by decide)
  have Xya:=zp true [14,47] [32] 0 1 (by decide)
  have Xyb:=zp false [18,29] [46] 0 1 (by decide)
  have Xyc:=zp true [11,14,21] [] 0 0 (by decide)
  have Xyd:=zl 63 1 [62,59,55,47,31] (by decide)
  have Xye:=zc 3 (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u6 := (R u70 (zs 5 (by decide)) 70)
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u77 := (R u80 (R u78 (R u70 (zu 13 1 [12,15,5] (by decide)) 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 (zu 13 1 [15,9,5] (by decide)) 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 (zu 13 1 [15,5,45] (by decide)) 70) 78) 80)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xag:=bk43.1.1.2.1.2.2
  have Xaj:=bk65.2.1.2.2.2.1
  have Xak:=bk107.1.1.2.2.2.2
  have Xav:=bk1.2.1.2.2.1.2
  have Xaz:=bk107.1.1.2.2.2.1
  have XaM:=bk65.2.1.2.2.1.1
  have XaN:=bk107.1.1.2.1.2.2
  have XaS:=bk45.1.1.2.2.1
  have Xbd:=bk65.2.1.2.2.1.2
  have Xbe:=bk107.1.1.2.2.1.1
  have Xbp:=bk1.1.1.1.1.2.1
  have Xbr:=bk45.1.2.2.2.1
  have Xbt:=bk113.2.1.1.2.2.2
  have Xbv:=bk1.2.1.1.1.2.1
  have Xbw:=bk43.1.2.1.1.2.1
  have Xby:=bk45.2.1.2.2.2.1
  have XbA:=bk49.2.2.1.1.2.2
  have XbB:=bk107.2.2.2.1.2.1
  have XbD:=bk43.1.2.2.2.1.1
  have XbK:=bk107.1.2.1.2.2.1
  have XbM:=bk113.1.2.2.2.2.1
  have XbS:=bk45.1.2.1.2.2.1
  have XbX:=bk107.1.2.1.2.1.2
  have XbZ:=bk43.2.2.1.1.2.1
  have Xcb:=bk113.2.2.1.2.1
  have Xcd:=bk43.1.1.1.2.1.2
  have Xce:=bk43.1.2.1.2.2.1
  have Xcg:=bk113.1.1.2.1.2.1
  have Xcj:=bk45.2.2.2.2.2.2
  have Xck:=bk1.1.2.2.2.2.2
  have Xcl:=bk43.2.1.2.1.2.2
  have Xcn:=bk113.1.2.2.2.2.2
  have Xct:=bk109.2.1.1.2.2.2
  have Xcx:=bk1.2.2.1.1.1
  have XcD:=bk113.2.2.1.2.2.1
  have XcG:=bk107.1.2.2.2.2.2
  have XcI:=bk49.1.2.1.2.2.2
  have XcL:=bk109.2.2.2.1.1
  have XcM:=bk65.1.2.2.2.2.2
  have XcN:=bk43.2.1.2.2.2.1
  have XcQ:=bk49.2.1.2.1.1
  have XcS:=bk1.2.1.2.1.2.2
  have XcV:=bk45.2.2.1.1.2.1
  have XcY:=bk43.2.2.2.1.2.1
  have XcZ:=bk1.2.2.2.2.1.2
  have Xdb:=bk49.1.1.1.2.1
  have Xdf:=bk45.1.1.1.2.2.2
  have Xdg:=bk107.1.2.2.1.2.1
  have Xdi:=bk49.1.2.2.2.2.1
  have Xdn:=bk107.2.1.2.1.2.1
  have Xdp:=bk49.2.1.1.1.1
  have Xdr:=bk1.1.1.2.1.2.1
  have Xdt:=bk45.2.1.1.1.1
  have Xdv:=bk113.2.1.1.1.2.1
  have Xdx:=bk1.2.1.1.1.2.2
  have Xdy:=bk43.1.2.1.2.1.2
  have XdA:=bk43.2.2.1.2.1.2
  have XdC:=bk49.2.2.1.1.1
  have XdE:=bk43.1.1.1.1.1
  have XdF:=bk43.1.2.2.1.1
  have XdH:=bk113.1.1.1.2.1
  have XdM:=bk107.2.1.1.2.1.2
  have XdN:=bk113.1.2.2.2.1
  have XdQ:=bk65.1.1.2.1.2.2
  have XdT:=bk45.1.2.1.2.1
  have Xea:=bk107.2.2.1.1.2.2
  have Xec:=bk113.2.2.1.1.1
  have Xee:=bk43.1.1.1.2.2.1
  have Xef:=bk43.2.1.1.2.1.2
  have Xeh:=bk113.1.2.1.1.1
  have Xek:=bk45.2.2.2.2.2.1
  have Xel:=bk1.2.1.1.1.1
  have Xem:=bk43.2.1.2.1.2.1
  have Xeo:=bk113.1.2.1.2.1
  have Xer:=bk1.1.2.1.2.2.1
  have Xeu:=bk109.1.2.1.2.2.2
  have XeC:=bk113.2.1.2.2.2.2
  have XeF:=bk107.1.2.2.2.1.2
  have XeH:=bk49.1.2.2.1.1
  have XeJ:=bk109.2.2.1.2.2.2
  have XeK:=bk65.2.1.1.1.1
  have XeL:=bk43.2.1.2.2.2.2
  have XeN:=bk49.2.1.1.2.2.2
  have XeP:=bk1.2.1.2.1.1
  have XeS:=bk45.2.2.1.1.1
  have XeU:=bk43.2.2.2.1.1
  have XeY:=bk49.1.1.2.1.2.1
  have Xfc:=bk45.1.1.1.2.2.1
  have Xfd:=bk107.2.1.1.1.2.2
  have Xff:=bk113.1.2.2.1.2.1
  have Xfj:=bk107.2.1.2.2.1.1
  have Xfl:=bk113.2.1.2.1.2.2
  have Xfm:=bk49.2.2.2.1.1
  have Xfn:=bk1.1.1.2.1.2.2
  have Xfr:=bk45.1.2.2.1.2.2
  have Xfv:=bk65.2.1.1.1.2.2
  have Xfw:=bk107.1.2.1.1.2.1
  have Xfy:=bk43.2.2.1.1.2.2
  have XfA:=bk49.2.1.2.2.2.2
  have XfC:=bk43.1.1.1.1.2.2
  have XfD:=bk43.2.1.1.1.2.1
  have XfE:=bk113.1.1.1.2.2.1
  have XfH:=bk45.2.2.2.2.1.1
  have XfI:=bk1.1.2.2.2.1.2
  have XfL:=bk113.1.2.2.1.2.2
  have XfO:=bk65.1.1.2.1.1
  have XfR:=bk45.2.1.1.2.2.2
  have XfZ:=bk113.2.2.2.1.1
  have Xgb:=bk107.1.1.2.1.2.1
  have Xge:=bk113.1.1.2.2.2.2
  have Xgh:=bk45.2.2.2.2.1.2
  have Xgi:=bk65.1.2.2.2.1.2
  have Xgj:=bk43.2.1.2.2.1.1
  have Xgo:=bk1.1.2.1.2.1.1
  have Xgr:=bk109.1.2.1.2.1
  have Xgz:=bk113.2.1.2.2.2.1
  have XgC:=bk107.2.1.1.1.1
  have XgE:=bk49.1.2.1.2.2.1
  have XgH:=bk109.2.2.1.2.2.1
  have XgJ:=bk43.2.1.2.2.1.2
  have XgL:=bk49.2.1.1.1.2.1
  have XgN:=bk1.2.1.2.1.2.1
  have XgQ:=bk45.2.2.1.1.2.2
  have XgT:=bk43.2.2.2.2.2.1
  have XgV:=bk43.1.2.2.2.1.2
  have XgX:=bk49.1.1.2.1.2.2
  have Xhc:=bk107.2.1.1.1.2.1
  have Xhe:=bk113.1.2.1.2.2.2
  have Xhi:=bk107.2.1.1.2.2.2
  have Xhk:=bk113.2.1.2.1.1
  have Xhl:=bk113.2.2.2.1.2.1
  have Xhm:=bk1.1.1.2.2.2.1
  have Xhp:=bk45.1.2.1.2.2.2
  have Xhv:=bk107.1.2.1.1.2.2
  have Xhx:=bk43.2.2.1.2.1.1
  have Xhz:=bk49.2.2.1.2.1
  have XhA:=bk43.1.1.2.1.1
  have XhB:=bk43.1.2.1.2.2.2
  have XhD:=bk113.1.1.2.1.2.2
  have XhG:=bk45.2.2.2.1.1
  have XhH:=bk1.1.2.2.2.2.1
  have XhK:=bk113.2.1.1.1.1
  have XhN:=bk65.1.2.1.1.1
  have XhU:=bk1.2.2.1.2.2.2
  have XhZ:=bk113.2.2.1.2.2.2
  have Xib:=bk107.1.1.1.2.2.2
  have Xic:=bk107.1.2.2.2.2.1
  have Xih:=bk109.2.2.2.1.2.1
  have Xii:=bk65.1.2.2.2.2.1
  have Xij:=bk43.2.1.2.1.1
  have Xil:=bk49.2.1.2.1.2.1
  have Xio:=bk1.1.2.2.1.2.2
  have Xiu:=bk43.2.2.2.2.1.2
  have Xiy:=bk49.1.1.1.1.2.2
  have XiC:=bk45.1.1.2.1.1
  have XiD:=bk107.1.2.2.2.1.1
  have XiF:=bk49.1.2.2.1.2.1
  have XiI:=bk109.2.2.1.2.1
  have XiK:=bk43.2.2.1.1.1
  have XiM:=bk49.2.1.1.2.2.1
  have XiO:=bk1.2.1.1.2.1.2
  have XiR:=bk45.2.1.2.2.1
  have XiU:=bk107.2.2.2.1.2.2
  have XiW:=bk43.2.1.1.1.1
  have XiY:=bk49.1.1.2.2.2.2
  have Xjd:=bk107.1.2.1.2.2.2
  have Xjf:=bk113.1.2.1.2.2.1
  have Xjj:=bk45.1.2.2.2.2.1
  have Xjk:=bk113.2.1.1.1.2.2
  have Xjs:=bk107.2.1.2.1.1
  have Xju:=bk65.1.1.2.2.2.1
  have Xjw:=bk113.2.2.1.1.2.2
  have Xjx:=bk65.2.2.2.1.1
  have XjB:=bk65.1.2.2.1.1
  have XjI:=bk113.2.1.2.1.2.1
  have XjJ:=bk65.2.1.1.2.2.1
  have XjQ:=bk45.1.1.2.2.2.1
  have XjZ:=bk49.1.2.2.2.1
  have Xkf:=bk109.1.2.2.1.1
  have Xkh:=bk1.2.1.1.2.2.2
  have Xkw:=bk49.2.2.2.2.2.2
  have XkB:=bk65.1.1.1.2.1
  have XkC:=bk109.1.1.2.2.2.1
  have XkL:=bk43.2.2.2.2.2.2
  have XkN:=bk43.1.1.2.2.2.1
  have XkQ:=bk1.2.2.2.2.2.2
  have XkX:=bk107.1.1.1.1.2.1
  have XkZ:=bk113.1.1.2.2.1
  have Xlc:=bk65.1.1.2.1.2.1
  have Xlf:=bk65.2.2.1.2.1.2
  have Xlk:=bk65.1.2.1.2.1.2
  have Xln:=bk43.1.2.2.1.2.2
  have Xlo:=bk45.2.1.2.1.2.1
  have Xlq:=bk65.2.1.2.1.1
  have Xlu:=bk107.2.1.1.2.1.1
  have XlD:=bk113.1.1.2.2.2.1
  have XlG:=bk1.1.1.1.2.1
  have XlL:=bk107.2.1.2.2.2.1
  have XlO:=bk65.1.1.2.2.1.1
  have XlR:=bk113.2.2.1.1.2.1
  have XlS:=bk65.2.2.1.1.1
  have XlU:=bk109.2.1.1.2.1
  have XlX:=bk65.1.2.1.1.2.1
  have Xmf:=bk65.2.1.1.1.2.1
  have Xmj:=bk109.1.1.2.1.1
  have Xmo:=bk107.2.1.1.2.2.1
  have Xmr:=bk49.1.2.2.1.2.2
  have XmN:=bk113.1.1.1.2.2.2
  have XmR:=bk65.1.1.1.2.2.1
  have XmU:=bk43.1.2.1.1.2.2
  have XmZ:=bk49.1.2.1.1.2.2
  have Xnf:=bk107.1.2.2.1.2.2
  have Xnn:=bk107.1.1.1.1.2.2
  have Xnp:=bk113.2.2.2.2.1.2
  have Xnv:=bk65.2.2.1.1.2.2
  have Xnx:=bk45.1.1.2.1.2.2
  have XnA:=bk65.1.2.1.1.2.2
  have XnH:=bk65.2.1.2.1.2.1
  have XnT:=bk107.2.1.2.1.2.2
  have XnU:=bk1.2.1.2.2.1.1
  have XnV:=bk113.1.2.1.1.2.2
  have XnY:=bk1.1.1.1.2.2.1
  have Xof:=bk107.2.1.2.2.2.2
  have Xoh:=bk65.1.1.2.2.1.2
  have Xop:=bk107.2.2.1.2.1.2
  have Xoy:=bk109.1.1.2.2.1
  have XoD:=bk107.2.2.1.1.1
  have XoL:=bk43.1.1.2.2.1.1
  have XoV:=bk113.2.2.2.1.2.2
  have XoY:=bk113.1.1.1.1.2.2
  have Xpc:=bk65.1.1.1.1.1
  have Xpe:=bk49.2.2.1.1.2.1
  have Xpf:=bk1.2.1.2.2.2.2
  have Xph:=bk43.1.2.1.2.1.1
  have Xpm:=bk113.1.2.2.1.1
  have Xpn:=bk1.1.2.2.2.1.1
  have Xps:=bk43.2.2.1.2.2.1
  have Xpu:=bk49.2.1.1.1.2.2
  have Xpv:=bk65.2.1.2.1.2.2
  have Xpy:=bk1.2.2.2.1.2.1
  have XpA:=bk107.1.2.2.1.1
  have XpJ:=bk43.2.1.1.2.2.2
  have XpK:=bk113.2.2.2.2.2.2
  have XpQ:=bk65.1.1.1.2.2.2
  have XpR:=bk49.2.1.2.2.1
  have XpS:=bk65.2.2.1.2.1.1
  have XpT:=bk107.1.2.1.2.1.1
  have XpW:=bk65.1.2.1.2.1.1
  have Xqa:=bk107.2.2.1.2.2.2
  have Xqc:=bk65.2.1.1.2.1.1
  have Xqv:=bk45.1.1.2.2.2.2
  have XqB:=bk107.2.1.2.2.1.2
  have XqC:=bk49.1.2.1.2.1
  have XqR:=bk49.2.2.2.2.1
  have XqV:=bk65.1.1.1.1.2.1
  have XqW:=bk109.1.1.2.2.2.2
  have Xrd:=bk49.1.2.2.2.2.2
  have Xre:=bk1.1.2.1.1.2.2
  have Xrh:=bk43.2.2.1.2.2.2
  have Xrj:=bk43.1.1.2.2.2.2
  have Xrk:=bk49.2.1.2.1.2.2
  have Xrm:=bk1.2.2.2.2.2.1
  have Xrt:=bk107.1.1.1.2.1.1
  have Xru:=bk113.2.2.2.2.1.1
  have Xrz:=bk65.1.1.1.1.2.2
  have XrD:=bk45.1.2.2.1.2.1
  have XrG:=bk1.1.2.1.1.2.1
  have XrL:=bk107.2.2.2.2.1.1
  have XrN:=bk107.1.1.2.2.1.2
  have XrO:=bk65.2.1.1.2.2.2
  have XrX:=bk43.2.1.1.2.2.1
  have Xsc:=bk65.2.2.1.2.2.2
  have Xsg:=bk65.1.2.1.2.2.2
  have Xsm:=bk107.2.2.1.2.2.1
  have Xsp:=bk113.2.1.2.2.1
  have Xsq:=bk65.2.1.1.2.1.2
  have XsF:=bk1.2.1.2.2.2.1
  by_cases h72 : (∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
    have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
    have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
    have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
    have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
    have u71 := (R u80 (R u72 (R u70 (zu 7 1 [6,5,15] (by decide)) 70) 72) 80)
    have u68 := (R u80 (R u72 (R u70 (zu 7 1 [5,3,15] (by decide)) 70) 72) 80)
    have u88 := (R u80 (R u72 (R u70 (zu 7 1 [5,15,23] (by decide)) 70) 72) 80)
    have u104 := (R u80 (R u72 (R u70 (zu 7 1 [5,15,39] (by decide)) 70) 72) 80)
    have u76 := (R u80 (R u78 (R u72 (zu 15 1 [13,11,7] (by decide)) 72) 78) 80)
    have u96 := (R u80 (R u78 (R u72 (zu 15 1 [13,7,31] (by decide)) 72) 78) 80)
    have u112 := (R u80 (R u78 (R u72 (zu 15 1 [13,7,47] (by decide)) 72) 78) 80)
    have good : Claims4 f s13017 := ⟨⟨⟨⟨⟨Xbp,(zu 38 0 [36,54,6] (by decide)),(R (R XsH u96 96) u112 112),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨Xbq,Xbr,XsI,(R (R (R XsJ u22 22) u86 86) u127 127)⟩,⟨Xbs,Xbt,(R XsK u79 79),XsL⟩,⟨Xaa,Xbu,(R (R (R (zp true [11,19,21] [] 0 0 (by decide)) u22 22) u76 76) u86 86),Xaa⟩⟩,⟨⟨Xbv,(R u45 Xbw 45),XsM,(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u86 86) u87 87)⟩,⟨Xbx,Xby,XsN,(R (R (R XsO u87 87) u96 96) u112 112)⟩,⟨Xbz,XbA,(R (R (zp true [21,35] [16] 1 0 (by decide)) u22 22) u86 86),XsP⟩,⟨Xab,XbB,(R XsQ u76 76),Xab⟩⟩,⟨⟨(R (R XbC u14 14) u26 26),XbD,XsR,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R XbE u22 22),(R u49 XbF 49),XsS,(R (R XsT u112 112) u127 127)⟩,⟨(R XbG u26 26),(R XbH u102 102),(R (R XsU u87 87) u102 102),(R (R (zp false [3,30,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨(R (R Xac u66 66) u102 102),XbI,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u76 76) u127 127),(R (R Xac u66 66) u102 102)⟩⟩,⟨⟨(R XbJ u16 16),XbK,XsV,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XbL,XbM,(R (R (zp true [11,31] [32] 0 1 (by decide)) u76 76) u96 96),(R (R XsW u68 68) u104 104)⟩,⟨(R (R XbN u77 77) u94 94),(R (R XbO u87 87) u127 127),(R XsX u102 102),(R (zp false [17,27,39] [] 0 0 (by decide)) u104 104)⟩,⟨Xad,(R XsY u64 64),(R (R (R XsZ u22 22) u79 79) u86 86),Xad⟩⟩⟩,⟨⟨⟨(R u1 XbP 1),XbQ,Xjm,(R (R (zp true [19,21,38] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨XbR,XbS,Xta,(R (R (R (R Xtb u22 22) u86 86) u112 112) u127 127)⟩,⟨(R u90 XbT 90),XbU,(R (R Xtc u79 79) u127 127),(R (R Xtd u88 88) u94 94)⟩,⟨Xae,(R u90 XbV 90),(R (R (R (zp true [11,21,26] [] 0 0 (by decide)) u22 22) u76 76) u86 86),Xae⟩⟩,⟨⟨XbW,(R u109 XbX 109),Xte,(R (R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u86 86) u87 87) u112 112)⟩,⟨XbY,(R u45 XbZ 45),Xtf,(R Xtg u127 127)⟩,⟨Xca,Xcb,(R (R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u86 86) u112 112),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104)⟩,⟨Xaf,Xcc,(R Xth u76 76),Xaf⟩⟩,⟨⟨Xcd,Xce,Xti,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R (R Xcf u69 69) u87 87),Xcg,Xtj,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102)⟩,⟨(R u90 Xch 90),Xci,(R (R Xtk u87 87) u127 127),(R (R (zp false [3,39,54] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨Xag,Xcj,(R Xtl u79 79),Xag⟩⟩,⟨⟨(R u49 Xck 49),Xcl,Xtm,(R (R (R (zp true [21,35,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨Xcm,Xcn,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R (R Xtn u71 71) u88 88)⟩,⟨(R (R Xco u22 22) u26 26),Xcp,(R Xto u102 102),(R (zp false [27,39,57] [] 0 0 (by decide)) u104 104)⟩,⟨(R (R Xah u68 68) u104 104),(R (R Xtp u94 94) u110 110),(R (R Xtq u79 79) u87 87),(R (R Xah u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xcq 65) u66 66) u69 69),(R (R Xcr u71 71) u104 104),Xjn,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R Xcs u87 87),Xct,Xtr,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R Xcu u74 74) 90) u94 94),Xcv,(R Xts u127 127),(R Xtt u88 88)⟩,⟨Xai,(R u90 Xcw 90),(R (R (R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76) u86 86) u102 102),Xai⟩⟩,⟨⟨Xcx,Xcy,Xtu,(R (R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u86 86) u87 87) u127 127)⟩,⟨Xcz,(R (R XcA u16 16) u64 64),XcB,(R (R Xtv u102 102) u127 127)⟩,⟨XcC,XcD,(R (R (zp true [21,55] [32] 0 0 (by decide)) u22 22) u86 86),(R (R (R (zp false [3,9,39] [] 0 0 (by decide)) u68 68) u74 74) u104 104)⟩,⟨(R u113 Xaj 113),(R XcE u64 64),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u113 Xaj 113)⟩⟩,⟨⟨XcF,XcG,Xtw,(R (R (R Xtx u22 22) u86 86) u127 127)⟩,⟨XcH,XcI,Xty,(R (R Xtz u112 112) u127 127)⟩,⟨XcJ,XcK,(R (R XtA u96 96) u112 112),(R (R (R (zp false [9,23,39] [] 0 0 (by decide)) u74 74) u88 88) u104 104)⟩,⟨Xak,XcL,(R (R (R XtB u22 22) u79 79) u86 86),Xak⟩⟩,⟨⟨(R u113 XcM 113),XcN,XcO,(R (R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨(R (R XcP u8 8) u22 22),XcQ,(R (R (R (zp true [14,21] [16] 1 0 (by decide)) u22 22) u79 79) u86 86),XtC⟩,⟨Xal,XcR,XtD,Xal⟩,⟨(R (R Xam u68 68) u104 104),(R XtE u64 64),(R XtF u79 79),(R (R Xam u68 68) u104 104)⟩⟩⟩,⟨⟨⟨XcS,XcT,XtG,(R XtH u112 112)⟩,⟨XcU,XcV,XtI,(R (R XtJ u87 87) u127 127)⟩,⟨XcW,XcX,(R (R (R (zp true [21,31] [16] 0 0 (by decide)) u22 22) u86 86) u96 96),XtK⟩,⟨(R (R (R (R Xan u79 79) u87 87) u96 96) u127 127),XcY,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u22 22) u76 76) u86 86),(R (R (R (R Xan u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨XcZ,(R (R Xda u74 74) u110 110),XtL,(R (R XtM u22 22) u86 86)⟩,⟨(zs 20 (by decide)),Xdb,(zb 59 3 (by decide)),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127)⟩,⟨Xdc,Xdd,(R (R (R (zp true [21,62] [16] 1 0 (by decide)) u22 22) u86 86) u127 127),(R (R (R (zp false [3,23,39] [] 0 0 (by decide)) u68 68) u88 88) u104 104)⟩,⟨XtN,Xde,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u76 76) u102 102),XtN⟩⟩,⟨⟨Xdf,Xdg,XtO,(R (R (R (zp true [21,31,41] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨Xdh,Xdi,(R (R XtP u76 76) u79 79),(R XtQ u68 68)⟩,⟨Xdj,Xdk,XtR,(R (R (zp false [9,39,53] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xao,Xdl,(R (R (R (R (zp true [14,21,37] [] 0 0 (by decide)) u22 22) u79 79) u86 86) u102 102),Xao⟩⟩,⟨⟨(R Xdm u22 22),Xdn,XtS,(R (R (R (zp true [21,38,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨(R u90 Xdo 90),Xdp,(R XtT u79 79),XtU⟩,⟨Xap,(R (R Xdq u88 88) u104 104),(R (R XtV u112 112) u127 127),Xap⟩,⟨(R Xaq u6 6),XtW,(R (R (R XtX u79 79) u96 96) u127 127),(R Xaq u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨Xdr,(zu 38 0 [34,54,6] (by decide)),XtY,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨Xds,Xdt,XtZ,(R (R (R Xua u22 22) u86 86) u112 112)⟩,⟨(R u90 Xdu 90),Xdv,(R Xub u79 79),(R Xuc u64 64)⟩,⟨Xar,Xdw,(R Xud u76 76),Xar⟩⟩,⟨⟨Xdx,(R u45 Xdy 45),Xue,(R (R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u86 86) u87 87) u96 96)⟩,⟨Xdz,(R u45 XdA 45),Xuf,(R (R (R Xug u87 87) u96 96) u127 127)⟩,⟨XdB,XdC,(R (R (zp true [21,38] [32] 0 1 (by decide)) u22 22) u86 86),Xuh⟩,⟨(R (R Xas u16 16) u64 64),XdD,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R (R Xas u16 16) u64 64)⟩⟩,⟨⟨XdE,XdF,Xui,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R (R (R XdG u69 69) u86 86) u87 87),XdH,Xuj,(R (R Xuk u96 96) u102 102)⟩,⟨(R u90 XdI 90),(R XdJ u86 86),(R (R Xul u87 87) u112 112),(R (R (zp false [3,33,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨(R Xat u66 66),XdK,(R (R Xum u76 76) u127 127),(R Xat u66 66)⟩⟩,⟨⟨(R XdL u16 16),XdM,Xun,(R (R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u86 86) u96 96) u127 127)⟩,⟨(zl 22 0 [23,20,30,6,54] (by decide)),XdN,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(R Xuo u68 68)⟩,⟨(R (R XdO u77 77) u94 94),XdP,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64)⟩,⟨Xup,(zu 61 1 [63,57,53] (by decide)),(R (R (R Xuq u22 22) u79 79) u86 86),Xup⟩⟩⟩,⟨⟨⟨XdQ,XdR,XcB,(R (R (zp true [19,21,41] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨XdS,XdT,Xur,(R (R (R Xus u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R XdU u74 74) 90) u94 94),XdV,(R (R (zp true [19,21] [16] 1 0 (by decide)) u22 22) u86 86),(R Xut u88 88)⟩,⟨Xau,XdW,(R (R (R Xuu u22 22) u76 76) u86 86),Xau⟩⟩,⟨⟨XdX,XdY,Xuv,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u22 22) u86 86) u87 87)⟩,⟨XdZ,(R u109 Xea 109),Xuw,(R (R Xux u96 96) u127 127)⟩,⟨Xeb,Xec,(R (R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u86 86) u112 112),(R Xuy u64 64)⟩,⟨(R u49 Xav 49),(R Xed u64 64),(R (R Xuz u76 76) u127 127),(R u49 Xav 49)⟩⟩,⟨⟨Xee,Xef,XuA,(R (R XuB u22 22) u86 86)⟩,⟨Xeg,Xeh,XuC,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102)⟩,⟨(R (R Xei u76 76) u96 96),Xej,(R (zp true [26,47] [16] 0 0 (by decide)) u112 112),(R (R (zp false [3,39,57] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨bk43.1.1.2.2.1.2,Xek,(R (R XuE u79 79) u96 96),bk43.1.1.2.2.1.2⟩⟩,⟨⟨(R u49 Xel 49),Xem,XuF,(R (R (R (R XuG u22 22) u86 86) u102 102) u112 112)⟩,⟨(R (R Xen u8 8) u22 22),Xeo,(R XuH u76 76),(R XuI u71 71)⟩,⟨(R (R (R Xep u14 14) u22 22) u26 26),Xeq,(R (R XuJ u102 102) u127 127),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u104 104)⟩,⟨(R (R Xaw u68 68) u104 104),(R (R XuK u94 94) u110 110),(R (R XuL u79 79) u87 87),(R (R Xaw u68 68) u104 104)⟩⟩⟩,⟨⟨⟨Xer,(R Xes u71 71),Xjo,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R Xet u87 87),Xeu,XuM,(R XuN u87 87)⟩,⟨Xev,Xew,(R (R (zp true [21,26] [16] 0 0 (by decide)) u22 22) u86 86),(R XuO u88 88)⟩,⟨Xax,(R u90 Xex 90),(R (R (R XuP u22 22) u76 76) u86 86),Xax⟩⟩,⟨⟨Xey,Xez,XuQ,(R (R (R (zp true [21,26,31] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨(zu 19 1 [17,27,51] (by decide)),(R (R XeA u16 16) u64 64),XuR,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127)⟩,⟨XeB,XeC,(R (R XuS u22 22) u86 86),(R (R (zp false [3,17,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨Xay,(R XeD u64 64),(R XuT u76 76),Xay⟩⟩,⟨⟨(R XeE u16 16),XeF,XuU,(R (R (R (zp true [21,31,35] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XeG,XeH,XuV,(R XuW u68 68)⟩,⟨XeI,(zu 54 0 [50,62,38] (by decide)),(R XuX u96 96),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xaz,XeJ,(R (R (R XuY u22 22) u79 79) u86 86),Xaz⟩⟩,⟨⟨(R u113 XeK 113),XeL,XuZ,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R XeM u26 26),XeN,(R (R (R (zp true [14,21] [32] 0 1 (by decide)) u22 22) u79 79) u86 86),(R Xva u88 88)⟩,⟨XaA,XeO,(R Xvb u127 127),XaA⟩,⟨XaB,(R Xvc u64 64),(R (R Xvd u79 79) u96 96),XaB⟩⟩⟩,⟨⟨⟨XeP,XeQ,Xve,(R Xvf u127 127)⟩,⟨XeR,XeS,Xvg,(R (R Xvh u87 87) u96 96)⟩,⟨(zl 26 0 [24,30,18,10,58] (by decide)),XeT,(R (R (R (zp true [21,31] [16] 1 0 (by decide)) u22 22) u86 86) u96 96),Xvi⟩,⟨XaC,XeU,(R (R (R (R Xvj u22 22) u76 76) u86 86) u127 127),XaC⟩⟩,⟨⟨(R (R XeV u74 74) u77 77),(R (R XeW u74 74) u110 110),Xvk,(R (R Xvl u22 22) u86 86)⟩,⟨(R XeX u22 22),XeY,Xvm,(R (R Xvn u102 102) u127 127)⟩,⟨XeZ,(R Xfa u22 22),(R (R (R (zp true [21,62] [32] 0 1 (by decide)) u22 22) u86 86) u127 127),(R (R (zp false [3,24,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨XaD,Xfb,(R (R Xvo u76 76) u102 102),XaD⟩⟩,⟨⟨Xfc,Xfd,Xvp,(R (R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u86 86) u96 96) u112 112)⟩,⟨Xfe,Xff,(R (R Xvq u76 76) u87 87),(R (R (zp false [3,39] [40] 0 0 (by decide)) u68 68) u104 104)⟩,⟨Xfg,(R (R Xfh u87 87) u127 127),(R Xvr u112 112),(R (R (zp false [9,39,54] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨XaE,Xvs,(R (R (R (zp true [14,21,38] [] 0 0 (by decide)) u22 22) u79 79) u86 86),XaE⟩⟩,⟨⟨(R u90 Xfi 90),Xfj,Xvt,(R (R (R Xvu u22 22) u86 86) u112 112)⟩,⟨(R u90 Xfk 90),Xfl,(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102),(R Xvv u64 64)⟩,⟨XaF,Xfm,Xvw,XaF⟩,⟨(R XaG u6 6),(R (R (R Xvx u96 96) u112 112) u127 127),(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u102 102),(R XaG u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨Xfn,Xfo,Xfp,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨Xfq,Xfr,Xvy,(R (R (R Xvz u22 22) u86 86) u112 112)⟩,⟨(R u90 Xfs 90),Xft,(R XvA u79 79),XvB⟩,⟨XaH,Xfu,(R (R XvC u76 76) u112 112),XaH⟩⟩,⟨⟨Xfv,(R u109 Xfw 109),XvD,(R (R (R XvE u22 22) u86 86) u87 87)⟩,⟨Xfx,(R u45 Xfy 45),XvF,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102)⟩,⟨Xfz,XfA,(R (R (zp true [21,41] [16] 1 0 (by decide)) u22 22) u86 86),XvG⟩,⟨(R (R XaI u16 16) u64 64),XfB,(R (R XvH u76 76) u102 102),(R (R XaI u16 16) u64 64)⟩⟩,⟨⟨XfC,XfD,XvI,(R (R (R (zp true [21,26,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨(R (R (zl 20 1 [21,22,16,28,52] (by decide)) u86 86) u87 87),XfE,XvJ,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102)⟩,⟨(R u90 XfF 90),(R (R XfG u86 86) u102 102),(R XvK u87 87),(R (R (zp false [3,39,51] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨(R (R XaJ u66 66) u102 102),XfH,(R (R XvL u76 76) u127 127),(R (R XaJ u66 66) u102 102)⟩⟩,⟨⟨(R u49 XfI 49),(R u107 XfJ 107),(zb 29 1 (by decide)),(R (R (zp true [21,35,38] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨XfK,XfL,(R XvM u76 76),(R (R XvN u64 64) u68 68)⟩,⟨XfM,XfN,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R XvO u64 64)⟩,⟨XaK,(R XvP u110 110),(R (R (R XvQ u22 22) u79 79) u86 86),XaK⟩⟩⟩,⟨⟨⟨XfO,XfP,XvR,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨(R XfQ u87 87),XfR,XvS,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R (R u90 (R XfS u74 74) 90) u94 94),XfT,(zp true [19,35] [32] 0 1 (by decide)),(R (R (zp false [23,39] [40] 0 0 (by decide)) u88 88) u104 104)⟩,⟨XaL,(R u90 XfU 90),(R (R (R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u76 76) u86 86) u96 96),XaL⟩⟩,⟨⟨(R XfV u8 8),XfW,XvT,(R (R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u86 86) u87 87)⟩,⟨XfX,(R (zl 47 0 [46,45,43,39,63] (by decide)) u64 64),XvU,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127)⟩,⟨XfY,XfZ,(R (R (R (zp true [21,47] [32] 0 0 (by decide)) u22 22) u86 86) u112 112),(R XvV u64 64)⟩,⟨(R u113 XaM 113),(R Xga u64 64),(R XvW u76 76),(R u113 XaM 113)⟩⟩,⟨⟨Xgb,(R u43 Xgc 43),(zb 23 4 (by decide)),(R (R (R XvX u22 22) u86 86) u112 112)⟩,⟨Xgd,Xge,XvY,(R (zp true [37,41,61] [] 0 0 (by decide)) u102 102)⟩,⟨Xgf,Xgg,(R (zp true [28,47] [16] 0 0 (by decide)) u112 112),(R (R (R XvZ u64 64) u68 68) u104 104)⟩,⟨XaN,Xgh,(R (R Xwa u79 79) u127 127),XaN⟩⟩,⟨⟨(R u113 Xgi 113),Xgj,Xwb,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨(R Xgk u22 22),Xgl,(R (R Xwc u76 76) u127 127),(R Xwd u71 71)⟩,⟨(R (R (R Xgm u14 14) u22 22) u26 26),(R Xgn u64 64),(R Xwe u112 112),(R Xwf u104 104)⟩,⟨(R XaO u68 68),(R (R Xwg u94 94) u110 110),(R (R (R Xwh u79 79) u87 87) u96 96),(R XaO u68 68)⟩⟩⟩,⟨⟨⟨Xgo,Xgp,XcO,(R (R (R (zp true [19,21,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨Xgq,Xgr,Xwi,(R (R Xwj u87 87) u96 96)⟩,⟨(zu 26 0 [27,24,18] (by decide)),Xgs,(R (R (zp true [21,26] [32] 0 0 (by decide)) u22 22) u86 86),(R (R Xwk u64 64) u88 88)⟩,⟨(R (R (R Xwl u87 87) u96 96) u127 127),Xgt,(R (R (R (R Xwm u22 22) u76 76) u86 86) u112 112),(R (R (R Xwl u87 87) u96 96) u127 127)⟩⟩,⟨⟨Xgu,(R Xgv u110 110),Xwn,(R (R (zp true [21,26,35] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R (R Xgw u68 68) u88 88),(R (R Xgx u16 16) u64 64),Xwo,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112)⟩,⟨Xgy,Xgz,(R (R (zp true [21,61] [16] 1 0 (by decide)) u22 22) u86 86),(R (R (zp false [3,18,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨XaP,XgA,(R (R Xwp u76 76) u127 127),XaP⟩⟩,⟨⟨(R XgB u16 16),XgC,Xwq,(R (R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u22 22) u86 86) u96 96) u102 102)⟩,⟨XgD,XgE,(zp true [19] [16,32] 0 1 (by decide)),(R Xwr u68 68)⟩,⟨XgF,XgG,(R (R Xws u96 96) u127 127),(R (R (R (zp false [9,29,39] [] 0 0 (by decide)) u74 74) u94 94) u104 104)⟩,⟨XaQ,XgH,(R (R (R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79) u86 86) u96 96),XaQ⟩⟩,⟨⟨(R (R XgI u22 22) u26 26),XgJ,Xwt,(R (R Xwu u22 22) u86 86)⟩,⟨(R XgK u26 26),XgL,(R (R Xwv u79 79) u87 87),(R Xww u94 94)⟩,⟨XaR,XgM,(R Xwx u112 112),XaR⟩,⟨XaS,(R Xwy u64 64),(R (R Xwz u79 79) u96 96),XaS⟩⟩⟩,⟨⟨⟨XgN,XgO,XwA,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112)⟩,⟨XgP,XgQ,XwB,(R (R XwC u87 87) u112 112)⟩,⟨XgR,XgS,(R (R (R (zp true [21,31] [32] 0 0 (by decide)) u22 22) u86 86) u96 96),(R XwD u94 94)⟩,⟨XaT,XgT,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87),XaT⟩⟩,⟨⟨XgU,XgV,XwE,(R (R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨(R XgW u22 22),XgX,Xfp,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127)⟩,⟨XgY,XgZ,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R (R (zp false [3,27,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨(R XaU u102 102),Xha,(R (R (R XwF u76 76) u102 102) u127 127),(R XaU u102 102)⟩⟩,⟨⟨(R Xhb u16 16),Xhc,(zb 27 0 (by decide)),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨Xhd,Xhe,(R (zp true [11,28] [16] 0 0 (by decide)) u76 76),(R (R (zp false [3,39] [40] 1 0 (by decide)) u68 68) u104 104)⟩,⟨(R (R Xhf u77 77) u94 94),(R (R Xhg u87 87) u127 127),XwG,(R (R (zp false [9,39,57] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨XaV,(R XwH u64 64),(R (R (R XwI u22 22) u79 79) u86 86),XaV⟩⟩,⟨⟨(R (R Xhh u66 66) u86 86),Xhi,XwJ,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R u90 Xhj 90),Xhk,(R XwK u79 79),(R XwL u88 88)⟩,⟨XaW,Xhl,(R XwM u127 127),XaW⟩,⟨(R XaX u6 6),(R (R (R XwN u96 96) u112 112) u127 127),(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u22 22) u86 86) u87 87),(R XaX u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨Xhm,Xhn,XwO,(R (R (R (zp true [19,21,37] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨Xho,Xhp,Xhq,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨(R u90 Xhr 90),Xhs,(R XwP u79 79),(R XwQ u88 88)⟩,⟨XaY,(R Xht u26 26),(R (R (R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u76 76) u86 86) u87 87),XaY⟩⟩,⟨⟨(R (R Xhu u68 68) u71 71),(R u109 Xhv 109),XwR,(R (R (R XwS u22 22) u86 86) u87 87)⟩,⟨Xhw,(R u45 Xhx 45),XwT,(R XwU u96 96)⟩,⟨Xhy,Xhz,(R (R (zp true [21,41] [32] 0 1 (by decide)) u22 22) u86 86),(R XwV u64 64)⟩,⟨(R (R XaZ u16 16) u64 64),(zu 59 0 [58,57,27] (by decide)),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R (R XaZ u16 16) u64 64)⟩⟩,⟨⟨XhA,XhB,(zb 22 3 (by decide)),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨(R (R (R XhC u69 69) u86 86) u87 87),XhD,XwW,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112)⟩,⟨XhE,(R (R XhF u86 86) u102 102),(R XwX u87 87),(R (R (zp false [3,39,53] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨Xba,XhG,(R (R (R (zp true [14,19,21] [] 0 0 (by decide)) u22 22) u79 79) u86 86),Xba⟩⟩,⟨⟨(R u49 XhH 49),XhI,XwY,(R (R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨XhJ,XhK,(R XwZ u76 76),(R Xxa u71 71)⟩,⟨(R (R (R XhL u14 14) u22 22) u26 26),XhM,(R Xxb u102 102),(R Xxc u104 104)⟩,⟨(R Xbb u104 104),(R (R Xxd u94 94) u110 110),(R (R (R (R Xxe u22 22) u79 79) u86 86) u127 127),(R Xbb u104 104)⟩⟩⟩,⟨⟨⟨XhN,(R (R XhO u71 71) u104 104),Xhq,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R XhP u87 87),(R u45 XhQ 45),Xxf,(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R XhR u74 74) 90) u94 94),XhS,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),(R Xxg u88 88)⟩,⟨Xbc,(R u90 XhT 90),(R (R (R (zp true [11,21,35] [] 0 0 (by decide)) u22 22) u76 76) u86 86),Xbc⟩⟩,⟨⟨XhU,XhV,Xxh,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u86 86) u87 87)⟩,⟨XhW,(R XhX u16 16),Xxi,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102)⟩,⟨XhY,XhZ,(R (R (R Xxj u22 22) u86 86) u112 112),(R (R (R (zp false [3,6,39] [] 0 0 (by decide)) u68 68) u71 71) u104 104)⟩,⟨(R u113 Xbd 113),(R Xia u64 64),(R (R Xxk u76 76) u102 102),(R u113 Xbd 113)⟩⟩,⟨⟨Xib,Xic,Xxl,(R (R Xxm u22 22) u86 86)⟩,⟨Xid,(R u113 Xie 113),Xxn,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127)⟩,⟨Xif,Xig,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R (R (zp false [9,18,39] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xbe,Xih,(R (R (R (R Xxo u22 22) u79 79) u86 86) u87 87),Xbe⟩⟩,⟨⟨(R u113 Xii 113),Xij,Xxp,(R (R (R (R (zp true [21,37,62] [] 0 0 (by decide)) u22 22) u86 86) u102 102) u127 127)⟩,⟨(R (R Xik u8 8) u22 22),Xil,(R (zp true [14,19] [32] 0 1 (by decide)) u79 79),(R (R (zp false [9,39] [40] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xim,Xin,Xxq,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64)⟩,⟨(R (R Xbf u68 68) u104 104),(R Xxr u64 64),(R (R (R Xxs u79 79) u87 87) u127 127),(R (R Xbf u68 68) u104 104)⟩⟩⟩,⟨⟨⟨Xio,Xip,Xxt,(R Xxu u96 96)⟩,⟨Xiq,(R (R u109 (R Xir u77 77) 109) u110 110),Xxv,(R (R Xxw u87 87) u112 112)⟩,⟨Xis,Xit,(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u86 86),(R Xxx u94 94)⟩,⟨(R (R (R (R Xbg u79 79) u87 87) u96 96) u127 127),Xiu,(R (R (R Xxy u22 22) u76 76) u86 86),(R (R (R (R Xbg u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨Xiv,(R (R Xiw u74 74) u110 110),Xxz,(R (R (R (zp true [21,26,37] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨(R (R Xix u68 68) u88 88),Xiy,Xjo,(R (R XxA u96 96) u127 127)⟩,⟨Xiz,XiA,(R (R (zp true [21,61] [32] 0 1 (by decide)) u22 22) u86 86),(R (R (zp false [3,20,39] [] 0 0 (by decide)) u68 68) u104 104)⟩,⟨XxB,XiB,(R (R XxC u76 76) u127 127),XxB⟩⟩,⟨⟨XiC,XiD,XxD,(R (R (R (zp true [21,31,38] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XiE,XiF,(R (zp true [22] [16,32] 0 1 (by decide)) u87 87),(R (R XxE u68 68) u88 88)⟩,⟨XiG,XiH,(R XxF u102 102),(R (R (zp false [9,39,51] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xbh,XiI,(R (R (R (zp true [14,21,35] [] 0 0 (by decide)) u22 22) u79 79) u86 86),Xbh⟩⟩,⟨⟨(R (R XiJ u22 22) u26 26),XiK,XxG,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R XiL u26 26),XiM,(R (R XxH u79 79) u96 96),XxI⟩,⟨Xbi,(R (R XiN u88 88) u104 104),(R XxJ u112 112),Xbi⟩,⟨Xbj,XxK,(R (R XxL u79 79) u127 127),Xbj⟩⟩⟩,⟨⟨⟨XiO,XiP,XxM,(R (R XxN u96 96) u127 127)⟩,⟨XiQ,XiR,XxO,(R (R XxP u87 87) u127 127)⟩,⟨XiS,XiT,(R (R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u86 86) u96 96),(R (R XxQ u64 64) u94 94)⟩,⟨Xbk,XiU,(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u87 87) u127 127),Xbk⟩⟩,⟨⟨XiV,XiW,XxR,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R XiX u22 22),XiY,Xjm,(R XxS u112 112)⟩,⟨(R XiZ u26 26),Xja,(R XxT u87 87),(R (R (R (zp false [3,29,39] [] 0 0 (by decide)) u68 68) u94 94) u104 104)⟩,⟨(R (R Xbl u66 66) u102 102),Xjb,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),(R (R Xbl u66 66) u102 102)⟩⟩,⟨⟨(R Xjc u16 16),Xjd,XxU,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨Xje,Xjf,(R (zp true [11,28] [32] 0 0 (by decide)) u76 76),(R (R (zp false [3,39] [46] 0 0 (by decide)) u68 68) u104 104)⟩,⟨(R (R Xjg u77 77) u94 94),(R (R Xjh u87 87) u127 127),(R XxV u127 127),(R (R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u74 74) u104 104)⟩,⟨Xbm,(R XxW u64 64),(R (R (R (R XxX u22 22) u79 79) u86 86) u112 112),Xbm⟩⟩,⟨⟨Xji,Xjj,XxY,(R (R XxZ u22 22) u86 86)⟩,⟨(R u90 (zu 24 1 [25,8,56] (by decide)) 90),Xjk,(R (R Xya u79 79) u112 112),(R Xyb u94 94)⟩,⟨Xbn,Xjl,(R (R (R (R Xyc u22 22) u76 76) u79 79) u86 86),Xbn⟩,⟨(R Xbo u6 6),(R (R (R Xyd u96 96) u112 112) u127 127),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u22 22) u86 86),(R Xbo u6 6)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p13017 ok13017)
  · have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s31350 := ⟨⟨⟨⟨⟨⟨Xbp,Xuv,Xbp,Xbp⟩,⟨Xgd,(zp true [31,55] [32] 0 1 (by decide)),Xgd,Xgd⟩,⟨Xam,(R (R Xtq u79 79) u87 87),Xam,Xam⟩,⟨XcX,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),XcX,XcX⟩⟩,⟨⟨Xjp,(zb 37 4 (by decide)),Xjp,Xjp⟩,⟨Xjq,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72) u79 79),Xjq,Xjq⟩,⟨Xjr,(R Xvf u127 127),Xjr,Xjr⟩,⟨XiH,(zp false [27,33] [40] 1 0 (by decide)),XiH,XiH⟩⟩,⟨⟨XcF,(zb 59 5 (by decide)),XcF,XcF⟩,⟨Xdj,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Xdj,Xdj⟩,⟨Xjs,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),Xjs,Xjs⟩,⟨Xfu,(zp false [17,23,51] [] 0 0 (by decide)),Xfu,Xfu⟩⟩,⟨⟨XcU,(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),XcU,XcU⟩,⟨(R u113 XaM 113),(R XuP u22 22),(R u113 XaM 113),(R u113 XaM 113)⟩,⟨XcI,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),XcI,XcI⟩,⟨(R Xjt u127 127),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R Xjt u127 127),(R Xjt u127 127)⟩⟩⟩,⟨⟨⟨Xju,Xui,Xju,Xju⟩,⟨Xjv,Xto,Xjv,Xjv⟩,⟨(R XaX u6 6),(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),(R XaX u6 6),(R XaX u6 6)⟩,⟨Xjw,XxI,Xjw,Xjw⟩⟩,⟨⟨Xjx,(zb 44 2 (by decide)),Xjx,Xjx⟩,⟨Xjy,(R (R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u87 87),Xjy,Xjy⟩,⟨XdY,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u87 87),XdY,XdY⟩,⟨Xcp,(zp false [30,33] [46] 0 1 (by decide)),Xcp,Xcp⟩⟩,⟨⟨(R XbJ u16 16),(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),(R XbJ u16 16),(R XbJ u16 16)⟩,⟨Xjz,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Xjz,Xjz⟩,⟨(R u45 XhQ 45),(zp true [26,31,38] [] 0 0 (by decide)),(R u45 XhQ 45),(R u45 XhQ 45)⟩,⟨(R u90 Xex 90),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R u90 Xex 90),(R u90 Xex 90)⟩⟩,⟨⟨XjA,XwZ,XjA,XjA⟩,⟨Xbl,Xth,Xbl,Xbl⟩,⟨XfL,(zp true [37,47,61] [] 0 0 (by decide)),XfL,XfL⟩,(R XtE u64 64)⟩⟩,⟨⟨⟨(R u70 XjB 70),(zb 26 5 (by decide)),(R u70 XjB 70),(R u70 XjB 70)⟩,⟨(R (R XjC u72 72) u87 87),(R XwM u127 127),(R (R XjC u72 72) u87 87),(R (R XjC u72 72) u87 87)⟩,⟨XfP,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),XfP,XfP⟩,⟨(R XjD u22 22),(zp false [18,57] [46] 0 1 (by decide)),(R XjD u22 22),(R XjD u22 22)⟩⟩,⟨⟨(R (R (R XjE u72 72) u79 79) u87 87),XxO,(R (R (R XjE u72 72) u79 79) u87 87),(R (R (R XjE u72 72) u79 79) u87 87)⟩,⟨XeZ,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87),XeZ,XeZ⟩,⟨Xce,(R Xvz u22 22),Xce,Xce⟩,⟨XjF,(R XvV u64 64),XjF,XjF⟩⟩,⟨⟨(R (R XgI u22 22) u26 26),(R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u72 72),(R (R XgI u22 22) u26 26),(R (R XgI u22 22) u26 26)⟩,⟨XaL,(R (R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),XaL,XaL⟩,⟨(R u45 Xhx 45),(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),(R u45 Xhx 45),(R u45 Xhx 45)⟩,⟨(R XjG u127 127),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R XjG u127 127),(R XjG u127 127)⟩⟩,⟨⟨XjH,(R Xub u79 79),XjH,XjH⟩,⟨XaQ,(zp true [11,37,59] [] 0 0 (by decide)),XaQ,XaQ⟩,⟨XjI,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),XjI,XjI⟩,XsH⟩⟩,⟨⟨⟨XjJ,XcO,XjJ,XjJ⟩,⟨XjK,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),XjK,XjK⟩,⟨Xip,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u79 79) u127 127),Xip,Xip⟩,⟨XbH,(R Xtd u94 94),XbH,XbH⟩⟩,⟨⟨(R (R XjL u14 14) u26 26),(zb 55 3 (by decide)),(R (R XjL u14 14) u26 26),(R (R XjL u14 14) u26 26)⟩,⟨(R u90 XjM 90),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XjM 90),(R u90 XjM 90)⟩,⟨XdM,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),XdM,XdM⟩,⟨XjN,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),XjN,XjN⟩⟩,⟨⟨Xfq,(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),Xfq,Xfq⟩,⟨(R (R XaI u16 16) u64 64),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R (R XaI u16 16) u64 64),(R (R XaI u16 16) u64 64)⟩,⟨XgX,(zp true [28,47,59] [] 0 0 (by decide)),XgX,XgX⟩,⟨Xde,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Xde,Xde⟩⟩,⟨⟨(R XdG u87 87),(R Xul u87 87),(R XdG u87 87),(R XdG u87 87)⟩,⟨XjO,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),XjO,XjO⟩,⟨XjP,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),XjP,XjP⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xfn,XuQ,Xfn,Xfn⟩,⟨XeG,(R Xws u127 127),XeG,XeG⟩,⟨XjQ,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u79 79) u87 87),XjQ,XjQ⟩,⟨XjR,(R (R (zp false [9,29] [40] 1 0 (by decide)) u74 74) u94 94),XjR,XjR⟩⟩,⟨⟨(R XjS u72 72),(zb 38 5 (by decide)),(R XjS u72 72),(R XjS u72 72)⟩,⟨Xis,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Xis,Xis⟩,⟨(R XjT u72 72),(zp true [19,31,61] [] 0 0 (by decide)),(R XjT u72 72),(R XjT u72 72)⟩,⟨(R XjU u87 87),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R XjU u87 87),(R XjU u87 87)⟩⟩,⟨⟨XjV,Xuj,XjV,XjV⟩,⟨XjW,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),XjW,XjW⟩,⟨Xhi,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Xhi,Xhi⟩,⟨(R XjX u26 26),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R XjX u26 26),(R XjX u26 26)⟩⟩,⟨⟨XjY,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),XjY,XjY⟩,⟨XaP,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),XaP,XaP⟩,⟨XjZ,(zp true [35,38,41] [] 0 0 (by decide)),XjZ,XjZ⟩,Xvs⟩⟩,⟨⟨⟨(R u65 Xcq 65),Xti,(R u65 Xcq 65),(R u65 Xcq 65)⟩,⟨XfK,Xxq,XfK,XfK⟩,⟨(R u70 Xka 70),(R Xwz u79 79),(R u70 Xka 70),(R u70 Xka 70)⟩,⟨XhZ,(zp false [17,54] [46] 0 1 (by decide)),XhZ,XhZ⟩⟩,⟨⟨(R u78 (R u70 Xkb 70) 78),Xta,(R u78 (R u70 Xkb 70) 78),(R u78 (R u70 Xkb 70) 78)⟩,⟨Xeb,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xeb,Xeb⟩,⟨Xez,(R XuB u22 22),Xez,Xez⟩,⟨(R Xkc u64 64),XvG,(R Xkc u64 64),(R Xkc u64 64)⟩⟩,⟨⟨(R u80 (R u78 Xkd 78) 80),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u80 (R u78 Xkd 78) 80),(R u80 (R u78 Xkd 78) 80)⟩,⟨Xke,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Xke,Xke⟩,⟨Xkf,(zp true [26,35,59] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨Xiu,(zp false [23,27,30] [] 0 0 (by decide)),Xiu,Xiu⟩⟩,⟨⟨XhW,(R (R (zp true [14,21] [32] 0 0 (by decide)) u22 22) u79 79),XhW,XhW⟩,⟨Xba,XuT,Xba,Xba⟩,⟨Xkg,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),Xkg,Xkg⟩,XtW⟩⟩,⟨⟨⟨Xkh,XsV,Xkh,Xkh⟩,⟨Xki,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Xki,Xki⟩,⟨Xkj,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u79 79) u127 127),Xkj,Xkj⟩,⟨Xkk,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Xkk,Xkk⟩⟩,⟨⟨(R (R (R Xkl u72 72) u79 79) u87 87),(zb 51 5 (by decide)),(R (R (R Xkl u72 72) u79 79) u87 87),(R (R (R Xkl u72 72) u79 79) u87 87)⟩,⟨(R u90 Xkm 90),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u90 Xkm 90),(R u90 Xkm 90)⟩,⟨XcG,(R XuN u87 87),XcG,XcG⟩,⟨Xkn,(zp false [3,17,51] [] 0 0 (by decide)),Xkn,Xkn⟩⟩,⟨⟨(R u90 Xko 90),(R (R (zp true [7,28] [16] 0 0 (by decide)) u8 8) u72 72),(R u90 Xko 90),(R u90 Xko 90)⟩,⟨Xkp,(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Xkp,Xkp⟩,⟨Xkq,(zp true [28,31,41] [] 0 0 (by decide)),Xkq,Xkq⟩,⟨(R Xed u64 64),(zp false [27,30,53] [] 0 0 (by decide)),(R Xed u64 64),(R Xed u64 64)⟩⟩,⟨⟨Xkr,(zp true [19,35] [16] 0 0 (by decide)),Xkr,Xkr⟩,⟨Xks,(zp true [11,41,59] [] 0 0 (by decide)),Xks,Xks⟩,⟨Xdv,(R (zp false [3,9] [46] 0 1 (by decide)) u74 74),Xdv,Xdv⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Xkt,(zb 33 3 (by decide)),Xkt,Xkt⟩,⟨(R u90 Xhr 90),(R (R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u79 79),(R u90 Xhr 90),(R u90 Xhr 90)⟩,⟨XgO,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),XgO,XgO⟩,⟨Xku,Xtt,Xku,Xku⟩⟩,⟨⟨XhA,(zb 56 1 (by decide)),XhA,XhA⟩,⟨Xkv,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Xkv,Xkv⟩,⟨Xem,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Xem,Xem⟩,⟨Xkw,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xkw,Xkw⟩⟩,⟨⟨XdS,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),XdS,XdS⟩,⟨Xkx,(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),Xkx,Xkx⟩,⟨XfE,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),XfE,XfE⟩,⟨XbI,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),XbI,XbI⟩⟩,⟨⟨Xky,(zp true [26,31] [16] 0 0 (by decide)),Xky,Xky⟩,⟨Xkz,(R (zp true [14,19,37] [] 0 0 (by decide)) u79 79),Xkz,Xkz⟩,⟨XkA,Xxa,XkA,XkA⟩,XtG⟩⟩⟩,⟨⟨⟨⟨XkB,(zb 17 4 (by decide)),XkB,XkB⟩,⟨Xfe,(zp true [35,41] [32] 0 1 (by decide)),Xfe,Xfe⟩,⟨XkC,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),XkC,XkC⟩,⟨XiT,(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),XiT,XiT⟩⟩,⟨⟨XkD,(zb 41 3 (by decide)),XkD,XkD⟩,⟨XiS,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),XiS,XiS⟩,⟨(R u45 Xbw 45),(zp true [19,35,55] [] 0 0 (by decide)),(R u45 Xbw 45),(R u45 Xbw 45)⟩,⟨XdP,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),XdP,XdP⟩⟩,⟨⟨XkE,(zb 61 5 (by decide)),XkE,XkE⟩,⟨(R (R XdO u77 77) u94 94),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R XdO u77 77) u94 94),(R (R XdO u77 77) u94 94)⟩,⟨Xbr,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),Xbr,Xbr⟩,⟨(R u90 XkF 90),(zp false [18,23,51] [] 0 0 (by decide)),(R u90 XkF 90),(R u90 XkF 90)⟩⟩,⟨⟨Xdz,(R (R (R (zp true [7,62] [16] 0 0 (by decide)) u8 8) u72 72) u127 127),Xdz,Xdz⟩,⟨XkG,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),XkG,XkG⟩,⟨Xdi,(zp true [35,41,61] [] 0 0 (by decide)),Xdi,Xdi⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Xgo,Xtw,Xgo,Xgo⟩,⟨(R Xgk u22 22),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R Xgk u22 22),(R Xgk u22 22)⟩,⟨(R u70 XkH 70),(R (zp true [14,28,55] [] 0 0 (by decide)) u79 79),(R u70 XkH 70),(R u70 XkH 70)⟩,⟨XkI,(zp false [18,24] [46] 0 1 (by decide)),XkI,XkI⟩⟩,⟨⟨XkJ,Xtr,XkJ,XkJ⟩,⟨XkK,(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XkK,XkK⟩,⟨(R (R XeW u74 74) u110 110),(R (R Xtx u22 22) u127 127),(R (R XeW u74 74) u110 110),(R (R XeW u74 74) u110 110)⟩,⟨Xin,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Xin,Xin⟩⟩,⟨⟨(R u49 XhH 49),(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(R u49 XhH 49),(R u49 XhH 49)⟩,⟨XaW,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),XaW,XaW⟩,⟨XeS,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),XeS,XeS⟩,⟨XkL,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),XkL,XkL⟩⟩,⟨⟨XkM,(R (zp true [14,26] [32] 0 0 (by decide)) u79 79),XkM,XkM⟩,⟨XkN,(zp true [11,31,37] [] 0 0 (by decide)),XkN,XkN⟩,⟨XcQ,(zp true [41,47,59] [] 0 0 (by decide)),XcQ,XcQ⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Xbv,(zb 29 3 (by decide)),Xbv,Xbv⟩,⟨(R XiL u26 26),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R XiL u26 26),(R XiL u26 26)⟩,⟨XkO,(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),XkO,XkO⟩,⟨XkP,(zp false [20,51] [46] 0 1 (by decide)),XkP,XkP⟩⟩,⟨⟨XkQ,(zb 53 3 (by decide)),XkQ,XkQ⟩,⟨XkR,(R (R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u87 87) u127 127),XkR,XkR⟩,⟨Xdg,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Xdg,Xdg⟩,⟨XkS,(zp false [3,23,51] [] 0 0 (by decide)),XkS,XkS⟩⟩,⟨⟨(R u90 XkT 90),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),(R u90 XkT 90),(R u90 XkT 90)⟩,⟨(R (R (R Xan u79 79) u87 87) u127 127),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xan u79 79) u87 87) u127 127),(R (R (R Xan u79 79) u87 87) u127 127)⟩,⟨(R (R Xgx u16 16) u64 64),(zp true [28,35,61] [] 0 0 (by decide)),(R (R Xgx u16 16) u64 64),(R (R Xgx u16 16) u64 64)⟩,⟨(R XeD u64 64),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R XeD u64 64),(R XeD u64 64)⟩⟩,⟨⟨Xgw,(R Xxj u22 22),Xgw,Xgw⟩,⟨XkU,(zp true [11,47,61] [] 0 0 (by decide)),XkU,XkU⟩,⟨XkV,XxE,XkV,XkV⟩,XvR⟩⟩,⟨⟨⟨(R XfV u8 8),(zb 35 0 (by decide)),(R XfV u8 8),(R XfV u8 8)⟩,⟨(R (R u90 (R XfS u74 74) 90) u94 94),(R (R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R (R u90 (R XfS u74 74) 90) u94 94),(R (R u90 (R XfS u74 74) 90) u94 94)⟩,⟨XkW,(zp true [19,26,28] [] 0 0 (by decide)),XkW,XkW⟩,⟨Xgg,(zp false [24,27] [46] 0 1 (by decide)),Xgg,Xgg⟩⟩,⟨⟨XkX,(zb 57 3 (by decide)),XkX,XkX⟩,⟨XcJ,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),XcJ,XcJ⟩,⟨XeL,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),XeL,XeL⟩,⟨Xhl,(R (R (zp false [9,29,33] [] 0 0 (by decide)) u74 74) u94 94),Xhl,Xhl⟩⟩,⟨⟨(R XhP u87 87),(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72),(R XhP u87 87),(R XhP u87 87)⟩,⟨(R u80 XkY 80),(zp true [11,19,28] [] 0 0 (by decide)),(R u80 XkY 80),(R u80 XkY 80)⟩,⟨XkZ,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),XkZ,XkZ⟩,⟨Xcj,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Xcj,Xcj⟩⟩,⟨⟨Xla,(zp true [28,31] [32] 0 1 (by decide)),Xla,Xla⟩,⟨Xlb,(R (R XtB u22 22) u79 79),Xlb,Xlb⟩,⟨Xcv,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Xcv,Xcv⟩,XwA⟩⟩⟩,⟨⟨⟨⟨Xlc,XwE,Xlc,Xlc⟩,⟨Xld,(zp true [35,61] [32] 0 1 (by decide)),Xld,Xld⟩,⟨Xle,(R XtF u79 79),Xle,Xle⟩,⟨XfA,(zp false [17,20] [46] 0 1 (by decide)),XfA,XfA⟩⟩,⟨⟨(R u70 Xlf 70),XsI,(R u70 Xlf 70),(R u70 Xlf 70)⟩,⟨Xlg,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Xlg,Xlg⟩,⟨(R u109 Xfw 109),(zp true [19,41,47] [] 0 0 (by decide)),(R u109 Xfw 109),(R u109 Xfw 109)⟩,⟨Xlh,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Xlh,Xlh⟩⟩,⟨⟨Xfc,XvY,Xfc,Xfc⟩,⟨(R (R Xli u14 14) u26 26),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xli u14 14) u26 26),(R (R Xli u14 14) u26 26)⟩,⟨Xhp,(zp true [26,28,61] [] 0 0 (by decide)),Xhp,Xhp⟩,⟨(R u90 XfU 90),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),(R u90 XfU 90),(R u90 XfU 90)⟩⟩,⟨⟨Xhw,(R XtP u79 79),Xhw,Xhw⟩,⟨Xlj,XvH,Xlj,Xlj⟩,⟨Xhe,(zp true [35,55,61] [] 0 0 (by decide)),Xhe,Xhe⟩,(R (R XuK u94 94) u110 110)⟩⟩,⟨⟨⟨(R u70 Xlk 70),(zb 24 5 (by decide)),(R u70 Xlk 70),(R u70 Xlk 70)⟩,⟨Xll,XxJ,Xll,Xll⟩,⟨Xfo,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Xfo,Xfo⟩,⟨Xdd,(zp false [18,33] [46] 0 1 (by decide)),Xdd,Xdd⟩⟩,⟨⟨Xiv,XtI,Xiv,Xiv⟩,⟨Xlm,(R (R (R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u127 127),Xlm,Xlm⟩,⟨Xln,(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),Xln,Xln⟩,⟨XeO,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),XeO,XeO⟩⟩,⟨⟨(R u113 Xii 113),(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),(R u113 Xii 113),(R u113 Xii 113)⟩,⟨XaH,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),XaH,XaH⟩,⟨Xlo,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Xlo,Xlo⟩,⟨XiU,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),XiU,XiU⟩⟩,⟨⟨Xlp,(R XtT u79 79),Xlp,Xlp⟩,⟨Xbe,(zp true [11,35,47] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨XiM,(zp true [47,55,61] [] 0 0 (by decide)),XiM,XiM⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u127 127)⟩⟩,⟨⟨⟨Xlq,(zb 31 1 (by decide)),Xlq,Xlq⟩,⟨(R u90 Xlr 90),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xlr 90),(R u90 Xlr 90)⟩,⟨Xes,(R (zp true [14,47,61] [] 0 0 (by decide)) u79 79),Xes,Xes⟩,⟨Xls,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Xls,Xls⟩⟩,⟨⟨XgU,(zb 54 2 (by decide)),XgU,XgU⟩,⟨Xlt,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Xlt,Xlt⟩,⟨Xlu,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Xlu,Xlu⟩,⟨Xlv,(zp false [3,30,33] [] 0 0 (by decide)),Xlv,Xlv⟩⟩,⟨⟨Xji,(R (R (zp true [7,35] [16] 0 0 (by decide)) u8 8) u72 72),Xji,Xji⟩,⟨XaT,(R (R Xyc u22 22) u79 79),XaT,XaT⟩,⟨(R Xlw u110 110),(zp true [28,38,61] [] 0 0 (by decide)),(R Xlw u110 110),(R Xlw u110 110)⟩,⟨Xlx,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Xlx,Xlx⟩⟩,⟨⟨(R XiX u22 22),(R (zp true [22,35] [16] 0 0 (by decide)) u87 87),(R XiX u22 22),(R XiX u22 22)⟩,⟨Xad,(zp true [11,59,61] [] 0 0 (by decide)),Xad,Xad⟩,⟨XbU,XtQ,XbU,XbU⟩,XcO⟩⟩,⟨⟨⟨Xly,(zb 37 0 (by decide)),Xly,Xly⟩,⟨Xlz,(R (R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72) u79 79),Xlz,Xlz⟩,⟨XlA,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),XlA,XlA⟩,⟨XgG,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),XgG,XgG⟩⟩,⟨⟨(R XlB u79 79),(zb 59 1 (by decide)),(R XlB u79 79),(R XlB u79 79)⟩,⟨XlC,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),XlC,XlC⟩,⟨XiK,(R (zp true [22,37,61] [] 0 0 (by decide)) u87 87),XiK,XiK⟩,⟨Xjl,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u74 74),Xjl,Xjl⟩⟩,⟨⟨Xgq,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),Xgq,Xgq⟩,⟨Xaf,(zp true [11,19,41] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨XlD,(zp true [31,37,61] [] 0 0 (by decide)),XlD,XlD⟩,⟨XcL,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),XcL,XcL⟩⟩,⟨⟨(R u70 XlE 70),(zp true [31,41] [16] 1 0 (by decide)),(R u70 XlE 70),(R u70 XlE 70)⟩,⟨Xah,(R (R XsZ u22 22) u79 79),Xah,Xah⟩,⟨XlF,(zp false [6,51] [46] 0 1 (by decide)),XlF,XlF⟩,Xue⟩⟩⟩⟩,⟨⟨⟨⟨⟨XlG,XvT,XlG,XlG⟩,⟨Xid,XuX,Xid,Xid⟩,⟨XaB,(R (R XuL u79 79) u87 87),XaB,XaB⟩,⟨XeT,(R (zp false [9,18] [46] 0 1 (by decide)) u74 74),XeT,XeT⟩⟩,⟨⟨XlH,(zb 37 5 (by decide)),XlH,XlH⟩,⟨XlI,(R (R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72) u79 79) u127 127),XlI,XlI⟩,⟨XlJ,(zp true [19,31,35] [] 0 0 (by decide)),XlJ,XlJ⟩,⟨Xdk,(zp false [27,39] [40] 1 0 (by decide)),Xdk,Xdk⟩⟩,⟨⟨(R XlK u16 16),Xfp,(R XlK u16 16),(R XlK u16 16)⟩,⟨Xfg,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Xfg,Xfg⟩,⟨XlL,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),XlL,XlL⟩,⟨XlM,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),XlM,XlM⟩⟩,⟨⟨XlN,(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),XlN,XlN⟩,⟨(R u113 Xbd 113),(R Xwm u22 22),(R u113 Xbd 113),(R u113 Xbd 113)⟩,⟨XeH,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),XeH,XeH⟩,⟨Xdl,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Xdl,Xdl⟩⟩⟩,⟨⟨⟨XlO,XvI,XlO,XlO⟩,⟨XlP,(R XuJ u127 127),XlP,XlP⟩,⟨(R XlQ u6 6),(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),(R XlQ u6 6),(R XlQ u6 6)⟩,⟨XlR,(zp false [17,39] [46] 0 1 (by decide)),XlR,XlR⟩⟩,⟨⟨XlS,(zb 44 4 (by decide)),XlS,XlS⟩,⟨Xfz,(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xfz,Xfz⟩,⟨XfW,(R (R XwS u22 22) u87 87),XfW,XfW⟩,⟨XlT,(zp false [30,39] [46] 0 1 (by decide)),XlT,XlT⟩⟩,⟨⟨(R XdL u16 16),(zp true [59] [16,32] 0 1 (by decide)),(R XdL u16 16),(R XdL u16 16)⟩,⟨Xal,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Xal,Xal⟩,⟨XlU,(zp true [26,31,41] [] 0 0 (by decide)),XlU,XlU⟩,⟨(R u90 XlV 90),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u90 XlV 90),(R u90 XlV 90)⟩⟩,⟨⟨XlW,XuH,XlW,XlW⟩,⟨Xac,(R Xuz u127 127),Xac,Xac⟩,⟨XhK,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),XhK,XhK⟩,(R Xvc u64 64)⟩⟩,⟨⟨⟨XlX,(zb 27 1 (by decide)),XlX,XlX⟩,⟨(R (R XlY u72 72) u87 87),(zp true [59,61] [32] 0 1 (by decide)),(R (R XlY u72 72) u87 87),(R (R XlY u72 72) u87 87)⟩,⟨XlZ,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),XlZ,XlZ⟩,⟨(R Xma u22 22),(R Xuc u64 64),(R Xma u22 22),(R Xma u22 22)⟩⟩,⟨⟨(R (R Xmb u72 72) u79 79),XsN,(R (R Xmb u72 72) u79 79),(R (R Xmb u72 72) u79 79)⟩,⟨XgY,(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u87 87),XgY,XgY⟩,⟨Xef,(R (R Xtb u22 22) u127 127),Xef,Xef⟩,⟨Xmc,(R (R (zp false [3,9,63] [] 0 0 (by decide)) u64 64) u74 74),Xmc,Xmc⟩⟩,⟨⟨(R (R XiJ u22 22) u26 26),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R (R XiJ u22 22) u26 26),(R (R XiJ u22 22) u26 26)⟩,⟨Xbc,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Xbc,Xbc⟩,⟨(R u45 XbZ 45),(zp true [28,31,35] [] 0 0 (by decide)),(R u45 XbZ 45),(R u45 XbZ 45)⟩,⟨XdD,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),XdD,XdD⟩⟩,⟨⟨Xmd,(R XvA u79 79),Xmd,Xmd⟩,⟨Xme,Xvo,Xme,Xme⟩,⟨Xhk,(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),Xhk,Xhk⟩,XtY⟩⟩,⟨⟨⟨Xmf,(zb 33 0 (by decide)),Xmf,Xmf⟩,⟨Xbs,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),Xbs,Xbs⟩,⟨XcT,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),XcT,XcT⟩,⟨XdJ,Xut,XdJ,XdJ⟩⟩,⟨⟨Xmg,Xtf,Xmg,Xmg⟩,⟨(R u90 Xch 90),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xch 90),(R u90 Xch 90)⟩,⟨(R u107 XfJ 107),(R (R XxP u87 87) u127 127),(R u107 XfJ 107),(R u107 XfJ 107)⟩,⟨Xdq,(zp false [6,18,30] [] 0 0 (by decide)),Xdq,Xdq⟩⟩,⟨⟨Xho,(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),Xho,Xho⟩,⟨(R (R XaZ u16 16) u64 64),(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),(R (R XaZ u16 16) u64 64),(R (R XaZ u16 16) u64 64)⟩,⟨XiY,XxS,XiY,XiY⟩,⟨Xfb,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Xfb,Xfb⟩⟩,⟨⟨(R XhC u87 87),(R XvK u87 87),(R XhC u87 87),(R XhC u87 87)⟩,⟨Xmh,(R Xtl u79 79),Xmh,Xmh⟩,⟨Xmi,(R XvN u64 64),Xmi,Xmi⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xhm,Xwn,Xhm,Xhm⟩,⟨XgD,XxF,XgD,XgD⟩,⟨Xmj,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u79 79) u87 87),Xmj,Xmj⟩,⟨XgS,(R (zp false [9,30] [46] 0 1 (by decide)) u74 74),XgS,XgS⟩⟩,⟨⟨Xmk,(zb 41 0 (by decide)),Xmk,Xmk⟩,⟨Xml,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Xml,Xml⟩,⟨(R Xmm u72 72),(R XxN u127 127),(R Xmm u72 72),(R Xmm u72 72)⟩,⟨(R (R Xhg u87 87) u127 127),(R XwD u94 94),(R (R Xhg u87 87) u127 127),(R (R Xhg u87 87) u127 127)⟩⟩,⟨⟨(R u80 Xmn 80),XvJ,(R u80 Xmn 80),(R u80 Xmn 80)⟩,⟨(R (R Xhf u77 77) u94 94),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xhf u77 77) u94 94),(R (R Xhf u77 77) u94 94)⟩,⟨Xmo,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Xmo,Xmo⟩,⟨Xmp,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Xmp,Xmp⟩⟩,⟨⟨Xmq,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),Xmq,Xmq⟩,⟨XaD,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),XaD,XaD⟩,⟨Xmr,(zp true [35,41,47] [] 0 0 (by decide)),Xmr,Xmr⟩,(R XwH u64 64)⟩⟩,⟨⟨⟨Xms,XuA,Xms,Xms⟩,⟨XhJ,(zp true [41,59] [16] 1 0 (by decide)),XhJ,XhJ⟩,⟨(R u70 Xmt 70),(R (zp true [14,28,35] [] 0 0 (by decide)) u79 79),(R u70 Xmt 70),(R u70 Xmt 70)⟩,⟨XcD,(R Xvv u64 64),XcD,XcD⟩⟩,⟨⟨(R u78 (R u70 Xmu 70) 78),Xur,(R u78 (R u70 Xmu 70) 78),(R u78 (R u70 Xmu 70) 78)⟩,⟨Xmv,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xmv,Xmv⟩,⟨(R Xgv u110 110),(R XvX u22 22),(R Xgv u110 110),(R Xgv u110 110)⟩,⟨(R Xmw u64 64),(zp false [30,57] [46] 0 1 (by decide)),(R Xmw u64 64),(R Xmw u64 64)⟩⟩,⟨⟨(R u80 (R u78 Xmx 78) 80),(R (R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72) u79 79),(R u80 (R u78 Xmx 78) 80),(R u80 (R u78 Xmx 78) 80)⟩,⟨Xbi,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Xbi,Xbi⟩,⟨Xgr,(zp true [26,35,61] [] 0 0 (by decide)),Xgr,Xgr⟩,⟨XcY,(zp false [23,27,54] [] 0 0 (by decide)),XcY,XcY⟩⟩,⟨⟨Xmy,(R (R Xwv u79 79) u87 87),Xmy,Xmy⟩,⟨Xag,(zp true [11,28,47] [] 0 0 (by decide)),Xag,Xag⟩,⟨Xgl,(zp true [38,41,55] [] 0 0 (by decide)),Xgl,Xgl⟩,(zu 63 1 [61,59,47] (by decide))⟩⟩,⟨⟨⟨XeP,(zb 28 4 (by decide)),XeP,XeP⟩,⟨(R Xmz u26 26),(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R Xmz u26 26),(R Xmz u26 26)⟩,⟨XmA,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),XmA,XmA⟩,⟨XmB,XvB,XmB,XmB⟩⟩,⟨⟨(R (R XmC u79 79) u87 87),Xuf,(R (R XmC u79 79) u87 87),(R (R XmC u79 79) u87 87)⟩,⟨(R u90 XdI 90),(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u90 XdI 90),(R u90 XdI 90)⟩,⟨XeF,(R Xwj u87 87),XeF,XeF⟩,⟨XmD,(zp false [3,18,23] [] 0 0 (by decide)),XmD,XmD⟩⟩,⟨⟨XmE,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),XmE,XmE⟩,⟨(R (R XmF u79 79) u87 87),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R XmF u79 79) u87 87),(R (R XmF u79 79) u87 87)⟩,⟨(R XhX u16 16),(R XxA u127 127),(R XhX u16 16),(R XhX u16 16)⟩,⟨(R Xga u64 64),(zp false [27,30,54] [] 0 0 (by decide)),(R Xga u64 64),(R Xga u64 64)⟩⟩,⟨⟨XmG,(zp true [19,55] [32] 0 1 (by decide)),XmG,XmG⟩,⟨XaE,(R Xum u127 127),XaE,XaE⟩,⟨XmH,XuW,XmH,XmH⟩,XcB⟩⟩,⟨⟨⟨XmI,(zb 33 4 (by decide)),XmI,XmI⟩,⟨(R u90 XbT 90),(R (R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72) u79 79) u87 87),(R u90 XbT 90),(R u90 XbT 90)⟩,⟨XmJ,(R (zp true [19,22,37] [] 0 0 (by decide)) u87 87),XmJ,XmJ⟩,⟨XhF,XuO,XhF,XhF⟩⟩,⟨⟨Xcd,XvU,Xcd,Xcd⟩,⟨Xei,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Xei,Xei⟩,⟨Xgj,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Xgj,Xgj⟩,⟨XmK,(zp false [6,30,54] [] 0 0 (by decide)),XmK,XmK⟩⟩,⟨⟨XmL,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),XmL,XmL⟩,⟨(R u80 XmM 80),(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),(R u80 XmM 80),(R u80 XmM 80)⟩,⟨XmN,(zp true [31,35,41] [] 0 0 (by decide)),XmN,XmN⟩,⟨XdK,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),XdK,XdK⟩⟩,⟨⟨(R u70 XmO 70),(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),(R u70 XmO 70),(R u70 XmO 70)⟩,⟨XmP,(R (zp true [14,19,47] [] 0 0 (by decide)) u79 79),XmP,XmP⟩,⟨XmQ,Xtn,XmQ,XmQ⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨XmR,(zb 17 5 (by decide)),XmR,XmR⟩,⟨XmS,Xvr,XmS,XmS⟩,⟨XmT,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),XmT,XmT⟩,⟨XbA,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u74 74),XbA,XbA⟩⟩,⟨⟨XhU,(zb 41 4 (by decide)),XhU,XhU⟩,⟨Xbz,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Xbz,Xbz⟩,⟨(R u45 XmU 45),(zp true [19,35,61] [] 0 0 (by decide)),(R u45 XmU 45),(R u45 XmU 45)⟩,⟨XmV,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),XmV,XmV⟩⟩,⟨⟨(R XmW u74 74),XwW,(R XmW u74 74),(R XmW u74 74)⟩,⟨XfM,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),XfM,XfM⟩,⟨Xdt,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u127 127),Xdt,Xdt⟩,⟨(R u90 XmX 90),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R u90 XmX 90),(R u90 XmX 90)⟩⟩,⟨⟨Xfx,(R (R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72) u127 127),Xfx,Xfx⟩,⟨XmY,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),XmY,XmY⟩,⟨XmZ,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),XmZ,XmZ⟩,(R XvP u110 110)⟩⟩,⟨⟨⟨Xio,XuU,Xio,Xio⟩,⟨(R (R Xik u8 8) u22 22),(R Xvb u127 127),(R (R Xik u8 8) u22 22),(R (R Xik u8 8) u22 22)⟩,⟨(R Xna u110 110),(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),(R Xna u110 110),(R Xna u110 110)⟩,⟨XiA,(zp false [18,27] [46] 0 1 (by decide)),XiA,XiA⟩⟩,⟨⟨Xey,XuM,Xey,Xey⟩,⟨XhY,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XhY,XhY⟩,⟨XgV,(R XuG u22 22),XgV,XgV⟩,⟨XcR,(zp false [39,53] [46] 0 1 (by decide)),XcR,XcR⟩⟩,⟨⟨(R u49 Xck 49),(R (R (zp true [7,19] [32] 0 0 (by decide)) u8 8) u72 72),(R u49 Xck 49),(R u49 Xck 49)⟩,⟨Xbn,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),Xbn,Xbn⟩,⟨XgQ,(zp true [26,41,59] [] 0 0 (by decide)),XgQ,XgQ⟩,⟨XgT,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),XgT,XgT⟩⟩,⟨⟨Xcz,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),Xcz,Xcz⟩,⟨Xnb,(zp true [11,31,41] [] 0 0 (by decide)),Xnb,Xnb⟩,⟨XeN,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),XeN,XeN⟩,(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Xdx,Xtm,Xdx,Xdx⟩,⟨Xnc,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Xnc,Xnc⟩,⟨XhO,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),XhO,XhO⟩,⟨Xnd,(zp false [20,53] [46] 0 1 (by decide)),Xnd,Xnd⟩⟩,⟨⟨XcZ,(zb 53 4 (by decide)),XcZ,XcZ⟩,⟨Xne,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Xne,Xne⟩,⟨Xnf,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),Xnf,Xnf⟩,⟨Xng,(zp false [3,27,33] [] 0 0 (by decide)),Xng,Xng⟩⟩,⟨⟨(R u90 Xnh 90),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R u90 Xnh 90),(R u90 Xnh 90)⟩,⟨(R (R (R Xni u79 79) u87 87) u127 127),(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R (R Xni u79 79) u87 87) u127 127),(R (R (R Xni u79 79) u87 87) u127 127)⟩,⟨(R u80 Xnj 80),(zp true [28,37,47] [] 0 0 (by decide)),(R u80 Xnj 80),(R u80 Xnj 80)⟩,⟨Xnk,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Xnk,Xnk⟩⟩,⟨⟨Xix,(R XuS u22 22),Xix,Xix⟩,⟨XaV,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),XaV,XaV⟩,⟨Xhs,(zp false [3,24] [46] 0 1 (by decide)),Xhs,Xhs⟩,Xhq⟩⟩,⟨⟨⟨Xnl,(zb 35 1 (by decide)),Xnl,Xnl⟩,⟨(R (R u90 (R XhR u74 74) 90) u94 94),(R (R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R (R u90 (R XhR u74 74) 90) u94 94),(R (R u90 (R XhR u74 74) 90) u94 94)⟩,⟨Xnm,(zp true [19,26,31] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨Xig,(zp false [24,30] [46] 0 1 (by decide)),Xig,Xig⟩⟩,⟨⟨Xnn,(zb 57 4 (by decide)),Xnn,Xnn⟩,⟨Xno,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Xno,Xno⟩,⟨XgJ,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u87 87) u127 127),XgJ,XgJ⟩,⟨Xnp,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u74 74) u94 94),Xnp,Xnp⟩⟩,⟨⟨(R Xcs u87 87),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R Xcs u87 87),(R Xcs u87 87)⟩,⟨(R u80 Xnq 80),(zp true [11,19,31] [] 0 0 (by decide)),(R u80 Xnq 80),(R u80 Xnq 80)⟩,⟨Xcg,Xuk,Xcg,Xcg⟩,⟨Xek,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Xek,Xek⟩⟩,⟨⟨(R u70 Xnr 70),(zp true [31,35] [16] 1 0 (by decide)),(R u70 Xnr 70),(R u70 Xnr 70)⟩,⟨Xns,(R (R XuY u22 22) u79 79),Xns,Xns⟩,⟨Xnt,XuI,Xnt,Xnt⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XdQ,XxR,XdQ,XdQ⟩,⟨Xnu,(R XxV u127 127),Xnu,Xnu⟩,⟨Xbj,(R Xvd u79 79),Xbj,Xbj⟩,⟨Xhz,Xva,Xhz,Xhz⟩⟩,⟨⟨(R u70 Xnv 70),(zb 42 4 (by decide)),(R u70 Xnv 70),(R u70 Xnv 70)⟩,⟨Xnw,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Xnw,Xnw⟩,⟨(R u109 Xhv 109),(zp true [19,47,61] [] 0 0 (by decide)),(R u109 Xhv 109),(R u109 Xhv 109)⟩,⟨XhM,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),XhM,XhM⟩⟩,⟨⟨Xnx,Xxn,Xnx,Xnx⟩,⟨(R (R (R Xep u14 14) u22 22) u26 26),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xep u14 14) u22 22) u26 26),(R (R (R Xep u14 14) u22 22) u26 26)⟩,⟨XbS,(R Xtg u127 127),XbS,XbS⟩,⟨(R u90 XhT 90),(zp false [20,23,27] [] 0 0 (by decide)),(R u90 XhT 90),(R u90 XhT 90)⟩⟩,⟨⟨Xny,(R Xvq u87 87),Xny,Xny⟩,⟨Xnz,(zp true [11,26,47] [] 0 0 (by decide)),Xnz,Xnz⟩,⟨Xjf,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Xjf,Xjf⟩,(R (R Xwg u94 94) u110 110)⟩⟩,⟨⟨⟨XnA,XxD,XnA,XnA⟩,⟨XnB,(R XtV u127 127),XnB,XnB⟩,⟨Xhn,(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),Xhn,Xhn⟩,⟨XnC,(zp false [18,39] [46] 0 1 (by decide)),XnC,XnC⟩⟩,⟨⟨(R XnD u8 8),(zb 48 2 (by decide)),(R XnD u8 8),(R XnD u8 8)⟩,⟨Xgy,(R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Xgy,Xgy⟩,⟨XdF,(R XxZ u22 22),XdF,XdF⟩,⟨XnE,(zp false [53,54] [46] 0 1 (by decide)),XnE,XnE⟩⟩,⟨⟨(R u113 XcM 113),(R (R (R (zp true [7,22] [16] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u113 XcM 113),(R u113 XcM 113)⟩,⟨XaY,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),XaY,XaY⟩,⟨XnF,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),XnF,XnF⟩,⟨XbB,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),XbB,XbB⟩⟩,⟨⟨XnG,(R XwK u79 79),XnG,XnG⟩,⟨Xak,(zp true [11,35,61] [] 0 0 (by decide)),Xak,Xak⟩,⟨Xdp,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Xdp,Xdp⟩,(R Xvx u127 127)⟩⟩,⟨⟨⟨XnH,(zb 31 2 (by decide)),XnH,XnH⟩,⟨(R u90 Xhj 90),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xhj 90),(R u90 Xhj 90)⟩,⟨XnI,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u127 127),XnI,XnI⟩,⟨XnJ,(zp false [23,24] [46] 0 1 (by decide)),XnJ,XnJ⟩⟩,⟨⟨XiV,Xye,XiV,XiV⟩,⟨(R u90 XnK 90),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XnK 90),(R u90 XnK 90)⟩,⟨Xhc,(R XwC u87 87),Xhc,Xhc⟩,⟨XnL,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),XnL,XnL⟩⟩,⟨⟨XnM,(R (R (zp true [7,35] [16] 1 0 (by decide)) u8 8) u72 72),XnM,XnM⟩,⟨Xbk,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u79 79) u87 87),Xbk,Xbk⟩,⟨Xiy,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Xiy,Xiy⟩,⟨XiB,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),XiB,XiB⟩⟩,⟨⟨(R XbE u22 22),(R XxT u87 87),(R XbE u22 22),(R XbE u22 22)⟩,⟨XaK,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),XaK,XaK⟩,⟨XdV,XsW,XdV,XdV⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨XnN,XxG,XnN,XnN⟩,⟨XnO,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72) u79 79),XnO,XnO⟩,⟨XnP,Xxu,XnP,XnP⟩,⟨XnQ,(R Xxx u94 94),XnQ,XnQ⟩⟩,⟨⟨XnR,Xwo,XnR,XnR⟩,⟨XnS,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),XnS,XnS⟩,⟨XnT,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),XnT,XnT⟩,⟨Xbu,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u74 74),Xbu,Xbu⟩⟩,⟨⟨Xiq,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),Xiq,Xiq⟩,⟨(R u49 XnU 49),XvC,(R u49 XnU 49),(R u49 XnU 49)⟩,⟨XnV,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),XnV,XnV⟩,⟨XeJ,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),XeJ,XeJ⟩⟩,⟨⟨(R u70 XnW 70),(zp true [31,41] [32] 0 1 (by decide)),(R u70 XnW 70),(R u70 XnW 70)⟩,⟨Xaw,(R (R Xuq u22 22) u79 79),Xaw,Xaw⟩,⟨XnX,(zp false [6,53] [46] 0 1 (by decide)),XnX,XnX⟩,XvD⟩⟩⟩⟩,⟨⟨⟨⟨⟨XnY,Xxh,XnY,XnY⟩,⟨XcH,(zp true [31,61] [32] 0 1 (by decide)),XcH,XcH⟩,⟨XaS,(R (R Xwh u79 79) u87 87),XaS,XaS⟩,⟨XnZ,(R (zp false [9,20] [46] 0 1 (by decide)) u74 74),XnZ,XnZ⟩⟩,⟨⟨(R Xoa u72 72),XtS,(R Xoa u72 72),(R Xoa u72 72)⟩,⟨Xob,(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xob,Xob⟩,⟨Xoc,(zp true [19,31,55] [] 0 0 (by decide)),Xoc,Xoc⟩,⟨(R Xod u127 127),(zp false [27,51] [46] 0 1 (by decide)),(R Xod u127 127),(R Xod u127 127)⟩⟩,⟨⟨(R XeE u16 16),Xjm,(R XeE u16 16),(R XeE u16 16)⟩,⟨Xoe,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Xoe,Xoe⟩,⟨Xof,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u87 87) u127 127),Xof,Xof⟩,⟨(R Xog u26 26),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xog u26 26),(R Xog u26 26)⟩⟩,⟨⟨XeR,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),XeR,XeR⟩,⟨(R u113 Xaj 113),(R Xxy u22 22),(R u113 Xaj 113),(R u113 Xaj 113)⟩,⟨XgE,(zp true [31,55,59] [] 0 0 (by decide)),XgE,XgE⟩,(zu 61 0 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Xoh,(zb 20 3 (by decide)),Xoh,Xoh⟩,⟨XbL,(zp true [38,47] [32] 0 1 (by decide)),XbL,XbL⟩,⟨(R Xbo u6 6),(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),(R Xbo u6 6),(R Xbo u6 6)⟩,⟨Xec,XtU,Xec,Xec⟩⟩,⟨⟨(R u78 (R u70 Xoi 70) 78),(zb 44 5 (by decide)),(R u78 (R u70 Xoi 70) 78),(R u78 (R u70 Xoi 70) 78)⟩,⟨Xhy,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xhy,Xhy⟩,⟨XhV,(R XtM u22 22),XhV,XhV⟩,⟨Xeq,XsP,Xeq,Xeq⟩⟩,⟨⟨Xoj,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Xoj,Xoj⟩,⟨XaA,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),XaA,XaA⟩,⟨Xct,(zp true [26,31,55] [] 0 0 (by decide)),Xct,Xct⟩,⟨Xok,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Xok,Xok⟩⟩,⟨⟨XfX,(R Xwc u127 127),XfX,XfX⟩,⟨Xat,XvW,Xat,Xat⟩,⟨Xcn,(zp true [37,55,59] [] 0 0 (by decide)),Xcn,Xcn⟩,(R Xwy u64 64)⟩⟩,⟨⟨⟨Xol,(zb 27 3 (by decide)),Xol,Xol⟩,⟨(R (R Xom u72 72) u87 87),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R (R Xom u72 72) u87 87),(R (R Xom u72 72) u87 87)⟩,⟨Xon,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Xon,Xon⟩,⟨XgZ,(zp false [20,23] [46] 0 1 (by decide)),XgZ,XgZ⟩⟩,⟨⟨(R (R Xoo u72 72) u87 87),(zb 51 2 (by decide)),(R (R Xoo u72 72) u87 87),(R (R Xoo u72 72) u87 87)⟩,⟨(R XiZ u26 26),(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R XiZ u26 26),(R XiZ u26 26)⟩,⟨(R u43 Xgc 43),(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),(R u43 Xgc 43),(R u43 Xgc 43)⟩,⟨XgM,(zp false [3,17,18] [] 0 0 (by decide)),XgM,XgM⟩⟩,⟨⟨(R Xdm u22 22),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R Xdm u22 22),(R Xdm u22 22)⟩,⟨Xai,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),Xai,Xai⟩,⟨(R u109 Xop 109),(zp true [28,31,37] [] 0 0 (by decide)),(R u109 Xop 109),(R u109 Xop 109)⟩,⟨XfB,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),XfB,XfB⟩⟩,⟨⟨Xoq,(R XwP u79 79),Xoq,Xoq⟩,⟨Xbh,(R XwF u127 127),Xbh,Xbh⟩,⟨Xjk,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Xjk,Xjk⟩,Xfp⟩⟩,⟨⟨⟨Xfv,(zb 33 1 (by decide)),Xfv,Xfv⟩,⟨(R u90 Xdu 90),(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u90 Xdu 90),(R u90 Xdu 90)⟩,⟨Xor,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u79 79) u127 127),Xor,Xor⟩,⟨Xos,(zp false [23,39] [40] 1 0 (by decide)),Xos,Xos⟩⟩,⟨⟨XdE,Xuw,XdE,XdE⟩,⟨(R u90 Xot 90),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xot 90),(R u90 Xot 90)⟩,⟨XhI,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),XhI,XhI⟩,⟨Xfm,(zp false [6,20,30] [] 0 0 (by decide)),Xfm,Xfm⟩⟩,⟨⟨Xou,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),Xou,Xou⟩,⟨Xov,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Xov,Xov⟩,⟨(R u49 XbF 49),(R XsT u127 127),(R u49 XbF 49),(R u49 XbF 49)⟩,⟨Xha,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Xha,Xha⟩⟩,⟨⟨Xow,(R XwX u87 87),Xow,Xow⟩,⟨Xox,(R XuE u79 79),Xox,Xox⟩,⟨XhS,(zp false [6,17] [46] 0 1 (by decide)),XhS,XhS⟩,(zb 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 XbP 1),Xxz,(R u1 XbP 1),(R u1 XbP 1)⟩,⟨XiE,XtR,XiE,XiE⟩,⟨Xoy,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u79 79) u87 87),Xoy,Xoy⟩,⟨Xoz,(R (zp false [9,33] [46] 0 1 (by decide)) u74 74),Xoz,Xoz⟩⟩,⟨⟨(R XoA u72 72),XwJ,(R XoA u72 72),(R XoA u72 72)⟩,⟨XcW,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),XcW,XcW⟩,⟨(R XoB u72 72),(zp true [19,35,41] [] 0 0 (by decide)),(R XoB u72 72),(R XoB u72 72)⟩,⟨(R (R Xjh u87 87) u127 127),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R (R Xjh u87 87) u127 127),(R (R Xjh u87 87) u127 127)⟩⟩,⟨⟨(R u80 XoC 80),(zb 61 2 (by decide)),(R u80 XoC 80),(R u80 XoC 80)⟩,⟨(R (R Xjg u77 77) u94 94),(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R Xjg u77 77) u94 94),(R (R Xjg u77 77) u94 94)⟩,⟨XoD,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),XoD,XoD⟩,⟨(R u90 XbV 90),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u90 XbV 90),(R u90 XbV 90)⟩⟩,⟨⟨XiQ,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),XiQ,XiQ⟩,⟨XoE,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),XoE,XoE⟩,⟨XiF,(zp true [35,41,55] [] 0 0 (by decide)),XiF,XiF⟩,(R XxW u64 64)⟩⟩,⟨⟨⟨Xer,(zb 23 2 (by decide)),Xer,Xer⟩,⟨Xcm,XtD,Xcm,Xcm⟩,⟨(R u70 XoF 70),(R (zp true [14,28,41] [] 0 0 (by decide)) u79 79),(R u70 XoF 70),(R u70 XoF 70)⟩,⟨XeC,(zp false [18,20] [46] 0 1 (by decide)),XeC,XeC⟩⟩,⟨⟨(R u78 (R u70 XoG 70) 78),XvS,(R u78 (R u70 XoG 70) 78),(R u78 (R u70 XoG 70) 78)⟩,⟨XoH,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XoH,XoH⟩,⟨(R (R Xiw u74 74) u110 110),(R (zp true [21,28,55] [] 0 0 (by decide)) u22 22),(R (R Xiw u74 74) u110 110),(R (R Xiw u74 74) u110 110)⟩,⟨(R XoI u64 64),(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),(R XoI u64 64),(R XoI u64 64)⟩⟩,⟨⟨(R u80 (R (R XoJ u72 72) u79 79) 80),(R (R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72) u79 79),(R u80 (R (R XoJ u72 72) u79 79) 80),(R u80 (R (R XoJ u72 72) u79 79) 80)⟩,⟨Xap,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Xap,Xap⟩,⟨(R (R u109 (R Xir u77 77) 109) u110 110),(zp true [26,37,47] [] 0 0 (by decide)),(R (R u109 (R Xir u77 77) 109) u110 110),(R (R u109 (R Xir u77 77) 109) u110 110)⟩,⟨XeU,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),XeU,XeU⟩⟩,⟨⟨XoK,(R (zp true [14,26] [16] 0 0 (by decide)) u79 79),XoK,XoK⟩,⟨XoL,(zp true [11,28,61] [] 0 0 (by decide)),XoL,XoL⟩,⟨Xil,(zp true [38,41,59] [] 0 0 (by decide)),Xil,Xil⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨XgN,Xun,XgN,XgN⟩,⟨(R XeM u26 26),(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R XeM u26 26),(R XeM u26 26)⟩,⟨XoM,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),XoM,XoM⟩,⟨XoN,(zp false [20,33] [46] 0 1 (by decide)),XoN,XoN⟩⟩,⟨⟨XoO,(zb 53 1 (by decide)),XoO,XoO⟩,⟨(R u90 XoP 90),(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u90 XoP 90),(R u90 XoP 90)⟩,⟨XgC,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),XgC,XgC⟩,⟨XoQ,(zp false [3,18,51] [] 0 0 (by decide)),XoQ,XoQ⟩⟩,⟨⟨(R u90 XoR 90),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(R u90 XoR 90),(R u90 XoR 90)⟩,⟨(R (R XoS u79 79) u127 127),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R XoS u79 79) u127 127),(R (R XoS u79 79) u127 127)⟩,⟨(R (R XcA u16 16) u64 64),(zp true [28,35,41] [] 0 0 (by decide)),(R (R XcA u16 16) u64 64),(R (R XcA u16 16) u64 64)⟩,⟨(R Xia u64 64),(R XvO u64 64),(R Xia u64 64),(R Xia u64 64)⟩⟩,⟨⟨XoT,(zp true [19,59] [32] 0 1 (by decide)),XoT,XoT⟩,⟨XoU,(zp true [11,47,55] [] 0 0 (by decide)),XoU,XoU⟩,⟨Xft,Xwr,Xft,Xft⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨XbW,(zb 33 5 (by decide)),XbW,XbW⟩,⟨(R (R u90 (R XdU u74 74) 90) u94 94),(R (R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R (R u90 (R XdU u74 74) 90) u94 94),(R (R u90 (R XdU u74 74) 90) u94 94)⟩,⟨XiP,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),XiP,XiP⟩,⟨Xci,(zp false [23,57] [46] 0 1 (by decide)),Xci,Xci⟩⟩,⟨⟨Xee,Xxi,Xee,Xee⟩,⟨Xgf,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Xgf,Xgf⟩,⟨Xij,(R (R Xug u87 87) u127 127),Xij,Xij⟩,⟨XoV,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),XoV,XoV⟩⟩,⟨⟨XoW,(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72),XoW,XoW⟩,⟨XoX,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u79 79) u127 127),XoX,XoX⟩,⟨XoY,(zp true [31,35,55] [] 0 0 (by decide)),XoY,XoY⟩,⟨XfH,Xwf,XfH,XfH⟩⟩,⟨⟨XoZ,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),XoZ,XoZ⟩,⟨Xpa,(R (R Xwa u79 79) u127 127),Xpa,Xpa⟩,⟨Xpb,(zp false [6,24] [46] 0 1 (by decide)),Xpb,Xpb⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xpc,XtL,Xpc,Xpc⟩,⟨Xhd,(zp true [35,55] [32] 0 1 (by decide)),Xhd,Xhd⟩,⟨Xpd,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u87 87),Xpd,Xpd⟩,⟨Xpe,(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u74 74),Xpe,Xpe⟩⟩,⟨⟨Xpf,(zb 41 5 (by decide)),Xpf,Xpf⟩,⟨Xpg,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Xpg,Xpg⟩,⟨(R u45 Xph 45),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R u45 Xph 45),(R u45 Xph 45)⟩,⟨Xpi,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Xpi,Xpi⟩⟩,⟨⟨XiC,Xtj,XiC,XiC⟩,⟨(R (R (R XhL u14 14) u22 22) u26 26),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R XhL u14 14) u22 22) u26 26),(R (R (R XhL u14 14) u22 22) u26 26)⟩,⟨Xfr,XwU,Xfr,Xfr⟩,⟨Xpj,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Xpj,Xpj⟩⟩,⟨⟨Xpk,(R (R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72) u127 127),Xpk,Xpk⟩,⟨Xpl,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Xpl,Xpl⟩,⟨Xpm,(zp true [35,47,61] [] 0 0 (by decide)),Xpm,Xpm⟩,(R (R Xxd u94 94) u110 110)⟩⟩,⟨⟨⟨Xpn,Xwq,Xpn,Xpn⟩,⟨(R (R XcP u8 8) u22 22),(zp true [47,55] [32] 0 1 (by decide)),(R (R XcP u8 8) u22 22),(R (R XcP u8 8) u22 22)⟩,⟨Xpo,(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),Xpo,Xpo⟩,⟨Xpp,(R Xyb u94 94),Xpp,Xpp⟩⟩,⟨⟨Xpq,Xwi,Xpq,Xpq⟩,⟨XcC,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XcC,XcC⟩,⟨XiW,(R Xwu u22 22),XiW,XiW⟩,⟨Xpr,(zp false [39,54] [46] 0 1 (by decide)),Xpr,Xpr⟩⟩,⟨⟨(R u49 Xel 49),(R (R (R (zp true [7,21] [16] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u49 Xel 49),(R u49 Xel 49)⟩,⟨Xaa,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),Xaa,Xaa⟩,⟨XiR,(zp true [26,47,55] [] 0 0 (by decide)),XiR,XiR⟩,⟨Xps,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Xps,Xps⟩⟩,⟨⟨Xpt,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),Xpt,Xpt⟩,⟨XaN,(zp true [11,31,59] [] 0 0 (by decide)),XaN,XaN⟩,⟨Xpu,(zp true [41,55,59] [] 0 0 (by decide)),Xpu,Xpu⟩,(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨Xpv,Xjn,Xpv,Xpv⟩,⟨(R u90 Xdo 90),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xdo 90),(R u90 Xdo 90)⟩,⟨Xpw,(R (zp true [14,47,55] [] 0 0 (by decide)) u79 79),Xpw,Xpw⟩,⟨Xpx,(zp false [20,54] [46] 0 1 (by decide)),Xpx,Xpx⟩⟩,⟨⟨Xpy,XwT,Xpy,Xpy⟩,⟨Xpz,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Xpz,Xpz⟩,⟨XpA,(R (R XtJ u87 87) u127 127),XpA,XpA⟩,⟨XpB,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),XpB,XpB⟩⟩,⟨⟨Xhh,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),Xhh,Xhh⟩,⟨XpC,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),XpC,XpC⟩,⟨(R u80 XpD 80),(zp true [28,37,61] [] 0 0 (by decide)),(R u80 XpD 80),(R u80 XpD 80)⟩,⟨XpE,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),XpE,XpE⟩⟩,⟨⟨(R XeX u22 22),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R XeX u22 22),(R XeX u22 22)⟩,⟨XpF,(zp true [11,55,61] [] 0 0 (by decide)),XpF,XpF⟩,⟨XpG,(zp false [3,27] [46] 0 1 (by decide)),XpG,XpG⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨(R XpH u8 8),XuZ,(R XpH u8 8),(R XpH u8 8)⟩,⟨(R (R u90 (R Xcu u74 74) 90) u94 94),(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R (R u90 (R Xcu u74 74) 90) u94 94),(R (R u90 (R Xcu u74 74) 90) u94 94)⟩,⟨XpI,(zp true [19,26,47] [] 0 0 (by decide)),XpI,XpI⟩,⟨XcK,(zp false [24,51] [46] 0 1 (by decide)),XcK,XcK⟩⟩,⟨⟨Xgb,XcB,Xgb,Xgb⟩,⟨XeI,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),XeI,XeI⟩,⟨XpJ,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),XpJ,XpJ⟩,⟨XpK,(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u74 74),XpK,XpK⟩⟩,⟨⟨XpL,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),XpL,XpL⟩,⟨(R u80 XpM 80),(zp true [11,19,35] [] 0 0 (by decide)),(R u80 XpM 80),(R u80 XpM 80)⟩,⟨Xeh,(zp true [31,37,47] [] 0 0 (by decide)),Xeh,Xeh⟩,⟨Xgh,(zp false [39,51,54] [] 0 0 (by decide)),Xgh,Xgh⟩⟩,⟨⟨(R u70 XpN 70),(zp true [31,35] [32] 0 1 (by decide)),(R u70 XpN 70),(R u70 XpN 70)⟩,⟨XpO,(R (R XwI u22 22) u79 79),XpO,XpO⟩,⟨XpP,(zp false [6,33] [46] 0 1 (by decide)),XpP,XpP⟩,XxM⟩⟩⟩,⟨⟨⟨⟨XpQ,(zb 18 5 (by decide)),XpQ,XpQ⟩,⟨Xje,XsX,Xje,Xje⟩,⟨(R Xaq u6 6),(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),(R Xaq u6 6),(R Xaq u6 6)⟩,⟨XpR,(zp false [17,27] [46] 0 1 (by decide)),XpR,XpR⟩⟩,⟨⟨(R u70 XpS 70),XtZ,(R u70 XpS 70),(R u70 XpS 70)⟩,⟨XdB,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72),XdB,XdB⟩,⟨(R u109 XpT 109),(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),(R u109 XpT 109),(R u109 XpT 109)⟩,⟨XpU,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),XpU,XpU⟩⟩,⟨⟨(R Xhb u16 16),Xty,(R Xhb u16 16),(R Xhb u16 16)⟩,⟨(R (R (R Xgm u14 14) u22 22) u26 26),(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R (R Xgm u14 14) u22 22) u26 26),(R (R (R Xgm u14 14) u22 22) u26 26)⟩,⟨XdT,(zp true [26,31,35] [] 0 0 (by decide)),XdT,XdT⟩,⟨(R u90 Xcw 90),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u90 Xcw 90),(R u90 Xcw 90)⟩⟩,⟨⟨XbY,(zp true [11,35] [32] 0 1 (by decide)),XbY,XbY⟩,⟨XpV,(zp true [11,26,55] [] 0 0 (by decide)),XpV,XpV⟩,⟨XbM,(zp true [37,38,59] [] 0 0 (by decide)),XbM,XbM⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩,⟨⟨⟨XpW,XtO,XpW,XpW⟩,⟨XpX,(zp true [55,59] [32] 0 1 (by decide)),XpX,XpX⟩,⟨XbQ,(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),XbQ,XbQ⟩,⟨(R Xfa u22 22),XsL,(R Xfa u22 22),(R Xfa u22 22)⟩⟩,⟨⟨(R XpY u8 8),Xvg,(R XpY u8 8),(R XpY u8 8)⟩,⟨Xiz,(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Xiz,Xiz⟩,⟨XfD,(R (R XsJ u22 22) u127 127),XfD,XfD⟩,⟨XpZ,(R Xuy u64 64),XpZ,XpZ⟩⟩,⟨⟨(R u113 XeK 113),(R (R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u113 XeK 113),(R u113 XeK 113)⟩,⟨Xae,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Xae,Xae⟩,⟨(R u45 XdA 45),(zp true [26,59,61] [] 0 0 (by decide)),(R u45 XdA 45),(R u45 XdA 45)⟩,⟨Xqa,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xqa,Xqa⟩⟩,⟨⟨Xqb,(R Xya u79 79),Xqb,Xqb⟩,⟨Xaz,(R XxC u127 127),Xaz,Xaz⟩,⟨Xfl,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),Xfl,Xfl⟩,(R XwN u127 127)⟩⟩,⟨⟨⟨Xqc,Xwb,Xqc,Xqc⟩,⟨(R u90 Xqd 90),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xqd 90),(R u90 Xqd 90)⟩,⟨Xqe,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Xqe,Xqe⟩,⟨Xqf,(zp false [23,27] [40] 1 0 (by decide)),Xqf,Xqf⟩⟩,⟨⟨(R (R Xqg u14 14) u26 26),(zb 54 5 (by decide)),(R (R Xqg u14 14) u26 26),(R (R Xqg u14 14) u26 26)⟩,⟨(R u90 Xqh 90),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xqh 90),(R u90 Xqh 90)⟩,⟨Xjd,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Xjd,Xjd⟩,⟨XiN,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),XiN,XiN⟩⟩,⟨⟨Xbq,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),Xbq,Xbq⟩,⟨Xab,(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),Xab,Xab⟩,⟨Xdb,(zp true [28,41,47] [] 0 0 (by decide)),Xdb,Xdb⟩,⟨Xqi,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Xqi,Xqi⟩⟩,⟨⟨Xqj,(R XsU u87 87),Xqj,Xqj⟩,⟨Xqk,(R XvL u127 127),Xqk,Xqk⟩,⟨XfT,Xuo,XfT,XfT⟩,Xxt⟩⟩,⟨⟨⟨Xql,(zb 37 2 (by decide)),Xql,Xql⟩,⟨Xqm,(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72) u79 79),Xqm,Xqm⟩,⟨Xqn,(zp true [19,28,41] [] 0 0 (by decide)),Xqn,Xqn⟩,⟨Xqo,XtK,Xqo,Xqo⟩⟩,⟨⟨Xqp,Xjo,Xqp,Xqp⟩,⟨Xqq,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Xqq,Xqq⟩,⟨Xdn,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Xdn,Xdn⟩,⟨Xqr,(zp false [17,18,23] [] 0 0 (by decide)),Xqr,Xqr⟩⟩,⟨⟨Xqs,(R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u72 72),Xqs,Xqs⟩,⟨(R u49 Xav 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 Xav 49),(R u49 Xav 49)⟩,⟨(R u113 Xie 113),(zp true [31,38,41] [] 0 0 (by decide)),(R u113 Xie 113),(R u113 Xie 113)⟩,⟨XgH,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),XgH,XgH⟩⟩,⟨⟨(R Xqt u94 94),(zp true [31,47] [16] 1 0 (by decide)),(R Xqt u94 94),(R Xqt u94 94)⟩,⟨XaO,(R (R XvQ u22 22) u79 79),XaO,XaO⟩,⟨Xgs,Xwd,Xgs,Xgs⟩,XwR⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xdr,Xtu,Xdr,Xdr⟩,⟨Xqu,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Xqu,Xqu⟩,⟨Xqv,(R (R (zp true [14,22,35] [] 0 0 (by decide)) u79 79) u87 87),Xqv,Xqv⟩,⟨Xqw,(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),Xqw,Xqw⟩⟩,⟨⟨(R Xqx u72 72),Xvt,(R Xqx u72 72),(R Xqx u72 72)⟩,⟨Xqy,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Xqy,Xqy⟩,⟨(R Xqz u72 72),(zp true [19,31,59] [] 0 0 (by decide)),(R Xqz u72 72),(R Xqz u72 72)⟩,⟨(R (R Xfh u87 87) u127 127),(zp false [27,54] [46] 0 1 (by decide)),(R (R Xfh u87 87) u127 127),(R (R Xfh u87 87) u127 127)⟩⟩,⟨⟨(R XgB u16 16),XsS,(R XgB u16 16),(R XgB u16 16)⟩,⟨XqA,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),XqA,XqA⟩,⟨XqB,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),XqB,XqB⟩,⟨(R Xht u26 26),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Xht u26 26),(R Xht u26 26)⟩⟩,⟨⟨XgP,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),XgP,XgP⟩,⟨Xay,(R (R Xvj u22 22) u127 127),Xay,Xay⟩,⟨XqC,(zp true [35,37,61] [] 0 0 (by decide)),XqC,XqC⟩,(zu 61 0 [60,57,29] (by decide))⟩⟩,⟨⟨⟨XhN,(zb 20 5 (by decide)),XhN,XhN⟩,⟨XqD,Xwe,XqD,XqD⟩,⟨XqE,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u79 79) u127 127),XqE,XqE⟩,⟨XfZ,(zp false [17,53] [46] 0 1 (by decide)),XfZ,XfZ⟩⟩,⟨⟨(R u78 (R u70 XqF 70) 78),Xhq,(R u78 (R u70 XqF 70) 78),(R u78 (R u70 XqF 70) 78)⟩,⟨Xca,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xca,Xca⟩,⟨Xcy,(R Xvl u22 22),Xcy,Xcy⟩,⟨(R XqG u64 64),Xuh,(R XqG u64 64),(R XqG u64 64)⟩⟩,⟨⟨(R u80 (R u78 XqH 78) 80),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R u80 (R u78 XqH 78) 80),(R u80 (R u78 XqH 78) 80)⟩,⟨XaR,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),XaR,XaR⟩,⟨Xeu,(R Xux u127 127),Xeu,Xeu⟩,⟨Xgt,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Xgt,Xgt⟩⟩,⟨⟨XqI,(R (R (zp true [14,21] [16] 0 0 (by decide)) u22 22) u79 79),XqI,XqI⟩,⟨XaJ,Xxk,XaJ,XaJ⟩,⟨Xeo,(zp true [37,59,61] [] 0 0 (by decide)),Xeo,Xeo⟩,XxK⟩⟩,⟨⟨⟨XcS,XxU,XcS,XcS⟩,⟨(R XqJ u72 72),(R (R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R XqJ u72 72),(R XqJ u72 72)⟩,⟨XqK,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),XqK,XqK⟩,⟨XqL,(zp false [20,27] [46] 0 1 (by decide)),XqL,XqL⟩⟩,⟨⟨(R (R (R XqM u72 72) u79 79) u87 87),(zb 51 4 (by decide)),(R (R (R XqM u72 72) u79 79) u87 87),(R (R (R XqM u72 72) u79 79) u87 87)⟩,⟨(R XbG u26 26),(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R XbG u26 26),(R XbG u26 26)⟩,⟨Xic,(R (R Xus u22 22) u127 127),Xic,Xic⟩,⟨XqN,(zp false [3,17,23] [] 0 0 (by decide)),XqN,XqN⟩⟩,⟨⟨(R (R XqO u22 22) u26 26),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R (R XqO u22 22) u26 26),(R (R XqO u22 22) u26 26)⟩,⟨Xax,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),Xax,Xax⟩,⟨(R u109 Xea 109),(zp true [28,31,38] [] 0 0 (by decide)),(R u109 Xea 109),(R u109 Xea 109)⟩,⟨Xcc,(zp false [27,30,39] [] 0 0 (by decide)),Xcc,Xcc⟩⟩,⟨⟨XqP,(R (R Xtc u79 79) u127 127),XqP,XqP⟩,⟨Xao,(zp true [11,41,47] [] 0 0 (by decide)),Xao,Xao⟩,⟨Xbt,(zp false [3,6] [46] 0 1 (by decide)),Xbt,Xbt⟩,XwO⟩⟩,⟨⟨⟨Xhu,(zb 33 2 (by decide)),Xhu,Xhu⟩,⟨(R u90 Xfs 90),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R u90 Xfs 90),(R u90 Xfs 90)⟩,⟨XeQ,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),XeQ,XeQ⟩,⟨XfG,Xxg,XfG,XfG⟩⟩,⟨⟨XfC,(zb 56 0 (by decide)),XfC,XfC⟩,⟨XqQ,(R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),XqQ,XqQ⟩,⟨Xcl,(R XsO u87 87),Xcl,Xcl⟩,⟨XqR,(zp false [6,23,30] [] 0 0 (by decide)),XqR,XqR⟩⟩,⟨⟨XbR,(R (R (zp true [7,38] [16] 0 0 (by decide)) u8 8) u72 72),XbR,XbR⟩,⟨(R u80 XqS 80),(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),(R u80 XqS 80),(R u80 XqS 80)⟩,⟨XdH,(zp true [28,55,59] [] 0 0 (by decide)),XdH,XdH⟩,⟨Xjb,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Xjb,Xjb⟩⟩,⟨⟨(R Xcf u87 87),(R (R Xtk u87 87) u127 127),(R Xcf u87 87),(R Xcf u87 87)⟩,⟨XqT,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),XqT,XqT⟩,⟨XqU,(zp false [6,18] [46] 0 1 (by decide)),XqU,XqU⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XqV,(zb 17 3 (by decide)),XqV,XqV⟩,⟨Xdh,(zp true [35,41] [16] 1 0 (by decide)),Xdh,Xdh⟩,⟨XqW,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87),XqW,XqW⟩,⟨XqX,(R (zp false [9,51] [46] 0 1 (by decide)) u74 74),XqX,XqX⟩⟩,⟨⟨(R XqY u72 72),(zb 41 2 (by decide)),(R XqY u72 72),(R XqY u72 72)⟩,⟨XgR,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),XgR,XgR⟩,⟨(R XqZ u72 72),(zp true [19,35,47] [] 0 0 (by decide)),(R XqZ u72 72),(R XqZ u72 72)⟩,⟨(R (R XbO u87 87) u127 127),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R (R XbO u87 87) u127 127),(R (R XbO u87 87) u127 127)⟩⟩,⟨⟨(R u80 Xra 80),(zb 61 4 (by decide)),(R u80 Xra 80),(R u80 Xra 80)⟩,⟨(R (R XbN u77 77) u94 94),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R XbN u77 77) u94 94),(R (R XbN u77 77) u94 94)⟩,⟨Xjj,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u127 127),Xjj,Xjj⟩,⟨Xrb,(zp false [18,23,27] [] 0 0 (by decide)),Xrb,Xrb⟩⟩,⟨⟨Xbx,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),Xbx,Xbx⟩,⟨Xrc,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Xrc,Xrc⟩,⟨Xrd,(zp true [35,41,59] [] 0 0 (by decide)),Xrd,Xrd⟩,(R XsY u64 64)⟩⟩,⟨⟨⟨Xre,Xxl,Xre,Xre⟩,⟨(R (R Xen u8 8) u22 22),(zp true [41,61] [32] 0 1 (by decide)),(R (R Xen u8 8) u22 22),(R (R Xen u8 8) u22 22)⟩,⟨(R u70 Xrf 70),(R (zp true [14,28,47] [] 0 0 (by decide)) u79 79),(R u70 Xrf 70),(R u70 Xrf 70)⟩,⟨Xgz,XwL,Xgz,Xgz⟩⟩,⟨⟨(R (R u70 Xrg 70) u72 72),Xxf,(R (R u70 Xrg 70) u72 72),(R (R u70 Xrg 70) u72 72)⟩,⟨XfY,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XfY,XfY⟩,⟨(R (R Xda u74 74) u110 110),(R Xxm u22 22),(R (R Xda u74 74) u110 110),(R (R Xda u74 74) u110 110)⟩,⟨(R Xgn u64 64),(R XwV u64 64),(R Xgn u64 64),(R Xgn u64 64)⟩⟩,⟨⟨(R u49 XfI 49),(R (R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72) u79 79),(R u49 XfI 49),(R u49 XfI 49)⟩,⟨XaF,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),XaF,XaF⟩,⟨XcV,(R Xtv u127 127),XcV,XcV⟩,⟨Xrh,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Xrh,Xrh⟩⟩,⟨⟨Xri,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),Xri,Xri⟩,⟨Xrj,(R Xwp u127 127),Xrj,Xrj⟩,⟨Xrk,(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),Xrk,Xrk⟩,(zu 63 1 [61,55,47] (by decide))⟩⟩,⟨⟨⟨XiO,XwY,XiO,XiO⟩,⟨(R XgK u26 26),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),(R XgK u26 26),(R XgK u26 26)⟩,⟨Xrl,(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),Xrl,Xrl⟩,⟨Xja,(zp false [20,39] [46] 0 1 (by decide)),Xja,Xja⟩⟩,⟨⟨Xrm,XvF,Xrm,Xrm⟩,⟨(R u90 XfF 90),(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R u90 XfF 90),(R u90 XfF 90)⟩,⟨XiD,(R Xxw u87 87),XiD,XiD⟩,⟨Xrn,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Xrn,Xrn⟩⟩,⟨⟨(R u90 Xfi 90),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R u90 Xfi 90),(R u90 Xfi 90)⟩,⟨(R (R (R Xbg u79 79) u87 87) u127 127),(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R (R Xbg u79 79) u87 87) u127 127),(R (R (R Xbg u79 79) u87 87) u127 127)⟩,⟨(R (R XeA u16 16) u64 64),(zp true [28,35,47] [] 0 0 (by decide)),(R (R XeA u16 16) u64 64),(R (R XeA u16 16) u64 64)⟩,⟨(R XcE u64 64),Xxc,(R XcE u64 64),(R XcE u64 64)⟩⟩,⟨⟨Xro,(R Xts u127 127),Xro,Xro⟩,⟨Xrp,(zp true [11,47,59] [] 0 0 (by decide)),Xrp,Xrp⟩,⟨Xrq,(zp false [3,20] [46] 0 1 (by decide)),Xrq,Xrq⟩,Xye⟩⟩,⟨⟨⟨XdX,(zb 34 0 (by decide)),XdX,XdX⟩,⟨(R (R u90 Xrr 90) u94 94),(R (R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72) u79 79),(R (R u90 Xrr 90) u94 94),(R (R u90 Xrr 90) u94 94)⟩,⟨Xrs,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u87 87) u127 127),Xrs,Xrs⟩,⟨Xej,(R Xwk u64 64),Xej,Xej⟩⟩,⟨⟨Xrt,(zb 57 2 (by decide)),Xrt,Xrt⟩,⟨Xif,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Xif,Xif⟩,⟨XcN,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),XcN,XcN⟩,⟨Xru,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u74 74) u94 94),Xru,Xru⟩⟩,⟨⟨(R XfQ u87 87),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R XfQ u87 87),(R XfQ u87 87)⟩,⟨(R u80 Xrv 80),Xud,(R u80 Xrv 80),(R u80 Xrv 80)⟩,⟨XhD,(zp true [31,35,61] [] 0 0 (by decide)),XhD,XhD⟩,⟨XhG,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),XhG,XhG⟩⟩,⟨⟨(R u70 Xrw 70),(zp true [28,31] [16] 1 0 (by decide)),(R u70 Xrw 70),(R u70 Xrw 70)⟩,⟨Xrx,(R (R (R Xxo u22 22) u79 79) u87 87),Xrx,Xrx⟩,⟨Xry,(zp false [6,27] [46] 0 1 (by decide)),Xry,Xry⟩,Xve⟩⟩⟩,⟨⟨⟨⟨Xrz,Xvk,Xrz,Xrz⟩,⟨XrA,XwG,XrA,XrA⟩,⟨XrB,(R (R (R Xxs u79 79) u87 87) u127 127),XrB,XrB⟩,⟨XdC,XtC,XdC,XdC⟩⟩,⟨⟨Xcx,XxY,Xcx,Xcx⟩,⟨XrC,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),XrC,XrC⟩,⟨(R u45 Xdy 45),(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),(R u45 Xdy 45),(R u45 Xdy 45)⟩,⟨XfN,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),XfN,XfN⟩⟩,⟨⟨Xdf,XuC,Xdf,Xdf⟩,⟨(R (R Xco u22 22) u26 26),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xco u22 22) u26 26),(R (R Xco u22 22) u26 26)⟩,⟨XrD,(zp true [26,28,55] [] 0 0 (by decide)),XrD,XrD⟩,⟨XdW,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),XdW,XdW⟩⟩,⟨⟨XrE,(R (R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72) u127 127),XrE,XrE⟩,⟨XrF,XsQ,XrF,XrF⟩,⟨Xff,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Xff,Xff⟩,(R (R Xtp u94 94) u110 110)⟩⟩,⟨⟨⟨XrG,(zb 24 4 (by decide)),XrG,XrG⟩,⟨XrH,Xwx,XrH,XrH⟩,⟨XrI,(R (R XxL u79 79) u127 127),XrI,XrI⟩,⟨XrJ,(zp false [18,30] [46] 0 1 (by decide)),XrJ,XrJ⟩⟩,⟨⟨Xgu,Xxv,Xgu,Xgu⟩,⟨XeB,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XeB,XeB⟩,⟨XbD,(R Xvu u22 22),XbD,XbD⟩,⟨XrK,(zp false [51,54] [46] 0 1 (by decide)),XrK,XrK⟩⟩,⟨⟨(R u113 Xgi 113),(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),(R u113 Xgi 113),(R u113 Xgi 113)⟩,⟨Xar,(R (R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Xar,Xar⟩,⟨Xby,(zp true [26,47,59] [] 0 0 (by decide)),Xby,Xby⟩,⟨XrL,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),XrL,XrL⟩⟩,⟨⟨XrM,(R XxH u79 79),XrM,XrM⟩,⟨XrN,(zp true [11,35,41] [] 0 0 (by decide)),XrN,XrN⟩,⟨XgL,(zp true [41,59,61] [] 0 0 (by decide)),XgL,XgL⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u127 127)⟩⟩,⟨⟨⟨XrO,XuF,XrO,XrO⟩,⟨(R u90 Xfk 90),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xfk 90),(R u90 Xfk 90)⟩,⟨Xcr,(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),Xcr,Xcr⟩,⟨XrP,(zp false [20,57] [46] 0 1 (by decide)),XrP,XrP⟩⟩,⟨⟨(R (R XeV u74 74) u77 77),(zb 54 0 (by decide)),(R (R XeV u74 74) u77 77),(R (R XeV u74 74) u77 77)⟩,⟨XhE,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),XhE,XhE⟩,⟨Xfd,(R Xvh u87 87),Xfd,Xfd⟩,⟨XrQ,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),XrQ,XrQ⟩⟩,⟨⟨XrR,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),XrR,XrR⟩,⟨XaC,(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),XaC,XaC⟩,⟨(R u80 XrS 80),(R Xvn u127 127),(R u80 XrS 80),(R u80 XrS 80)⟩,⟨XgA,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),XgA,XgA⟩⟩,⟨⟨(R XgW u22 22),(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R XgW u22 22),(R XgW u22 22)⟩,⟨Xbm,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Xbm,Xbm⟩,⟨XrT,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),XrT,XrT⟩,Xjn⟩⟩,⟨⟨⟨(R XrU u8 8),Xwt,(R XrU u8 8),(R XrU u8 8)⟩,⟨Xev,(R (R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72) u79 79),Xev,Xev⟩,⟨XrV,(zp true [19,26,59] [] 0 0 (by decide)),XrV,XrV⟩,⟨XrW,(zp false [24,54] [46] 0 1 (by decide)),XrW,XrW⟩⟩,⟨⟨Xib,XuR,Xib,Xib⟩,⟨XgF,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),XgF,XgF⟩,⟨XrX,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),XrX,XrX⟩,⟨XrY,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u74 74),XrY,XrY⟩⟩,⟨⟨(R Xet u87 87),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R Xet u87 87),(R Xet u87 87)⟩,⟨(R XrZ u94 94),(zp true [11,19,37] [] 0 0 (by decide)),(R XrZ u94 94),(R XrZ u94 94)⟩,⟨Xge,(zp true [31,37,55] [] 0 0 (by decide)),Xge,Xge⟩,⟨Xih,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Xih,Xih⟩⟩,⟨⟨Xsa,(zp true [31,37] [32] 0 1 (by decide)),Xsa,Xsa⟩,⟨Xbb,(R (R XxX u22 22) u79 79),Xbb,Xbb⟩,⟨Xew,(zp false [6,39] [46] 0 1 (by decide)),Xew,Xew⟩,XsM⟩⟩⟩,⟨⟨⟨⟨XfO,XsR,XfO,XfO⟩,⟨Xsb,Xxb,Xsb,Xsb⟩,⟨(R XaG u6 6),(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),(R XaG u6 6),(R XaG u6 6)⟩,⟨Xcb,(R Xww u94 94),Xcb,Xcb⟩⟩,⟨⟨Xsc,Xvy,Xsc,Xsc⟩,⟨Xsd,(R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Xsd,Xsd⟩,⟨(R u109 XbX 109),(R (R XvE u22 22) u87 87),(R u109 XbX 109),(R u109 XbX 109)⟩,⟨Xse,(R (R XxQ u64 64) u94 94),Xse,Xse⟩⟩,⟨⟨(R Xjc u16 16),XuV,(R Xjc u16 16),(R Xjc u16 16)⟩,⟨Xim,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Xim,Xim⟩,⟨XfR,(zp true [26,31,37] [] 0 0 (by decide)),XfR,XfR⟩,⟨(R u90 Xsf 90),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Xsf 90),(R u90 Xsf 90)⟩⟩,⟨⟨XdZ,XvM,XdZ,XdZ⟩,⟨XaU,(zp true [11,26,59] [] 0 0 (by decide)),XaU,XaU⟩,⟨XdN,(zp true [37,47,55] [] 0 0 (by decide)),XdN,XdN⟩,(R Xxr u64 64)⟩⟩,⟨⟨⟨(R u70 Xsg 70),Xvp,(R u70 Xsg 70),(R u70 Xsg 70)⟩,⟨(R (R Xsh u72 72) u87 87),Xvw,(R (R Xsh u72 72) u87 87),(R (R Xsh u72 72) u87 87)⟩,⟨XdR,(R (R XtX u79 79) u127 127),XdR,XdR⟩,⟨(R Xsi u22 22),(zp false [18,54] [46] 0 1 (by decide)),(R Xsi u22 22),(R Xsi u22 22)⟩⟩,⟨⟨Xsj,XwB,Xsj,Xsj⟩,⟨Xdc,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Xdc,Xdc⟩,⟨XhB,(R Xua u22 22),XhB,XhB⟩,⟨Xsk,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Xsk,Xsk⟩⟩,⟨⟨Xsl,(R (R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72) u87 87),Xsl,Xsl⟩,⟨Xau,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),Xau,Xau⟩,⟨(R u45 Xfy 45),(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),(R u45 Xfy 45),(R u45 Xfy 45)⟩,⟨Xsm,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Xsm,Xsm⟩⟩,⟨⟨Xsn,(R XsK u79 79),Xsn,Xsn⟩,⟨Xso,(zp true [11,37,47] [] 0 0 (by decide)),Xso,Xso⟩,⟨Xsp,(R Xtz u127 127),Xsp,Xsp⟩,(R Xyd u127 127)⟩⟩,⟨⟨⟨Xsq,Xxp,Xsq,Xsq⟩,⟨Xsr,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Xsr,Xsr⟩,⟨Xgp,(R (zp true [14,55,61] [] 0 0 (by decide)) u79 79),Xgp,Xgp⟩,⟨Xss,XwQ,Xss,Xss⟩⟩,⟨⟨(R (R XbC u14 14) u26 26),(zb 55 0 (by decide)),(R (R XbC u14 14) u26 26),(R (R XbC u14 14) u26 26)⟩,⟨(R u90 Xst 90),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xst 90),(R u90 Xst 90)⟩,⟨XbK,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),XbK,XbK⟩,⟨Xsu,(R XvZ u64 64),Xsu,Xsu⟩⟩,⟨⟨Xds,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),Xds,Xds⟩,⟨(R (R Xas u16 16) u64 64),(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),(R (R Xas u16 16) u64 64),(R (R Xas u16 16) u64 64)⟩,⟨XeY,(zp true [28,47,55] [] 0 0 (by decide)),XeY,XeY⟩,⟨Xsv,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Xsv,Xsv⟩⟩,⟨⟨Xsw,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Xsw,Xsw⟩,⟨Xsx,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u87 87),Xsx,Xsx⟩,⟨Xsy,(zp false [3,54] [46] 0 1 (by decide)),Xsy,Xsy⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Xsz,(zb 37 3 (by decide)),Xsz,Xsz⟩,⟨XsA,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u79 79),XsA,XsA⟩,⟨XsB,XtH,XsB,XsB⟩,⟨XsC,Xvi,XsC,XsC⟩⟩,⟨⟨XsD,Xvm,XsD,XsD⟩,⟨XiG,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),XiG,XiG⟩,⟨Xfj,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Xfj,Xfj⟩,⟨Xdw,(zp false [17,18,51] [] 0 0 (by decide)),Xdw,Xdw⟩⟩,⟨⟨XsE,(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),XsE,XsE⟩,⟨(R u49 XsF 49),(R Xuu u22 22),(R u49 XsF 49),(R u49 XsF 49)⟩,⟨XsG,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),XsG,XsG⟩,⟨XiI,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),XiI,XiI⟩⟩,⟨⟨Xeg,XtA,Xeg,Xeg⟩,⟨Xbf,(R (R (R Xxe u22 22) u79 79) u127 127),Xbf,Xbf⟩,⟨Xit,(zp false [6,57] [46] 0 1 (by decide)),Xit,Xit⟩,Xte⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
