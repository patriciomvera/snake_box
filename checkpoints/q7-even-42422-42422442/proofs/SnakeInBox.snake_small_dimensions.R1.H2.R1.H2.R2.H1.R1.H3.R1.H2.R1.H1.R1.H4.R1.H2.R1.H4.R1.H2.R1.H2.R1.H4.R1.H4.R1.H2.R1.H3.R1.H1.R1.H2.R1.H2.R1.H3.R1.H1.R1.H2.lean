import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s16349 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107044910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030800529) (lf 127554355527716) (lf 132503030800529) (lf 132503030800529)) (lf 1007709) (lf 3162467)) (node (node (lf 42334217707533) (lf 113263120072776) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564854) (lf 8781415881189735350308) (lf 1564854) (lf 1564854)) (lf 7449927719) (lf 1597498)) (node (node (lf 10671546503) (lf 1062965523287736382) (lf 10671546503) (lf 10671546503)) (node (lf 15772278987) (lf 9003074055346641010738) (lf 15772278987) (lf 15772278987)) (lf 8121131093) (lf 113259361976336)) (node (node (lf 26940786647049) (lf 1071950177184858124) (lf 26940786647049) (lf 26940786647049)) (lf 8855446076609906966728) (lf 3424537) (lf 9150485867354883948574))) (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (node (lf 7852204083) (lf 17181261866) (lf 7852204083) (lf 7852204083)) (lf 778319) (lf 3252619)) (node (node (lf 927820697673220230) (lf 123159530176596) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97926681079912863791333380) (lf 1153025969217847332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052579048063176) (lf 954875282128011340)) (node (node (lf 972878684850651272) (lf 8560027915313891016712) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 129756131049668) (lf 1153051262549065832) (lf 129756131049668) (lf 129756131049668)) (lf 66528306077753) (lf 100065759117336)) (node (node (lf 128105521225897) (lf 1062953972912341004) (lf 128105521225897) (lf 128105521225897)) (lf 134704470204565) (lf 3359031) (lf 11274764328))) (node (node (node (lf 13355835527) (lf 13825065018) (lf 13355835527) (lf 13355835527)) (node (lf 9076626847213796245654) (lf 129754720993336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 106994141370981130044981282) (lf 1116999919636250640)) (node (node (lf 114358941237384) (lf 14966620196) (lf 114358941237384) (lf 114358941237384)) (node (lf 98531217785703672605851654) (lf 7674674290458467172394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177963) (lf 5829855753602429288464)) (node (node (lf 999886538786652302) (lf 828743699054886924) (lf 999886538786652302) (lf 999886538786652302)) (lf 44535523123217) (lf 2056437) (lf 9150503878454858579992)) (node (node (lf 59926403964941) (lf 107762072190996) (lf 59926403964941) (lf 59926403964941)) (lf 1777815) (lf 3227973) (lf 116559507521576))) (node (node (node (lf 92919001391241) (lf 13690830912) (lf 92919001391241) (lf 92919001391241)) (node (lf 101717107875993) (lf 17181573200) (lf 101717107875993) (lf 101717107875993)) (lf 7315726437) (lf 1080971124227833896)) (node (node (lf 10268876933) (lf 950363985986175012) (lf 10268876933) (lf 10268876933)) (node (lf 99135164195684672269221896) (lf 8560118009296671146032) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722695761) (lf 1080943082922672144)) (node (node (lf 1026913085091496068) (lf 2097164) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 114912858316945) (lf 3514795) (lf 1080950779504066590)) (node (node (lf 35737416622125) (lf 6789203541226405904404) (lf 35737416622125) (lf 35737416622125)) (lf 6510288921) (lf 3391829) (lf 16643981356)))) (node (node (node (node (lf 1335429) (lf 12214288438) (lf 1335429) (lf 1335429)) (node (lf 131953274978448) (lf 93469628776486) (lf 131953274978448) (lf 131953274978448)) (lf 614427) (lf 3309929)) (node (node (lf 43432789811215) (lf 136352864600136) (lf 43432789811215) (lf 43432789811215)) (node (lf 1441187619047669808) (lf 7010555471708161441828) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1908841) (lf 116559171977280)) (node (node (lf 31337759285257) (lf 9126903816) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928551710789) (lf 1153029269094957112) (lf 59928551710789) (lf 59928551710789)) (lf 1117027414004498644) (lf 136349106503696)) (node (node (lf 57728185999369) (lf 855780690384781324) (lf 57728185999369) (lf 57728185999369)) (lf 679955) (lf 3359007) (lf 113260301500446))) (node (node (node (lf 4630683653) (lf 112155286831162) (lf 4630683653) (lf 4630683653)) (node (lf 3825508373) (lf 127555160834096) (lf 3825508373) (lf 3825508373)) (lf 1826975) (lf 3449251)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (node (lf 125907840344261) (lf 9003074047650059616292) (lf 125907840344261) (lf 125907840344261)) (lf 7449976939) (lf 13691543628)) (node (node (lf 1302683) (lf 1153014972222357512) (lf 1302683) (lf 1302683)) (lf 100948774286038799349235726) (lf 113643491687329514818043960) (lf 900803493190172696)) (node (node (lf 25841543503883) (lf 1099008059235991564) (lf 25841543503883) (lf 25841543503883)) (lf 1098995421161226388) (lf 3359035) (lf 1008898681950699560))) (node (node (node (lf 22541666230281) (lf 15033172026) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639543) (lf 107764890763326) (lf 8120639543) (lf 8120639543)) (lf 1876163) (lf 89620801224734)) (node (node (lf 3422724115) (lf 14966833214) (lf 3422724115) (lf 3422724115)) (node (lf 15503843527) (lf 8707718980185845383210) (lf 15503843527) (lf 15503843527)) (lf 1080994218402152652) (lf 8855121781696298680336)) (node (node (lf 303139) (lf 11006148620) (lf 303139) (lf 303139)) (lf 53331750395977) (lf 2105581) (lf 8265096191712208519192)) (node (node (lf 59926403915789) (lf 6493992585651732906004) (lf 59926403915789) (lf 59926403915789)) (lf 1826967) (lf 3375433) (lf 113254932529196))) (node (node (node (lf 6198790635083801870468) (lf 1008922871206674496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 136351858360472) (lf 130857722298476) (lf 136351858360472) (lf 136351858360472)) (lf 7315693637) (lf 136352529055788)) (node (node (lf 954846693886673028) (lf 1098994318561935396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 114912455598217) (lf 7674701315354766327856) (lf 114912455598217) (lf 114912455598217)) (lf 141303419363561) (lf 100065222246416)) (node (node (lf 88859811084653856798556166) (lf 828752495148040204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709085573265) (lf 3293449) (lf 1116979577059917854)) (node (node (lf 35737416622097) (lf 9002839851673342902292) (lf 35737416622097) (lf 35737416622097)) (lf 15101272277) (lf 3359063) (lf 123151745237038)))) (node (node (node (node (lf 1335431) (lf 1008906378532094006) (lf 1335431) (lf 1335431)) (node (lf 7717969971) (lf 134151559610406) (lf 7717969971) (lf 7717969971)) (lf 2056395) (lf 3244397)) (node (node (lf 113809185431691) (lf 8855446073854818779212) (lf 113809185431691) (lf 113809185431691)) (node (lf 175926222979120) (lf 6789203550022498926628) (lf 175926222979120) (lf 175926222979120)) (lf 66528037642281) (lf 131952334995520)) (node (node (lf 84628054252196339615170568) (lf 93467615510536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100344237589254090412032012) (lf 1153051259327840312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8121147447) (lf 92369177608216)) (node (node (lf 97318121824393) (lf 1062947375842476044) (lf 97318121824393) (lf 97318121824393)) (lf 1728659) (lf 3227941) (lf 136350046027806))) (node (node (node (lf 11074183301) (lf 524346) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 17181311024) (lf 1499191) (lf 1499191)) (lf 1585320401457348696) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 116010422517772) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 117111747289221) (lf 1153018272770555942) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 1117009268907638868)) (node (node (lf 1269909) (lf 1153022668803866632) (lf 1269909) (lf 1269909)) (lf 8191291231262545068174) (lf 141303956283625) (lf 1008889885857677336)) (node (node (lf 15704875170) (lf 127552879132686) (lf 15704875170) (lf 15704875170)) (lf 974919) (lf 3408193) (lf 7822320299542938452008))) (node (node (node (lf 79791760605869319544422404) (lf 927851479636181056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362543145) (lf 130854635290686) (lf 4362543145) (lf 4362543145)) (lf 1892547) (lf 1008913529518686238)) (node (node (lf 1220629) (lf 2097247) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 8781713122063677227050) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666995278) (lf 8855148803294062952464)) (node (node (lf 1368227) (lf 12348489740) (lf 1368227) (lf 1368227)) (lf 53331750395921) (lf 17249018081) (lf 9150666008041444212760)) (node (node (lf 61026049810471) (lf 9002749779680795328532) (lf 61026049810471) (lf 61026049810471)) (lf 9076798002143725928598) (lf 3391821) (lf 475180))) (node (node (node (lf 2885787659) (lf 1080987063388209216) (lf 2885787659) (lf 2885787659)) (node (lf 35738356244527) (lf 17181868148) (lf 35738356244527) (lf 35738356244527)) (lf 15638241445) (lf 100066497347638)) (node (node (lf 2080563207) (lf 1004403883919212594) (lf 2080563207) (lf 2080563207)) (node (lf 8560262138234951729288) (lf 9003074054247129382960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057856689) (lf 918813493921579024)) (node (node (lf 1035920284480454790) (lf 1098968476816801804) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114912724066449) (lf 3408145) (lf 86865714036766)) (node (node (lf 26941055115281) (lf 1153049057888632852) (lf 26941055115281) (lf 26941055115281)) (lf 15101272265) (lf 3318163) (lf 123151745286190)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (node (lf 1089971177395601554) (lf 107763548586026) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510321749) (lf 3441009)) (node (node (lf 113810124955787) (lf 116562057658446) (lf 113810124955787) (lf 113810124955787)) (node (lf 1630403) (lf 8707691955289546227748) (lf 1630403) (lf 1630403)) (lf 132506789404873) (lf 918844288233209928)) (node (node (lf 828746454143238280) (lf 129751499767816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 130306155323595) (lf 1153035866970128452) (lf 130306155323595) (lf 130306155323595)) (lf 16577880247) (lf 1008889885857529880)) (node (node (lf 128104984289445) (lf 1044936275599491084) (lf 128104984289445) (lf 128104984289445)) (lf 102762089264516544363790356) (lf 3326247) (lf 92363272175656))) (node (node (node (lf 9597689991) (lf 13422362682) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 104465953177656) (lf 105015777091735) (lf 105015777091735)) (lf 123709958062288) (lf 878288798419763216)) (node (node (lf 114908697059465) (lf 134154579509260) (lf 114908697059465) (lf 114908697059465)) (node (lf 8412670170696942895236) (lf 8707655929791062081578) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129722466349) (lf 15033720928)) (node (node (lf 10551960982613777399830) (lf 9932275724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 62127843434573) (lf 9187586568371679461560) (lf 9150485864056349065240)) (node (node (lf 26941055131661) (lf 93468420816916) (lf 26941055131661) (lf 26941055131661)) (lf 1777875) (lf 3522881) (lf 8855355982071061905448))) (node (node (node (lf 92919001325703) (lf 13422362688) (lf 92919001325703) (lf 92919001325703)) (node (lf 8120639513) (lf 134153572876356) (lf 8120639513) (lf 8120639513)) (lf 1990851) (lf 92369916002344)) (node (node (lf 5704458261) (lf 950357388916310052) (lf 5704458261) (lf 5704458261)) (node (lf 44535120437257) (lf 6789203556619568693296) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913796814) (lf 8855193839290336739344)) (node (node (lf 3020234789) (lf 15570108428) (lf 3020234789) (lf 3020234789)) (lf 62127843385361) (lf 3162371) (lf 86864505962526)) (node (node (lf 91276186993368266130636814) (lf 6567833605142233874452) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 8120901717) (lf 3440975) (lf 13825065004))) (node (node (node (lf 11476885643) (lf 16643981376) (lf 11476885643) (lf 11476885643)) (node (lf 34638576148527) (lf 6567806592340562624548) (lf 34638576148527) (lf 34638576148527)) (lf 16443547845) (lf 13087719478)) (node (node (lf 10268893319) (lf 1004407182856798264) (lf 10268893319) (lf 10268893319)) (node (lf 5302231115) (lf 8707691962986127622194) (lf 5302231115) (lf 5302231115)) (lf 141303419117745) (lf 9150485859658302554128)) (node (node (lf 57727112241189) (lf 801734195516096524) (lf 57727112241189) (lf 57727112241189)) (lf 132506252353737) (lf 3522833) (lf 954849988058808350)) (node (node (lf 62125695672337) (lf 96768029491236) (lf 62125695672337) (lf 62125695672337)) (lf 14564270233) (lf 3473761) (lf 13825065006))))) (node (node (node (node (node (lf 1106053) (lf 16643981358) (lf 1106053) (lf 1106053)) (node (lf 11879645328) (lf 129753378816036) (lf 11879645328) (lf 11879645328)) (lf 761883) (lf 3309923)) (node (node (lf 9887797105876965343236) (lf 116561655005256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819284126) (lf 9002776810074652622884) (lf 12819284126) (lf 12819284126)) (lf 16040911015) (lf 109962102112320)) (node (node (lf 12282224791) (lf 1062972120357503038) (lf 12282224791) (lf 12282224791)) (node (lf 13893197963) (lf 1153051258925187122) (lf 13893197963) (lf 13893197963)) (lf 16443662549) (lf 116557896908816)) (node (node (lf 57727649128485) (lf 1098971775351734284) (lf 57727649128485) (lf 57727649128485)) (lf 8855378520966094717072) (lf 3473689) (lf 109961766567966))) (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (node (lf 3422855189) (lf 101166881374256) (lf 3422855189) (lf 3422855189)) (lf 778271) (lf 3375481)) (node (node (lf 927828394321764490) (lf 131955623329876) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97926681115941660810297348) (lf 9003056033251550101540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150666052579048063144) (lf 954875284275494988)) (node (node (lf 1269787) (lf 6494001586253917896712) (lf 1269787) (lf 1269787)) (node (lf 129756332400836) (lf 1153055660595642472) (lf 129756332400836) (lf 129756332400836)) (lf 13872496543863466164312) (lf 927825091356999704)) (node (node (lf 128105521160329) (lf 140750642249740) (lf 128105521160329) (lf 128105521160329)) (lf 1098997070630109380) (lf 3408183) (lf 900812289283194920))) (node (node (node (lf 13356032135) (lf 1080980466318344250) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 130854232637496) (lf 1515577) (lf 1515577)) (lf 1892581) (lf 13087408144)) (node (node (lf 114361021636750) (lf 14161477688) (lf 114361021636750) (lf 114361021636750)) (node (lf 13893181639) (lf 8560118005998136262698) (lf 13893181639) (lf 13893181639)) (lf 16175177957) (lf 684626312090026000)) (node (node (lf 999903581552459926) (lf 1062930883167813644) (lf 999903581552459926) (lf 999903581552459926)) (lf 62128917192783) (lf 2056429) (lf 112160387203096)) (node (node (lf 26941055082509) (lf 129752305074196) (lf 26941055082509) (lf 26941055082509)) (lf 1728663) (lf 3293509) (lf 8855446054063609479208))) (node (node (node (lf 110511187435657) (lf 954876376337989696) (lf 110511187435657) (lf 110511187435657)) (node (lf 136901614182553) (lf 129757942218856) (lf 136901614182553) (lf 136901614182553)) (lf 7852597349) (lf 13087604776)) (node (node (lf 14295441557) (lf 1004407181514620964) (lf 14295441557) (lf 14295441557)) (node (lf 99135754527527676485877768) (lf 8707691961886615994416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13577312605488510795824) (lf 1116971880478507024)) (node (node (lf 1026913085091496068) (lf 765702099425329164) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 123709085573321) (lf 3547567) (lf 1116979577059901470)) (node (node (lf 62125695688749) (lf 8707664924895688933396) (lf 62125695688749) (lf 62125695688749)) (lf 8120901705) (lf 3473749) (lf 100059853537326)))) (node (node (node (node (lf 1597573) (lf 918834384642506806) (lf 1597573) (lf 1597573)) (node (lf 131953274978448) (lf 104464745218086) (lf 131953274978448) (lf 131953274978448)) (lf 1827019) (lf 3342697)) (node (node (lf 43433863553039) (lf 113263388508236) (lf 43433863553039) (lf 43433863553039)) (node (lf 175926223028280) (lf 8560081973902582349860) (lf 175926223028280) (lf 175926223028280)) (lf 66528037642343) (lf 116561319460928)) (node (node (lf 10330428896601853558792) (lf 828737101985054728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 59928820162629) (lf 8707908139066776682552) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 711652308303462424)) (node (node (lf 97318121824421) (lf 1062946276330831884) (lf 97318121824421) (lf 97318121824421)) (lf 1745107) (lf 3440927) (lf 116558836432926))) (node (node (node (lf 10000343173) (lf 116553870213178) (lf 10000343173) (lf 10000343173)) (node (lf 7852204069) (lf 129754184122416) (lf 7852204069) (lf 7852204069)) (lf 1843297) (lf 3473785)) (node (node (lf 9346855575561) (lf 116009482878988) (lf 9346855575561) (lf 9346855575561)) (node (lf 125908377215173) (lf 6789167522324991524902) (lf 125908377215173) (lf 125908377215173)) (lf 7315742763) (lf 13691805772)) (node (node (lf 1269907) (lf 8560081958509419560968) (lf 1269907) (lf 1269907)) (lf 100949364644900102929465358) (lf 13872496543862660726840) (lf 918817891968090136)) (node (node (lf 58827026571307) (lf 140753461166092) (lf 58827026571307) (lf 58827026571307)) (lf 778329) (lf 3391803) (lf 1080956277062369320))) (node (node (node (lf 40133852274697) (lf 1117024657037197370) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558553) (lf 114361960628286) (lf 35737953558553) (lf 35737953558553)) (lf 1876131) (lf 819744752982736926)) (node (node (lf 82814444134824463330082835) (lf 15839420524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13893165191) (lf 9002893906963499352106) (lf 13893165191) (lf 13893165191)) (lf 1957999) (lf 9150269686876188377104)) (node (node (lf 319523) (lf 11140382732) (lf 319523) (lf 319523)) (lf 62127843418185) (lf 2007277) (lf 9150539907251877609496)) (node (node (lf 61026184060967) (lf 6567779561946705330196) (lf 61026184060967) (lf 61026184060967)) (lf 2023623) (lf 3408201) (lf 376876))) (node (node (node (lf 7379382255801213173892) (lf 1080980466318344256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11585104751532957909018) (lf 134156257230956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7852564549) (lf 1335340)) (node (node (lf 1237015) (lf 1099000915631702052) (lf 1237015) (lf 1237015)) (node (lf 8560262142083443769540) (lf 8707718983484380266544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419363537) (lf 1080943082922786832)) (node (node (lf 88859811120682653817520134) (lf 855774093314916364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 132505178595473) (lf 3326217) (lf 10603577374)) (node (node (lf 62126769446959) (lf 1153022669609173012) (lf 62126769446959) (lf 62126769446959)) (lf 14564368585) (lf 3473751) (lf 475182)))) (node (node (node (node (lf 1597575) (lf 1080963973643763766) (lf 1597575) (lf 1597575)) (node (lf 63225610002451) (lf 96768432144426) (lf 63225610002451) (lf 63225610002451)) (lf 1663131) (lf 3162479)) (node (node (lf 87420906365063) (lf 123158993305676) (lf 87420906365063) (lf 87420906365063)) (node (lf 565315) (lf 8707664933691781955620) (lf 565315) (lf 565315)) (lf 66527500509225) (lf 131954482479168)) (node (node (lf 10330573028832560988168) (lf 96766150443016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100344827939109294114947084) (lf 1153055657374416952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986896951) (lf 10200907800)) (node (node (lf 128105521160359) (lf 1098976173398310924) (lf 128105521160359) (lf 128105521160359)) (lf 1744981) (lf 3162407) (lf 11274649640))) (node (node (node (lf 13221666949) (lf 918844280247222330) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 101167015591986) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348688) (lf 3219847)) (node (node (lf 10035389090457605750792) (lf 122607492284428) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8412670172896167502018) (lf 8707691956389057855526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846250155) (lf 14228676692)) (node (node (lf 1261716) (lf 1153029265873731592) (lf 1261716) (lf 1261716)) (lf 1712209) (lf 141303956185305) (lf 1080947480969347096)) (node (node (lf 128654337392778) (lf 17181032462) (lf 128654337392778) (lf 128654337392778)) (lf 581655) (lf 3440961) (lf 8265042157312772997160))) (node (node (node (lf 84122371432583) (lf 954873077803057216) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362543129) (lf 17181425726) (lf 4362543129) (lf 4362543129)) (lf 1990891) (lf 1116999920575774750)) (node (node (lf 1677893651) (lf 2097375) (lf 1677893651) (lf 1677893651)) (node (lf 40136939708425) (lf 9003074050948594499626) (lf 40136939708425) (lf 40136939708425)) (lf 13503521126143666995246) (lf 9150296708473952649232)) (node (node (lf 1400995) (lf 12751192076) (lf 1400995) (lf 1400995)) (lf 62127843418129) (lf 17248952545) (lf 131951596797976)) (node (node (lf 34637770743823) (lf 1153011674492731412) (lf 34637770743823) (lf 34637770743823)) (lf 1777753) (lf 3457357) (lf 524332))) (node (node (node (lf 10403045515) (lf 15033172032) (lf 10403045515) (lf 10403045515)) (node (lf 35738356244511) (lf 6494001601647080685604) (lf 35738356244511) (lf 35738356244511)) (lf 16443613413) (lf 100066497396790)) (node (node (lf 3691241495) (lf 950363986925699122) (lf 3691241495) (lf 3691241495)) (node (lf 8560262142083443769480) (lf 1153052358302613552) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419347153) (lf 1080943082922835984)) (node (node (lf 1384489) (lf 828753594659684364) (lf 1384489) (lf 1384489)) (lf 132506252353741) (lf 3440913) (lf 10603675678)) (node (node (lf 62125695672361) (lf 9003074038853966594068) (lf 62125695672361) (lf 62125695672361)) (lf 16711950553) (lf 3375457) (lf 524334)))) (node (node (node (node (lf 1597587) (lf 112162400469046) (lf 1597587) (lf 1597587)) (node (lf 133052920774802) (lf 127554758180906) (lf 133052920774802) (lf 133052920774802)) (lf 6510321741) (lf 3457393)) (node (node (lf 113810124955783) (lf 131955220676686) (lf 113810124955783) (lf 113810124955783)) (node (lf 1663171) (lf 9002839860469435924516) (lf 1663171) (lf 1663171)) (lf 136905372803273) (lf 1008916280780783688)) (node (node (lf 972861642219094152) (lf 17180983304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1062963875027697860) (lf 9003074065242245660740) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577781943) (lf 10200924184)) (node (node (lf 101716168319113) (lf 1062950674377408524) (lf 101716168319113) (lf 101716168319113)) (lf 102762974726248130400632852) (lf 3162411) (lf 954855485616898088))) (node (node (node (lf 11208302727) (lf 1008918473160097850) (lf 11208302727) (lf 11208302727)) (node (lf 135802505339063) (lf 107764488110136) (lf 135802505339063) (lf 135802505339063)) (lf 140752589668568) (lf 878301992559493136)) (node (node (lf 114910844559503) (lf 134155384815628) (lf 114910844559503) (lf 114910844559503)) (node (lf 8412670172895966150788) (lf 8707664936990316838954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429734148749317144620) (lf 15033983072)) (node (node (lf 10551960982613777399822) (lf 738671705165299724) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523155985) (lf 9445854496202495295672) (lf 109961363914776)) (node (node (lf 59926672416811) (lf 96766955749396) (lf 59926672416811) (lf 59926672416811)) (lf 1827033) (lf 3547567) (lf 112161460944936))) (node (node (node (lf 110511187370119) (lf 1008918473160097856) (lf 110511187370119) (lf 110511187370119)) (node (lf 66524816023593) (lf 17181474884) (lf 66524816023593) (lf 66524816023593)) (lf 1990819) (lf 107213658521640)) (node (node (lf 10268876947) (lf 1004400584444756004) (lf 10268876947) (lf 10268876947)) (node (lf 57729259970569) (lf 8707664940288851722288) (lf 57729259970569) (lf 57729259970569)) (lf 131957436268750) (lf 92368640737296)) (node (node (lf 88255274378863047984037892) (lf 15838576652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 62128917192721) (lf 3195139) (lf 819741997224263710)) (node (node (lf 91277957943850287122169870) (lf 6789194534027151147028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5973385241) (lf 3457359) (lf 14227767340))) (node (node (node (lf 13624500363) (lf 7822338331533634011208) (lf 13624500363) (lf 13624500363)) (node (lf 34638576148511) (lf 6789167521225479897124) (lf 34638576148511) (lf 34638576148511)) (lf 16443547813) (lf 10939269178)) (node (node (lf 12282175639) (lf 1062965522885083192) (lf 12282175639) (lf 12282175639)) (node (lf 13893214411) (lf 9002839868166017318962) (lf 13893214411) (lf 13893214411)) (lf 16443662515) (lf 109960827043856)) (node (node (lf 26940786663433) (lf 828755793682972684) (lf 26940786663433) (lf 26940786663433)) (lf 123709085524113) (lf 3358995) (lf 1116979577060065310)) (node (node (lf 35737416572945) (lf 97867541135396) (lf 35737416572945) (lf 35737416572945)) (lf 16711884953) (lf 3490145) (lf 14227767342))))) (node (node (node (node (node (lf 1138821) (lf 100059853570102) (lf 1138821) (lf 1138821)) (node (lf 16107577512) (lf 134151425392676) (lf 16107577512) (lf 16107577512)) (lf 778267) (lf 3178857)) (node (node (lf 1171471) (lf 123158724870216) (lf 1171471) (lf 1171471)) (node (lf 1564830) (lf 1153014974101405732) (lf 1564830) (lf 1564830)) (lf 16577781927) (lf 109964249595968)) (node (node (lf 12282159239) (lf 1099000917376532542) (lf 12282159239) (lf 12282159239)) (node (lf 8634004080183119200394) (lf 7674701319752812838968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712114389) (lf 123154966773776)) (node (node (lf 57727112224777) (lf 801737494051029004) (lf 57727112224777) (lf 57727112224777)) (lf 696403) (lf 3490073) (lf 112160789856286))) (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (node (lf 7852154917) (lf 104465416306736) (lf 7852154917) (lf 7852154917)) (lf 1843423) (lf 3408249)) (node (node (lf 927828394321764486) (lf 136353669906516) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97926681115943859833552900) (lf 1153049058962374692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9150666052579047833768) (lf 1080976073842098252)) (node (node (lf 2080595979) (lf 8560036922513145774088) (lf 2080595979) (lf 2080595979)) (node (lf 61028197523471) (lf 1153055660864077932) (lf 61028197523471) (lf 61028197523471)) (lf 13872496543863466164280) (lf 1008889885857628184)) (node (node (lf 8560118009301034107016) (lf 140753058463756) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 972894631594852500) (lf 3424567) (lf 927833887450071080))) (node (node (node (lf 1122313) (lf 14227767354) (lf 1122313) (lf 1122313)) (node (lf 4362543159) (lf 134152767569976) (lf 4362543159) (lf 4362543159)) (lf 1925349) (lf 10939990040)) (node (node (lf 936845489248256136) (lf 14966784056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 15503794375) (lf 8707691958588081111082) (lf 15503794375) (lf 15503794375)) (lf 132507057823949) (lf 7379382255796850196496)) (node (node (lf 999903581552459918) (lf 1098959680723648524) (lf 999903581552459918) (lf 999903581552459918)) (lf 53331750412305) (lf 17248985325) (lf 8265069170114444247064)) (node (node (lf 59926672416805) (lf 134150351650836) (lf 59926672416805) (lf 59926672416805)) (lf 1827015) (lf 3342661) (lf 123156577386536))) (node (node (node (lf 110512261177481) (lf 1080977167783411776) (lf 110512261177481) (lf 110512261177481)) (node (lf 136351858475176) (lf 134155988795496) (lf 136351858475176) (lf 136351858475176)) (lf 7047258181) (lf 13086605356)) (node (node (lf 117108257235077) (lf 1062965521542905892) (lf 117108257235077) (lf 117108257235077)) (node (lf 99135754527527676485861384) (lf 9002839867066505691184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13577312605488242360368) (lf 9664036880)) (node (node (lf 125355399856260) (lf 792723697592205324) (lf 125355399856260) (lf 125355399856260)) (lf 114912858284177) (lf 3178761) (lf 10603560990)) (node (node (lf 35737416622121) (lf 9002812830075578630164) (lf 35737416622121) (lf 35737416622121)) (lf 5973286937) (lf 3490133) (lf 4295442478)))) (node (node (node (node (lf 1138823) (lf 927841584031465526) (lf 1138823) (lf 1138823)) (node (lf 3959873587) (lf 127554489745446) (lf 3959873587) (lf 3959873587)) (lf 1826971) (lf 3178861)) (node (node (lf 43433863667727) (lf 8855392030659290234956) (lf 43433863667727) (lf 43433863667727)) (node (lf 175926223028272) (lf 8707655926492527198244) (lf 175926223028272) (lf 175926223028272)) (lf 66527500738633) (lf 123156241842240)) (node (node (lf 10330573011789929414664) (lf 140746615259144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 59928551661581) (lf 1153049060304551992) (lf 59928551661581) (lf 59928551661581)) (lf 8121147507) (lf 86871619387416)) (node (node (lf 101716168335525) (lf 1098975073886666764) (lf 101716168335525) (lf 101716168335525)) (lf 1728707) (lf 3473695) (lf 9150666011339979096094))) (node (node (node (lf 11074084997) (lf 123151745286202) (lf 11074084997) (lf 11074084997)) (node (lf 7852204053) (lf 130853695766576) (lf 7852204053) (lf 7852204053)) (lf 12986944728738600517712) (lf 3506553)) (node (node (lf 26939175837705) (lf 122606552645644) (lf 26939175837705) (lf 26939175837705)) (node (lf 117111478853765) (lf 1153014974235623462) (lf 117111478853765) (lf 117111478853765)) (lf 15906726059) (lf 1008919579315667022)) (node (node (lf 1269899) (lf 1153018270757289992) (lf 1269899) (lf 1269899)) (lf 100949364644900102929432590) (lf 13872496542763149099064) (lf 927825091357048856)) (node (node (lf 90068884532266470469812234) (lf 140753863868428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 974937) (lf 3350935) (lf 11274813480))) (node (node (node (lf 40134926082057) (lf 16107044922) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524816023607) (lf 127556100358206) (lf 66524816023607) (lf 66524816023607)) (lf 1925351) (lf 878301993499017246)) (node (node (lf 12013707411) (lf 15839518828) (lf 12013707411) (lf 12013707411)) (node (lf 8486430125394151096454) (lf 1153029268155433002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856929839) (lf 83572547584016)) (node (node (lf 352291) (lf 11408850956) (lf 352291) (lf 352291)) (lf 44535388905489) (lf 140754267570412) (lf 116558433779736)) (node (node (lf 34637770743847) (lf 6789140490831622602772) (lf 34637770743847) (lf 34637770743847)) (lf 1630359) (lf 3424585) (lf 1116992771199516716))) (node (node (node (lf 7379454317793297612932) (lf 1117009263874179136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564735) (lf 17181802604) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 1597484)) (node (node (lf 2080579607) (lf 1062965522348212272) (lf 2080579607) (lf 2080579607)) (node (lf 7969930299079227113608) (lf 1153029268558086192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507191877809) (lf 1116971880478621712)) (node (node (lf 819747502366670982) (lf 1062939679260966924) (lf 819747502366670982) (lf 819747502366670982)) (lf 123709085556937) (lf 3244301) (lf 819741997895434270)) (node (node (lf 62125695688721) (lf 1153025968144105492) (lf 62125695688721) (lf 62125695688721)) (lf 16711885013) (lf 3490135) (lf 109955995140142)))) (node (node (node (node (lf 1204363) (lf 1116992771199598646) (lf 1204363) (lf 1204363)) (node (lf 100067571941522) (lf 97867943788586) (lf 100067571941522) (lf 100067571941522)) (lf 2056347) (lf 3211631)) (node (node (lf 113809185431687) (lf 131955086458956) (lf 113809185431687) (lf 113809185431687)) (node (lf 581699) (lf 9002812838871671652388) (lf 581699) (lf 581699)) (lf 108807456308923179341512744) (lf 136350381572160)) (node (node (lf 10330573028832560971784) (lf 104462731952136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 100344827939109294114897932) (lf 8560226103384309628990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16712130791) (lf 83567179055128)) (node (node (lf 101716705222821) (lf 140749434142732) (lf 101716705222821) (lf 101716705222821)) (lf 64327135043605) (lf 3211559) (lf 1008898681950552104))) (node (node (node (lf 13221798021) (lf 954873077803057210) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 129754318340146) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457315920) (lf 3416479)) (node (node (lf 10035389090457605734408) (lf 116011227922444) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7822338331541218279556) (lf 1153022670817132582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772246187) (lf 1080987066810892384)) (node (node (lf 1302559) (lf 1153055654153191432) (lf 1302559) (lf 1302559)) (lf 44535523156041) (lf 141303956185273) (lf 1116976278525181976)) (node (node (lf 128654337392778) (lf 6789167509130851991566) (lf 128654337392778) (lf 128654337392778)) (lf 974871) (lf 3473729) (lf 109962437656616))) (node (node (node (lf 92918464454791) (lf 1080973869248479296) (lf 92918464454791) (lf 92918464454791)) (node (lf 8120705081) (lf 127556503011396) (lf 8120705081) (lf 8120705081)) (lf 1925315) (lf 13087522846)) (node (node (lf 46730922074131) (lf 950356289404665892) (lf 46730922074131) (lf 46730922074131)) (node (lf 57729259986953) (lf 1153052357899960362) (lf 57729259986953) (lf 57729259986953)) (lf 13503521126143666798638) (lf 86871082516496)) (node (node (lf 1466531) (lf 13153894412) (lf 1466531) (lf 1466531)) (lf 62128917192777) (lf 141303956250849) (lf 136349643374616)) (node (node (lf 61027123585067) (lf 1153012774004375572) (lf 61027123585067) (lf 61027123585067)) (lf 6510288981) (lf 3539277) (lf 13422362668))) (node (node (node (lf 11476787339) (lf 1117024657037197376) (lf 11476787339) (lf 11476787339)) (node (lf 35738356211743) (lf 8560036937906308562980) (lf 35738356211743) (lf 35738356211743)) (lf 15906676933) (lf 954870335600754742)) (node (node (lf 10268893331) (lf 1098994319501459506) (lf 10268893331) (lf 10268893331)) (node (lf 8560262142083443753096) (lf 1153055656837546032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419314385) (lf 1116971880478670864)) (node (node (lf 26940786663461) (lf 140748628738060) (lf 26940786663461) (lf 26940786663461)) (lf 123709085556881) (lf 3457297) (lf 900806791725056030)) (node (node (lf 35737416605713) (lf 1153051256911921172) (lf 35737416605713) (lf 35737416605713)) (lf 15101272217) (lf 3408225) (lf 13422362670)))) (node (node (node (node (lf 7158066364012550996100) (lf 113261912113206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825623077) (lf 129753781469226) (lf 3825623077) (lf 3825623077)) (lf 6241820749) (lf 3482023)) (node (node (lf 711647915559436422) (lf 136353267253326) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1613893) (lf 1153022670682914852) (lf 1613893) (lf 1613893)) (lf 132506789159081) (lf 1080973874818842696)) (node (node (lf 972878684850667668) (lf 6125057697579801018376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 114362968260804) (lf 1153055658179723332) (lf 114362968260804) (lf 114362968260804)) (lf 1117028513516142774) (lf 819738699360550936)) (node (node (lf 128105521160357) (lf 1098979471933243404) (lf 128105521160357) (lf 128105521160357)) (lf 102762974708232082422267924) (lf 3359023) (lf 1008898681950650408))) (node (node (node (lf 10134610055) (lf 1080976068271767610) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669479) (lf 114361557975096) (lf 135802102669479) (lf 135802102669479)) (lf 140752589668560) (lf 918841536031588368)) (node (node (lf 114910844559497) (lf 950363984912433172) (lf 114910844559497) (lf 114910844559497)) (node (lf 1630279) (lf 1153019372550635562) (lf 1630279) (lf 1630279)) (lf 13429734148749316948012) (lf 16107724912)) (node (node (lf 10551960982613777367054) (lf 792714901499052044) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412361) (lf 2056427) (lf 7822338305145354944536)) (node (node (lf 24741897609229) (lf 97866467393556) (lf 24741897609229) (lf 24741897609229)) (lf 1777863) (lf 3178821) (lf 113260972589096))) (node (node (node (lf 84122371432581) (lf 1080976068271767616) (lf 84122371432581) (lf 84122371432581)) (node (lf 66524816023577) (lf 127557308317776) (lf 66524816023577) (lf 66524816023577)) (lf 8929278100447367282850) (lf 1008913530189774888)) (node (node (lf 117108257235091) (lf 950360687451242532) (lf 117108257235091) (lf 117108257235091)) (node (lf 57729796874249) (lf 9002812845468741419056) (lf 57729796874249) (lf 57729796874249)) (lf 131957436235982) (lf 79167924568080)) (node (node (lf 92370051022980) (lf 15972810764) (lf 92370051022980) (lf 92370051022980)) (lf 114912858317001) (lf 3293443) (lf 900806791724892190)) (node (node (lf 91277957943850287122137102) (lf 9002803822876323872788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510288969) (lf 3490127) (lf 15033172012))) (node (node (node (lf 42332338626571) (lf 9150503904843137646664) (lf 42332338626571) (lf 42332338626571)) (node (lf 34638576082975) (lf 7010528450110397169700) (lf 34638576082975) (lf 34638576082975)) (lf 15369543845) (lf 13086752826)) (node (node (lf 10671546515) (lf 1098994319904112696) (lf 10671546515) (lf 10671546515)) (node (lf 15772262603) (lf 1153022671622438962) (lf 15772262603) (lf 15772262603)) (lf 2007157) (lf 9150503874056812068880)) (node (node (lf 57727649128487) (lf 855777391849848844) (lf 57727649128487) (lf 57727649128487)) (lf 132505178546321) (lf 3375385) (lf 10603724830)) (node (node (lf 62126769446953) (lf 101166076067876) (lf 62126769446953) (lf 62126769446953)) (lf 778333) (lf 3514795) (lf 1080987063388209198))))) (node (node (node (node (node (lf 1204357) (lf 1080963973643714614) (lf 1204357) (lf 1204357)) (node (lf 16107577488) (lf 17181212708) (lf 16107577488) (lf 16107577488)) (lf 1007699) (lf 3211625)) (node (node (lf 25840603766799) (lf 131954818023496) (lf 25840603766799) (lf 25840603766799)) (node (lf 1441187619047669808) (lf 6567833613938326896676) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959) (lf 112161125400640)) (node (node (lf 1253401) (lf 140751650029648) (lf 1253401) (lf 1253401)) (node (lf 1679437) (lf 8707746009480191049784) (lf 1679437) (lf 1679437)) (lf 16443547861) (lf 131951059927056)) (node (node (lf 57727649128457) (lf 828759092217905164) (lf 57727649128457) (lf 57727649128457)) (lf 942163) (lf 3522841) (lf 9150512888952648220702))) (node (node (node (lf 4630618117) (lf 109955995140154) (lf 4630618117) (lf 4630618117)) (node (lf 7852154901) (lf 107763951239216) (lf 7852154901) (lf 7852154901)) (lf 1827023) (lf 3424633)) (node (node (lf 927828394254614662) (lf 131956428636256) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 117111747322053) (lf 8781713118765142343716) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052578913616040) (lf 1117004870861127756)) (node (node (lf 3959676955) (lf 6789167505832317108232) (lf 3959676955) (lf 3959676955)) (lf 100949364644900102929465414) (lf 13872496543863466033208) (lf 10201022488)) (node (node (lf 32438747504683) (lf 1071986461069115404) (lf 32438747504683) (lf 32438747504683)) (lf 1098997070630109332) (lf 3506487) (lf 954855485616947240))) (node (node (node (lf 13745036271623) (lf 1080987063388209210) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825655833) (lf 17181376568) (lf 3825655833) (lf 3825655833)) (lf 1990885) (lf 13087473688)) (node (node (lf 114361021636744) (lf 14161526846) (lf 114361021636744) (lf 114361021636744)) (node (lf 13490512007) (lf 1153022671085568042) (lf 13490512007) (lf 13490512007)) (lf 16175177933) (lf 7526956208386795044880)) (node (node (lf 999903581552427150) (lf 140747420631052) (lf 999903581552427150) (lf 999903581552427150)) (lf 62127843434513) (lf 2105589) (lf 113259898847256)) (node (node (lf 59926672416781) (lf 17181081620) (lf 59926672416781) (lf 59926672416781)) (lf 2023647) (lf 3293511) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 13825065024) (lf 110512261243017) (lf 110512261243017)) (node (lf 136351858475160) (lf 17181769832) (lf 136351858475160) (lf 136351858475160)) (lf 7852630117) (lf 136350381572140)) (node (node (lf 14295408773) (lf 1062972118612672548) (lf 14295408773) (lf 14295408773)) (node (lf 114912455614661) (lf 1153022671488221232) (lf 114912455614661) (lf 114912455614661)) (lf 13577312604388730732592) (lf 9664053264)) (node (node (lf 88858040197222780681601030) (lf 801730896981164044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 132506252353743) (lf 3211529) (lf 86865713938462)) (node (node (lf 62125695688745) (lf 8707691946493453205524) (lf 62125695688745) (lf 62125695688745)) (lf 8120901657) (lf 3539285) (lf 116553870164014)))) (node (node (node (node (lf 1204359) (lf 954863182198341686) (lf 1204359) (lf 1204359)) (node (lf 3691405331) (lf 129753513033766) (lf 3691405331) (lf 3691405331)) (lf 1728715) (lf 3195245)) (node (node (lf 87420906365067) (lf 116561923440716) (lf 87420906365067) (lf 87420906365067)) (node (lf 1441187619047669808) (lf 9002803831672416895012) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 66528037642313) (lf 123158389325888)) (node (node (lf 10330573028832560988180) (lf 1153002877594271752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344827939109294114947140) (lf 9003074058645175894072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8121147495) (lf 8264898033328603856920)) (node (node (lf 92919941079177) (lf 828760191729549324) (lf 92919941079177) (lf 92919941079177)) (lf 1990867) (lf 3490079) (lf 131951999451166))) (node (node (node (lf 13221568645) (lf 131948912050234) (lf 13221568645) (lf 13221568645)) (node (lf 7852040213) (lf 134152230699056) (lf 7852040213) (lf 7852040213)) (lf 12986944728738600517712) (lf 3539321)) (node (node (lf 44533509398537) (lf 116010288283660) (lf 44533509398537) (lf 44533509398537)) (node (lf 125908377247941) (lf 8560081975002093977638) (lf 125908377247941) (lf 125908377247941)) (lf 16846282987) (lf 13826023502)) (node (node (lf 10671579275) (lf 8707691939896383438856) (lf 10671579275) (lf 10671579275)) (lf 8781650092566125297862) (lf 141303956300009) (lf 954846689523925016)) (node (node (lf 11476942986) (lf 96766553096206) (lf 11476942986) (lf 11476942986)) (lf 729111) (lf 3375425) (lf 7527172394363048755240))) (node (node (node (lf 79791760605864921497911300) (lf 16643981370) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136281) (lf 129755123646526) (lf 66524279136281) (lf 66524279136281)) (lf 1990887) (lf 918841536971112478)) (node (node (lf 12013723795) (lf 2097235) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 1153049059365027882) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 711647910256951312)) (node (node (lf 1351843) (lf 11811553292) (lf 1351843) (lf 1351843)) (lf 62128917192781) (lf 17249018097) (lf 123155503644696)) (node (node (lf 25841409253391) (lf 8707601874500905631764) (lf 25841409253391) (lf 25841409253391)) (lf 2023575) (lf 3457353) (lf 12214255660))) (node (node (node (lf 1006739467) (lf 14227767360) (lf 1006739467) (lf 1006739467)) (node (lf 35738356244535) (lf 17181818990) (lf 35738356244535) (lf 35738356244535)) (lf 15638241477) (lf 1597486)) (node (node (lf 3691192343) (lf 950360688390766642) (lf 3691192343) (lf 3691192343)) (node (lf 8560226109437932765320) (lf 1153049059767681072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419347177) (lf 9664151568)) (node (node (lf 1035927981128999074) (lf 1071946878649925644) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 132505178579145) (lf 3375377) (lf 100066161770526)) (node (node (lf 35737416605737) (lf 1153029266679037972) (lf 35737416605737) (lf 35737416605737)) (lf 14564368537) (lf 3539287) (lf 116553870213166)))) (node (node (node (node (lf 1597579) (lf 12214337590) (lf 1597579) (lf 1597579)) (node (lf 133053122240674) (lf 101166478721066) (lf 133053122240674) (lf 133053122240674)) (lf 1126021966727823514) (lf 3342703)) (node (node (lf 113810124972175) (lf 136353133035596) (lf 113810124972175) (lf 113810124972175)) (node (lf 1614019) (lf 8560118002699601379364) (lf 1614019) (lf 1614019)) (lf 108807751456828358694338600) (lf 1597504)) (node (node (lf 101715094446217) (lf 127552476479496) (lf 101715094446217) (lf 101715094446217)) (node (lf 114912724082885) (lf 8707800059272789360708) (lf 114912724082885) (lf 114912724082885)) (lf 16712130743) (lf 954846689523777560)) (node (node (lf 97318121808009) (lf 882806686598234124) (lf 97318121808009) (lf 97318121808009)) (lf 102762974726248130400632900) (lf 3309863) (lf 8264961092519480180776))) (node (node (node (lf 2617319431) (lf 1117002666804314170) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091751) (lf 134152364916786) (lf 105015777091751) (lf 105015777091751)) (lf 1153045214564909264) (lf 3383707)) (node (node (lf 97316511015049) (lf 122608297689100) (lf 97316511015049) (lf 97316511015049)) (node (lf 8412634141899923931268) (lf 6789194546121779052586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 1080987068958376032)) (node (node (lf 10551960965571011592206) (lf 9529573388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412365) (lf 9445854497302812360888) (lf 10201071640)) (node (node (lf 26941055131685) (lf 90169885884436) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038938879508502) (lf 3506497) (lf 7822338313941447966760))) (node (node (node (lf 110510650499207) (lf 1117002666804314176) (lf 110510650499207) (lf 110510650499207)) (node (lf 8120639529) (lf 129755526299716) (lf 8120639529) (lf 8120639529)) (lf 1925283) (lf 878301994170105896)) (node (node (lf 5704425491) (lf 1004399484933111844) (lf 5704425491) (lf 5704425491)) (node (lf 57729796874309) (lf 1153055656434892842) (lf 57729796874309) (lf 57729796874309)) (lf 132507192090831) (lf 756683906530738192)) (node (node (lf 1351717) (lf 13959299084) (lf 1351717) (lf 1351717)) (lf 53331750363153) (lf 141303889133792) (lf 92369580261406)) (node (node (lf 61026049810447) (lf 1153014973027663892) (lf 61026049810447) (lf 61026049810447)) (lf 5973385289) (lf 3359055) (lf 13690830892))) (node (node (node (lf 13624270987) (lf 16107044928) (lf 13624270987) (lf 13624270987)) (node (lf 35738356146207) (lf 6494019616045590200356) (lf 35738356146207) (lf 35738356146207)) (lf 15906676901) (lf 1008913531129298998)) (node (node (lf 10671562903) (lf 1099000916571226162) (lf 10671562903) (lf 10671562903)) (node (lf 1663051) (lf 7010591508201761865778) (lf 1663051) (lf 1663051)) (lf 141303419314353) (lf 9664200720)) (node (node (lf 22542605918217) (lf 792726996127137804) (lf 22542605918217) (lf 22542605918217)) (lf 132505178579089) (lf 3490065) (lf 918821190502973470)) (node (node (lf 62126769446957) (lf 93469494558756) (lf 62126769446957) (lf 62126769446957)) (lf 16711885001) (lf 3440993) (lf 13690830894)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (node (lf 3825623061) (lf 134151828045866) (lf 3825623061) (lf 3825623061)) (lf 794719) (lf 3506545)) (node (node (lf 7600770206283894702214) (lf 8855446078252865290324) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 46734412161093) (lf 8707718976887310499876) (lf 46734412161093) (lf 46734412161093)) (lf 136904835670185) (lf 13423370312)) (node (node (lf 972878684850667656) (lf 6493992579054663139336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 129756332400842) (lf 1153049061915164752) (lf 129756332400842) (lf 129756332400842)) (lf 2039929) (lf 9150404799263056248856)) (node (node (lf 101716705222793) (lf 140749836845068) (lf 101716705222793) (lf 101716705222793)) (lf 119311307415701) (lf 3506479) (lf 1080956277062320168))) (node (node (node (lf 11208351879) (lf 13690830906) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 127555697705016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1153045214564909264) (lf 1008913528579162128)) (node (node (lf 96766755192968) (lf 14161313828) (lf 96766755192968) (lf 96766755192968)) (node (lf 5302198343) (lf 7231952432688632627242) (lf 5302198343) (lf 5302198343)) (lf 13429734148748914294828) (lf 16644595832)) (node (node (lf 86441664369572064459407374) (lf 801722100888010764) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62127843434569) (lf 2105595) (lf 8265060162915189489688)) (node (node (lf 59926403964965) (lf 101165002326036) (lf 59926403964965) (lf 59926403964965)) (lf 2023641) (lf 3195205) (lf 8855392010868080934952))) (node (node (node (lf 92918464454789) (lf 1117004865827602496) (lf 92918464454789) (lf 92918464454789)) (node (lf 66524279021593) (lf 130855843250256) (lf 66524279021593) (lf 66524279021593)) (lf 1876069) (lf 1080956280485314600)) (node (node (lf 14295408787) (lf 1004403882979688484) (lf 14295408787) (lf 14295408787)) (node (lf 99135754527527676485877828) (lf 1153019372953288752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1974385) (lf 927820693310373904)) (node (node (lf 125355601207458) (lf 16375513100) (lf 125355601207458) (lf 125355601207458)) (lf 123709085573325) (lf 3326211) (lf 927828389891768350)) (node (node (lf 1450033) (lf 1153018271562596372) (lf 1450033) (lf 1450033)) (lf 8120967257) (lf 3375445) (lf 16107044908))) (node (node (node (lf 42332338626565) (lf 112163608428616) (lf 42332338626565) (lf 42332338626565)) (node (lf 34638307647519) (lf 8707628904894762926116) (lf 34638307647519) (lf 34638307647519)) (lf 7047274535) (lf 1335354)) (node (node (lf 12282159251) (lf 1099000916973879352) (lf 12282159251) (lf 12282159251)) (node (lf 13758980235) (lf 1153025970157371442) (lf 13758980235) (lf 13758980235)) (lf 8121131123) (lf 112159850332176)) (node (node (lf 57727112241161) (lf 1062942977795899404) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353681) (lf 3408153) (lf 7822320294045380313118)) (node (node (lf 62126769446929) (lf 104464611000356) (lf 62126769446929) (lf 62126769446929)) (lf 761931) (lf 3539297) (lf 15033172014))))))
set_option maxRecDepth 524288 in
private def p16349 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x121e1c58486854b00a4152415182a22da2253c429094d16462148b4682ab05542c842b3852e0aca15cc297057110f60a98b32835f054c0d74439884a10f2213c425087105c60a8817082db05440b643a987160ea21d2c38b07490c1614d8304856b0a5c15a42b7852e0ada198c427066110fe212843e859b0a6416641b182a606c20d9c15303650cbe213832e8437055410d421982aa086210ac1550429085e0aa8216828f10a40a34141885205020a1c4290285051621481448a7b0fc429e41b582a606d226ec3f109b92ff600e80db17f703d408d4bf9884a0dfc2a9843c97ef00bc18e4815885220525fac0d9021d0b1616283d097e703440994bf1826e1024194400f801e03a25f7c2fb063d141e2a2832285570e2c28382aa97af03645eb4bed81ce04ca5f5c42705860f425f4c11d023e03745de412f885204ba5f3c29d05d914f6212836d0871024e212853c811f023c049801c8863107c2184be586fa018c08d83cd05e52f8e1f3825f009a124c0898b750a552f8621180ed02712f7e0688ba297bb0ebc2c445cd8c5217325edcbcb02251d6613982710eb110ee212855308752ebe2128bae97b3144429545c98bae17221ccc38507312f5e280857e978f108c5e3458988460a3c2d785b30c6e18a42c4862702720ed42954bd5857e0b8a5e9c5d70add2f4606883a787da0e9a2aec0010be215725e7c0ed021d2f3608c86e1823603ec132461b879a046a2c1c5cf0b05179630d862a8b7717f42f245798b7615e22ebc6370bad04560fe81fb0dc1042e08a83af021510de2a98436979716042d943a787160e9a5d0c38b1741186e27284c18c3a186a1d1c4170a9a1304263830485570aac1d143a78a0a0e9a2c9c4230b2514ee13980ed051614ec2f04b9d884607a40438b9d05192f265df852697532ea42914bc782722f1629d828e9787018c5a04bc1968604ca5dfc5dd0c492ef602e80530039170621481290282129c04780b901b6046a2d5c38b0b81168e13585a30c6a16aa2d0c6370b412dfe1c28419165614045bf45878b0e16822f4c6370bd20eda5ddc38b01c60fbc1d34bb989fa149a21bc42506f20fc421b45b98b7616e25dbc5010a4d2ed60f4828e8bb718742ed4bb3898e0ddc18f4bb18096044a597c51104922cba5d7c37f08792eb61f1848f0a55043606c810c885b0f741aa842c972f0e2c5cb4bab884a0fcc21d4ba987620b8a29ec373086d1306260853d0a992e9e1ba84388b4b18a42d24ba5821e17dc2c0c6290b012e3e06f801c8b27164c09c45fb8b5e16dc31b85fd0b1217ec09c840308612e3620f8127085e17cc31b80ed04fa2e325c2cb8f0b11163e2c78b8505192e8e1c583a697430a9c1d14b9f86c20bec18e4b9d8b6e2de409d4b9b87160e8a5ccc5fd0bf52e5e07183a6972b2cd40874b9381da1782163c2c707a12e460f5828e971f18dc2f94b8d8b1204e2253c101094d04be097808f028115fe1ed83850afd2e2e5958b8985162e1e2fd8b858bfa16da06dc0e101b600725c1c42508752dde2128b7697030b0c1794b7f967e0e6a2f0c42304e6049c09c45cb85ca178431a85ca8aff0e6c08785e10c6a15fa5bbc3f316ed2df607b811c96f702240594b798bfa163a5bbc55108752d5e2fd85fd0c59164e145853b8b1218dc2d74515884a2d5a243c3eb0749121612e83e7022508f602785930c6215920b7c487090a0f42021c15102de08f41e88487008505be0a8816f04ca145429d473988a6115c39c4b758c5a16162fe8584894711b42514b7380f2105a256c4ad0361010e02181708b8717c42e14b7182aa111c10c4b6f85260e541514b6d87d60f4229dc48707a114de29b83bf0a75161e31b86228ab31564000455b8ab60002152c29308d60e54152415b829e056a2b1c5630b0d058e0a7816285770a5c15d4b6b80860f425b4c03f02e12d9e23d815f829e057a27dc6310b2505960a7847b09f60594003821896cb053c002816496c7053c0b24b59829e2d625b0c297006a11f415b4b5f852e00d423e82b896bb053c238815e8b3718c42cd4b5b85fe0c7a310c00f058e03a41fc82f28b830fac1d3456d8ada18842e0459189f6086a0aec14f02b905860a7803508fa058225ac6210b2106d625a807b03692d6610a8217000e111c0b24b5787d210e25aac56f014b18dc2c440a3814600340524b5382aa1ce6095821a82d300dc23f816880ef215c129873880e70eec1dc807300ee105a5a8c28f169f189c31485b28b9f18742e74b4d884a0fc41bd8438894f024c5a344a5894e110c2524b4b89f20822490c42507160fa41e8417582fa05d44904b49801e000c0748132968f04a40a048b7916a22dc1e844af895e136217ac12f00390bbe17a83bd05dd2d160a7847d02c912be25884af082d2d0e095812d00392d061fc811e967f17d42eec6350bc10c4617c83108ac315842ee4b3d884e0b0c17d835d06612cee161842506c60cc226ec42506da10da26dc4dd089a136a59cc42307ce03b412e813d166f044c59ac5890c6e15f2090c51b08b9046609083c102312cce03c81b4966309541454b2f841a08ca596c06705e10ff61f3824f0a4d0eae1c283ab07fa0e6a595c41f07aa106421848158252050a38fc71f04a6091c40a471f8e6a091438f4b29883e0d6c1f08434964f115c222815b806205920a4c14902b5) (q (ReplayFast.packedGroup 6 0x2f82226c44d0991240e0e48902941b09cc3774a01924610a43be827d106105b601f816c9247248c3f5842904e61daa11fc285047d248e214827704e21dca48fc03702d513ae27584da923b0f5461647af86161eba48bc4950bda16623d9c48302a115b601f80a682930fd45c14083804e0a842b68082804b00940a446ad87ea2cca351c2bf067a0ca2350c6a30d420072114c6ad0452087c54946ad9532088c57c450587da1412352c29f06962c5a1e5c3f707950c561eb8314830f0f7421a40e587de0174072811a830b038c09941838922123c3d9417d81c60e920bcc179030605f40c3891c82f31a940c2817912451a96539891e8d3b245c506817714011a6e015806c8d331a6c352869d069e1a62352c35506921a9234dc6b70d360cfc3564a9192e22aa40e38a8e94f329b40e08a2094e705fc53949e5832e05724bcc97913ca06fc0de899093cb2a4c0e0896692f32aec53c81c912f1278623b815a939727844f28a95045a272a4f2c22b045227924f0cafb13c208bc5484c6f88ee057a632c3e917052f7e20d842e8b07182424a41478bde16040a342e587ce123c02581130b060b922e3c3e7021d0bd61f385c6828f0f9c1fe8bdf021d04061e6810106620c0c00e408f98ca023c6328147028a040417a4c6d825a04ac02f8055003931ae0328c6698d307e45154c6786e2031a5d3c3e10861031603280c4970b0f041e682f085972e145d34095859602541984c5380ca314a5bcc37d018d169e13d80f3165e049c2d38b79027d319607e881498c715a43044c6185f20caa62acb2f18aa300a31bc1010c6d168e106827b0b462cba62fc3690871317644c8c5b899e1fea2afc55f0a5531662f7852a98af0dd421c4bc997920e5a597c0f3165d31565bc85a6862b107414f831498a712741be82ee801f000c0074b95806214a623d8b628757001400a80e885ab140445042d1870a0b442ef85e70bba17a42b1862502220b5429442d381da2e545f042d1870a0eac1ce82d3022215f42b185e90c5e0b42169c2d305b617a4311852898a310741cd4bbf977e0e6a627c5d10625313628886e8989703bc0874c49819a03a2623c3d9188b140420e8bf487330a7c1cc4c438a222082620c3e70bde160429583b5021d30fe1b38438987b0dcc21c4c3b87e22e0a61cc27501e6107c1454c3780ce098407d8b40855b0ab40738486986b131c18d4c33800a01aa5a2c3d7168930c61aa87d485a30b442944c2f853a0c72616c419085d2e165c28b2a8b8f012c2478bd88b87171c2e182a09857022409b4c2995da0e544ef4c27859a0f422e9c089171d0c561cb85d306290c4620e83110ba60e5a291c397177e148a2afc55f0c5930965cc84308987131c26182b6984709242934c2181f6047a60fc0f90235301e2488c06983b018c08c4c1b88260c7a60cc2bf064d305e01982b8982b2e7c17d8c13857211d418f4c118a422902607c0610231303607b812f094e036a605c47d05752d6e263836f16b5302607b8590980f095c29643cf879e047a602c0f7023d300e13d8127174d2ff607c8bfc965f09ec59745c181ee1702600c205017d2ffe14e84fd1735172e14f841d0b960e625facbc9073510862c084208137026c2c8458d8b9a0b8a2c5c0ed07ce0be404481370b1616342f785810bb6043c19480d107622ee45d142c78bb6163201ec03d058d15fe06c857e97e309640878be9876a149a26bc3e9087d0cbe18084d7065d2f665d48b7517b12f9e015806a8843162c2ec842097cb2f9c1cb410d87b604325efc4fd17bd2f661278bd8975303bc1278112971f0afc1944b8d891e2ea207fc10501fd141e5b482a70a0d024610080c700aa017c0484b3f967e0e5a262c543082d024617d8b9f16860c7c0618133098a02445c782b8968b0a7c1cc830f0ba7174c2f14539883214e230fc129026515862b0861e8c6f03f400e4635878216421e5c3cb05e118ce23c82b68c632efc1cb462985f60cba204c409065117d6081812e8a7310bc2fa85dd0a71189e04283288abb15742e346178c2e148a307c5ef0c1e184c14e84fd075118860768bf48c3b00d45a2461787620b7a309c48f0a59183e2e685ef091e0b7c1d8852a864f0be419345398a020e6a1e5c3cb0a71182e01982b68a0b14145cd4603805600bc1d240ff81fe0072210c42117e117ee1f78be8883f107c2fd4601800618822fec3f917c912b61f08b8c822b07bc08a417b82a612b20bac17b02e905a60bf81688277108c09d41678296059a21ac41f086906b60a681ac85430a4c15042a385260a8a1cec38507390ca6210832887370e141cd4397870a0e5a219c41f086504fe211813e826f108c09b413d884604f2196c42106590c9e210832686571084195455f8bfa157a2bbc5fd0aed156e319855a8b7f18cc2df45f18c66183a2e9c61d0ba515d630e85748bdf18a431345d18c6a1742065c637019516a631b85a88b3b18dc2ce45ad8b5a185a2f6c5ad0c1517162d685c4858317c416045698be215a2220c6310881156631885588bd718c430944418c0211022e3c60308810ede2f583b68af717bc1db455f8bda0eda160c5c70581032e2bd80ca8003157c000416b829605aa216c41f08592e9e0798139884604e2217c41f085d2e8600a821a96d30fac5d04b47825203dc0a143fd8a220ff2599c425174d) (ReplayFast.packedGroup 6 0x123c393874709161c6a5c0c1dd17021b325d1c5b916612e0612a81dd162a2d3439d8c7b035a1d3258acbf90ea52c163f88ae983ba1cda30bc3970bc617742e786250c2d2abe24883ac94e72d4429345d383fe0a422c5c5d708b915f62f78be886770cec194445d869a0be42e9430187d22e8a164c301059211722b8c1f50f9514b60fb8290890b09dc0f0828e85cb248443742b397f221da0eec2b30a5a15f40ee8b4d04ba03b43e886ef010207e425c8bd706a616bc2d985b5014a16042608571090a139c172884083bb0acc12e852d0afa20e43e8848f069612e40fb84e703ba0a422bec57d04ba03b464086ee8afb2fe4426452d990e0aca172c489008a2e02159c83104b2049c076851f05661bdc490886f07d214b443b835305ca21642c5886706c615f43f9813504fa07b41428b0515d22c540d082688afb0f9c24480ed17020114089857d014a29ca296c4370aa6216421f8aaf06ce219a159c3e7169a2fe443b82b307d21454199836910ce216415f848f05be17645f287f285672164159886e85bf17bc2e6852d17fe0b7a643c25d0a7532162ba80b296eb14b45ba8484990709dc3f54c81978a1faa189c353010212e41894a7394e631fe13e87f298fb133c3f742e585ca31f414e84fd125531f61f3804b091e044c5ba83ac98f70da428a4c798a22093429347fd83fa12445ee479598f21ff40fe879498f307940f587c2978b07a45e24c77840209a21fec51107ce16bc2d985a10bde160411983fd044e043a3f8c7f1109131d6247834b09c91fc63f8887297cb0ce40468be48fe31cc43a7c53b0e9d176e2ed85e28fd31fc413b82730fd11fc6416827d0fe11cc612a82590e61147622884590a3a18c2250c44908a21282181c29b0606036a639c5dd0c4a301c3e2459d988622842ce882098e3018c5bc4c0b806a302a159c2590359069615a82b316c200bc23781a498c3012c48d4c518972139a066c0cd0435115e2258457099104461f380ed022115160da84168753315441042b78a8a0ea415b47b189221ec2627c47d02b5311e3a6829f0e7530ae52084759386042448c447381da30aa1ddc3bb082d0ea62398475075131164f48c358a3211725efc33717bd30b623b8b628c0716ac30142b78b560adc1d44aaf869a0afc16347ff84b22aba043c0870ffd160e249841d053e11b214ac2950b05308e20d8430952b0f7c20d8a9497fb03642808c509773090c5dc4a958a022a525fdc0970b212fc61ef84310bee17bc2c08bf0904714444114ba7986e1b8259fc51118452a561a4829f167e10ba490c2591241180e5b083a88b3b0924623459b88362e9a266c0e30c66180c08d448b83d609c4267828909ca077626085b483b3211441c81ad8a02168a092c27504e62022078ca950ee501fe043835303d609dc5e2828f075e0ed407980f10b5e16cc2da80a50b3a17bc2ba813b0a562eb405880b3024a1244245808100fe01442b284fb0b36247c0ee81d9099a06b2490caaf076a24825f2c4cf18c12e061f8836317012f160438277178a04f25eec12704e62f745e44be1822a07d43c942c785f2022409b82c706512f660fe81f70f252f5e0fa82909793049c1398bc6924310745eb42c98a360b2449040e781be039c00e457185f2022409b80b10806313c2b84943824e09cc53a4523962e148c124848f1025148e1f1841d053e1404291493d8a22205a318c299071a0f42271c41707160eaa251c4b909c503761f780dd17f511b61ec8630889b128c236844c8c6705f41f78633172d24ee1e08bfc8dc30fe403186e11839105620a81328c37250c49d81c512790ef61de861a96272c4c4f5839516112a561398a9485770bcc176846f05752ede1fc811b023a019c1324ba987b22eda5cec3f902fa038c174811a8bcb31842b084e48a4b0f642808c450a4e0344312811b0bba0f345f243ad8a4a0eb429645cb8696123c2e545a3883a0f645ce455f8a020f640fe84910bca301a203c5a3080e157a5cec48f053e18c6318852c81cb05f45cb80e50c652db644388231146144458b464d81f60184130811e8c97192c326801c80b703e402d811a965b151c5cb4b1787c6107414f850117912bee0fb828895770fc41b18426955f0f9c06c8c44818b0df4062433186d2109c1de83c10662104c0a04399883a0e6254ac26f0edd168e09385a294030f9c5ec45cb87ae172a309c3dd0c2511e613b8b9c871328043f942c187ce2ea2065c38901950a5614a82c0874311e41d049e5805a279203ac075035d0e961f483a485570fac1554a758b1e04ea216c42d06aa17e426084e693d30e2c5b646a385f21a8a4e8c3ed173524ae1f48b9a924b0a5c14d83208a730f7c29c4181939627a410e89d082c7065c0b14179899e19ba0bbc37d125505d60bc817702ea29d40c0892495170ddc4db49bd87f20a5c14c849d165926de14b829b186905f61f7817c930f0a6c1c68129082d24ae14b829900c60fe41764903930e266c0dd897a82ef05e44958a8b02ee2aba45bc3fb071a0a6428b80fb07a11f264de8225136d161e2c38b2e8dbf1aac34f829f0d65171e12e85c687430e8415c46dd8dba1f2404386de8dbb023404486dc879306bc0d88005079105a60a58168879311140b143c784e61c9a1e2c3c511c500ee01d80c0878b0f141e383c90776240c45b4a73824e))) (q (ReplayFast.packedGroup 6 0x9741f3813500fe107c1b882df03be1e5463380c317662d6c02b870485bf03b45e3828f024616cc099858105bd1e560ef8c6b0f291d2627e850116d21d2220fc53b107503163f8841f0a3e04d4393812704e60a1440c8a530276155c04280c504d2095451c4819814a16bc0d6448584aa0f7c61c40c58402031220fc25d0a76097407683df19061fac20f84850fa1201e29d88328ff309dc5c847f184aa1cec29d88388f6b0afc19a82e08f63173c5ea44cd81f613323d1c33f0f330afc0468797899e0c9238dc1a30342031a38bc07f10b91c1617d80a68e03123c24987aa8b7701843804397973216ec2178397066630ba251c25709451c0610080c68dc3104c5fb8b428db312dc48181c1038e2ada35cc41316860ac418e467d81da2cdc09b45cb8cf619f441487990b9620ba322cc13063918be1ba85148c2f0a1452945cb86ee172a2f2c2fb06c20c7a2f0c3550c1d177e0688c40822b04545f08bd90db117460fa828c8b9708040998c6d018d013612e804d09262dd22d1cbcb0521163e04489428b07163c09c4523866a3062251c49307591176153817c8727104c5f9412b830a0fbc071817d025a04ac158801d177a307a1c2cb5107590dfe1af842686f7140419d434b8a020eb2192c4e50ac20cb2189c3af17d10b7e0688bce85930ed462c4209891e0f8c2f782df07622eb20fec34b094506b61398b30810f096c0fd828e80ff0b2404383f502922cb403f40eb84ae2aba03fc0eb00fe21ba075c2c9010e0fd40a48b2d00fe03ac40f8c55108900be0be863301c600bc08c40eb84aa0b24043830707ea03ec07584cd0c5e01fc0d6864d1146220c24783130e0506b61648087060e0fd407d80eb099a18bc03f88a3035a1f040fe8208862707fc104cbdd108906b624787b081d70b2407d862f010e0fd42138b4d157630dc5ce82c9010e01fc1fa842706661f043818899114607ec248808918b6179203fc07f01d618bc0d6893d0a4621620ecc249102d06b60438abb169a01fc07588170dee219c04485a7106103ae03f82c9010e0fd421380fb035a090c08e811f01a20114075837b0c9a0dfc0ec85cb041103ae03f80eb0ded082612b87aa83b3095c3d141ad80fe0b2404383f5084e140407586f706f619341bf8859035a185a075c50100fe10741ec82c9010e0fd4213833301d621dc2518859157630dc43387ad05f2301c31285d106261f4a075c37906ce2164433829f08ba176c2ef407f84aa0b2404383f5084e03ac1bf836906f601fc1c98b6d035a0f641c9838511022064288827501e61f5419281d881d7140403f82c9010e0fd4213833301d610ec10484a30b462062104c39316d903ae075807f07b208243748c4d0a4e188c2d08b2f0ddd08260ff85a3034a2022075c51f0592021c21b807f083a0f644118bf50a4e03443118bb7014a03ac2d185e1100d01fe28082c9010e0fd4213807f06fe0dec32683690666082425188810f6a157c26787f48413221c2c187c680ff140403f86450592021c1fa84270666128c37d807f0c8a0b2404383f5084e0ccc61b8abb0e021b6c2af84cf0dcd01fe280864503fe0b2404383f5084e0ccc08384a3034a01fc3fa82c9010e2aec61b8645020e07fc0d2807f0c5e04d410480a30ff202244d746458c5e140419d884c8c5f0b2404385530291185e42a85830f55128e20e829f091e128a2fec2491025168e13a824d0b45177e1ec841d072d168e28883d90b46149a0d2c1a5075e2f220d2c2730c2d021e42488730592135c2fe8885034a21243f488a1083a0a7c280812707c60e5c2ef80a5010e04ea16ac4fd17760b522fec2c907f217f4439833b1091185e5e483b514e517f627e8b9705a90b1628d82c48bd3096c12687968b4718bc2dc828a89470f8c30b433981c61b82192c1270672108c57d81f70b5e16d405285e9098204fc19284a280b70fe407182ad00b616760be82970c89162e1a58c508afb16842be436585860d9415d41a590e6069438245258dc212742fe41a5834a0c1c164858b0a3e22841ec841d0a0214942ab88a70b4603442ce839b186e31ca2d1c06307f204d45d3811b0fd22124410828301ea083410a8afe8a4b0c1c164858b1142140420e83d9034a018c1fc82550a3e0df42928c43174e03441cd85e70b7231c40ef87e90511069618382c90b160692236c261181d069612a830711422214280829f162e168c2368c43114e098410081a51475162e09a817d07de038c14b87e90b160ab402d86b90c8b2d0c0c2458b87de2e5c28180e302fa2cb4266818516c203ec5a9858a88db107414f87c5092611b22c5c28315fe27b41118aa089af0fbc5cb84fd06750b263f88b0505922ba40ee84d68afb188c5d444d78e4e049c19d84790a021c5a19dc255024e09cc2be83af0b250b260ee8ae90b160b2419d873b086e191219dc273024e095459885930b5e1d1c1d985d705f2022419d42c983ba2ba42c582c909ae19160ee8ae904aa1c6c3a942c984e6049c1f4838b04aa2cc462a85930b5e1c8432286470e7603ac05282ab17d604ec28c808505922cea2c5c1dd0b162ba22bec273024e095459885930afa16ca2c5cb150e4e09cc59885af0b161d1a58ac4d70ea6123c0ff825517ba1c6e03f871a89af154c1b384d6960b1fc458281dd17021b345a681dd0e76077412a8b150696) (q (ReplayFast.packedGroup 6 0x76c43b873703c601941008b7883df0b9443041e3804a010c430885908360d2441884ad0fe5076e01281ee8273106416182fb0c520e5c265859f03b504de153850705de0684523412383c61e6204ac25907ce03b40128147012a0ccc1b084350be617dc2fc80a50b0213045e7811301a201140998123027204dc04280bf03be085c247860f09ca31f44314217904e09f43f64095828e0964012809510a6123c1aa8a5d0e3628f20a3c41901b214045f8409584b20f9c0128095086a29842fb85490b020c7c1c98bce812b0d541a186850d0621440b382fb012904161ef8333086a17dc2c085ef05560ab41f580ed09be009428f8147179e03442d584870fa62d8c27e8503052e0b9c293850b13d2085c082868708ae12e42a38a6c842f0344133880b042e291c25c82b7045104160828bc085932a2c349416787161ae40998167082d097e19e886483df10ac5fc871683cb009443887a900860ddc2638bb3064606d43e9816102b225a454c81c114f50136012851f04d21cdc3e9804d118a230c523853f0a8e15245228a4103ca26fc0988951082e07040da8a1683cb089c1178a3313fa02460ae815f000e111c10d404d84be1eb2021c07f10b5009612a82c900fe013404880250086147c09a81e503de1ab42ab87e9148e294c130828283df123c1f1834b107d079603f81ef0d5a0792164c04d0122009428f81350856155c52382610a4907be03f86b70d6a2244095889f0a020cec42341e5907a0cec27e8501177622320e5c50103ee0e120d6c59b00fd024612a802500860f8c04883c70ea6123c3938127059102460268043035a123c0e5807f012214ec41f83750a2a21143e880d90a5a31042d941cb835a123c1f1851f0856060c2ab85f7148e299c2f78c41033a0eb41178a06835b14ec42641a383ee0a320c9c1c91455060e1aa8434804b0954012405f86ee16ea012c04d004a2fe402f81930752212202fc04d004a010c09a81a305060494030891503060b7402f418387c6060a0d1c025009a064e130813505be1212012c0250a3e04d4092828304ce28e2012cbf9004a02463a78848804b024409a82df090a010c246804d026a0a14012805f9712061a012c201144a137c0b982cf05ae0b741a48a49122a017c0cd84c313fe293c0e284bf0c2212d4012895282cf0bfc0734091809a08045fc804307c602443f4807f02ce0ddc06180c7010a011459c82c9024e1c920b3c41f0e7d02460268043059e04d40b38a47147e13d451e833d06921214139867f0d022104048883e82cf08c40268201026a059c5338a2903260a14526419384e615243e88a63038e25620b3c04d026a068c0c9816705be185a0b3c04d09be05cc02183e3026a13d427484ef05be1354142816683070a2c33882c882cf282c48a8a4b149e294424081cb006e059c19e84a909a216b42cc404d84aa07bc0f2804d00860f8c16781ad03061ab403f87ba83071f0c3ce81830697049c13982c8835b0d2c0c385f70bfe17bc2dc81ad0c2612ec27e8273177614043cd41ad835a1e7a25dc5ff0b722f64147434b86aa0d2432f86610f3e1ee4095837b0f7d07be0f2804317f21f140f781870bfe16e40d687a083df0cf40f787bd05f62eca0f7c3490f75079602182cf0a3e0794252804d0086124c28f8a670aae10ac356807f04b620fc3fe889483cb0d2c02181350506049426f849314a6293427484ef09ea13dc5288a4f1496079426b8a2483cb12a412d849307c613540f281ef067a0d2425d434b97f2096c0218493009a0d2c25e84d717ba212226bcbf903de1f7225ec25b09260f8c25e84d58b1219c414744d3984a16da25ec0fb059e07bc25e42c99662164c16485b2897b0bcc3e8837b0fb50d2e02680fb17f2096c0218493059e09cc3f482f3108a2cac1a585f688cf00c40ae4325857e0cfc192434b8bde0d2a026c4670e22147c02182cf009a2fe4252825b0979119e269825d08cd134e12e8043059e147c0268bf9094a12f62498269147d013602182cf0a3e01342ab84a514ce123c24987c6809b095402644bb897a18342f584d4809b147c0268269026a0f1c242c28514710136021851f04d20134233c53b0f41013652380ed09be0f8c2498be3009a28fc28784f709d213bc5118a43148207bc0f284a908ce134c25d85f10c29015e1b08c148087010c02b8b4d0d5a10ac03f887e85ab14442be8b2e8087015c021884905aa0cea021c0570e0a095424282730a3e04d4021828314a628e42ab8265076b0df42dd4043890a135c1fc806301f630dc5e18273024e0f7c09a8285122a2324463804314160cec0d685930a0216cc1da87c10bde1c3a248c1e5051d121612a851f026a12142ab84910a4b0a0c0928a5289231244242c51f0a4a034424283df16fe2112387c17f0a55124624283df0a3e2e9c61b80d116fe0f7c3cd88430fce079c24887f904ee1624338c5b708063092242c51f0672016c61b84850ce11c1602b883909ae0cec280888285e70fbc07180e5018b04cc2098bb280af015c5a6873b00ae2d3406282df84e6320a062c25d07ce10ac03f880706ea0b7c0ef80c3018e02140228b38811b06841794057818a1fc402b8725024e1c643f4807f0e7e1cc43a48705051216bc2d980a50bde0c4c09f8085011a2cf43a2470583be079463380650e1d015e06287e90fe2) (ReplayFast.packedGroup 6 0x1d0a0c3c097066101f614985950b2e16fc2ad8569054201f40274183800e00140d98453043505d60108461061a059e16d82a082ab040c40a415381de0ff4145413b824e09cc09d413d908209cc433412584a614ea078c12501e104e61eb8398826f248c1c4410181fa040209ac2a70a09048e60188248243038c1d3411d86ae061a08bc47102b5044606c8ba4820b175c0528089027a04ec1d9840881eb0964124871c81d72e1c21a40dd844e08ca063c27d1009031612d8490812b093413a828e811b03b412e8bc880e70784146406586b610d2031c0fb04c208fa02fc4c706de0c6a02ec501167d015e1f582ea80ab1274175405387be123c0c183550bee177c30740418b7e181a01fc04b171900f60258886805f013401f8025005e00f402e805300c201043568055022e1ea412b8493059e147c0f287d302ba137c0ac84a5152d0156356868d0d1e2f02020c041009a00fc029805d007a00bc0128063011a018406880550e020b3c28f84a5022e014c02e80570fa6017c039806501b60bfc32280bd0a721e9c12b81f315c102361678377098e2ecc4db832305fe0ae422580da80c70104026803f00c2014c02e803d005e00940628701059e147c252805702661f4c0ae805f00c62d0c34580eb0cb5018e0468658808301340718025009a00bc01f804100c2147c13283ef023a03d40824041809a00fc030805300ba00f401280fb059e147c179817d17761674252870102c21f4c32c854702b22a9201fc03f009a00bc356802510e500fe02080d101ba025401f803d059e00bc026802501c204443e9805700c50106020804d181e090c06e809502e600fc01e802f004a04cc20981110242123c0918361018e0c7c0d08549163d048e24783e30846048c4078863105603cc28882bf080d048e1f184190a020e5c3168612824300bc1838025102621ac16a85ca82230ccc1aa80c1010a04da06ec095005e013401280dd020b05f45dd8297055e0ac40aa87d302562d8c2a581530ce619ec1068978812b0104026846d01a200fc01e82cf0c9a0fbc017802501c21f4c02b805f00c7018c24780658a7221aa031c05f0a7221ac43180630fdd017e1aa825e808301340328025009a00f401f804106660254017836100be000c0028c01026a029a075c501123a2d5c25140958f561e9c280891d0a7217dc06885ef0232090c309405f807e017c600408d8a3e112c22d86890a1214040ac8aa280bf00bc02083610666009401e803f0e020b3c28f84a50176017c068853910d61fbc43181e70f3101ce29c868a80bf013428f8135179a1054039815d0ada05d2020c03f040a031a01fc04d005e017c0178377136e131c01e82cf009a009428f81350082099408c80d1018e0304191831f02c200cc1d0840f0816104420982fb05fe0e8c05384f7002203e401f85fb012a1e9c3d2833d0a7101060178377136e131c01e82cf009a009409a80c106460c7c0b0840f08160bec17f82fd014e000c0088041007e023415c846f0f5a0256249869c811b03ec1f782af07a214640904063867e048a01ec04d005e1ab4012809501d600f4408886904920b54416403d87be03ac017811106e20134031803d012a009428f8c6703be03043e98085011a03440828419026e14e42808343073617743128b3f100a1f8c406827d034e04e209bc8130b4e20ba082c80f0b4e20aa046c3f900c630745e683bd011903ae0268111005e00f40318c37040a319a02ac6890cb203ac348403d805e013428f8135020a04441fc806306ee017c5d98b5b04ca103c20582fb0182015401e80a6820b0254026802f026a03ec088806307f2046c1bb89b7098e2ecc5ad840f08160bec17e832301820aa405380110c0200f424c8c34812b0134017845d009a00bc01286850d0604aa021c50103f900be012886100fe0094430842b008600940178a9510dd00be2158043059e0f7c0268025012a04144058511005e161c4144105812a01342158043059e0f7c0128349083610bc2fb85ef127a00be0178bb91775025602683ef0856010c16784cc8087009402180250222218420d851f009a041404a8137004a0f7c43b834f085e17dc2f7893d10de07645d4413780c60df42dd83f904ca2f3408f83cd057600cc1764095804a2184082804d00c60fe407d811b01a20094070836510de02544334105809a00940828025026e01340b3841b07be21dc1a7842f0bee17bc02d8bbb0ce613f459f4167809a0ed4026851f067104de026851f186e0ce2088c02510b10416343805a81d70f7c20c8501177e03aa061c0e30231025619b853880cb147c1f780e3179901561df83ce809b0134012805501861cdc012842301da0f9c0328b4d06ea145442c848f04b221bc28080d9075a0b4431186250c5a0ec42eb85dd0b0a0e6c1ce811107fe0a7416c8045173e0304313886680cb00940328873004a051c43740658a3e137c2ab802510e6234c12c809506e2019409b8c66812b09641f38025012a216420a848f0306034462085f68187009439b80250186077443040c3804a010c28f84df0aae234c1f38861069e06b453085f70b0207bc12c8105179e216406885e080ab013401281db0e6e0094159802510e60f9c01282c904b2051c437887704020ddc5d980c70186102c208804500aa021433e8167024e19ea0edc04d004a)))) (q (q (ReplayFast.packedGroup 6 0xab41578b671856298c18d817303161194507847f006e125c6318050800307044e18c0b14ae01145358001072a11c4381830501020f2c5c283f7032a046c3db80490e79010615d8c0b013a0104057cb9502b6117c23b812c808302bc50b82bb18162864023851f008a02744dc8119021201042a582fd143d01066058a19143a0b1423482af16ce05cc0c58040815f02740ca8202808f027415d80af008e302c50c8199143611dc022815b055a152c4dc8119142e287c1ca81090a421d2a023c09d015e066423b82bb181601142a5804714b229540ad82ad1382046451d81090a42034a023c09d015e0aec4f0804705490666278819908990a962a489c681a71d0404086ca808f0a4c038814d08ee008400082ad148a04241578c6f14ca05cc0c582db142211fc01b80510aca13ec2ac816b019208c45ac8a3680030a4c038814d004201141ca870301020a942e282ad02321cf402380d300010bf61ca870301021cf2162c045023228744dc8a1f142e2864084830d072a1cf2057c09d05760b1402282af05fa117c23e812d015e06541348bcd07f20c140e089b9143e286c50c8395061a0b6c43d430594d6295c18d89c3072a21ec0408702825b0abc0108031025a05740b9818b008207045318a570636283c23f8037092e181c30485bf0ad20a84040804e8083287450d8a19141205d416d847f008102be02280ae85fb0abc022815b055a2d8c01a80af815e07044dc8a1f05bb08b450b40af823202bc5358c2b14ae270c1ca874a85770aec2a582c58a8e29e215dc2bb013a0b1418282fd0c060b744f082af07d60e7c37c831b03820c3450c431b94c60b6c52b43058dfa0bf61f682dc858b020416242dd8c06313c5cd42c58c06056c23e8b9b02fa27441f58741009621f215dc09d0c0604b6096803102b611c423b815d032a02ba096c0310382287c0ad847102ba286c0ca8521142d02be5358c1114c50276155809d058a11dc15d815b006a00b405781b91372286448880ad0a96287c1ca86030e0502be15580af0a96257a057c09d058a0aec0168909006a2554155847702b624e41ca82dd0e0607d40fc80af12ae04b443542dd89fa11dc0ad8602858b0b144a681b712910b160e181b913ed0aee61682aa825b13cc4b0409d8556284c4a781bd13f211dc0ad8133025a04a44dd854b16c6180c5178003006a00b451383950e060aec04e89ae855706140a34263844e28d20c2c185038e07045094185943a06e45154147929e256c0dd894c821f043c0a38892821f137c08781030b221fdc04b81eb1116136c1a184cf14be02ec516411180c2098a087c81b01b6225c35586a9025206143a1824b01de04444478bed011e09b40a3889307c20a2c2d9858117a2043a088c0db112e04445bb8892822306143a183db01de092c0888b2a830b04a406d88970d561aa41fd8c0d028e06145be8893060a223a0a3c0db16ee225a06dc0e30dfe036c3c2883f024e0cc2071c0db005e1e1206dc1471126038c37f87f703d2036c3a1825d107e09c4155887f00960b0c44a855301ca10e44458333011602cc2ba85b5050d0b0e025825d06b2123c14785b30b9a1604100c20102550aae3fb843707e22aec61d889509b6109c44584cf056628b20a3c7f701b61d0c07186ff07ce097421486ab0d520ce421a8b29023a2cac1998345112a21fc447888b07d60aac1c582c3065e20fc13881531036040c1628c4481c7036c3a1825d0fee038c4498187169a2fe4445887f112a0cfc247848b107d038e35486ab0252036c3a1851f0856051c4478bed011e0a042fa831a81b7036c449825501c5036e1fa8427066610ec44a80f70d561aa45a380db0132223c1b187f71116133c2af87bb05ba098414040e381c60bf444743398bfe16e4430825d17ae1f5a198c4790fed0c6e41f874310c2225c12e87f70fae06bc0f081a71442284c50b8c770aad0b4e139812705a50c4e5f381328617039c1d3426387f6098a183c5790b720a3c0598243008a2d02131c263023d0c1612182fd968e09b45c540db82920fd4596409b8b22004c00b80a0813309f41fa85c1087603dc2c883830136026406d861e85e7097418985c685a7094c06c82d285d712c418242e784da0a22172c5770b6d0b8e49d811e85bf04a4606813282cf11940b342a7854e0c6a16ec0671681026e07c809a80e709c403942d9824e29d2079c0f317910b5e247838485ab0bfc06d42d181ee05020f9c08b0f2d07c600486830d2a1a1c348863300861a2208ac1150fa607c43d581f90dad07c60f881f30de50b26367807f0de10aee4a780ab1225020e16d80828573070453b427b8fca1d9c13d87e2856f0bfc1c142b389f2081a158c55318790abe0cc8b5c8083010424b42ad832a057a154c4d3051909f61fa842684eb0a045a340eb84a60f84075828a84cb0eac00780a084bf0a4c2e1425b86160b6415042578446089c50242498496312a095c3e5176103962a98c3e80b70fbc02d812b01c9038e071861e847f04a421481af03b604bc1e18544827f049c079827b027d08a6230847f05ba138424a421788ca05a415085bf0b2901ae01c806b000a0282100c3af07660b8a0fec281102907be214898683cf0f7c21a41e587e610fa0f1c9cd044e2a6a0a2c129028905be0b78c2683b712cc0d841d988360d4421941ad988e) (q (ReplayFast.packedGroup 6 0x4b409ac2710cdd04b60d1866c82031aec35982cb0cf103ae14b85050d650126025804881cf0dcc4db40e39396060410f82231535035628b8429020618c2051c96912f606fc4cd409790ce133c3f9409584b215fa014c46305b600a202ec3d900b901ae1328132809b032c0994049857e0a7c17c87b50b920ca2019c02500661f74335866d0fa21f4c02487cf02061f2c5fd82710fb20d0c16f80eb0e2501263e887d309be08c4137824504ea1c4c0a98b8b01d61f843ed834f01aa04d43eb403b83de150c492403380761f7c01287dd025204cc1bb84c7064600cc5d982ff15161f4c253866b05be039c04787130fb609b41298b8a80770124012804d046201ac3ee87e10fae1f6413a8713048e00ec07783e1174a2f7a035cbfb012e04a4335866d0fbe0dac09980c100560402026c7cf094e10a4081812f0b222fec04280250fba1f84335866d0fbe1f5c3ec85170616153c19b82f90fb624742f985d70d460ca43ea82bd07ee0df448383d08093009402487dd0f9e1f5c1ef8103184620543e985ff04da2e8a024c2310fa209d4389824f0fa609bc0a94025804a01240268bf90fbe01ac0518b3280d72ddc0b381870fc21f2c3e980e302ea1f62026c025009201340968b77012a1f4c2a9842502ce0b3c03583f501ee109c28e83330dca1f843ef866b049a07fc2478bad013218ac1af84c10fb2139426787ca825b00940248b8301470f040fe40958a221f82026c0250f9d01260248765005e05ba024c02500921b943e7876507ea10ec3e98b7702ce1f843ef8511049a07fc5d68b4f0129012601287130dca059c1678b7707ca012c02687630eb603bc1608a010a22158c096855301ca234446780490ebd0136035804d01ca028c36e89b2809b059c5bb804c80d72ddc0b38553009b1f843e786e50e260bd43ef40258fa619ac336816f0f9600943b2810302aa16440b3826d010a0b3c3e8804d00d60fd413e809908760ccc1af87df04aa1f64247848a80d71f2c37281e902ce0b3c389804b05861f7c2a980e500d6246a026c16717f2061c3ef87d903d6123c0b08324804b1f2c012871304ba062402686e4804b10ac03f87d70f96009413e81490dca0dcc1af81e902d61f620c4c0ed17890616025848f06b22eb4315862d0b9e16141004175857e0cd40f584cf18ea1584193416f96ee1f820b6c2710fa1059e3ea816707e22d3461d8abb084e1f643e986e503fe137c0b5c7cb09d6081c0b08a2c82cf10dc3ef4161899e1f7a0a3c2530c4104ae0448341057e03b4210812a825b1d843b1848f0eb904265b5816e81ab30c43ef40b38046059a045c04b057e022c1a080b317a60cb2065c03305690326077812a815f0f6c1694049857e15ea01dc0d101b20e9c3ed4035809200d40e08949007600d40e0861d12a900ee01a81c10092252401d80350382256401a81c1096e0abc0a3403b806a07040dd804900760b6c4a4894f13ca242201dc035038206ec4a780c9006a03540e0803b02ba27940af80031212110c0b8894b00a305fc057403b853a12dc01d832304060ddc102403b8352070425581bb029a042410182050076252c23f81cf03a224dc05b8909004605fc028403b8212254c065893703ae257424184ed007605c2065c489053a05b405b80bb046e2424177895701962542084c1cd03aa074c4a5895d0f6624da065c1890f5d032601a81c1009203240118949019607040cb8908819707040dd894e8193012401a81bb038203244a7894908fe032a064c035038206ec4a780c9006a070406580d5809200d40e089488197062c4a540c982e6032c0578035038206ec02480c8819705cc01a81c1095606ec0a680490352073c0e881cd00a20326484894f032e2522028c469052600dc06486050c0e182427d84410ab216fc2b4891f070e096c0b382a300a2013c07782130a2612e418483db01aa02c42b785750bae032c1958405052a0eda064c03708d20a4c24b8495045212e40b3825f0b7a171428684fb0ab215ac48f8051009e03bc109824f016208cc2d28572815f11fc16d802308d2085c0b484b9122d00a60148b6e806b01244fb80350c3a286201ac4b7009227dc064810902c20654488829d006a287c09680af12990586084804913ee05841578a1a82c301244fb84670192244402489f702c228644dc894d02ea16f427d815d000e2d9c0af8a1f088e04b41138a15043208c411a8a0902c700dc23f817f02d504b616e89b8821312dc15540c9896e032415540d3805a0572064c04913ca27da024c1bf0392253201acb67172a14a40b9801f006a00b40248185025a0abc0c5819501a628744e18a570636298c6158a0f029a01c4149847f006e01442b284fb0ab2247c064823102ca28d2069c1c11372286450d8a1714120b6c0ba8109006e17142b58050809305cc49c814712b6255448482af0316065423489591296254416d847f006e042402885670ad616fc2f682a109721252020c4250aad00060008049037a0102000c001013a034c4f2812d9232070448840d38002027423b80d30a92246a069c02d02c501264fb81c10091011e0668b53026500060008047038206f4024ca030a92281a023c00113ee01060e48a1d0a922882000c041008e0aec605809d015e000423b82ad0a96152415785368003070428f8c0b0042011452b800108f6) (ReplayFast.packedGroup 6 0xa5637a8857069a217a13ac2750d81085610a81bf037a269a147cad1130207245404215954e07044b7405f8046017a067c0cf042900360068c32815700dc14a408380060a3a037c06f0156020a14bc6370b2103fe07f8240852b0084027428f888605c2041c461061a020a143c25500ed018e03f806284ff04944254201824e080213dc72b00fe1cd213ac6cb00fe1b1a132c70900fe1bfa12fc739082d096e0da831e849f040c0db424d806a29a2125c035138509264b682251321062625c8188848f0bec15342378f1e07dc3b2416d82da1f2a119c1f503ee1c1a0f3c1e703d31c1c0f48800845309345a88c7884330bfc32240b1868e123c05842178aa61e3a02fc46500bd084e0bf8228804f0c34013407d804201f201fc359007d077608381dc84071c9c139870c82c318740b041fb85f207ea100c2730b05079e0ff81e683f70cd45c741e183c207a42b841e18dca078437341f396be0c8a0f5c243050d079e0f586e683c732142da41d786be2fba058c2bf016107561d8858c83a7317445140b183da07ca000c001016107463d8862a839f133c40140f787ea03dc08d41cd838224ba0b5c9db15ca089c56c40a382d62b1405181bd153106ee1178adc8327259c54381c7152505de01a8a1c80a705dc0298a030386256a0bbc9f90326253a04fc09f02ed06de0d7807500f205020c7c02d031e05720cbc22d133d056e0ad84470199060e0d881af088a2d92064c19703062d8a062c0c9018905de0bb81b703920ae20dbc965037e25da0d1c8e7038e235a0c0c1811311068611088d883330664115822d13a506664f5822f1539065e2228447174206ca0c4c2f900a906064d081c512d505f61af843882f304a45f64177813e2a3455c81bd1315031e21e854480af015c063827904fe1dc2063c0c70ed905be0b7817714fa07044b54177839206fc4be416f93422a7c0de8ac882d7028c0e081c914f5059e495860b0601044e2d18112804f11a401382a082a71fd413b8782826b1bec44080890f0504b60d08204821f00d44ad8a1d037a280a079c23907a103be05d8b4a81cf0e3c1c8821a81bb0ee41dd40c98db2240c0dc8ac4818b1b64571409f813e070c0e381b914fd027e04f896d036e25fa04fc1bb038a258a04dc1c3038e2392043c06310c101a61c5841680c7036c44b405f85b60a8a02bc0f104f500fe1f1803e80ab10745a24053838a071c4a4404998522bd201dc941128a088449f401b806a28aa005c00b0d01005e14b829b06ea0c72005c00b013e00ec34b80170d7614f403f80da802f00ec00586550d760fc45c1853f03dd002e215800b00c61af4357845508a213642ab817914dd002e04f803b0d2e1abc00580170036014c32189bd07be0d1421a85ff0cc601a42dc8087009209cc32a40538c8e1abc34b803b013e002c00b801b04ba0f7c14b829b00be190c06d8bdf0bfe16e433782711769006e14b817718a62a2c1ef864701b6198c5ef85f30bfe02942dc8b930caa040c40a826d018a19ba00bc03b086e1aea005c09f00761a5c0058017086e26f40bb86770bd2197431f81fb013603cc32840178d762d34029400b813e00ec34b86af00aa19e414b829b0016005c1a2833700be18f200bc26f049a14441ef84350be617dc2d085ef0b0231e432380ef01ba0922005c24d0a220f7c14b800b00360a6400b801315160df403985b30b6e17bc5cc852b16562f7c24480570d4101ce1378b3080ab027c01d86970d5e0a5c0be89bd02ee015403985b717322cac0f383450e0501ce126826f051e190c034c1fb0cc5015614b817d0016006c00b80130cea195c31d8419068a07ec21985ff0b72012404382730c95014e14b800b0532004c1f8805506f201a2024c12901ee2d1c0a0826d010a0c1a01dc0630d7e00ec0a98697009200ec06486bd0c8e0974029869e807700ec024807300c61a641c082970aae1b7c58c40738d661a7c34b8049013e032420c86bd091e249425b842d03d601ca064c03b0d7501ce0fb86648077012434b80730076027e03186be80771af403184a1007604b404d869f0c8619e432381ff04de0b0a01dc1ef08aa112401d84c9004a043c34f84b9091e14fc590407380921af403186bf0caa012403184a10d3e00bc35780170026027c24789b10112190a024c69700e61a7c5fc855301ce01240a486468093018c3578049019209740b383350269059e31e812b0c9d04d6215813500fe18e209ac2bf026a1952064c2bf0d4e19043298335026901261f280630d5e04b45c1843918ca0f041998591010a0324353864100921ac2064c2bf01920ca417c86aa819309742ec85810c86032433c40738d3e1aec357833d07ba1a5c33684350bfe16e4039866e80d301a41764161874a2e544954055852e0a641f8837900a904d609380ed058d0406093847281c7038c4e58221044a078a04dc0f7013503ae14d838d01ab04c420b40638d2e2ddc35d81350caa04d406a812704e610ac14b8459003603ac28281010a2e086c031866304a22e2a06ac0d50c8d054e14b817c826b03543238429116e09d2096c1030135024e1f9855501250356092829705321954075850507b62ddc35d8b2b0bee17fc2c085b9025a1af42a7813502a6126c1fb82f101aa011433c80ef0496044a0a9c29702a6190c54586df14b5054e2e8866c825b))) (q (q (ReplayFast.packedGroup 6 0x2dc213809f02660efc0a7802d01a6063c0ad819b01fd0036094800d00260c4a006c12906260034001801100720a5a03bc1f706a6020414682e5016901a61a38b7a80af07441d6404d828a02e414d401d8aa2015c0268243003a154c43a85fd023603ba02bc057169a0134121801d0aa610942a385490a7e15443e9806900ee0e2c63d80c30602059c39b81310886030425784b901b901de5a68243012e047c1b48187014e03c408a84b9005e11d403b886d01961a9208fc243012e109439b80c1097211d446581310756105c17580dc8183096442f409781820412034c01d0fa6152402b855306ea0c8c5f7825b0c3a136c04b806881bb025c53440578aa2047c0268243003a154c2a4853f00ae030406e40578486015c08d80dd84b21cda02bc7d30486015c07a828301b903be0778732823f007443c411b87ea308208cc09710ed03d607a871e822b09643bd40ef84b221d2060c3f51809029e39a802f0e15013600e855310ee15440264069842a0a3a026c06901de00742a985490a7e0094026818703de04a409980a704ce093c26d80970499029e5a68c0d0d5a07c2026c025009a099c0818207036e0aaa026cb47009a0a02034c01d0a92154403480a70aa2007421582bb01f9029e082842b01fa17941ba831f05fe030460d8b49014d041621586ad01fb0a7443c40698aa6081c03440f984ae28dc11789fa81ef06d40d98321088a305a034c0250a7e15242a3842501ee0c040b0813100d2027a07bc549004a00742a880f90c3a1bdc63484b901ee04cc2098321010d03de0128549003a154407785530a7e03dc02680f9164e0eac0d982aa81f3014c012404d884a0fd407d826102360454105813108ce013207bc2670506015c1fa80f7166603c425c8a4e81ef1bdc103828300ae28944a980ad122903be0778129084a152429f82a7004903be14280ee81e3217c017877681df03bc40a8155003a20c440b80cf041a1fcc13c8af680d306d403440dd884a0fd406e827c81df0074418877d18fe28e2075c1f3014502c639680b10e29034637682010da50176138876a80ab163c3a3403d8e0e00f43a9401d803a0fd42a9827d0a8e152429f8551004a015407b8c05168e302403a828104c2119c077809e80ab2eec07081f700ba1ab45a6808709720154021c0430f210156356808704fa0da45a68333005e22944278889113a1074139829f05f20c3c02a85d501a216e40f5811880bb2eec07081f707ea01743c8878b07b2140407580fb0236047c130875708ce082c0ac8a9081d703c4114876e80bb2eec1fa805d01f6046c08f826108ce082c029405d81c207dc13e833307ea1094078828301ba090c14485af0b6602942f7805d0246213a02ec0a501e210ac03f80db0a7a075c02e80eb0a2204fc5d6813481d71ba4082881c80bb202402e884481c322a43c7884d06f6228a06ec119023e038409880eb07860f3407c8417036a05bc0a7861d022e0b8c18182f1056d013604f81b5082e235447681c9115d007600e8553009a152429f8551004a03f445481f702a6094c42780dd051209b41378155104903765a68889030e227419f85af0bae037444b81cf0a4503760948b3306ea037414c82f7010a2e3a0bac425054e099c134824f021e065400d415384a607dc0948425057103f62a98551011e03ce0fb8551013b1e44100884e811f09fc3c6404d803a15443aa401d854a147c2a984250a8e152429f802502a604a40f7804d003a097404e8b4d094e061c06d80fd07160fa40bc816100d2059c0da84430896028c166808f04ce08ec07940fd8972061c5a6825d03ee147c21280fd02aa09b414485b10bba069c44c87fb02ea220a0d3c3e717f903f6094826703fa30ac47d80fd01d2105c01881b50145027604e801d809a07bc094851f084a036c25c8255034e2d34253801d03cd069e0fb8129084a069c06f816100d206d410441a7840e2bc206fc5010e9901360f781290a3e10943a9825d05862d34253804d003b05e40b0830100d2059c06f81b508960074051808f025e08e4133404d912a2d34094804d058a093c42688a3110e2004280829f034e2b2a162c8230ffe228a161c753013b097428f842501390826103809e813b04a41538267020606dc103809c82a7154c29f85490a8e10941608b4d005e095416281f701b612e4161838b07d214540b0816706661114063828502de054c24782090c32139a161c4b90585010e3c580430f050b1601782168583152421582c101b601fc25c86d50102256a161ca6b0a021e2a160c42b112a01fc10b42bf92421e2a156c50101b20bca152c553007e00920f3c2550ea61d34393873b03ee1404247838504da080c13781550e4100fe28f8255057614fc2a48547084a0afc152803f02520a9c1338103040e079c156403f87ce0aec29e80af03ea0a442d985ef0b9a16041608c87042e1e2c3c18501007d02be36a86ef015e1c0a160c773028e2112100c0ed04010afe3a9874d03ee14041528207145d0af612a850105ad0aee29f8547084a0fa45cd8301084e0c5c098806885730a9c1338103056b081c156c1b700350a9e52088c30a8a00d2152c3750646096c30e810e8543096409541fb8bb607ea14ec77d00fe218213dc27b0e15073648581cd124d0a6e40a83c1084d0a6631a842682270f9c12e80ed0225) (ReplayFast.packedGroup 6 0x3c3ec401b83c20aa2007c4c7001d006601287dc802f100c200826a8027146c22780cd048100461158a70801f0d74123400d926a24cc1ca890e8017071c04b4009806a29b2000cb770012002c006814900022d345d78c5f18ca10e41998025010e1d54452889d111222a406c818880030004384800d8002002c004800d001e2d345d78c65005e021c021878e801f0524215827505923194057400d8012002c21c8b8302520f041f483f1028202140068baf18be02ec11f8025010e136c004800f0232002426d800f03a605240f3801103ee28c2008c89b110e07ec0d3400f95e626ac0dc8ad4801b00245c183c10252050c136800b07d205240008703010e1b3437b8255034e179c2dc81e105110006004814900123194000800d0e6a002461d8857009602a4005829510be21b41ed829f01b204e42f185e70b9e158c17083b3021900360008009001a30ec394800f18ca1cba007c00b0e560d341ec829f0fa614040408311062a1cb425c80e50e6500360008009001e31940ee892101521de45c183f1001a3184429400f8016021a000c00f0eaa003c0058009004a07d404e82530001003e0058009001e009406d808108722e0c19983d307d20fc406f874d03ce06b418883670e8d00060fa8b8300020f042ba88150b6a0b9a007c02503ea097400580090856018c14885b50aea0004632800b057e036a000c0a908722e0c19983c10b22021403a8000801700240a4800918ae002c37b80091756002c004800f0d9600943618011007a1c0c280833b0d81004612a84dd0d8a10e45c1812906e60f041f481430d921c0c136848f0395003e005800f004a0ac400881f701a21b5404686ee8023023c3688c870dd5003e0058009084a10e45c1812906e60ee41e085910e0e005c03a8207004a07dc00d400b80122eac00484dd0016003c3948735002210e41af80b0801f0044005800f004a0074386801900261c8a00ec025002207fc26f8009084a10e45c1812907720f0400b82b4803307fc044820305b21c9a008c00b00120042009c1f500a9004621c83730ea5002e0048bab001205f4005801100261df400e88788027002426e885707ce00f40154011801200fc00580190022012c26f87d3040e004a008c0090016137442c400b80122eac02280390032002c007804d0f0e00443b4404d81da094c02583e517b6174a005c04b07ca09740054045807200640ff800909ba0a1c2e985b30bde160401e8045040220dc41a83e7028d01163c082ad0efd00f60048c64807300245c183c1025205041f4843906be01aa015c77510ae214442980ed0a02025412c80d908062f3c59a84728033002401581e506be024c00c84dd0f1e21dc44380b7113500ae00c82b100121374454878f10ee00f40f48112803b0a844334019801210e45c183c1025205041dc8425004a01d401a8a6d002f0c64262401383f224b2008c1ed099e022a007c00902f9002e1ac85d3030a123c0ea85b280131544005801d0072002439b80990209002e2a880390016003c215805901f9002e2a8800f001200e4215800b04f5003e0048039001e1ab459983f30022029a007c5510aa6002401c800f0e6e0fd413e837f06da21e443b87d30dee216443381f9091e1e8c3f9400f8072002400e800f00b21df2007c03f0e150026004800f00721544215801101f9003e01c85510012041c215800b01f900260838039003a01145a68b330c5e0dd400b8009077e0fcc01582191892152419180f7001e03a43e9861d00da0064009809f048603d40c880fe808b154c0838039003a011401f85490fa6075c43b877d0dee07e4418886702022d54034403f8a7a003201cc551003a00e401f804d00ae09f403080bd0a92014c01240578eaa00bc386404d802200e2004c1330012104c0018644807f1544026803f01721e42026c551025200fc00e85530072015c08385490a7e094c3f081f702e900fe00e85530072015c12e804d005e147c0838b4d0f06123c3b282370a5a00fc2da80870982162a02bc0570aa222a202bc02f042e013612e804502520134136828b0b6616045f9810a8073154c00e8045085602841fa827d0666032c06985470a9215440128bbb0466015c043803906c6010c03f884f04e601dc1324039810e12e41198333008a0e0c03380c10072030a02bc53d06fe015c01c8a0d0e121c0c15e86fa8073037401c8089113a210444c82550a02069206ec13d04e601a4427857504aa16d45eb40578f061e243c8878b04aa0f8c247850100ad034e06580a10aa6151c2a88bbb01c1032e02c80a081831b9410580d301821b6a061c7650416034c3ab80c182b22a32050c5510016154c01280c1014200fc16040c18ea622a44268c870f1d02860798754801700740068abb0016151c050861e8173049442740b784a604aa047c08f0ea1002609984130dc20024322409984fa02e4604405381a6014a02cc553040e302403a853f03de152400e8129004a04cc04f814f01a601640338098814300ac00683f11576109c1748b9b01d2003c1d5801901420a5a05ac8bd11e6088c470409783922a2202cc02b029e034c04b805905a9025e30e8c2d064100e60ff81e30519004e5a6801d06ea306c191825b02661874075800f0d36067c04f4011804a15240c3800b003a0134094823f0502040c2c8812f0172)) (q (ReplayFast.packedGroup 6 0x6dc14280170169004e0988013035e0a1400b83c5003622d447081c91201006e2a5854102de01ec06a4019800231bc23380268017119402840018002003a002c19508cd00060008005030600d2002c00b000214fc2a38035117e2304002801900cd004e03a842905a20072005c5490a8e006c00981570015004e2a38001003607240098025003222ec11288b2804b151c00081c90036004c025806c8037006c02384530361006e00081bf0a9205da009c8b1044a22e2005c979044a002a000c0010a92151c53588cd1196280c11789c30032043a000c5490a8e000430e801302e6298c5358a5700e600bc520819503360634507891912b6006c012402f94d608b411089c302b628d2012c2db00a202ac280806b0acd008e01182db006e08f40b1401b9456256c05689188027057c22384670792011c2a485470496098c5354005836a00ba000c00f0002004c02a82af000a045c01d8063038e152402940138a92151c01280130002038c01f8039006601c400d4025800225e401284f70a8e002c110812d0145004e0008013007e0104298805900b600660988018808300fc27b81310082151c29f80650a8900fe27b812c802700042a380390a7e06d401f400b808601140de81c915a500062a380010026002c27b85570a6a0abc073806f00d201b2037c00b001e0abc0098549050a005c0b7400b80161524155800e8017003c2a4801301920a1400b800a802710a4094801300ee039c00cc53f0a89004e03785350a5e14cc21484f701ce00641e88207094e07f430f8bfb0026127c10240778a92009408b861e80df04a421485490002155c29f84f701ce105c0da8025022e04ca034c285002e238c47c822b1209018e037816a8077018c01d405b80d2016c47840718326089c30d81c7139d01be037822d043e2b72037c9dd04422762031c0631326087c4ce4063845a089c4c740618462058a02ac19d16b9001e11a818d000d009e013802080a30b6c23f8077092d013e2de847f02fe13ec48f4045930606fc4d4403f807e0112017c055018d009e02e81c1164a2c0c11389f480432af44eb822715ad000e0518063018a000c4f281cc8007000c03080c50146008401381c11556062c0af844302a201bc4da402792e6062c0af808302b90086001806100460a4c23080a3029611fc01b80510042058c118802712f612ac0d48b5900fe263a013c00300c200dc0bf82db004603140e0802700ee1714109856b1582013c01780a90565018605180610382187455f4061814618744cb40218b3217b42ca85bf05b602cc25c8060800703140518ac51336053403889e50c3a073458382db00420a4c2328003161e2d9c5ca81730316279c55980370102165403e85bf01ae017a040c03708fe05340b18169046206ac0b28af900ff083c108855c80071874583846509fa01fc233815f02ba279c0298443000600a400385bd046213ec0b18171156501fe16d8293029a05cc0c58ab308fe01dc24b850109fe017c2de84fb088206ac0b4407785b6181c30485bf0ad202cc04080aa80e711942318461163501b60da81db16e606ba003c15d02be001c5b8406b8b7e017a002c54b0a5200140d782aa80d301a4115821d11ed01a6475822111b5016e47f822511bd006608180ce802f006400b805a8037006c03489d9044a2772034c2230375019e07c87c913890196073805880c72b0c58581c11331004e084801305990186230847f02fe125202ec995128e089c4d6404d93be2b7c1138af480170604005804c807b05ec0ed854c807300f401c403380662a4202dcc7f0ef9016602c88dd11fa0894477405980b206844744059843a08ac47a4011948e00445034057935a268c1ca894680ab039c12f405380a6015457c8227161d0156029822d043e2c02029c9f313c608844f3404d953e06040e18aea806700cc0e48af1038600ca025c40d0265011606a81a31159010e5418aa9038225c201fc8d5013622aa01ec1c303922bc41128ada807300cc1248225038a2612019c9a9038a2632017cac7162207044cf402b9442281c0de8960804b027c007401d836a076c27181ae80372a1c5478227139100663f5877304ee20c200bc27300b9003e3e987d1002e006c3ac8017003a003c07d801902421f6c1ea841917160aa412887930222078200dc019001e04843ed83d508322d1c13680330035007600c800f002e04843ed8025168e09b400e40258fa2003c00b81210fb60064017801d971609143e740178fa2003c00c801d005600940178b8b05161f6c2d78bbb014a13f400b8c0306761f3200bc02b003a1f4400c80170ec500be13782730eb500ae00e87d10eb2003c07d801d003200ac01c8255005e2e2c324866d00b61f6a01cc00f005603ec00e87d10032199c334876300b61f6c20c83d516562e2c15485f304a2077c05287930276018404280be805700743e8802b0ec61b8c09384790f9500ae3e8800f003209545c587db177613f419d8764803b003c5a3826d00661f843728b31170e0072012c255048a1f3200bc0170eb5003e01280190e260f84218841b16561f6c21a87d30fa21f5c092876500661b94032800e804b1f4c38982530bfe16e40b6828a802f0f7c1378073041a16bc2db85a91732005c218401d80322cac0ec811d0fb61f5c22e87d4801f04741a287df0faa) (ReplayFast.packedGroup 4 0x3c0098001000a000c0008a70800b152c0044003800200140078007001a000c005822d15ce06e44cf400b8002001c4ef81b90035000e0008199000e002c001822d13ea070400d4003855e004c001400b80020664157861d09fa0084637801b02e6062c0058931156a27ac5848b13161a089c02f8afd0b7a2d6427d8060801713f40108001045a0074012890f13aa1484005400d801e001427e8001004e0042003c01300022b1c116822b0442275c542815b157900160078001000a004c015400589fa004c002819501220062002c00500aa187427e80210026000400a801716b20244003801f046205cc014802d005e008c235800d159e06e457740238042004c0008929037224b2006c2db0046058c00685950b7e0a8a017c01300022ab40dc8ab0805b004c0008acd03722bb2014c90d128e268c4d28975009e00a2002c031000a005a013c0130002278400440158026000400a40218042004c000802b001d00960008b23045a27c2010c9e5005a003c00bcc2d002d00760008b1d045a27ba00dc001032e251a00bc01305550056010805d03720132006c049001a02b402b4013801e05ec000803d0306004c2a081b5035e01e400b8015082d005e2148137050a0f1200ac1af002a06c4229821b0786)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16349 : (runProg 6 (evenMask 217) (s16349,get4 s16349 0) p16349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s16349 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1246,(R (R Z7302 u16 16) u80 80),Z1246,Z1246⟩,(R u45 Z2300 45),Z3765⟩,⟨⟨Z263,(R (R Z5801 u63 63) u127 127),Z263,Z263⟩,⟨(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),Z7420,(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127)⟩,(R u49 Z2588 49),(R (R (R Z4552 u63 63) u93 93) u127 127)⟩,⟨⟨(R u107 Z556 107),Z6614,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1930 109),Z7728,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u26 Z2962 26),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z1001,(R Z6968 u70 70),Z1001,Z1001⟩,Z2096,Z3434,Z5282⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5701 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1311 26),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3854⟩,⟨⟨(R Z349 u87 87),(R (R Z5856 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1754,(R Z7467 u64 64),Z1754,Z1754⟩,Z2675,Z4626⟩,⟨⟨(R Z617 u80 80),Z6788,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7845 u64 64),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z3067,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1033,(R Z7012 u70 70),Z1033,Z1033⟩,Z2201,Z3572,(R (R (R Z5372 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5737 u63 63) u93 93) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R (R Z7358 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2505 49),Z4040⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z6236 u16 16) u80 80),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1807,Z7591,Z1807,Z1807⟩,(R u126 Z2762 126),Z4734⟩,⟨⟨(R Z772 u80 80),(R Z6907 u70 70),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2056,(R u126 (R u94 Z3191 94) 126),Z5033⟩,⟨⟨Z1105,(R (R Z7181 u16 16) u80 80),Z1105,Z1105⟩,(R u107 Z2230 107),Z3635,(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,(R (R (R Z5767 u63 63) u96 96) u127 127),Z184,Z184⟩,⟨Z1447,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1447,Z1447⟩,(R u49 Z2523 49),Z4300⟩,⟨⟨(R u78 Z496 78),Z6318,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1859,Z7647,Z1859,Z1859⟩,Z2852,(R Z4809 u86 86)⟩,⟨⟨(R Z932 u86 86),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2079,Z3337,(R Z5218 u86 86)⟩,⟨⟨Z1203,Z7238,Z1203,Z1203⟩,(R u43 Z2249 43),Z3708,(R (R (R Z5507 u63 63) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5662 u63 63) u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R Z7307 u16 16) u80 80),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,(R u45 Z2310 45),Z3799⟩,⟨⟨Z309,(R (R Z5815 u63 63) u127 127),Z309,Z309⟩,⟨(R (R Z1647 u30 30) u64 64),Z7426,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2628,(R Z4566 u96 96)⟩,⟨⟨Z579,(R (R (R Z6715 u16 16) u70 70) u80 80),Z579,Z579⟩,⟨Z1949,(R Z7753 u64 64),Z1949,Z1949⟩,(R Z2996 u90 90),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z1009,(R Z6974 u70 70),Z1009,Z1009⟩,(R u45 (R u43 Z2115 43) 45),Z3460,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5709 u93 93) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1321 26),(R (R Z7338 u16 16) u80 80),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3861⟩,⟨⟨Z353,(R (R Z5870 u63 63) u127 127),Z353,Z353⟩,⟨Z1769,Z7484,Z1769,Z1769⟩,(R u49 Z2682 49),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z6817 u64 64),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z2018,Z3076,(R Z5012 u96 96)⟩,⟨⟨Z1045,(R Z7032 u70 70),Z1045,Z1045⟩,(R Z2206 u110 110),Z3589,(R Z5377 u96 96)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5746 u63 63) u93 93) u127 127),Z158,Z158⟩,⟨(R u26 Z1417 26),(R (R Z7370 u16 16) u80 80),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u113 Z2509 113),(R Z4194 u86 86)⟩,⟨⟨(R u1 Z414 1),(R (R Z6264 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1827 107),Z7608,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2783 u86 86),Z4747⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2060,(R u126 (R u94 Z3199 94) 126),Z5042⟩,⟨⟨Z1114,Z7190,Z1114,Z1114⟩,(R u107 Z2237 107),Z3652,(R (R Z5424 u86 86) u87 87)⟩⟩,⟨⟨⟨Z188,(R Z5774 u96 96),Z188,Z188⟩,⟨(R (R Z1465 u90 90) u96 96),(R (R Z7392 u16 16) u80 80),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,(R u49 Z2528 49),(R Z4360 u86 86)⟩,⟨⟨(R Z509 u90 90),Z6342,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1876,Z7661,Z1876,Z1876⟩,Z2871,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z959,(R Z6936 u70 70),Z959,Z959⟩,Z2084,Z3357,(R Z5232 u87 87)⟩,⟨⟨Z1209,Z7255,Z1209,Z1209⟩,(R u107 Z2269 107),Z3716,(R (R Z5537 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5667 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1258 26),(R (R Z7318 u16 16) u80 80),(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u109 Z2325 109),Z3813⟩,⟨⟨Z330,Z5828,Z330,Z330⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7434,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2646,(R Z4574 u96 96)⟩,⟨⟨Z589,(R (R Z6766 u16 16) u80 80),Z589,Z589⟩,⟨Z1965,(R Z7765 u64 64),Z1965,Z1965⟩,(R u43 Z3009 43),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1021,(R Z6988 u70 70),Z1021,Z1021⟩,(R u109 (R u107 Z2141 107) 109),Z3491,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5716 u63 63) u93 93) u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R (R Z2458 u16 16) u64 64),Z3866⟩,⟨⟨(R Z377 u16 16),(R Z6058 u70 70),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1775,(R Z7511 u64 64),Z1775,Z1775⟩,(R u113 Z2719 113),Z4684⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z6847 u64 64),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,Z2044,Z3089,(R Z5016 u96 96)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z7063 u16 16) u80 80),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,(R u43 Z2222 43),Z3615,Z5384⟩⟩,⟨⟨⟨Z165,(R Z5754 u96 96),Z165,Z165⟩,⟨(R u26 Z1424 26),(R (R Z7374 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u113 Z2513 113),Z4236⟩,⟨⟨Z459,(R (R (R Z6291 u16 16) u64 64) u80 80),Z459,Z459⟩,⟨Z1840,Z7627,Z1840,Z1840⟩,(R Z2808 u63 63),Z4780⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2064,(R u126 Z3302 126),Z5051⟩,⟨⟨Z1161,Z7200,Z1161,Z1161⟩,(R u107 Z2241 107),Z3672,(R (R (R (R Z5463 u63 63) u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5779 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1574,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1574,Z1574⟩,(R u113 Z2552 113),(R Z4470 u93 93)⟩,⟨⟨(R u43 Z530 43),Z6496,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1887,Z7683,Z1887,Z1887⟩,Z2879,(R Z4860 u96 96)⟩,⟨⟨(R Z985 u87 87),(R Z6944 u70 70),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2088,Z3393,(R (R Z5258 u93 93) u96 96)⟩,⟨⟨Z1213,(R Z7286 u64 64),Z1213,Z1213⟩,(R u107 Z2273 107),Z3756,(R (R Z5546 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5679 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1304 u90 90),(R (R Z7325 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2330 45),Z3828⟩,⟨⟨Z341,(R (R Z5842 u63 63) u127 127),Z341,Z341⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7449,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2660,Z4592⟩,⟨⟨(R Z612 u80 80),(R (R Z6775 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1972,(R Z7822 u64 64),Z1972,Z1972⟩,(R u107 Z3041 107),(R Z4974 u87 87)⟩,⟨⟨Z1028,(R Z6996 u70 70),Z1028,Z1028⟩,Z2177,Z3506,(R (R Z5363 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5724 u63 63) u93 93) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R (R Z7354 u16 16) u80 80),Z1392,Z1392⟩,(R (R Z2483 u80 80) u110 110),Z3984⟩,⟨⟨Z386,(R Z6094 u70 70),Z386,Z386⟩,⟨Z1781,Z7574,Z1781,Z1781⟩,Z2750,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6901 u16 16) u70 70) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2052,Z3102,Z5026⟩,⟨⟨Z1098,(R (R Z7175 u16 16) u80 80),Z1098,Z1098⟩,(R u107 Z2226 107),Z3619,Z5393⟩⟩,⟨⟨⟨Z175,(R (R (R Z5760 u63 63) u96 96) u127 127),Z175,Z175⟩,⟨(R u26 Z1429 26),(R (R Z7381 u16 16) u80 80),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u113 Z2518 113),(R Z4274 u96 96)⟩,⟨⟨(R u26 Z475 26),Z6306,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1850,Z7633,Z1850,Z1850⟩,(R Z2834 u127 127),Z4795⟩,⟨⟨(R u26 Z894 26),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u26 Z894 26),(R u26 Z894 26)⟩,Z2068,Z3317,(R (R Z5208 u86 86) u87 87)⟩,⟨⟨Z1169,Z7227,Z1169,Z1169⟩,(R u43 Z2245 43),Z3683,(R (R (R Z5493 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5787 u63 63) u96 96) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1583,Z7412,Z1583,Z1583⟩,(R u113 Z2556 113),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u107 Z547 107),Z6540,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u45 Z1892 45),Z7693,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2886,Z4873⟩,⟨⟨Z993,(R Z6960 u70 70),Z993,Z993⟩,Z2092,Z3399,(R Z5271 u96 96)⟩,⟨⟨Z1217,(R (R Z7295 u16 16) u80 80),Z1217,Z1217⟩,(R u107 Z2277 107),Z3761,(R (R (R Z5571 u63 63) u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z7303 u16 16) u80 80),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,(R u45 Z2301 45),Z3773⟩,⟨⟨(R Z269 u14 14),(R (R Z5806 u63 63) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z7421,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,(R u113 Z2614 113),(R Z4554 u96 96)⟩,⟨⟨(R u107 Z557 107),Z6616,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u109 Z1931 109),(R Z7729 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2978 126),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z1002,(R Z6969 u70 70),Z1002,Z1002⟩,Z2098,Z3436,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5704 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1315 26),(R (R Z7333 u16 16) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3858⟩,⟨⟨(R Z350 u87 87),(R (R Z5859 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1755,Z7481,Z1755,Z1755⟩,Z2676,Z4628⟩,⟨⟨Z618,Z6794,Z618,Z618⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7848 u64 64),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R Z3073 u64 64),(R Z5005 u93 93)⟩,⟨⟨Z1035,(R (R Z7021 u64 64) u70 70),Z1035,Z1035⟩,(R Z2202 u110 110),Z3574,(R Z5373 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5739 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R (R Z7359 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2506 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z6254 u16 16) u80 80),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u107 Z1815 107),Z7592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2771 126),(R Z4740 u93 93)⟩,⟨⟨(R Z773 u80 80),(R Z6913 u70 70),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2057,(R u126 (R u94 Z3193 94) 126),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1107,(R (R Z7184 u16 16) u80 80),Z1107,Z1107⟩,(R u107 Z2234 107),Z3639,Z5408⟩⟩,⟨⟨⟨Z185,(R Z5768 u96 96),Z185,Z185⟩,⟨Z1459,(R (R Z7388 u16 16) u80 80),Z1459,Z1459⟩,(R u49 Z2524 49),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u78 Z498 78),Z6320,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1862,Z7648,Z1862,Z1862⟩,(R Z2864 u64 64),(R Z4810 u86 86)⟩,⟨⟨(R Z933 u90 90),(R Z6933 u70 70),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2080,Z3339,(R Z5219 u86 86)⟩,⟨⟨Z1205,Z7244,Z1205,Z1205⟩,(R u43 Z2250 43),Z3712,(R (R Z5522 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5664 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R Z7312 u16 16) u80 80),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,(R u109 Z2319 109),Z3800⟩,⟨⟨Z310,(R (R Z5822 u63 63) u127 127),Z310,Z310⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7429,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2633,(R Z4568 u96 96)⟩,⟨⟨(R Z586 u16 16),(R Z6721 u70 70),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1955,Z7759,Z1955,Z1955⟩,Z2999,(R Z4927 u96 96)⟩,⟨⟨Z1016,(R Z6978 u70 70),Z1016,Z1016⟩,(R u109 (R u107 Z2129 107) 109),Z3463,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5711 u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1322 26),(R (R Z7339 u16 16) u80 80),(R u26 Z1322 26),(R u26 Z1322 26)⟩,Z2435,Z3862⟩,⟨⟨Z354,(R Z6042 u70 70),Z354,Z354⟩,⟨Z1771,Z7491,Z1771,Z1771⟩,(R u49 Z2688 49),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6824,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2020,(R Z3077 u64 64),(R Z5013 u96 96)⟩,⟨⟨Z1046,(R (R Z7035 u64 64) u70 70),Z1046,Z1046⟩,(R u43 Z2211 43),Z3591,(R Z5378 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z5747 u93 93),Z159,Z159⟩,⟨Z1419,(R (R Z7371 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2510 113),Z4206⟩,⟨⟨Z429,(R (R Z6278 u16 16) u80 80),Z429,Z429⟩,⟨(R u107 Z1828 107),Z7616,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2787,Z4748⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2061,(R u126 (R u94 Z3202 94) 126),Z5044⟩,⟨⟨Z1155,Z7191,Z1155,Z1155⟩,(R u107 Z2238 107),Z3653,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127)⟩⟩,⟨⟨⟨Z189,(R Z5775 u96 96),Z189,Z189⟩,⟨(R Z1489 u30 30),(R (R Z7393 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2530 49),(R (R (R Z4366 u63 63) u86 86) u127 127)⟩,⟨⟨Z512,Z6344,Z512,Z512⟩,⟨Z1884,Z7663,Z1884,Z1884⟩,Z2874,(R Z4855 u93 93)⟩,⟨⟨Z960,(R Z6938 u70 70),Z960,Z960⟩,Z2085,Z3359,(R (R (R Z5234 u63 63) u87 87) u127 127)⟩,⟨⟨Z1210,(R Z7256 u64 64),Z1210,Z1210⟩,(R u107 Z2270 107),Z3721,(R (R (R (R Z5541 u63 63) u87 87) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5668 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1270,(R (R Z7320 u16 16) u80 80),Z1270,Z1270⟩,(R u109 Z2326 109),Z3818⟩,⟨⟨Z331,(R (R Z5831 u63 63) u127 127),Z331,Z331⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7440,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2648,(R Z4576 u96 96)⟩,⟨⟨(R Z590 u16 16),(R (R Z6767 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1967,(R Z7768 u64 64),Z1967,Z1967⟩,(R u43 Z3015 43),(R (R (R Z4965 u63 63) u86 86) u127 127)⟩,⟨⟨Z1024,(R Z6990 u70 70),Z1024,Z1024⟩,Z2155,Z3498,(R (R (R Z5326 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5717 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1383,(R (R Z7343 u16 16) u80 80),Z1383,Z1383⟩,(R (R Z2459 u16 16) u64 64),Z3868⟩,⟨⟨(R Z378 u16 16),(R Z6060 u70 70),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1778,Z7527,Z1778,Z1778⟩,(R u113 Z2725 113),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z6868 u64 64),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,Z2049,Z3095,(R Z5017 u96 96)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u43 Z2223 43),Z3616,Z5385⟩⟩,⟨⟨⟨Z172,(R Z5755 u96 96),Z172,Z172⟩,⟨(R u26 Z1425 26),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u113 Z2515 113),Z4244⟩,⟨⟨(R u26 Z462 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1841,Z7628,Z1841,Z1841⟩,(R Z2809 u63 63),Z4781⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2065,(R u126 Z3304 126),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1162,(R Z7201 u64 64),Z1162,Z1162⟩,Z2242,Z3675,(R (R (R (R Z5472 u63 63) u86 86) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z5782 u63 63) u96 96) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1575,Z7399,Z1575,Z1575⟩,(R u113 Z2553 113),(R Z4474 u96 96)⟩,⟨⟨(R u43 Z531 43),Z6502,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1888,(R Z7686 u64 64),Z1888,Z1888⟩,Z2880,(R Z4864 u96 96)⟩,⟨⟨Z989,(R Z6949 u70 70),Z989,Z989⟩,Z2089,Z3394,(R (R (R Z5267 u63 63) u93 93) u127 127)⟩,⟨⟨Z1214,Z7288,Z1214,Z1214⟩,(R u107 Z2274 107),Z3758,(R (R (R (R Z5550 u63 63) u87 87) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5686 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z7327 u16 16) u80 80),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u45 Z2331 45),Z3829⟩,⟨⟨Z344,(R (R Z5849 u63 63) u127 127),Z344,Z344⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7451,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2671,Z4604⟩,⟨⟨(R Z613 u80 80),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1990 u110 110),Z7828,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u107 Z3045 107),(R (R (R Z4978 u63 63) u87 87) u127 127)⟩,⟨⟨Z1029,(R Z6997 u70 70),Z1029,Z1029⟩,Z2178,Z3517,(R Z5367 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5727 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1393,(R (R Z7355 u16 16) u80 80),Z1393,Z1393⟩,(R (R Z2484 u80 80) u110 110),Z4004⟩,⟨⟨Z389,(R Z6096 u70 70),Z389,Z389⟩,⟨Z1782,Z7584,Z1782,Z1782⟩,(R Z2756 u62 62),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z6902 u70 70),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2053,Z3104,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z1099,(R (R Z7176 u16 16) u80 80),Z1099,Z1099⟩,(R u107 Z2227 107),Z3620,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R Z5763 u96 96),Z176,Z176⟩,⟨Z1431,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1431,Z1431⟩,(R u113 Z2519 113),(R Z4276 u96 96)⟩,⟨⟨(R u78 Z486 78),Z6308,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1853,Z7639,Z1853,Z1853⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z906,(R (R (R Z6928 u16 16) u70 70) u80 80),Z906,Z906⟩,Z2069,Z3319,(R Z5210 u86 86)⟩,⟨⟨Z1172,Z7228,Z1172,Z1172⟩,(R u43 Z2246 43),Z3684,(R (R (R Z5498 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5790,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1584,Z7413,Z1584,Z1584⟩,(R u113 Z2557 113),(R (R Z4514 u93 93) u96 96)⟩,⟨⟨(R u107 Z548 107),Z6554,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u109 Z1918 109),Z7695,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2928 113),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z995,(R Z6961 u70 70),Z995,Z995⟩,Z2093,Z3401,(R Z5274 u96 96)⟩,⟨⟨Z1218,(R (R Z7296 u16 16) u80 80),Z1218,Z1218⟩,(R u107 Z2278 107),Z3762,(R (R (R Z5576 u63 63) u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5653 u93 93) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z7305 u16 16) u80 80),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,(R u45 Z2305 45),Z3793⟩,⟨⟨Z300,(R (R Z5810 u63 63) u127 127),Z300,Z300⟩,⟨(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R Z7422 u64 64),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127)⟩,(R u113 Z2616 113),(R Z4556 u96 96)⟩,⟨⟨(R u107 Z558 107),Z6624,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1939,Z7742,Z1939,Z1939⟩,(R u126 Z2984 126),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z1005,(R Z6971 u70 70),Z1005,Z1005⟩,(R u45 (R u43 Z2103 43) 45),Z3437,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5706 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1316 26),(R (R Z7335 u16 16) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 (R u107 Z2409 107) 109),Z3859⟩,⟨⟨(R Z351 u87 87),(R (R Z5861 u63 63) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1756,(R Z7482 u64 64),Z1756,Z1756⟩,Z2679,Z4636⟩,⟨⟨(R u45 Z633 45),Z6801,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2015,(R Z7851 u64 64),Z2015,Z2015⟩,(R Z3074 u64 64),(R Z5007 u93 93)⟩,⟨⟨Z1041,(R (R Z7030 u64 64) u70 70),Z1041,Z1041⟩,(R Z2203 u110 110),Z3575,(R Z5375 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5742 u63 63) u93 93) u127 127),Z141,Z141⟩,⟨(R u26 Z1414 26),(R (R Z7360 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2507 113),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z404 u80 80),(R (R Z6256 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u107 Z1818 107),Z7593,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2772,Z4742⟩,⟨⟨(R Z774 u80 80),(R Z6915 u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2058,(R u126 Z3195 126),Z5037⟩,⟨⟨Z1108,(R (R Z7186 u16 16) u80 80),Z1108,Z1108⟩,(R u107 Z2235 107),Z3641,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨Z186,(R Z5770 u96 96),Z186,Z186⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z7390 u16 16) u80 80),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,(R u49 Z2525 49),(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z500,Z6334,Z500,Z500⟩,⟨Z1863,Z7650,Z1863,Z1863⟩,(R Z2865 u64 64),(R (R (R Z4812 u63 63) u86 86) u127 127)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z6934 u70 70),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,Z2082,Z3351,(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨Z1206,Z7246,Z1206,Z1206⟩,(R u43 Z2251 43),Z3713,(R (R (R Z5532 u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5665 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1255 26),(R (R Z7315 u16 16) u80 80),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u109 Z2321 109),Z3810⟩,⟨⟨Z320,Z5824,Z320,Z320⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7430,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2642,(R Z4570 u96 96)⟩,⟨⟨(R Z587 u16 16),(R (R Z6730 u64 64) u70 70),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1962,(R Z7762 u64 64),Z1962,Z1962⟩,(R u43 Z3002 43),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1017,(R Z6980 u70 70),Z1017,Z1017⟩,(R u109 (R u107 Z2139 107) 109),Z3464,Z5307⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5712 u93 93) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1323 26),(R (R Z7340 u16 16) u80 80),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R Z2456 u64 64),Z3863⟩,⟨⟨Z365,(R Z6044 u70 70),Z365,Z365⟩,⟨Z1772,(R Z7500 u64 64),Z1772,Z1772⟩,(R u113 Z2714 113),Z4656⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6828 u64 64),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z2021,(R Z3078 u64 64),(R Z5014 u96 96)⟩,⟨⟨Z1067,(R (R Z7036 u64 64) u70 70),Z1067,Z1067⟩,(R u43 Z2213 43),Z3613,(R (R (R Z5381 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5749 u63 63) u93 93) u127 127),Z161,Z161⟩,⟨Z1420,(R (R Z7372 u16 16) u80 80),Z1420,Z1420⟩,(R u113 Z2511 113),Z4208⟩,⟨⟨(R u65 Z440 65),(R (R Z6280 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1833,(R Z7617 u64 64),Z1833,Z1833⟩,Z2791,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2062,(R u126 (R Z3205 u110 110) 126),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1159,Z7192,Z1159,Z1159⟩,(R u107 Z2239 107),Z3654,(R Z5451 u86 86)⟩⟩,⟨⟨⟨Z191,(R Z5776 u96 96),Z191,Z191⟩,⟨Z1572,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1572,Z1572⟩,(R u113 Z2549 113),(R (R (R Z4368 u63 63) u86 86) u127 127)⟩,⟨⟨(R u43 Z519 43),Z6478,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1885,(R Z7672 u64 64),Z1885,Z1885⟩,Z2876,(R Z4856 u93 93)⟩,⟨⟨(R Z983 u87 87),(R Z6942 u70 70),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2086,Z3375,(R Z5248 u96 96)⟩,⟨⟨Z1211,(R Z7271 u64 64),Z1211,Z1211⟩,(R u107 Z2271 107),Z3722,(R (R Z5542 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5669 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z7321 u16 16) u80 80),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,(R u109 Z2327 109),Z3820⟩,⟨⟨Z333,(R (R Z5834 u63 63) u127 127),Z333,Z333⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7442,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2651,(R Z4578 u96 96)⟩,⟨⟨(R Z591 u16 16),(R (R Z6771 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1969,Z7803,Z1969,Z1969⟩,(R u107 Z3033 107),(R (R Z4969 u87 87) u96 96)⟩,⟨⟨Z1026,(R (R Z6991 u64 64) u70 70),Z1026,Z1026⟩,Z2175,Z3500,(R Z5335 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5719 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R (R Z7349 u16 16) u80 80),Z1388,Z1388⟩,(R (R Z2460 u16 16) u64 64),Z3875⟩,⟨⟨(R Z379 u16 16),(R Z6070 u70 70),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1779,(R Z7530 u64 64),Z1779,Z1779⟩,(R u113 Z2726 113),Z4694⟩,⟨⟨Z724,(R Z6883 u64 64),Z724,Z724⟩,Z2050,Z3096,(R Z5018 u96 96)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z7097,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u43 Z2224 43),Z3617,(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨Z173,(R Z5757 u96 96),Z173,Z173⟩,⟨(R u26 Z1426 26),(R (R Z7378 u16 16) u80 80),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u113 Z2516 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z463,Z6302,Z463,Z463⟩,⟨Z1847,(R Z7631 u64 64),Z1847,Z1847⟩,(R Z2811 u63 63),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2066,Z3307,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1163,(R Z7214 u64 64),Z1163,Z1163⟩,(R u43 Z2243 43),Z3679,(R (R (R Z5480 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5783 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1578,Z7406,Z1578,Z1578⟩,(R u113 Z2554 113),Z4492⟩,⟨⟨(R u107 Z542 107),Z6526,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1889,(R Z7687 u64 64),Z1889,Z1889⟩,Z2883,(R Z4865 u96 96)⟩,⟨⟨Z990,(R (R Z6958 u64 64) u70 70),Z990,Z990⟩,Z2090,Z3395,(R Z5268 u96 96)⟩,⟨⟨Z1215,(R Z7289 u64 64),Z1215,Z1215⟩,(R u107 Z2275 107),Z3759,(R (R (R Z5558 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5692 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1309 26),(R (R Z7328 u16 16) u80 80),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u45 Z2334 45),Z3830⟩,⟨⟨(R Z347 u87 87),(R (R Z5851 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1731,(R Z7452 u64 64),Z1731,Z1731⟩,Z2673,Z4608⟩,⟨⟨(R Z614 u80 80),Z6779,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7832 u64 64),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R Z3047 u127 127),(R Z4992 u96 96)⟩,⟨⟨Z1030,(R Z6999 u70 70),Z1030,Z1030⟩,Z2179,Z3536,(R Z5368 u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5728 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1395,(R (R Z7356 u16 16) u80 80),Z1395,Z1395⟩,(R (R Z2485 u80 80) u110 110),Z4020⟩,⟨⟨Z398,Z6202,Z398,Z398⟩,⟨Z1784,(R Z7587 u64 64),Z1784,Z1784⟩,(R Z2758 u62 62),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R Z749 u16 16),(R Z6905 u70 70),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2054,(R u126 (R u109 Z3139 109) 126),Z5030⟩,⟨⟨Z1101,(R (R Z7177 u16 16) u80 80),Z1101,Z1101⟩,(R u107 Z2228 107),Z3632,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,(R Z5764 u96 96),Z178,Z178⟩,⟨Z1432,(R (R Z7383 u16 16) u80 80),Z1432,Z1432⟩,(R u113 Z2521 113),Z4296⟩,⟨⟨Z489,Z6310,Z489,Z489⟩,⟨Z1856,Z7641,Z1856,Z1856⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4799 u86 86) u87 87)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (R Z6929 u16 16) u70 70) u80 80),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2076,Z3325,(R Z5213 u86 86)⟩,⟨⟨Z1173,Z7236,Z1173,Z1173⟩,(R u43 Z2247 43),Z3686,(R (R (R Z5502 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨Z251,Z5793,Z251,Z251⟩,⟨Z1586,Z7415,Z1586,Z1586⟩,(R u113 Z2558 113),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u107 Z551 107),Z6562,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1924 109),(R Z7696 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2946,Z4880⟩,⟨⟨Z996,(R Z6963 u70 70),Z996,Z996⟩,Z2094,Z3432,(R (R (R Z5276 u63 63) u96 96) u127 127)⟩,⟨⟨Z1219,(R (R Z7297 u16 16) u80 80),Z1219,Z1219⟩,(R u45 Z2297 45),Z3763,(R Z5577 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5659 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,(R u45 Z2307 45),Z3794⟩,⟨⟨Z308,(R (R Z5813 u63 63) u127 127),Z308,Z308⟩,⟨(R (R Z1646 u16 16) u30 30),Z7423,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2617 113),(R Z4558 u96 96)⟩,⟨⟨Z565,(R Z6670 u64 64),Z565,Z565⟩,⟨Z1943,Z7750,Z1943,Z1943⟩,(R u126 Z2989 126),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z1008,(R Z6972 u70 70),Z1008,Z1008⟩,(R u45 (R u43 Z2114 43) 45),Z3439,Z5295⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5708 u93 93) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1317 26),(R (R Z7336 u16 16) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3860⟩,⟨⟨(R Z352 u87 87),(R (R Z5865 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1768,Z7483,Z1768,Z1768⟩,Z2680,Z4640⟩,⟨⟨(R u45 Z634 45),Z6808,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2017,(R Z3075 u64 64),(R (R (R Z5011 u63 63) u93 93) u127 127)⟩,⟨⟨Z1044,(R Z7031 u70 70),Z1044,Z1044⟩,(R Z2204 u110 110),Z3578,(R Z5376 u96 96)⟩⟩,⟨⟨⟨Z146,(R Z5743 u93 93),Z146,Z146⟩,⟨(R u26 Z1416 26),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2508 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z6262 u16 16) u80 80),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u107 Z1819 107),(R Z7596 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 Z2774 126),Z4743⟩,⟨⟨(R Z775 u80 80),(R (R Z6916 u64 64) u70 70),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2059,(R u126 (R u94 Z3197 94) 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1111,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1111,Z1111⟩,(R u107 Z2236 107),Z3649,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨Z187,(R (R (R Z5773 u63 63) u96 96) u127 127),Z187,Z187⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,(R u49 Z2527 49),(R Z4358 u86 86)⟩,⟨⟨(R u78 Z503 78),Z6336,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1864,(R Z7651 u64 64),Z1864,Z1864⟩,(R Z2866 u64 64),(R (R (R Z4825 u63 63) u87 87) u127 127)⟩,⟨⟨Z957,(R Z6935 u70 70),Z957,Z957⟩,Z2083,Z3352,(R (R Z5225 u87 87) u96 96)⟩,⟨⟨Z1208,Z7253,Z1208,Z1208⟩,(R u43 Z2252 43),Z3715,(R (R Z5536 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5666 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1257 26),(R (R Z7316 u16 16) u80 80),(R u26 Z1257 26),(R u26 Z1257 26)⟩,(R u109 Z2322 109),Z3811⟩,⟨⟨Z328,(R (R Z5827 u63 63) u127 127),Z328,Z328⟩,⟨(R (R Z1650 u16 16) u64 64),Z7432,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2645,(R Z4572 u96 96)⟩,⟨⟨(R Z588 u16 16),(R Z6763 u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1964,Z7764,Z1964,Z1964⟩,(R u43 Z3007 43),Z4947⟩,⟨⟨Z1018,(R Z6982 u70 70),Z1018,Z1018⟩,(R u109 (R u107 Z2140 107) 109),Z3465,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5713 u93 93) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1327 26),(R (R Z7341 u16 16) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R Z2457 u16 16),Z3864⟩,⟨⟨Z372,(R Z6054 u70 70),Z372,Z372⟩,⟨Z1774,Z7507,Z1774,Z1774⟩,(R u113 Z2718 113),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u109 Z659 109),Z6844,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2043,Z3083,(R Z5015 u96 96)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z7056 u16 16) u80 80),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,(R u43 Z2214 43),Z3614,Z5382⟩⟩,⟨⟨⟨Z164,(R (R (R Z5751 u63 63) u93 93) u127 127),Z164,Z164⟩,⟨Z1423,(R (R Z7373 u16 16) u80 80),Z1423,Z1423⟩,(R u113 Z2512 113),Z4224⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1837,(R Z7626 u64 64),Z1837,Z1837⟩,Z2797,(R Z4774 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2063,(R u126 Z3301 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1160,Z7198,Z1160,Z1160⟩,(R u107 Z2240 107),Z3656,(R (R (R Z5453 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5778 u63 63) u96 96) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1573,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1573,Z1573⟩,(R u113 Z2551 113),(R (R (R Z4420 u63 63) u87 87) u127 127)⟩,⟨⟨(R u43 Z522 43),Z6494,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1886,(R Z7681 u64 64),Z1886,Z1886⟩,Z2877,(R (R (R Z4858 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z984 u87 87),(R Z6943 u70 70),(R Z984 u87 87),(R Z984 u87 87)⟩,Z2087,Z3392,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1212,(R Z7277 u64 64),Z1212,Z1212⟩,(R u107 Z2272 107),Z3724,(R (R Z5545 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5671 u63 63) u96 96) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z7322 u16 16) u80 80),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,(R (R u109 Z2328 109) u110 110),Z3825⟩,⟨⟨Z335,(R (R Z5836 u63 63) u127 127),Z335,Z335⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7448,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2652,(R (R (R Z4588 u63 63) u96 96) u127 127)⟩,⟨⟨Z605,(R (R Z6774 u16 16) u80 80),Z605,Z605⟩,⟨Z1970,Z7819,Z1970,Z1970⟩,(R u107 Z3035 107),(R Z4973 u87 87)⟩,⟨⟨Z1027,(R Z6994 u70 70),Z1027,Z1027⟩,Z2176,Z3505,Z5358⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5722 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1391,(R (R Z7351 u16 16) u80 80),Z1391,Z1391⟩,(R Z2482 u110 110),Z3881⟩,⟨⟨Z385,(R Z6072 u70 70),Z385,Z385⟩,⟨Z1780,Z7568,Z1780,Z1780⟩,Z2734,Z4696⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6885 u16 16) u70 70) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2051,Z3100,(R (R (R Z5020 u63 63) u96 96) u127 127)⟩,⟨⟨Z1096,(R (R Z7173 u16 16) u80 80),Z1096,Z1096⟩,(R u43 Z2225 43),Z3618,Z5391⟩⟩,⟨⟨⟨Z174,(R Z5758 u96 96),Z174,Z174⟩,⟨(R u26 Z1428 26),(R (R Z7379 u16 16) u80 80),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u113 Z2517 113),Z4268⟩,⟨⟨(R u26 Z469 26),Z6304,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1849,(R Z7632 u64 64),Z1849,Z1849⟩,Z2816,(R Z4789 u96 96)⟩,⟨⟨Z883,(R (R (R Z6926 u16 16) u70 70) u80 80),Z883,Z883⟩,Z2067,(R (R Z3315 u96 96) u127 127),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z1164,(R Z7226 u64 64),Z1164,Z1164⟩,(R u43 Z2244 43),Z3680,(R (R (R Z5487 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5785 u63 63) u96 96) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1580,Z7411,Z1580,Z1580⟩,(R u113 Z2555 113),Z4496⟩,⟨⟨(R u107 Z545 107),Z6528,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1890,Z7689,Z1890,Z1890⟩,Z2884,(R (R (R Z4867 u63 63) u96 96) u127 127)⟩,⟨⟨Z992,(R Z6959 u70 70),Z992,Z992⟩,Z2091,Z3397,(R Z5269 u96 96)⟩,⟨⟨Z1216,(R (R Z7294 u16 16) u80 80),Z1216,Z1216⟩,(R u107 Z2276 107),Z3760,(R (R (R Z5565 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5697 u63 63) u127 127),Z35,Z35⟩,⟨(R u26 Z1310 26),(R (R Z7330 u16 16) u80 80),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3831⟩,⟨⟨Z348,Z5853,Z348,Z348⟩,⟨Z1742,Z7464,Z1742,Z1742⟩,Z2674,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R Z616 u80 80),Z6781,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z7836 u64 64),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,Z3052,Z4999⟩,⟨⟨Z1032,(R (R Z7000 u64 64) u70 70),Z1032,Z1032⟩,Z2196,Z3542,(R Z5369 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5731 u63 63) u93 93) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R (R Z7357 u16 16) u80 80),Z1409,Z1409⟩,(R Z2486 u80 80),Z4032⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z6234 u16 16) u80 80),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u43 Z1789 43),Z7590,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2760 u62 62),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z750,(R Z6906 u70 70),Z750,Z750⟩,Z2055,(R u126 (R u94 Z3188 94) 126),Z5031⟩,⟨⟨Z1102,(R (R Z7178 u16 16) u80 80),Z1102,Z1102⟩,(R u107 Z2229 107),Z3633,Z5404⟩⟩,⟨⟨⟨Z179,(R Z5765 u96 96),Z179,Z179⟩,⟨Z1433,(R (R Z7385 u16 16) u80 80),Z1433,Z1433⟩,Z2522,Z4298⟩,⟨⟨(R u78 Z492 78),Z6312,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1858,(R Z7642 u64 64),Z1858,Z1858⟩,Z2840,(R Z4806 u86 86)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (R Z6930 u16 16) u70 70) u80 80),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2077,Z3327,(R Z5215 u86 86)⟩,⟨⟨Z1201,(R Z7237 u64 64),Z1201,Z1201⟩,(R u43 Z2248 43),Z3707,(R (R (R Z5505 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨Z260,(R (R Z5795 u63 63) u127 127),Z260,Z260⟩,⟨Z1589,Z7419,Z1589,Z1589⟩,(R u49 Z2579 49),(R (R (R Z4550 u63 63) u93 93) u127 127)⟩,⟨⟨(R u107 Z554 107),Z6564,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u109 Z1925 109),(R Z7711 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u26 Z2950 26),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z999,(R Z6967 u70 70),Z999,Z999⟩,Z2095,Z3433,Z5279⟩,⟨⟨Z1221,(R (R Z7299 u16 16) u80 80),Z1221,Z1221⟩,(R u45 Z2299 45),Z3764,(R (R (R Z5580 u63 63) u87 87) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16349 ok16349)
