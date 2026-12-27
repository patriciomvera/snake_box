import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517937393688) (lf 8707800044979138199594) (lf 57349)) (node (lf 837764100167843978) (lf 1080958476085461020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192781) (lf 1144046255204073518) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 8707601867903835865096) (lf 7584194665) (lf 7584194665))) (node (node (lf 13490135177) (lf 107214597963822) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376418857106) (lf 1116979577059917854) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711885013) (lf 9371846809433940754486) (lf 16711885013) (lf 16711885013)) (node (lf 2056435) (lf 936825693676175372) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 139649252048936) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 8855392028460266979400) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 846766900637040676) (lf 3473695) (lf 3473695))) (node (node (lf 15100813471) (lf 100065759117336) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 954857684640301100) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 116009618112550) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359063) (lf 7010528450110397169700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 123158389325852) (lf 936852081955274808) (lf 1597579)) (node (lf 11068532865973856059404) (lf 14227767324) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1745107) (lf 123157785346106) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 8707745983091911983112) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 9150404802561591132190) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 8265042167208377647162) (lf 1827037) (lf 1827037)) (node (lf 137454792966332) (lf 846764700405825550) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 31337759285257) (lf 1008922875703066708) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691405471) (lf 9371846801737359360040) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852630117) (lf 8855446074954330406990) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 1098969579281874982) (lf 3326251) (lf 3326251))) (node (node (lf 10773096719422698307588) (lf 864774696439644184) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107668971721) (lf 9372026947921477763116) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1004407181514620964) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 8707709969688055742500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 1116979577059827742) (lf 8781713131959281877052) (lf 10000375941)) (node (lf 34637770743847) (lf 109956263641116) (lf 34637770743847) (lf 34637770743847)) (node (lf 729111) (lf 139651399532616) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 846764700271607820) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171597) (lf 16644595832) (lf 1171597) (lf 1171597)) (node (lf 67624193450027) (lf 9371846796239801221150) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510321741) (lf 9372062984415078187066) (lf 6510321741) (lf 6510321741)) (node (lf 8523751489) (lf 8707709957593427836942) (lf 8523751489) (lf 8523751489))) (node (node (lf 1946378251) (lf 954846689523630104) (lf 1946378251) (lf 1946378251)) (node (lf 4362592313) (lf 1116987273641312300) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 950352988990685192) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 114359947362360) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120682653817520134) (lf 9150539907251877609496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 102259682132014) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 1062965521945559082) (lf 16175177901) (lf 16175177901)) (node (lf 3178869) (lf 1044926379994841126) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1122313) (lf 1080971124227833896) (lf 1122313) (lf 1122313)) (node (lf 1974445) (lf 1144046255204073500) (lf 1974445) (lf 1974445)) (node (lf 1630359) (lf 136354475212896) (lf 1630359) (lf 1630359)) (node (lf 8121131113) (lf 8781388846397831544844) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 9372062969021915398174) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 9371900858127027437632) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765))) (node (node (lf 10551960965571011592206) (lf 774702701878804504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 9371765739143089799212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 950373879980359692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 1044949473497514064) (lf 3391821) (lf 3391821))) (node (node (lf 57728185999369) (lf 837761893560287260) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 1144024264971190318) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 720654014831771656) (lf 140203907735759) (lf 140203907735759)) (node (lf 878288798956634136) (lf 855777391849963562) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213926793244) (lf 882803388063350834) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 105557411610652) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085573321) (lf 109963377180726) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 7231889363602151653384) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 107215269134382) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 9150512902146787754038) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 7674692288364302270476) (lf 17114816747) (lf 17114816747))) (node (node (lf 3691241495) (lf 927851487487967304) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 8855274917277769089064) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 9371954905720602493000) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1044925284241702948) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454617) (lf 10201169944) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 1144008871808434220) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 116011094507580) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490135) (lf 8707628904894762926116) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 107212987285534) (lf 8560145037491505184828) (lf 1089541)) (node (lf 15906218155) (lf 17046683676) (lf 15906218155) (lf 15906218155)) (node (lf 1744981) (lf 109964048269376) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121271134789636) (lf 13087801408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 66524279136297) (lf 7822257243650597011486) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 1080966172667117626) (lf 1810587) (lf 1810587)) (node (lf 8523800639) (lf 8707601871202370748430) (lf 8523800639) (lf 8523800639))) (node (node (lf 10330573028832560988168) (lf 1144030866671910996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200686117023) (lf 8855364989270316662824) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 9372062995410194464846) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 855777398426681386) (lf 3162419) (lf 3162419))) (node (node (lf 125905424130181) (lf 9371810764144247308312) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560262138234951729288) (lf 12885426222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155)) (node (lf 3178857) (lf 8707800041680603316260) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 1144003926154002462) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585067) (lf 113254932774940) (lf 61027123585067) (lf 61027123585067)) (node (lf 1777875) (lf 16643981388) (lf 1777875) (lf 1777875)) (node (lf 17114800375) (lf 1044923083876270092) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319055) (lf 878307492667850806) (lf 1319055) (lf 1319055)) (node (lf 105016045559979) (lf 1144001175227039774) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 927847081589702720) (lf 6241755165) (lf 6241755165)) (node (lf 8120967233) (lf 765699907515662356) (lf 8120967233) (lf 8120967233))) (node (node (lf 10671579275) (lf 1143997876691763224) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421857) (lf 109962706092076) (lf 106115691421857) (lf 106115691421857)) (node (lf 6912794663) (lf 1071972718918615048) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 882808891795603516) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 9371954879332323426328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 1116994970222805038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574799) (lf 1062965523153518652) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408249) (lf 7674692302657953431590) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152082650513412) (lf 1144021519011135528) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1974465) (lf 8855193846986918133790) (lf 1974465) (lf 1974465)) (node (lf 6510288981) (lf 139654620758136) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 6567806579146423091212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013707411) (lf 954870335869190202) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 864783491727212584) (lf 35738221912093) (lf 35738221912093)) (node (lf 8302034753247350751392) (lf 9150666030031676768320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375385) (lf 846758097833099284) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572064459407374) (lf 7600833261072361553944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276696404162) (lf 7822257251347178405932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205487820840) (lf 1071979316256817164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359055) (lf 1071984265401319528) (lf 3359055) (lf 3359055))) (node (node (lf 11342766217) (lf 927833887449874460) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297806) (lf 954876376337989678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 765699906710355976) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 107212584632344) (lf 7231970447087142141994) (lf 107212584632344) (lf 107212584632344))))) (node (node (node (node (lf 1335429) (lf 100066497314844) (lf 8560136024794692288562) (lf 1335429)) (node (lf 59926403964965) (lf 136347495284764) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206735) (lf 131953610063926) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 846751500763332616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403029131) (lf 123158389325870) (lf 10403029131) (lf 10403029131)) (node (lf 93696104703966975552176150) (lf 123155906297886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 9150593966940080570422) (lf 761931) (lf 761931)) (node (lf 16846266557) (lf 8707718963693170966540) (lf 16846266557) (lf 16846266557))) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 12282175639) (lf 12282175639)) (node (lf 34638576082975) (lf 7822284270745919422504) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 1080977167783411788) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 765703206855852070) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 131951596797976) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 9371873825534146887724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 127558315409512) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 8560090981101837107236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 878304192522305566) (lf 8707746011679214305340) (lf 4630585349)) (node (lf 12684992677) (lf 900825483422728220) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 720657313635139596) (lf 16443662549) (lf 16443662549))) (node (node (lf 43433863667727) (lf 14228676692) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524816023577) (lf 9371783745845017919518) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 8265096210403906191418) (lf 2056403) (lf 2056403)) (node (lf 1148555360443547838) (lf 801718802756026382) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7969714099905612644488) (lf 1117024662070427760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 9150593959243499175976) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241477) (lf 9150666041026793046100) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 1062942981286101034) (lf 3359035) (lf 3359035))) (node (node (lf 1026913085091496068) (lf 1008889885857775640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 15033172014) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 950357389318963242) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195245) (lf 7010528451209908797478) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617368583) (lf 11275624488) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 136347495530524) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777815) (lf 131955220676686) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 6567779557548658819084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319053) (lf 1008913531129298998) (lf 1319053) (lf 1319053)) (node (lf 105015911211163) (lf 8855392005370522796062) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 1144019866924712000) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 855771900063236116) (lf 3326211) (lf 3326211))) (node (node (lf 837756402512576650) (lf 711652309108768792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1004392886252634124) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 1071960076145508412) (lf 3342661) (lf 3342661))) (node (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 954868679756480558) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438291503) (lf 1062972120357503038) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 8707800042780114944038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10268778631) (lf 954857689941966892) (lf 10268778631) (lf 10268778631)) (node (lf 11289920815357227327522) (lf 7822194193255813709854) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288969) (lf 7822257256844736544822) (lf 6510288969) (lf 6510288969)) (node (lf 136905708437720) (lf 7674611223571009454092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46731190542357) (lf 1144021520219095098) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559213) (lf 1144006672784932904) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1008916274136842312) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 8707709960891962720276) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 9150359763266782461976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 900814488574951468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 116009215361044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539279) (lf 6272640672762163413028) (lf 3539279) (lf 3539279))) (node (node (lf 15637749925) (lf 1116985074618007580) (lf 15637749925) (lf 15637749925)) (node (lf 44535523156041) (lf 1144027563506122798) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 936836692550746120) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 878304192119652376) (lf 8781496949281563050026) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 1335431) (lf 109964249595932) (lf 8707908135768241799218) (lf 1335431)) (node (lf 33538124849165) (lf 12885426204) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948553) (lf 109963645616186) (lf 16174948553) (lf 16174948553)) (node (lf 16175177937) (lf 8560136001704948105224) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476787339) (lf 136352529055790) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 6863008537417445982238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007691) (lf 8265006138411358617658) (lf 1007691) (lf 1007691)) (node (lf 15906611389) (lf 8707908114877520871436) (lf 15906611389) (lf 15906611389))) (node (node (lf 12282224791) (lf 131954482479180) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672815) (lf 9371810772940340330536) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315726437) (lf 8265096221399022469198) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 855775199403425830) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 9371900847131911159852) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 134154579869812) (lf 7181262891) (lf 7181262891)) (node (lf 3408225) (lf 7010609514903689986084) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 954870333990141982) (lf 8781587031169715273788) (lf 9463472261)) (node (lf 15906218125) (lf 1008911876090232860) (lf 15906218125) (lf 15906218125)) (node (lf 9003002018649834406036) (lf 116561655005256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 738678309214519308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 34638710399027) (lf 9371810767442782191646) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 9150593969139103825978) (lf 2056347) (lf 2056347)) (node (lf 8523817073) (lf 1044913185855307790) (lf 8523817073) (lf 8523817073))) (node (node (lf 972865490711117960) (lf 774702701744455704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1144019871287656606) (lf 9372062974519473537064) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 9372026976508780085344) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1044932980823097394) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 8265069170114444247064) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 837769590141796398) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 950363986388828202) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342703) (lf 8560090982201348735014) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 1417385) (lf 1080987063388209180) (lf 1417385) (lf 1417385)) (node (lf 1827015) (lf 131955623329876) (lf 1827015) (lf 1827015)) (node (lf 9372063017957968363702) (lf 7231862344203410636812) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1712265) (lf 1116999922186387510) (lf 1712265) (lf 1712265)) (node (lf 9224227824150620029082) (lf 9150593953745941037086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 9371873836529263165504) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1071944682177413140) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606868) (lf 9371657641756916432920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 7379517379178834346028) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004406080392364044) (lf 16577781927) (lf 16577781927)) (node (lf 3424585) (lf 1044942876427747396) (lf 3424585) (lf 3424585))) (node (node (lf 57727112241161) (lf 86866519113756) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 1144019866924613678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 720652915320127496) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441023) (lf 8560090984400371990570) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11342520453) (lf 1080971124496269356) (lf 11342520453) (lf 11342520453)) (node (lf 133602945163411) (lf 10603577374) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973286937) (lf 864791189114060854) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 6936777489418304241676) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 11274911784) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925349) (lf 7822347338732888768584) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 747687708834709540) (lf 3522845) (lf 3522845))) (node (node (lf 10805829785) (lf 1008889885857529880) (lf 10805829785) (lf 10805829785)) (node (lf 13893181639) (lf 8855337969871575646252) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803301) (lf 950352989795991572) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 8781397866791225835556) (lf 3391829) (lf 3391829))) (node (node (lf 32438747504683) (lf 94563100622876) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434569) (lf 1080987063388209198) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1098966279136378888) (lf 62129856946257) (lf 62129856946257)) (node (lf 954870333587488792) (lf 7674728333653995716650) (lf 954870333587488792) (lf 954870333587488792)))))) (node (node (node (node (node (lf 90119) (lf 107212987154460) (lf 8707908131370195288106) (lf 90119)) (node (lf 1053944578930204834) (lf 1116987273641295900) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192777) (lf 1144050653250650158) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 6936723444023752441864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13490266249) (lf 102265520603182) (lf 13490266249) (lf 13490266249)) (node (lf 8929061901273685835922) (lf 100066161770526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368537) (lf 1008906378532192310) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 1062926485121597452) (lf 2056427) (lf 2056427))) (node (node (lf 1677910035) (lf 1144021520621748288) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956087) (lf 8264961092519480180776) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 9150539933640156676168) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 855774099891798052) (lf 3490079) (lf 3490079))) (node (node (lf 123708011454623) (lf 102264782405656) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 1008900880974053420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 116009886548010) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408215) (lf 7231889378995314442276) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 131954482479132) (lf 1044938474622779448) (lf 1335443)) (node (lf 11611234469) (lf 15033171996) (lf 11611234469) (lf 11611234469)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 8855337977568157040698) (lf 1810643) (lf 1810643)) (node (lf 1126034063100707004) (lf 855771899660582926) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117051) (lf 1008898681950797864) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693637) (lf 9371954909019137376334) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 801734202898137130) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923201055662114) (lf 7822284261949826400280) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8560262142083443769540) (lf 9372062976718496792620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 950373881590972452) (lf 16846282987) (lf 16846282987)) (node (lf 3539297) (lf 8781496945983028166692) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 1116982328389730334) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 25841409253391) (lf 1080973869248479260) (lf 25841409253391) (lf 25841409253391)) (node (lf 581655) (lf 14227767372) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 855771899526365196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026924173) (lf 17046986878) (lf 14026924173) (lf 14026924173)) (node (lf 94905178124558541550665754) (lf 1008893184392658974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 900825483691229248) (lf 6510321693) (lf 6510321693)) (node (lf 8523620417) (lf 8781496933888400261134) (lf 8523620417) (lf 8523620417))) (node (node (lf 3959660571) (lf 1008889885857382424) (lf 3959660571) (lf 3959660571)) (node (lf 4362575929) (lf 100067101294636) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 950362884595482632) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 127554087092280) (lf 3522881) (lf 3522881))) (node (node (lf 819747502366670982) (lf 9371900836136794882072) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 954865381221548078) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1071972721200316458) (lf 15906676909) (lf 15906676909)) (node (lf 3195253) (lf 1062940778772758566) (lf 3195253) (lf 3195253)))) (node (node (node (lf 40134926082057) (lf 1116985077504344104) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581225) (lf 1144050653250650140) (lf 1581225) (lf 1581225)) (node (lf 2023575) (lf 139653010145376) (lf 2023575) (lf 2023575)) (node (lf 8121131065) (lf 747674507715854348) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422773267) (lf 900827140340645946) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026797) (lf 94569274638376) (lf 35738222026797) (lf 35738222026797)) (node (lf 12986944728738600517712) (lf 8855446067257749012544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 6936723450620822208532) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777399830) (lf 94568200896536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 7379535393577343860780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 1004417075508805644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440973) (lf 1062963872007028816) (lf 3440973) (lf 3440973))) (node (node (lf 11342766245) (lf 864783491727163420) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 131948912148526) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 6936615357632695353352) (lf 140203773485263) (lf 140203773485263)) (node (lf 878294296514854936) (lf 1044928579018096682) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1106053) (lf 13086605340) (lf 1044932977064607794) (lf 1106053)) (node (lf 1417261) (lf 109955994992668) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 12214435894) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 7674611221371986198536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 109964249595950) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930791) (lf 10603823134) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 8265096208204882935862) (lf 16711885001) (lf 16711885001)) (node (lf 17114816699) (lf 8560136003903971360780) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 34638576148527) (lf 7379562412976084877352) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925315) (lf 9372026963314640552008) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1062939682751217700) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 113259898847256) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 7822347323339725979692) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 116011631378500) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539287) (lf 8781415881189735350308) (lf 3539287) (lf 3539287)))) (node (node (node (lf 872488965) (lf 13087522846) (lf 8707718990081450033212) (lf 872488965)) (node (lf 95119232770189) (lf 864793387331960860) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 12885524544) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675405039932162148) (lf 6272532573176966791180) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11610988677) (lf 1597516) (lf 11610988677) (lf 11610988677)) (node (lf 66524279136281) (lf 8264979101420431556638) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827027) (lf 1144016568389828666) (lf 1827027) (lf 1827027)) (node (lf 8523735103) (lf 6936723447322287325198) (lf 8523735103) (lf 8523735103))) (node (node (lf 10330573028832560971784) (lf 1080987068958376032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911309471) (lf 9371873823335123632168) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 8855446078252865290324) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 882798996190953514) (lf 3359031) (lf 3359031))) (node (node (lf 774711505958748292) (lf 7822320290746845429784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769480) (lf 13422362670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1071972720797663268) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 8707908128071660404772) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 116553870311452) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827033) (lf 17046683724) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 1062937482385784844) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071631) (lf 900827140072210486) (lf 14027071631) (lf 14027071631)) (node (lf 105016045559963) (lf 7822347315643144585246) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1008911876090331200) (lf 15101305045) (lf 15101305045)) (node (lf 7584096321) (lf 801728704534691860) (lf 7584096321) (lf 7584096321))) (node (node (lf 12550660251) (lf 6346391613663047041048) (lf 12550660251) (lf 12550660251)) (node (lf 12953575585) (lf 11543347244) (lf 12953575585) (lf 12953575585)) (node (lf 16040927463) (lf 950340894631034892) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 936852087324147772) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 9150666008041444212760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 900825483422728238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574767) (lf 1062972120223285308) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 8560136018197622521894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869319544422404) (lf 11544059948) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131954281644200) (lf 94568603549726) (lf 131954281644200) (lf 131954281644200)) (node (lf 5973385289) (lf 7379535399074901999670) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 765688906225369100) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 1423172670715166748) (lf 1008898681950552104) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1013431976714764448) (lf 9372026958916594040896) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408153) (lf 882786895388934164) (lf 3408153) (lf 3408153))) (node (node (lf 105014166282391) (lf 7822194189957278826520) (lf 105014166282391) (lf 105014166282391)) (node (lf 954873085387358340) (lf 8264979109117012951084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807456308923179341512744) (lf 1098994316951322636) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408207) (lf 1099005863165591656) (lf 3408207) (lf 3408207))) (node (node (lf 15637749927) (lf 954855485616750620) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125265038) (lf 1008919572671741998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 87970057486344) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 10939990040) (lf 7674692304856976687146) (lf 10939990040) (lf 10939990040))))) (node (node (node (node (lf 1597573) (lf 107214597963804) (lf 8707709977384637136946) (lf 1597573)) (node (lf 33538124898317) (lf 139646432821276) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 136351656640566) (lf 16174948559) (lf 16174948559)) (node (lf 16175194345) (lf 1044909887320424456) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 131952334995502) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 131951999451166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 9371954895824997842998) (lf 1007709) (lf 1007709)) (node (lf 16443613405) (lf 7674728317161321299980) (lf 16443613405) (lf 16443613405))) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705583) (lf 8265006128515753967656) (lf 69823216705583) (lf 69823216705583)) (node (lf 1597603) (lf 1080987063388209228) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 801732003874881574) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 136349643374616) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 8265096202707324796972) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 129756533358700) (lf 7315742763) (lf 7315742763)) (node (lf 3473755) (lf 8707664933691781955620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 878307491057238046) (lf 8781532987974186729532) (lf 2483134469)) (node (lf 11611185293) (lf 105558217064476) (lf 11611185293) (lf 11611185293)) (node (lf 134704470204565) (lf 131954281152576) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 6936642381429482881036) (lf 16712114405) (lf 16712114405))) (node (node (lf 9961593105863866925062) (lf 15033172003) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 66524279021593) (lf 864777994974527518) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 8855392020763685584954) (lf 1728667) (lf 1728667)) (node (lf 1148555359906676926) (lf 7010564466812788293646) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972865490711134356) (lf 1144046259834699888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 864796144299327646) (lf 9371954888128416448552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638241445) (lf 9372026969911710318676) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 1098971778305130538) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284114751620) (lf 1080947480969445400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 16107044910) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144652) (lf 116009885696042) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244397) (lf 8560054953404329705510) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4765048839) (lf 878301994170105896) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585039) (lf 139646433067036) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728711) (lf 136353267253326) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 738667308461096972) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071629) (lf 1080963977066709046) (lf 14027071629) (lf 14027071629)) (node (lf 138001528610987) (lf 9150539910550412492830) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 7822347334334842257472) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 882793497827508244) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 7822131139562495524888) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 131952938975276) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 950352989259120652) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 1062953976402378814) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241189) (lf 774706000279355420) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806795) (lf 1008911876090232878) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 950373883738456132) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359103) (lf 801734195918815274) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11342520455) (lf 954870334929666092) (lf 11342520455) (lf 11342520455)) (node (lf 11289920813158002606098) (lf 8264916051025648255006) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967257) (lf 8264979114614571089974) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 8560054939110678544396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117108257235091) (lf 900827140743299136) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565801365676) (lf 102265856147496) (lf 105565801365676) (lf 105565801365676)) (node (lf 942183) (lf 1080973869248512072) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8560172037099036901396) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 87970863112212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211601) (lf 747687701855387684) (lf 3211601) (lf 3211601))) (node (node (lf 128104447385737) (lf 1144006672784883740) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 1080980466318344238) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 1044923083607834632) (lf 1974385) (lf 1974385)) (node (lf 878307490654584856) (lf 8560145027595900534826) (lf 878307490654584856) (lf 878307490654584856))))) (node (node (node (node (lf 1597575) (lf 13086851100) (lf 9003056040948131495986) (lf 1597575)) (node (lf 59927477723173) (lf 13422362652) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079633) (lf 12482871354) (lf 16175079633) (lf 16175079633)) (node (lf 16175145169) (lf 8707709954294892953608) (lf 16175145169) (lf 16175145169))) (node (node (lf 13624270987) (lf 139648916504622) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220161174) (lf 819741998700740638) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 614427) (lf 8855301948771138011194) (lf 614427) (lf 614427)) (node (lf 137455329968348) (lf 738678309348737038) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12282159239) (lf 136352529055820) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672799) (lf 900812289551695912) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852597349) (lf 8855392031758801862734) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 882796797167697958) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 7822257240352062128152) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 9150593961442522431532) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 950352990869733412) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 7231970443788607258660) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 1008895937332641822) (lf 8707908141265799938108) (lf 10000343173)) (node (lf 103915460010125) (lf 1080969471201902620) (lf 103915460010125) (lf 103915460010125)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004498644) (lf 747685508469276684) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 34638710399019) (lf 7822320294045380313118) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956932425629850) (lf 9371954898024021098554) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523817057) (lf 7231970431693979353102) (lf 8523817057) (lf 8523817057))) (node (node (lf 1269787) (lf 10200776728) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298398) (lf 11543101484) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547845) (lf 9372063005305799114848) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 1062947379332612146) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 8855364980474223640600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 954863182198259758) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 950367284923760682) (lf 16175177963) (lf 16175177963)) (node (lf 3441009) (lf 846767993437749286) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208417415) (lf 1008898686447255592) (lf 11208417415) (lf 11208417415)) (node (lf 16174653609) (lf 1117015860944044060) (lf 16174653609) (lf 16174653609)) (node (lf 2023647) (lf 136353669906516) (lf 2023647) (lf 2023647)) (node (lf 2039929) (lf 7674584201973245181964) (lf 2039929) (lf 2039929))) (node (node (lf 1712289) (lf 1144014371850010678) (lf 1712289) (lf 1712289)) (node (lf 9224227824150619963546) (lf 9371954882630858309662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 8265096213702441074752) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 1098966279941685268) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038606860) (lf 92369177608216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 950363984375562252) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 1062957274937262148) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 954849988058529820) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 954873077803057198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 6936606350433440595976) (lf 132507192090831) (lf 132507192090831)) (node (lf 3473791) (lf 8707664936990316838954) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13490004101) (lf 1116987276527599660) (lf 13490004101) (lf 13490004101)) (node (lf 837769598262853778) (lf 819741997224280094) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901657) (lf 9150449851752004452406) (lf 8120901657) (lf 8120901657)) (node (lf 8523833451) (lf 8707664920497642422284) (lf 8523833451) (lf 8523833451))) (node (node (lf 116558434312338) (lf 1008913531800387648) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244511) (lf 123156577386536) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 8265069196502723313736) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 765702107344224292) (lf 3359007) (lf 3359007))) (node (node (lf 106113677910169) (lf 1080947480969199640) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503794375) (lf 9150485875051465343020) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 950362885400789012) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424597) (lf 6567806592340562624548) (lf 3424597) (lf 3424597))) (node (node (lf 90068884478223274941366282) (lf 927836086473162780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 1117015860944044078) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 6272631650169745866760) (lf 7584211049) (lf 7584211049)) (node (lf 1008913529116033048) (lf 8560172049193664806954) (lf 1008913529116033048) (lf 1008913529116033048)))))) (node (node (node (node (node (lf 155655) (lf 92369915805724) (lf 8781695107665167712298) (lf 155655)) (node (lf 1053936882281627786) (lf 1144008871808172060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396716465226540220488) (lf 102266795671606) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584194641) (lf 8781397851398063046664) (lf 7584194641) (lf 7584194641))) (node (node (lf 110512261243017) (lf 107214866432046) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 102265185058846) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1144014369366573110) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 7010609501709550452748) (lf 2056379) (lf 2056379))) (node (node (lf 2080579607) (lf 109962102145096) (lf 2080579607) (lf 2080579607)) (node (lf 35738356146207) (lf 7084387486198430908456) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892547) (lf 9371900862525073948744) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 882795697656070180) (lf 3522847) (lf 3522847))) (node (node (lf 12953329817) (lf 105563317338136) (lf 12953329817) (lf 12953329817)) (node (lf 1646665) (lf 1080958476085723180) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 10738098232) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424599) (lf 7674611236765148987428) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 136352529055772) (lf 1062952873400696888) (lf 1597587)) (node (lf 12684992683) (lf 16107044892) (lf 12684992683) (lf 12684992683)) (node (lf 1990867) (lf 136351925076026) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 8781695088973470040072) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217805837) (lf 13087752250) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 7084387480700872769566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 9371846811632964010042) (lf 1810635) (lf 1810635)) (node (lf 134156258083004) (lf 882793497424855054) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10330573011789929414664) (lf 1080980471888609364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 1080956277062467624) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693605) (lf 9150666037728258162766) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 93469226237994) (lf 3506477) (lf 3506477))) (node (node (lf 88255274378863047984037892) (lf 8855301930079440338968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7969930299079227113608) (lf 12214255662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 1004417077119418404) (lf 16040943819) (lf 16040943819)) (node (lf 3162467) (lf 8707718976887310499876) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 1116979577060089886) (lf 8707908145663846449220) (lf 13221601413)) (node (lf 61026049810471) (lf 1117002666804314140) (lf 61026049810471) (lf 61026049810471)) (node (lf 974871) (lf 15033172044) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805698697) (lf 17047249022) (lf 10805698697) (lf 10805698697)) (node (lf 94905178124558541550600218) (lf 1080950779504328734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 9150485886046581620800) (lf 6241820749) (lf 6241820749)) (node (lf 8121098337) (lf 8781505941087655018510) (lf 8121098337) (lf 8121098337))) (node (node (lf 3959676955) (lf 1080947480969052184) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047702584) (lf 102266124582956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 1004406080123928584) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 129753110380600) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981128999074) (lf 8855446045267516456984) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928820162573) (lf 1008908577555300398) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152620) (lf 1098994318964588586) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3277173) (lf 1071947978161717286) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740061028098481635332) (lf 1116999921246863400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817449) (lf 92369580261406) (lf 16174817449) (lf 16174817449)) (node (lf 9076798002143725928598) (lf 136355548954736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306077753) (lf 6936723446222775697420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 107214866579514) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 9150359772062875484200) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709622460577) (lf 9150593972437638709312) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326221) (lf 6936741465019331723284) (lf 3326221) (lf 3326221))) (node (node (lf 10551960982613777399822) (lf 6715389545532692463640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 837764093791649836) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 1062965519932293132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1071971071261786192) (lf 3457357) (lf 3457357))) (node (node (lf 92919941079177) (lf 900812289282998300) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 136347495530542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 738678308946083848) (lf 140203773452495) (lf 140203773452495)) (node (lf 774708756306296856) (lf 1062942977796014122) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 1138821) (lf 1335324) (lf 1062947375842525234) (lf 1138821)) (node (lf 33538124898341) (lf 113254932529180) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448521) (lf 116560447045686) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 8560054936911655288840) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885804043) (lf 13086851118) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 113260301500446) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 9150539923744552026166) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 8707709956493916209164) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671562903) (lf 1008916280780783688) (lf 10671562903) (lf 10671562903)) (node (lf 34638576148511) (lf 864783492532666408) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 9372062992111659581512) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1071946882005975076) (lf 3260709) (lf 3260709))) (node (node (lf 1008911880453079192) (lf 116558433779736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 8265069181109560524844) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 116012436684880) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359067) (lf 801730897383931940) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 819744752982736926) (lf 7674728343549600366652) (lf 1409359877)) (node (lf 130303739125925) (lf 1008908577555300380) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 113262583201856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316500) (lf 6936615359831718608908) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 94567463469188) (lf 13826023502) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953443865) (lf 8855274911780210950174) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 7822347331036307374138) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 7010510423617259749390) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520954912905) (lf 1117015865977405536) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866551) (lf 9150539916047970631720) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906709733) (lf 9150593983432754987092) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 936842191719497770) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284316102818) (lf 8265042148516679974936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443753096) (lf 622638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1071979317867429924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 765703199876530214) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 92369915854888) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 123151745384476) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777863) (lf 116562057658446) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 1071944681640542220) (lf 16712130743) (lf 16712130743))) (node (node (lf 1712271) (lf 107214598144054) (lf 1712271) (lf 1712271)) (node (lf 103916399648923) (lf 9371873817837565493278) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843421) (lf 1080969471202000960) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 87970862792724) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 86871619387416) (lf 12550627475) (lf 12550627475)) (node (lf 12953559201) (lf 113261241024556) (lf 12953559201) (lf 12953559201)) (node (lf 16577798375) (lf 116009215295500) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 1044938478381236284) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 9372026936926361485336) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 105558217064494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 1071979319478042684) (lf 62129856700463) (lf 62129856700463)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083657170950) (lf 13087637548) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 6715389548831227346974) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 837769591349788726) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933528) (lf 6936741460621285212172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013756563) (lf 1080971125435793466) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 1080956277062221864) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 9372062987713613070400) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 1044916484390191124) (lf 3424537) (lf 3424537))) (node (node (lf 105014166282383) (lf 8264916047727113371672) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026930679425286276) (lf 9150422824656682041388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 122606285078542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440975) (lf 1071986464424575084) (lf 3440975) (lf 3440975))) (node (node (lf 128104447402121) (lf 1008898681950502940) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 1080977167783411758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 846764700003172360) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 13087473688) (lf 8560136020396645777450) (lf 13087473688) (lf 13087473688))))) (node (node (node (node (lf 1138823) (lf 107214866432028) (lf 8560145031993947045938) (lf 1138823)) (node (lf 59927477723179) (lf 12214255644) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353737) (lf 139650191573046) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 7231970428395444469768) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624254603) (lf 131954482479150) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841255) (lf 136350046027806) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 9372062982216054931510) (lf 761883) (lf 761883)) (node (lf 16443613373) (lf 8560226075896518934540) (lf 16443613373) (lf 16443613373))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705567) (lf 8855301938875533361192) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 1117024657037197388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 91270202982438) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 139648178307096) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 8855392013067104190508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960523) (lf 130852622024787) (lf 7449960523) (lf 7449960523)) (node (lf 3318163) (lf 846766893926121508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 8560226102284798001212) (lf 2483200005)) (node (lf 15906218149) (lf 927847081589604380) (lf 15906218149) (lf 15906218149)) (node (lf 9003002018649834406084) (lf 136352327729216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114389) (lf 7010429357724455305228) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671480971) (lf 15033720928) (lf 10671480971) (lf 10671480971)) (node (lf 11511308765289750265880) (lf 7822284265248361283614) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056395) (lf 9150539925943575281722) (lf 2056395) (lf 2056395)) (node (lf 1148553160883421374) (lf 846754799298215950) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 972861642219094152) (lf 1144050655733727352) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287689398) (lf 9150666016837537234984) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16443613413) (lf 9372062998708729348180) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 97867272749106) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 1143997876692156440) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 16643981358) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 950362886877184042) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342701) (lf 8707628905994274553894) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9597689991) (lf 864783498371137576) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 1080977167783411740) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2023635) (lf 139651802185806) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 6936714439023520940044) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712269) (lf 1080971125167358006) (lf 1712269) (lf 1712269)) (node (lf 7010609527555859234970) (lf 9371900839435329765406) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 8855365002464456196160) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 1044923084413141012) (lf 3547567) (lf 3547567))) (node (node (lf 10478020865789331144716) (lf 8264852997332330070040) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 136350985551916) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 116007872430092) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 1071961175657136190) (lf 3375433) (lf 3375433))) (node (node (lf 31338833174537) (lf 10603446300) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806735) (lf 1080969471201902638) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834670) (lf 1062965523690389572) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3383707) (lf 6936777505910978658346) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370119) (lf 1008913530458210348) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920815357025861650) (lf 9150359766565317345310) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288921) (lf 9150422830154240180278) (lf 6510288921) (lf 6510288921)) (node (lf 136905708339416) (lf 8707628891700623392780) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117108257235077) (lf 105564055633984) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1117002666804346952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8707800032884510294036) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843072142) (lf 10200924184) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 7822320301741961707564) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 122606285127700) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 6936723459416915230756) (lf 3244369) (lf 3244369))) (node (node (lf 15637749897) (lf 11543085084) (lf 15637749897) (lf 15637749897)) (node (lf 62127843434573) (lf 1117009263874179118) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 1062937482117349384) (lf 62129856946281) (lf 62129856946281)) (node (lf 900827138058944536) (lf 8707718980185845383210) (lf 900827138058944536) (lf 900827138058944536))))) (node (node (node (node (lf 1204363) (lf 116559171977244) (lf 9003074055346641010738) (lf 1204363)) (node (lf 59926403915789) (lf 622620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898670280) (lf 113262180548666) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 8781496930589865377800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476885643) (lf 139651063988270) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 7822239229252087496734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007643) (lf 9150449853951027707962) (lf 1007643) (lf 1007643)) (node (lf 137455329968316) (lf 747685508603494414) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 6715326495144419672198) (lf 139651063988300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216607263) (lf 8265042157312772997160) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 9150539936938691559502) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 1044926383753330726) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 8855274908481676066840) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 9371954890327439704108) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 950362886474530852) (lf 16846266603) (lf 16846266603)) (node (lf 3473761) (lf 7674692301558441803812) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 1008913529518686238) (lf 8781695117560772362300) (lf 11074084997)) (node (lf 130303739076749) (lf 1116998268757737500) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 131954818023496) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 13892837519) (lf 16107724912) (lf 13892837519) (lf 13892837519)) (node (lf 33539064487979) (lf 8855337962174994251806) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 9150666026733141884986) (lf 1810525) (lf 1810525)) (node (lf 8523817025) (lf 7674692289463813898254) (lf 8523817025) (lf 8523817025))) (node (node (lf 2080612379) (lf 864774695634042904) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 954857684640055340) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 9372063014101892137072) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 103364830920760) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952419553314) (lf 8265096191712208519192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551710789) (lf 1008906378532012078) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 950373881993625642) (lf 15906726061) (lf 15906726061)) (node (lf 3457393) (lf 855775192826708006) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 1008913530189774888) (lf 13356032135) (lf 13356032135)) (node (lf 1581229) (lf 1144037459110920220) (lf 1581229) (lf 1581229)) (node (lf 1826967) (lf 139652204838996) (lf 1826967) (lf 1826967)) (node (lf 8121147509) (lf 8560027917512914272268) (lf 8121147509) (lf 8121147509))) (node (node (lf 936836692953890952) (lf 1144021519950659638) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 9224218816401005428890) (lf 9150666011339979096094) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089183) (lf 8855392024062220468288) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 6936714443421567451156) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038557708) (lf 7084306412609045069848) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1004407179904008204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539273) (lf 1071964474192019524) (lf 3539273) (lf 3539273))) (node (node (lf 57728185999397) (lf 92362064068636) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 1080973869248479278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 7231754255613330292744) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506559) (lf 9002812842170206535722) (lf 3506559) (lf 3506559)))) (node (node (node (lf 92919001325701) (lf 1335342) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089973376620322978) (lf 837756396002197534) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272277) (lf 9371810780636921724982) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 846753699786588172) (lf 8523833403) (lf 8523833403))) (node (node (lf 116558232961156) (lf 1080971125838446656) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 131952670539816) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 8855365006862502707272) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 801730904363253796) (lf 3408159) (lf 3408159))) (node (node (lf 123705863954585) (lf 1116976278525034520) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512007) (lf 9371846803936382615596) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803273) (lf 116009483894820) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473749) (lf 765702100364902436) (lf 3473749) (lf 3473749))) (node (node (lf 90068884532267569981440010) (lf 954857684640038940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 1144037459110920238) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 6936714436824497684488) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080971123154092056) (lf 8707746001783609655338) (lf 1080971123154092056) (lf 1080971123154092056)))))) (node (node (node (node (node (lf 155659) (lf 94568939094044) (lf 855781789896474674) (lf 155659)) (node (lf 8633913990596238000266) (lf 376860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716473473078755400) (lf 105565330604086) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584161873) (lf 6936741458422261956616) (lf 7584161873) (lf 7584161873))) (node (node (lf 7379454317793297612932) (lf 105564055535662) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34638441930803) (lf 105563719991326) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711950553) (lf 7822347328837284118582) (lf 16711950553) (lf 16711950553)) (node (lf 17114816755) (lf 7231970430594467725324) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691192343) (lf 109964249628744) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956079) (lf 8264979106917989695528) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892515) (lf 8855446071655795523656) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 936838893184614436) (lf 3178789) (lf 3178789))) (node (node (lf 15100813465) (lf 109961363914776) (lf 15100813465) (lf 15100813465)) (node (lf 40136939708425) (lf 1116987273641558060) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 14161281080) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473751) (lf 8560054952304818077732) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7158066364012550996100) (lf 139651063988252) (lf 1071960072789655608) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 16643981340) (lf 11611234445) (lf 11611234445)) (node (lf 1728659) (lf 139650460008506) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 720654015100207116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797121270128132100) (lf 12886237248) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772715033) (lf 837756397210255390) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 1008908577555447866) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 6936714440123032567822) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560988180) (lf 1117009268907638868) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117047) (lf 1144006672785178664) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564549) (lf 9372026966613175435342) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 846770199171924010) (lf 3457327) (lf 3457327))) (node (node (lf 10773348921001831055364) (lf 9150449835259330035736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 12482723886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1062965521542905892) (lf 16040943787) (lf 16040943787)) (node (lf 3309923) (lf 8707745998485074772004) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 1116999920575774750) (lf 9003074071839315427408) (lf 11074183301)) (node (lf 34637770743823) (lf 1144024264971190300) (lf 34637770743823) (lf 34637770743823)) (node (lf 103367511432038938879508502) (lf 16107044940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 936836692819181580) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171593) (lf 878304194132918326) (lf 1171593) (lf 1171593)) (node (lf 105016045559987) (lf 1116979577060163614) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 9371846814931498893376) (lf 6241820701) (lf 6241820701)) (node (lf 8121098305) (lf 738678309751390228) (lf 8121098305) (lf 8121098305))) (node (node (lf 10671579283) (lf 1116976278524887064) (lf 10671579283) (lf 10671579283)) (node (lf 12953575613) (lf 105564659515436) (lf 12953575613) (lf 12953575613)) (node (lf 7449927719) (lf 1044951121154342920) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 134151156957240) (lf 3178821) (lf 3178821))) (node (node (lf 1035920284480454790) (lf 9150593950447406153752) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 1080966172666970158) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 950367286131720252) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 7231970444888118886438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 1144006675268616232) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974441) (lf 7084306415907579953182) (lf 1974441) (lf 1974441)) (node (lf 1777753) (lf 139654083887216) (lf 1777753) (lf 1777753)) (node (lf 8121032761) (lf 7674593209172499939340) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403094675) (lf 954865386523361338) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 11274666024) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764496) (lf 9371954901322555981888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 801722101290909716) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777367054) (lf 6862963498122637312024) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 7600896322462261133356) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 1062972117002059788) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 1062977066146562152) (lf 3490125) (lf 3490125))) (node (node (lf 128104447402149) (lf 92364077334556) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 139646433067054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 747685508200841224) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 878296495538143256) (lf 7010609518202224869418) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1098976173398360114) (lf 1204357)) (node (lf 24741897609229) (lf 131948911902748) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 123157516910646) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 8707628889501600137224) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 123156241842222) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 9371900852629469298742) (lf 16711884953) (lf 16711884953)) (node (lf 16846332141) (lf 8781496932788888633356) (lf 16846332141) (lf 16846332141))) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705591) (lf 7600923341861002149928) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 1008919572671742028) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1098968479770247204) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 9150512896649229615148) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052578913616040) (lf 127557510103144) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391835) (lf 6936777502612443775012) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 878301993499017246) (lf 8560172059089269456956) (lf 2483101701)) (node (lf 130303739125901) (lf 1116994970222805020) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762089264516544363790356) (lf 116561118134336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114419) (lf 8707502790911056789516) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 9150422816960100646942) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 8855364999165921312826) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 6936741461720796839950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 720660063086346376) (lf 1144037463741677664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551866527) (lf 8855446054063609479208) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443580645) (lf 9371954912317672259668) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 1044928582776586282) (lf 3277113) (lf 3277113))) (node (node (lf 8412490009117514285188) (lf 8855337958876459368472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 14227767342) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 950352991003951142) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 6936741474914936373286) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617319431) (lf 107213658374184) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 131948912148508) (lf 61027123585063) (lf 61027123585063)) (node (lf 2023641) (lf 123159127523406) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 6272631652368769122316) (lf 17114783987) (lf 17114783987))) (node (node (lf 1155209) (lf 954870335600754742) (lf 1155209) (lf 1155209)) (node (lf 105015911276715) (lf 8265096195010743402526) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 1116998268757835840) (lf 1810645) (lf 1810645)) (node (lf 3293443) (lf 846764700808478740) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 7084261376612771282968) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304800) (lf 116559775957036) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257863) (lf 950349690724188172) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 1062952876890751036) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174565) (lf 9372062965723380514840) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 927847081589604398) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1098994320172548156) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 8781496947082539794470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083657170948) (lf 900827139401121836) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11289668611578869858322) (lf 7379472335485979164702) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385241) (lf 7600896327959819272246) (lf 5973385241) (lf 5973385241)) (node (lf 136905708437736) (lf 7010528436916257636364) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1220629) (lf 1116994973108994106) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1116985074618056744) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976446263456) (lf 927851479636213832) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522841) (lf 7231970434992514236436) (lf 3522841) (lf 3522841))) (node (node (lf 8191075032088930599054) (lf 8855211858086892765208) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 9371783753541599313964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 950352989393338382) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457359) (lf 1099008062188847212) (lf 3457359) (lf 3457359))) (node (node (lf 11342749833) (lf 1080956277062172700) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 1117005965339246638) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341966) (lf 882793497022201864) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 878301993096364056) (lf 8707709972986590625834) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 1204359) (lf 107215269134364) (lf 8560226096787239862322) (lf 1204359)) (node (lf 59926403964941) (lf 12482723868) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 105565599039546) (lf 15101206729) (lf 15101206729)) (node (lf 16175177961) (lf 7674692286165279014920) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403045515) (lf 136350381572142) (lf 10403045515) (lf 10403045515)) (node (lf 855784546461073558) (lf 139648580960286) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 864793388137316410) (lf 680011) (lf 680011)) (node (lf 16443482301) (lf 8707800028486463782924) (lf 16443482301) (lf 16443482301))) (node (node (lf 10671546503) (lf 123158389325900) (lf 10671546503) (lf 10671546503)) (node (lf 34638307647519) (lf 9150449844055423057960) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 1144046255204073548) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 846768000148668454) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 7822239225953552613400) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 9150539918246993887276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 130856044986478) (lf 7449960491) (lf 7449960491)) (node (lf 3375457) (lf 1062939679261130788) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 107212987531294) (lf 8707800054874742849596) (lf 4630814725)) (node (lf 15906349229) (lf 954868679756480540) (lf 15906349229) (lf 15906349229)) (node (lf 8117540287063797563540) (lf 139650862661696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 8707529812508821061644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706443) (lf 15033172035) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 9150449838557864919070) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 9371900854828492554298) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 855761998687174670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972865490711134344) (lf 1144050657881211000) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019871287689374) (lf 9372026945722454507560) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15906676933) (lf 9150666047623862812768) (lf 15906676933) (lf 15906676933)) (node (lf 3244349) (lf 855781796473192498) (lf 3244349) (lf 3244349))) (node (node (lf 30239724216359) (lf 7822347312344609701912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 17046683694) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 1004406082405629994) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3285391) (lf 801731996895559718) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 878307491728326696) (lf 11208302727) (lf 11208302727)) (node (lf 12953428137) (lf 1144027563506122780) (lf 12953428137) (lf 12953428137)) (node (lf 1728663) (lf 123159530176596) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319049) (lf 1116992774085738550) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029098) (lf 8855446048566051340318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 9150512907644345892928) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 1062937482922655764) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 9150296712871999160344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 139649520484396) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 950362884863918092) (lf 16040911015) (lf 16040911015)) (node (lf 3408201) (lf 936856485370658884) (lf 3408201) (lf 3408201))) (node (node (lf 57728185999399) (lf 864777994168942620) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 1116998268757737518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 1062965524495695952) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408255) (lf 7010564482205951082538) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10268778629) (lf 1080958479508570156) (lf 10268778629) (lf 10268778629)) (node (lf 133603213631667) (lf 9371720695450234617886) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901705) (lf 9371783759039157452854) (lf 8120901705) (lf 8120901705)) (node (lf 136905574121688) (lf 8781415867995595816972) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 83572884127876) (lf 107215269232704) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356244535) (lf 109962437656616) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 1144024264971223112) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 8781713109969049321492) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140077751713934) (lf 954846689523777560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 950349691261059092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 7674593222366639472676) (lf 3375445) (lf 3375445))) (node (node (lf 1044928033423917192) (lf 900814488306286620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412361) (lf 1144030862041055278) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211053) (lf 1071944681372106760) (lf 7584211053) (lf 7584211053)) (node (lf 107212584878104) (lf 8781505956480817807402) (lf 107212584878104) (lf 107212584878104))))) (node (node (node (node (lf 1335435) (lf 116561319460892) (lf 882808885621522488) (lf 1335435)) (node (lf 59927477723149) (lf 13825064988) (lf 59927477723149) (lf 59927477723149)) (node (lf 696403) (lf 116560715481146) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 7674728314962298044424) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220062870) (lf 8264961087021922041886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608356753915930) (lf 9371810782835944980538) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 137455329837244) (lf 765699907113009166) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1253401) (lf 1117005968225271886) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 9150485872852442087464) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 9371900865823608832078) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 1062940782262845478) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 9150422813661565763608) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 9150666019036560490540) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1004406082002976804) (lf 15906726091) (lf 15906726091)) (node (lf 3490145) (lf 8560136017098110894116) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 9003056046445689634876) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1144019866924613660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974937) (lf 136352864600136) (lf 974937) (lf 974937)) (node (lf 8523817079) (lf 87970325921804) (lf 8523817079) (lf 8523817079))) (node (node (lf 927828394254614662) (lf 16644333688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638576115755) (lf 9150485867354883948574) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 9372026955618059157562) (lf 6510321749) (lf 6510321749)) (node (lf 8523751521) (lf 8560136005003482988558) (lf 8523751521) (lf 8523751521))) (node (node (lf 1946378259) (lf 83567984214040) (lf 1946378259) (lf 1946378259)) (node (lf 4362592317) (lf 1008900880973807660) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 116009215262728) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 104464342564920) (lf 3440961) (lf 3440961))) (node (node (lf 88859811084653856798556166) (lf 8855392002071987912728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1116992771199516718) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 1044951123436044330) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 936839987327336486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 1080956280485314600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817453) (lf 1117024657037197340) (lf 16174817453) (lf 16174817453)) (node (lf 2023623) (lf 131956428636256) (lf 2023623) (lf 2023623)) (node (lf 8121147449) (lf 8707601870102859120652) (lf 8121147449) (lf 8121147449))) (node (node (lf 1204243) (lf 864793393975787578) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 9372026940224896368670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826975) (lf 9150539929242110165056) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 7010501419716539875348) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 9150404810258172526636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 950367282910494732) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 1098986071956291652) (lf 3375437) (lf 3375437))) (node (node (lf 57727112224777) (lf 11274616860) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644899552838074382) (lf 1117002666804314158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 7674476113383164837896) (lf 132507192058063) (lf 132507192058063)) (node (lf 107212584484888) (lf 846770192461004842) (lf 107212584484888) (lf 107212584484888)))) (node (node (node (lf 11342651529) (lf 1597486) (lf 11342651529) (lf 11342651529)) (node (lf 1089971177395601554) (lf 954849988058660894) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564368585) (lf 8265042165009354391606) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 882782497342423052) (lf 2089211) (lf 2089211))) (node (node (lf 116558434312324) (lf 1116998271643877440) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356211759) (lf 136350717116456) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876131) (lf 8265096218100487585864) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 90170691354660) (lf 3440927) (lf 3440927))) (node (node (lf 12953329823) (lf 1143997876691910680) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 927836086473424940) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803241) (lf 122606553661476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539285) (lf 6936741473815424745508) (lf 3539285) (lf 3539285))) (node (node (lf 129205167038635) (lf 1008900880973791260) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 1117024657037197358) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 7231862342004387381256) (lf 7584211025) (lf 7584211025)) (node (lf 1116999920173121560) (lf 8560226092389193351210) (lf 1116999920173121560) (lf 1116999920173121560)))))))
set_option maxRecDepth 524288 in
private def p28686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf14732519d836e0a4a8cdc40b20c91c9e3df8726a333101c0b1519781e205628cac4df0232052c0bb51938c521a728c8c0f3004d0a663188514852f0a5c2318298a31f1954899518d894e12a416c50e989be43a28c5c4d922fd449625484a122494626040906ea30f13648ba47c98ae21f228c2c07700e2009a8c1c4dd0cfe195419386b08e671f443995181883e0d74216472b8faa1caa8bfc48909d51e063ea8781088d45f632786530a2945ee26c8415090a139a3a1c7450e851f6e3ed876f8f7e1dba8bcc0f1024d45de26c90faa2eb106c276505989be0cbc82c51738aa216228b8c41307d545be3268670a2db15e48b58514a2bb0bb48ae516b8b761a0c34d516789be459a8b4c4df064a449c8768147004d459e19090588e0b1d143825165810216228b1c7cb0e5945863cd86ed8f961bb28afc64b0c8e14528aec6850d3d456e22386e90faa1e028acc5e107c9455e26e832902e212e4358512989a2051427187970faa04141889128a25744ac37d51558d121a1c28a5153808203dc00e80aca2a3109434386268877108421d514f817a0f9a8a6c42108711c0e3a0870302c9452e2108434a2931e843cf51478b36182c86f514582860b940ac514382b2450687e86eaa1eb04f408290f502c544fe2038126a27b041488c513b8cfe44e6266869ea20715e488150738a9614b483951318c92137431786330cfe44c289bc0f12217107c88551358c9244ce26e867f0d6144c6357912f8bb2177428a512d891e04ca895c7d50f2d44a637d8162a24f137c1929125823205c2880c48f2201448e0a480b502dd4456237841f222944863cf87a10e81447e326911d891615f433a47d38faa1f4a874c32b02324162196c32d21d1446e26c910ca233135c17d814502c5445e1cb87798ef21f443ab5107891e441a3bdc7cb0ef54456218812722271de43e886eaa2231a2c32484dd06461ac2887c7790fa21bf2886c48721f5442e21891098ef61f2c37a8158a20f05ec0868132a20b152c35751038c9213742b985150d1217643575101822204ca87fc62f0c661452381c7a10e0543f63e886f2a1f7133427550f98df61f5439d50f7827a417487ac15921e71bec3ea86f0a103136484050f1890219c2877c47509c543b60a48170834b00dc0d250838126420a389c0690e261f3436b455b8ab6156423250eb8b4e17a2874c68b21cf195435850e5808202b2871c52d0b0d43862978586a1bf14b42e250dd8cce15a286dc6670bf615a239bc09d09751c2e39b870aa1b3122c232508f8aae169c84781caa1af0c2c59d50d58b42080a869c6170a5a15440f585868f6b06743da50d18c26161a867c597049602340fd50cd8aa207ac85644e5889a113c272427b833a09ea865c54b0bd10a560ce829503890a060ce828082db05b419950c98916160c33950c781320812862c54f0749024604880ac8e9f1e543a750c3808203da2dcc5930b710df61be80268f8b1edc3e2862aa18311fc23250bf8a5e1622839c60b0b1119de02490728cdf19bc2278676829b053c0a68026a17b14242f450bb8b361712366c6cd001142e60c8828904e11cde3e38736a16f1a6434880908f871f0c3e787aaa093065c8244729812602b236ac7cd0e511a9636a86ee8d3b1a7425386a4a16b017423250b38a961622858c54b0b0d42be3db87c486e30d541b8462d855618b211dc197008608ec0d550ad80b2071a855c53d035b065c0d647b581d2422a369c6d30f6942a63e68712a14f065c025853f036116762ce859f097506ce0cb853d0c4206cc007827e8e3b1c543e7871ca123078c0cb90a5035e13dc27c9090a14b002c00681c70a020812851c5a104094286070826ea13f065c00681b2a137065c84d509d832e06ca84dc043036542661aa804b0a7e0db284bc355009614fc1b7509586aa012c29f83708877120421d5093832e14cc0d6471b8f9a1c6a848c1c7211f0054102508d899e10e23a5c7c70e95422e3108280a113065c025853f035d421e3d990858f8e1c2a103c5ab013e081a841c5a704094206265847d09d141fe0c98051048606fa83ec7d50df541ee29b869aa0f3013c2a181be95cb2b942b28b7a89cb136427286af096a0f923adc7bf0eb5163e26c8485082e13a22c6c58f09ee163283bc4d9090e13aa832c4db20c935762d385ea9ab7356c6ae8464a0eb16a410243ad8292009a1d3c3ad089a0e9a839c355086614ec1b845a38b4a168c25d5071891a04d2837c48d026d41b63cc85718fa21de22b7c57109e215ba835c4c7085e055c834c77b0f961bd2833c4c302ae138c37987d10f310f2e1d883ca9aab35541a18d56a0c7121426c840920c61294273506586f20faa831c37909b210241f350618d161aca2f7c5a7041117b62f785010bd91dce26b847b020a0ac40b38129080f1bec3ea86e88273123c09b412f8272114409742d787160d8420387490f9e1dca16ac2d709720b5282fc263035e003410245d78a82165c2eb4a2d8a5e16124ffd05f145a0b8c4ff505f85ca0ba45b5505d89ae04f4828505b8b7a170c28a5059829605c282bc45f089e415604283a8a0a7230445f8514a0a30c04825504f8bfa17e481d504d932630d41518c12a09704240b140918122025425d5049808e06ca72cc0e904fd37fe0c781a49bbb37fc019802f1bb937fe72c802b1bfd) (ReplayFast.packedGroup 6 0x45d2377c6ef055a1b0c4b946ef8dde1b0c8ee46fb880e1bec33f864909ba1abc338862f0c6621ac436912e8e8b1f9c439917910dd1d0628a90ff0c8e19b2381c5bf16811bee5a391b923aa2d42379d12106891bbe3618b6e880f2d1c1968ae3080e112c22786f30cfe1ac417a86ef090a123423f91db0df6476c26186c912e22db45cb82e501e245148e683448ddf2b8c1968b47080e1bcc33f844f08961abc2f086b105ea119c3a08b4923b627fc23e839302860b943cf86ef0e8a018c8ba8703172d1d165ba8b7314de131c07884d321e91c0e8ba8a71167a2e2c05887728ddf25844b4894b09a61c0a1c9c5e112ce2d8c5b48b6700c603c41ba8b6502460fc41ae86ef07261d143ae49ffa3b62dec4ff8b9b028646dc8f290e714e52d2633f844f08961abc2f085c708ce12242418b7717362e4c5c6856709a60dd45c183f107620d741eb8b4907211bce379848523551be63a286f896f72db43648b6a8de71bcc8d6904b171e11f48ed91dd0d7a25c45bd9179172d47764b98b7d173245e60319175898e03c4091914122891bce24491aa880f2d1c1968ae30de6476c20391af23c219fc8d986fb96d627fc5cd814322f2439c8db440795c62d1c37991db065a1bec8ba874123aa2ddc5b58a7312da11e403181050252101c88c5175a35a477237dcae3168e1bcc8ed832d22ea19fc87386fb23d20b943cf8b9b236f25b459f8b5d05f219048db51e98f3e2daa8bacb47235a2e3c3cfc4cd22e91bce5a3832d15c61e7c8f086f3236646bc5b589ff028645e41578b9aa2f346bc5b58a7305f619fc26e91e522f146ce3648b54968316ec28a46f3a2fe2d441968b470f3e478433f90e715c6130c3648b6d16be2d0417282a123661cf43e886f3228a03bc8f3c10d02f2020409851e1a35646be266917aa35746bc8d58b9aa35f1b248d7479fa3c213743cf818721f51e7e571832d168e1e7c5a851e589ae178459f8b8d0e0702c438151e387e22e0a8f0cae3065a2d1c3cf8b4723bb2e3c8eac4d9099a4772825cb6d0d7a2dba5c7d1af17351e7e8d687418cfe1bee37d86c916f51bee36491d502860b945c7865509a22d7c17b874114ea412c37d87d50f2e468c8f14741a3c21d043d0879f2146478a5c7c4dd09a21ac435782f50bc2478c3cb879f0faa1e8437d874123c2439c3648a7516822e3c0588164a3c711c426184d10d92138c1fb8b8ea3c31b245a08b5f23af0a848d951d58d922db28e4c64d0ce945d626c818122e9468e26e85e122f31abc35986550665453e26f8379081a453a873c4df0662439a7dfc1b71f7d428e26f85e1017a1abc22f917096931da43aa4435883e10ba196cae30d0a428c19684d9099a2d1c8e491d7090e139c8ef8417237e475421a8b4905ea468c5ab4b49820a04f426b81630df61f5439d86e9068a0b8434f8b49239e11e48bc4435a392258a1b2c43506ca17128ebc26b15c62d1c8e490a3065a133426c917b23be113c8eb91e1060a2cea8f0c68516aa258c5ab8b4916761abc03185e10ee602c45a651df89b2477620d84e6a3b70abc1568970a3af475c5a351d9898e44560789114a3af1af45aa51d58d822d4a886c4d9030e44328e6d0fd0e79472619691c78912133426c818709d546662cd917ca11b158c2b38b788e071c0c1a2496585c2056221cc37507290cb6851813d0d0a2b8c1968b47238e25944b682ad020a466437d87d50dd21bc4846846708de2e4c21086351706132421c5199827a135c82e816316ba0c248e08b9ca11b45e40938b9316c303bc5acc481211925968e3896508ea258a4b2cb47239a0cb45a391c90d8625945ab91cb09022d3a4b2d0a3168e471c361813d065a2b8c8e484d70d0a2d848d182f52396122c4b282a120a2042437d87d50dd245e44b1496589ae2d644b28063055a04148cc812896c304f426b897316c20ab408280f1227e41428e3d1c716a1442e263910aa3a71b2c5a951d1891e19c28e7c635169d471e19691c7168d47368e091b88a9f19d42a78464a38f123c8e486cb0d861a14435886d16a62d5c26e864923461abc8a891c70cd9472e3248670a39321ac43686cb0d862d4c8988b56a38f182c163869c887f21cc4389130865b2b8c851813d168e10fc5cd82af09ae1af45ce84dd065a2cfc5ae8305036e414432081090e5b1bfc8b18292887f2d1c8e3843f0d962e7a367c0090f2a1b3a21fd1c70986428c5a3813d09ae1a1457191c9174613741968b5f0542414418081090df61bfc3ea87cb0f2e1cb45a081b7052618f421f86af09c62e1c2f083f3171d47263618b46a38f1b245a351c5820a049a8e1c60b0d3910e6267869f08720b8407781588637135c18d904aa383137419651bb89ae0c5c825515986f24562851d1bb214629aa8dfc2ad12c546f626c818122191da63ea8768a147060426684d922ea09aa095c19b2145048e09584410245467618c919ca2ff133426c817d22fd46ee8dd8a6aa2a31924898866d22a2440a8ddc685168e46c45a891bb234646e28ddc32f23731b0c5ab51b7820e06dc8d982930e561cea8dac49d09260562846c421211946ce17f8344a3632d1c5aa86c916a146be35e8b9ca35b1b248d5c6c317451ef63df87bca35311442318670a34f192c2b9866ca34b1194336857d0705468e26e86490d61423631a908ca34311bc8bc519f9f9a)) (q (ReplayFast.packedGroup 6 0x49b62c18674a437051490d4a6d820e04140bf8a6ca4d749ac4b58475172549ae237846912d949a62f285e30a29499e29b836ca4c71abc35885c705ea498c1ee431b827a0c6a932c13d02c50e0e1c184648ecb13141e587650859498e3b8870502c949869158160a4bf41f40b2525d8a760da292dc5bf06d9496622f83aaa4af0de41f25255929625821e6c4990799494e09e815892cf16fc4b3525187621ce2927c4630265493629d836ea4970dd48ac5249891e491e2bf8674a48b01640e552438cca3d12920d12b09c548fe5a08588a47b01fc097523b8cfe48e632486aea46f01fc09b52358b5e1a6a13bc2770c4d48ce23181368f3b1dbc3ce5231821a04da916d22d086148be21a922d8ae21e64271522b88860f62914c3f322b1489e186814521f54896242841509dd488e266858ea4431a143505161a2c244a290fc1070556468290ec33102e1445e1ae84c5222e10d290dc3150df54866022836ca42f118c0b852158afe19ba8ced19d0861484e314842ca2f345e40915211865e4832907c01701ed483634586b0a4171ac435782f50b8e059c1ed92098ede1c02903d12307511d6e8898122872b111c3ad839486e7107c1d583a706e60d6c3688571085948160a581768ef30e5c2d1c77908590f862d183e1076d480e1bc83e6a403469c8ffc3930d3d47f61ba83d8a3f700fc1b551f98a6a19ca833c11b20cd47de24384e6a3eb041409e8160a3e71a4425d51f18106122c2c18b66a3df0d7421a91ed87921d963b2877c8f9313141ae87c9086947ae23e9176a3d3039c0b751e782de052c19a51e5899a13b28f0c5cd07b9477624384eea3b70ec41ec51c98b5e1a728e1c67f0d65435626480f123420d7486a478d8d9e1e328dfc6550d6146de26691ad890a139a8d5c53106d9468e2fa83d6a33b444c0925195899611f427351798cc610c28bac04b0a7e42728b8c2f5231d45b62f091698cfe1aba537ca6f0d5d45661d883d6a26f19fc82f5129898643ba891c45f0ce94486024836ca1eb18d433750d5a22610d2852c5c907ad42861c986aea11f0de41d15079807600fc21b506b8a6a14dc336845f0745419e08a80268ebf0f241eb87690ebd2586241896086cb10841b242d786a20b5a82fd0a323451f5608c91688fa3135c87a47cf898e44da3e6c41f20d51f2e26890668f8f097482f47bf8c8a46723dcc47522511ede20591588f63136c8b841a58a5606923d7c19921a91e9e0cd90d48f4b066c84747a1832a42823cac1d920f11e4e0cd90a482cb135c0b241bb832206ea139c19504e509c60ca827084eb065413a426f832a09ba0dfc191037d06f60c881bc83f7064c0fd41fd832607f21b0c35106c10d8e1a883628347063c0d143d989a60f62218c41f086110b620f842c82d3135c0b4416189ae05820b3c4d702cd1ab626a86ac87bf134c1ef43dd89a60f721ebc4d307ad0f6e26983da834f063c0d341a1831e06823a9c7a10ea51b6e3e386da8e931f3c3a447098f9e1c223c4c7cf0f611d963df87648f071f2c3c147878fa21e1a3b0c7d10ec11ce63ea87888e631f5439843778e720dda3c8c7390f711e3e39c87ae8ea31ce43a846e78f2a1b9a36ec7950db91cbe3db872e89eb1f3427a46cd8f9a1b3227ac7a509e91e363d384f4893f1e4c24f478b8f22127a3c4c78d093d1e1e3c7849e888f1e1c22347858f16111a3c1c785088d1d4e3c484468da31e0c22343778ea60dda004c6d1001144162a181c18322070287dc10902c7135c0b150ef88ea138e26884e2a1db04340b8505189ae41425a0c4dd1681433e24791c8a19b12348f350c789be43b2856c18b230d424626e90faa117064c86750838336431a83ac199215941860cd9082a09706748454e59833641d25c7c4dd20c117be0cd85ee8363065c0d8436986aa0da21b7c35506dd189e2128626835f065c0d741ab832e06aa0e4c1990391072e0cc81ca8403066c10044ed89b213b2275c4d909d513a626c84e889cf136427341c78332071a0e2c1990389070e0cc81c2886f108421b43b786b20eda1b5c35506d50db61aa836c87cf136c1f344ef89b213ba1c1c357070508260cd82088407066c1014205833608121f4c4db07d10f9626d83e487d7136c1f543ed89b60fb235bc4dd0d6d1abe26e86ae8d6713743594283833a0a0a13fc19d04fd09f60ce827c971b067472c4b83822204e20bac4df02e905be26f816e82e3137c0b8417389be05ca358c4dd0d611ad626e86b486570cac8ca4b7b83324332103c19b040d2dbe111909096d719c433791a70c8e45b20bbc4df02ed2d9e1bc840d07552d9623a84d1025245848774b6389162d262be866c9683194c8824a6f8c7218c489749ff8cfe439a4b3c5bb22f92586099813701e646124a5c4df224521be32486748ecf1e843b347c98ef20e42334c7c90cd102d605a80b9004d1f9e08690588fcb05f4874432d865a09aa3a2c66d0d36157c2d786088df7135c08281628ddf131c0789144880f25bc0788b9487271a0c3408514865b2d1c57184070df6123c8df84070df6119c2478481168e121c571832d09161f9c26186ef0cfe113c22586af0bb217741c9814305ca1d143f2886e8eb31f2c3ac442f883e03c48a29069085d21be179886c8fcb18a487f8871226e1f92436d1c30cdd1f9e5bb8b6b172625b43b9c063055a) (ReplayFast.packedGroup 6 0x7a40f5813726063fca805c15d2266194c8c1901b050e402a80dd1832266194c0e2815d1e320a2479f5019976207e4610500f899e19fc8be863925fe1a6a805cf3f051a071478a500984223b5a803c2ed05e22d147db82f1230644cc0ae8b4308c6113c803828705120aa41558f1915c6258c0f48136a00f435c79f4fd3861606dc78c4fb7a26a0bb48c1913308c60bc47db8c13218e4ba27dbd183226a0bb40ae82f10cfe3edc6098f3f05123c6435b801525d13ede54a8c13061a0c5c5e44f9383de06aa0aec2ed05e219fc359815d1f23169c1014f8d98423b9e3628c229cf73b9c7c68211041e39ea7c6cf93042e39420aec15d23060bb431282f1226a4aca773cfdb1ef608747344b5f803a03f20aed1330ca6460c13181c502ba098c5af9133089e460c176862505e2194c231867f0d6644d409b81331fa600ec0d58f351dce184c7c68f910cce4062773cee70cce198c80c90e120393b9e01d81ab1dce3e347c8c21115c607740e78fb89f1b199c7c84ee7810216320aec26316be460c176862505e244cc329864f0cfe1acc89a900701f63f4c0ae90d1201a3edc7738fdd248a402c80d900f0a6614c47c69009042210ac5a7500b8a5e14f48058f8d0c02074c108840713dd49163098b3b2036084429e8f8c9fbb18ec7ee8613203543468c1867f0d660bc4176862502ba4bda7eec63b0b0e406a7e9cfd30cce198c7ec8fdd0a5e4342803c263226a460c5af82ed0c4a0bc489986530cfe1acc267869b0c7249140ae8fd30cce43447ec415da60205748035245a3060bb43128f3523064bda758c44f248a4be48be801b25e1057612082471f6e057475853058d8a3082981d2f726034c041558b4303f23012980c96303f2260a97bcba5055625d25afd18305da2d7c3128f22a5672d546098c2525662ed25afc6950cfe1acc2cd913323060bb431282f10ca6118c89a860f04c6438c80d92f716be30940fc8a81254e2efa80dd3012036198c80553018cce198480752ff889e45348a5853725f14bf65aa8b5116db1b145a94b5f96da2d7c9538a74a5f71b1445d52f7a5ee05d297cc023004a45f297bc0bd0bd54bd629c81aca5e7010407e52458022004c8be415d8aae49120aac155092a0572978c0f7004e0d5421b52ef8092009a976c4cf0b7e18e434d52e996aa2ed4612820106164ba2975c3db0923124427152e983f23ca224bc4970f054b9e023804b086d29be27c85ea8d6f072c32985570d6d0a463508a6f0d3d06560c8819505214b9616a82d9029e0812093c47b024d45368a592e52299189613e86250c461ac2972c04901ed4b8e25384a905b5045e230811707ce4b861da8026a5bf0fac1f48461096e05da96ec5010b0902d696b80b494df19fc4b38a6e888f1dbc22340b5816a0eb696b817502e6045c1d64079a2fa1ad2039c07900e6009a94dc043253545868b091a087970d741ba84bf07954ade95b86a0a5b7114423083a881770e0405d83e6a5b3142431d52b181064ac296bc147022605c296ac27f003a0812969c46909861bf483e90fd0ae21e5c0ab84350786138a968c56b259f01a4966c6dd0f594b2e1d883daa59317043505275899a47ba8e7c107239d47be899867f0c9e1a7c93a86a0a14b0ffc1d883752149468e1ff83b1234647ba89fc0f108de04f489f52c7882213b2962c46d08ee26aa961cd1f0b9a2fda90bd21709d6113c2289156a583121420b83aaa42f12a42538329242e1d8e19486b087970f2c3b28763257f1d6495ec66107210e562698375072919a6236866908614456263810722294aee09e86faa573170434e52b78a6a18ec28485c4a56b02c4945d28b02d144fe084913f21f54ace18581f91fad4ac62c08419074d4abe22884eaa55b140c31d52ab808e4aa629e909ca54f0c3479b52a59766308c0fc8b52a547041489f86fa874326fc35c89c287330e841cc8464a54312fc218511787fe445a4d6c46908de11ac4d6529fa52e0e4a385c70b253b4a4c63486bf18c94a5e29792968e17318c62f86b918c10bae6128c270d72308a0d1c1a30e160baa94dc539047a427294ac0bd02dd4a4e94986c50d76319a949cc5f0d72318a93cc107024d49de1ae8434a4d7003410251cf820a2a828ccc40f09d908be117812a9adb02c46b6465f8cbe1e0a5cec10524361bfc33186ed234125b6895927e81ff2e6c4b640fb81fe003c07d4b9b84d22d1a4b6c96d16a52e1e245857d07452d7633f82ed064646648ae496d968e062c4b64b3f890e45ba539c7390de129b631491ca92db2d1c4b68b9324ee2e4c2f986bf1732473c949496d968e4a544b6918324f22e745cd496da52a49ac4fa8a6d12da1b144b84a6d968e05fc5a38a6d14e62cfc5ae82ab17352cfe3628b5494e703c426381270dd21bb483e879b170e29cc5ae813d23762cfa5c3c4e30d8a10045c352998132009a94ad295168d4a5e296869ca52b2d4435f8b57069644d2949d135069219bc34e852d0d3a19fc32490bb0d5d4a461949134a51f169c102528d8c32139a945d20907b94a260498204a50f1cac3745285807e0dc2941c35909754a06058816096e72de42f08b72a4ff12fc271527d8bc20f9293dc44d07c949e636286bf174549de3628b96973b1ae45ce51998d4214d489991990d6549d629a863aa4e741f490d52718d762d5a937c59b0a29))) (q (q (ReplayFast.packedGroup 6 0x6bc00581c69ad335a410c8dac9b5333b46b3c5d319ad35466d48d591aa2086c6b347c7833614e42d087c6845f024c1174795833a066c16e419183221e52995c5010409401e0219006a65313e40d75327808a0dc2992c093040137462998da1808606ba22cc4591b41356e02b80dc88b3116422d845d089637446ad53238aa20712990c6c316614c7e297858aa63b051437d43cb88ee0f2a0f9c53303e600f40d7531183da4c426d4cda9043a08646e5531b8e1e1b74032531980d24c5e36e870ea62b14042e24da99b3e087c6d44dd1843a374251fca39147a1aec51f5313854e44fa988c55100ae0722987cbd317b21aec5eb530d8aae0712985cc0318021b145fe530980b2070a2dbc5910b6d175e1ea85d6a60f1544974530380ae071a980c05703854bfe02b92fd8aa2071a97dc04d00d14be60268064a5ef42a493f52f18a52187c31552e9838e006c28a52e593da1b0c4f95275809e49d296ac557038d4ace02781c0a54b136c26e85eca4ff014412892758a8e06fa922c0990bdd47e63cb91ef88d249fa895c3c1163543865898b0f07e62c32846c56b20531e3c38c501b8aae41d20d0c033034140562478674a02300bc6ff500b8b4208a48414fdd80d23f663a886de9f730dd41fb83d89e273c4c67983f71a2133be2008cee9f130fd41fc8cf099df0fec2018cee9e270fcc1fe8cfc9cd312042678635229539462ef837f07c90e7e1cf8531007e0dba571c52d23f1025e0738097004d1ade02c86b6909f10f422184e32256058a31cc119064a05fc0ba42d5890601dc07a8130857700fc298839f06d90a1e2d08539045a171212bc22d25e9057689a867f2266193c0ae82bb0c7213f412b8f8884db0aa40db8fc084af44d433f86b32266194c14382bb0c7213f42858ae30b8a133c136815d0c9e460c01284fd04ae08a497182831fba2302143c28709ba0aec31c83592266115433f84bb0a16009401084fd003609b40ae86530c9e1acc89a918304fe183c2e28257045208d40e4902905aa05440bd8f371e2639a47918241109d0a1e0ae913523de0aec31c91330a160a1a571c67f0c1e1aca43dc8d10ff6208488a89228577097415d4877899e0dc215dc2691ca2098c43b913510f609b40ae91330ca62d745718563057539460cd815d033a065c1368e511107004400f80ac8577066c0ce82d503323ee480890151fb20aec12088829fab14dc29d869c9ef7290c2b189e487970ff41e54efd93de15844f24e7b95fa158457b463984ba18e2572cae3211a2b945cf4e699dfa3c4c0e98f388c73402c734815d04d219fc899844f0c7244d493a92fc9cd3402c27c815d2266194c22f867f0d6639ec4b385350d3e1294870867f02ba39ec29a869f09f214e480d92e304da460c3128e519ca23dec7ea82191cd13dee106820f1cf139467bd8f8f04263942916d22d1f3a083c744522d8426083472d518d9fd639c410c8f84a03719fc0ae820b2266193c3599183203539ee10584f904da0574899864f0cfe1acc8c186a10d3a129429e918d1cf6406e96a901a9cf74b8c3128e7aa31b44cc329845f0cfe1acc13490e1a18e17aa805c15d2266193c33f86b3226a45f42cd8f898d421a74267863a9ceb39d47c48e6d042239527c4c217201539d67468fa1041e3fba72fce5f042608647c44e5f9cea083472f50d7867a09740c280fea1a3085c81b50c7818203541f350298c16438a80ec021002602b280dd2e51f21401e29c81ae9fe7181c2b545b38c0214642d942d988d248b2136c15d2266193c89a82d9200e133c266826d09fe18ec34e886b0b8222fc97d88b484db09a480384cd05b244d4136825725f93e363338e7c84db406c0ae91330ca644d45ae826d1f1a3fcc15f82b91fd93fce81482bd1fe53e3689a91330ca605745ae9007099e0b64327845f089e3e346328aff16aa23042b2905b187e407434e4f8da26a44cc329815d16ba401c26782d90c9e117c2278f8d16a622f457e905b0ace1a7461e901d8c7614ec1d480d907453e3680384cd203909b689a815d04da401c8c684cd1f1941ee0bd817092db11a44b6501d8ac61b1457d501b82ba09b4803918d0cfe1acc12e8f909f1b3e34612500784ba44cc33f86b302ba1a842cd844f226a47bc31c900685b30574899844f0cfe1acc89a820b05b247bc3508639201f166c803c60f0b89302e0c4917696bb4a5c2c342d9981613345ae826d04160b641348f8c9fcf38f41068e38981719fc359820b04da0b647c884cd16ba057489986532306098c13481c51816401c18581f91fce3ec417381b713bd401e5d986c517613f9e18581f91fcd302e50a8ba518160b9c0529006a01708747bf500783f23f9c7368faf018209347574b5da26a460c5ae8c129f87010c0d542d982ba19fc35982d905aa053c9474b5d84da057489a88c1117e3f0c8c68b5c9f8744d410591330ca619fc3599183184a3e441318aff176a07147dbc1b7061607e47d84161a48205827b9c30d061629e2731cf731f864a6c7314287889e19fc26782870c73133c31c907b22953ac687e8154850f403c0108eb082bb0d340ae91831f6e44cc2279177181e1b141348c1082bb401c7db815d2266113c8bb82ed05e2118c33f86b32306402c1328f91203a406c1438f24a0373e4480d8fe0a03b406436292a4a0373e4414486671e32) (ReplayFast.packedGroup 6 0x1ad2a16c7690f2e43ba975c70120fa1dbc3cb92eaa8570dfc3d85429862e04f487d542785de2d1a46ac40111a948ce2279232a84b0b9c5a3542381e210c2a10c011004603daa0fc67f25da193aa0ec2e72651193e32786b0a837100c2008cc2a833171c9e75417930a0acc57a541596261aec58c541384223c9aa08c02f0a4a069aa07c04701f950361ae8916a79b2d049e68a2d0d35502e15282b113314cd60249334a7df0c049f75409889a0f9aa03c7910e31501602381aaa8070abc158895aa46b18a491a54018b820bca8c3c4cd230d4ffe848844f2265446683e9118a7fb3f541b853fb808e4e7a9fcc2e926511cb60848317237606dc39653f7808203e2945c3f906ea02c494552cb87e602c4965528b8622173494551e186ea47829fac13d0f994fce01781a6a7e313d43e05329899202940ad422b8086024c115932904094fbe1828bb888db0d74236924aa7db13942f0840f094a129c1f2845f0d5d492e1f8924a8ac7158c67985671649158e2b1856116354fae15892a2a4bf497c39d4981854a0ac44c051db87e6476a236c77d08d94fa61ae846d88da13142164b03855e0a9458153e78a6e0da29f2c67f06661ac29f1c379081a4e129f0c40f23294f7e05892628813121420453dd8b560eda9edd02d078e3a229ecc4550d5d4f5e27b85ea86fb0d5c1be53d5881e2e429e9c2ab180d4f1e1c993c6a7a3158461444e58bc2103c8cc84e509cd4f3e32a86ae8813102427353cd8a5a16129e5c3b110394f260c8804f0e252ef61828301177941962069064a08719fc964416987ea02c40b4920920854f1e350869f0c62416a3bec76f0ef9127e3b7849ea78b17849ce4bc5860a0bec5e246598a0a143c32c8f7aa78713f42828584a6bf14141ab850b06b24d7a9e0cafb0552303a9dfc1ef27514ef6088829ea7770a7c14b865105014ee630686aea76f3f541b44b5d96822d729dac53524a54ece0748280a763070c0e2805b0ab54ebe0e3805b05354eb604f8208a35717cc2b18e7a87370e6c8d553ab855630528dfc327237d4e9e9d38f44a75314f41198da0a74f3b5c0908df4822b0a5c14f811505014c9e29d9326a74b195435a53a3889612ea9d0c53921394e7e29e81b0a73b104c1f4539b8cfe1a829ccc323171d4e5e188931c96cb01845b253958bc219fc35789670d414e4e17a815c91ab0fcc66a48d391a62354013539186f20ed296cc4f925b141e60fc82c486cb11fc1b25047a0f204c2821c5cd25953bd690483d88927411c77a842b20850f3624983cca01b40947f282bd20193dee1ab842308c93bf67bd85671df94e3e871852d26294e36224845702614e2e27c85010b15493e227924ea7134bd40d693878a7a1a6a9b5c19d03320a729b4c11126d604da96dc08126d24b6a9c2c3ab074a207e2988370903b107c26287869023207440f80268b47204c408802680df168c1c8406d80da0004037482f822248da416c82d105e009a957c17302ea12a49575383881a480a9c0c44d09d14dfe20884e9089a11441f39347896e05ba93bc4c524ed4ba60cc92e8a60f0664983511788d6445a3e4c46b0f9141ae296906aa4a716849a34f1399de3c4a7c4c3fb1f110b6625f82d886ef130c929435386a60dda9b9c4dd26e54cd629d9334a0f7043483d4f93807a3e4a962c47b25894df604c8200a6f7121c8e5521d823248723dbc4dd0f6d06960c781a48f5f08a43d7537984521e9a917c469097e48ba860c10d21814cde23e93369817122460552178306485a970c4cd23ed0fae1f583e907024b82860c17b22cd193e329864f22aa44bc35943e1884243021ebc3f706ea0f5a04dc4bb01360f823afc3b10ebd4dde0a5816ea6eb05e40868137129646127dcc3b11f714dce2118357091e1924232537185f20bdc440501fa04a39f41e3901ea6df0fb420e536d8d7624ca9b5c44f05394da628284fd0b164d6c2c3536780fe16229b2c35506ae141427e8485082e0e8c1d280830b0d4d8e3249014a6c311ac23b892688bb117409b535f8bd20fb29aec1ef035d4d6e20c9354a5b70d541ab848d075148b696d906ea31b48b48c6516583ea141427e826922c949ce9398776a0ab067c73a821b1cbd0b4616884ba8b0312341aa83570b0241529acc4dd08460d5c450c65511414d5e34284ba922b0fbc5c38909922a0fcc1fe8908922b24541fb8906a6ab0d541ab8081091a0e929a9c41324f94d469a886c90d8624da9a8c9010d76240a93ec35906ae49f25c3c35506ae2e1a9a7c1f11ba14cfe99f84bd8d96145425e88a89157123c21183570c9a22860888464897b0d64211802500424d3c26e815d0cfe0c8c19481510976203c26784bd23060574194832305ea229441588a1116222ac0a190fb08d21004920534f8d7e23129a6c10d22594d2e194815c92db25b40b1534986aa39a29a3c2290b894d16245926ca687123c8e55341858e0a0299fc8b90a294cf636288b8a67723dc1ae88f8a6732474489835d1251049e1588126876b02dc1da83e6a3470dd4264847906ba03c421a87c90eee1da48d1508f8816423a99bc4cb086d4cd6219836e8f9f11bc3e7533389124242998c099251d4cbe022932d8a6e0dc266dcce119b61aec66f4c9f841e356264ccc9f19321aec64e530ba6164cb45fd86b917f14cb635d86bf17fd36b62a881e30a66)) (q (ReplayFast.packedGroup 6 0x4440868332a967133427354b1883e1bbc37c8784a95f13348c554ada38216a47c886aea923492c23884c1292143662c485870c9a4362827d4ad209e40d42fa9036a95b40e481e86032081523624084cf291918e605e8638a3d3043409b9375018e47a281fc667207d52ae0ed81d51ee952a62a5859b267d529e7e481cf1f392d7633f8b5ca12707c4849503f8cc640faa52c0e9171a0c7c14054a38bb6495aa50d0150a5e4d0a88cc44122321bc23f3c1790fcd527e016851b071a10ac1b18495892a15b2a4ec2311f254ee626693b8a937193414d432386460572a4cd101170600ec07e54978c821cb295ac375256952561329074a0f3050c1739078a927259c3079168a9231e7427153b9a7724b8204dc32f241a1acc2318455013648129dcc67f0c924ee4898869aa91f0bfc1a290f928e9440e88186872471523634f866f0ce215341c94075821e01d4837548ba2fa45a2a44c68505de1a82a43c457089204d2a42c52d0cdd520e79e94831dfe086c10682191e8a3c941178e3ea907521476681531c7e010ca418263035d5216023909d290713e429c8f45042a087c79292891c7d509617294248d6b192435a436f8a620dba8f3c3c107160d822fcc48909dd171610585c4880b17e42024d399d363c0c1238efa880b0f542024d3799aa34843618d2699cf34dc69c93c10d8a1ae467350e398d230dc3648c629f5b185c8714f6d836e3a727b2d1e7067139d673a85ff0c0a3db273acf650bee3d8a72fcfad15fd393e73a8e5f043e085472745b78bf216daa40c61f04e5069601881a500d151fe046908b0e3f02cc373871ea8fb147c0d351578512455aa3dc1cf034d51e618487d0a4f30a8c93c54778302488aa3ac0b10212059a850c5e122fa42828d6c417235951ce0c3918a86fb12341be802700ea0e923bed2770efa0f62a1ec14702dd4c5e0c4918a8eb71d6c93b47db88221f6a77ac0b1060a05944278ef48173043c0bc80b902dd16e610885b886f70dec1d44d3b87660fb269bd3171a6e1b043658d3a9a6f34dc3618d3ca78334e467586bb19c534e635e86c70d9234e298bd43d19c9292e99e892a8a2312fc26084c31495141e288850d0a0e13fc82941a5a62e06929acc5eb0d5d058609e84730986058259ad359166a2cc435f8b38a6b34d6459986b9165d4d6635d86c5166d49c60c0858ea3570cbc0a5920d171e118c9988176a2af42a436a92b309e609ca7ecc51d071a01b47e9cfd906c13eb658086bb15f53cd679f8f25057e3cd204bc17b021a19248ab4055826e04cc02a803b012d1f5629981b080fb1f5403e8fad23561aec7e951ab80fa1f547d691ab16a2097ca3951aba1823f4c35386bb25263084607830f041609949be901924e23ec27e9d0c102f64f04a3991ab1fa609949ac547382ba4a4a9e0c15d18294d660ae8b00a35705745db4fd382ba3f4c6134fad8faa01f4860832925260d1c132825f26fa46ac7d68e6324e21aec60a8bb7036e2c02938cc0f176247ce0db8afa9f5b3eb435d93c09f5b30541548b009cc73eec7d68215041a084c73151aba4e22d423eac07d0faa09949845047884e108407e46998d3247ca73dd1ab1cf6159c61e47d580b201f40bd810d039615648ab929280fb05ec860810d224e0c9425c8149028e05d49dd819900b21f54823802700fa00ec09b923309120a6c140850321ce071c132929280fb05ec8938149028e0434192817521824eec02c81990faa411c013924f025e0a6c03e82810a0641d2823c50f00260a0407e924f05351f56086817b064a05d4893814721824eec02c81990952120c82387d526b223148bb86bb1171411e24180f5208d51c6310827c8533133c97682990d3551be026946d805601a2939c51d03220d843a48714973b11bc2638b9d24e6508aa19c64b0c8e145487f9432a8d7178491d5469802a071a2adc55b0705519e19e898120994dfe32282928b5316a4101525189a6130492840e781ce03da3edc0bd26fe060425284a907ce1276230816e888b059c0b28443088a126c24e83df0fb61ab2a32c68b0d5d518e0158519078e51861c68360a8bf133c31a915ca8bb171c236545b88364772a2cc649249116ae2d58204a8af03c495153af830a20ba328c2970a0619449d7545581e21f4266ecce10d7e3372a29c1110c9a4daaa28c57d219d50be3658d32a5d7059c0b28441285d0f7638092eb0ede10f41ee537f83024dfa835c48b20d54a8623492a0885b11a421642778ca209da93bc46b24ed4eb62d593aca34b469c8d241178226045a3bcc46b0ef1435623790d4a33b11bc8ce42d780620b5a8d1c3f52345513e2bb866ca89b171c356544b890218d48b75123889a448aa24c301060a2efaa23c68b247115e62bc8672a88b02c41ed54438afa19ba6e6c5570bd535a66b48dcca883109c212827ea87f0c141848bb6a7e34fc43155431816250c2a1ecced0d7e33a2a1dc79d07b150e615387bea86f34a435f8d24a86b0fec05885cd25d6059aa19c5790cdd4f4e0828166a7234f4c4c2457b881a4e422bac57b0ae950c618281668aeb15d428a528388464a0a930c4250c75049e0828126885b12fc21644998ed241f424e849924c112563a487aa89231c0483e876f0f2e12441ec43db8d5e1ac42e382f525d6059424a849b09c61e741ed542f892a138a193c655064e) (ReplayFast.packedGroup 6 0x85c38c87c50a863784026808d039a148c0c98e391eb6037c3a3d1e70d9b035478340df86a21d1c3a886cd0dbe037c035811f0242430c76347c59bea150c74e47198e321f141b182171c7a3a760f18e3b01823a7271ec19f0e320d8c10b8df59c72030474d4719839a1c641b1819f20fe37d43d686dd25f637826fac1cd0a4618042b54de19bc2379c0f18de49bc307a40f78ef88e33148c38a94f90e311f160e68de1092a0d8c10b819f0f8937860e68363042e067c12180070f8b1d340f787c3819e38e23a6cdd901823782003c04f259e013c291856b0b623f74003443386c608540cf85af29ee539c21981cd03de07c40f18ded1e9a3c5c24a824301823a8224ac543071a00c42919273032216c484644338b5e067c24a94f686c31994291803103c210cc1b085b10c561f0c2b744338f8a1d321b1cf25201210cc0cf8efb04160d8c0d581ad008e00f42998ec91bd248b479781e10242256a24ac20b1f86539a1b1c19f1df616bc6fa91c9039a4024795852308660e140cf8efb0b5e082c6fa9093293a078c7998f2f1bd23c443328543092a15b4a4f8e3d0f563b240218362a013067c77d8f6f841645d2791c0e122ad10ce0cf8efb1e4616bc0cf8efb086643940e681f11e5e14640f18f110a8637a41c6835b1e4a082c6fa8f33201219940238f6f0ada38f43d583638e920d8a872c19f1df6082c87290931e5d43960cf8efb041650142198de9033e3bec10590891e560e34804cec91bd23c940978121130d0d8e018838d06c610a407e801d21c93c8e84c8f2a8c5b00f40d54433833e3bec1058f92833f084410e8e3d033e033c6f4419f8422087471e85250b5e067c017843324863d6c0ed80d51e5a0e2c3164e9f83d645ca316c0c101aa3a7c796804d1fba479a219c5af042253d495984332012048479244338422087471e94f52566011401780610a4a067c0d387070e1a42bc7ad862d08663cca316c6d5023e03ec07b842901be03a4791861f0c5a5202959c211043a38f40178525034e1c3c36e92b300c953ee342869a88670114219933501fa03ec085906ea9eb076c79252b3809a030474f5243a9ea3c127adceff04223c926fac20b21564aac29e92a921360734014804b007a53ec6fa909303c653fc7988ed71eb6490c7b393a71e3e064c04583510a86013c03586d721521b3495980e1050a06cc79d54ff842e3b247958f2f1e4a3c441c694630242013ca7ec7510dbe01aaa7dc1cd041638c47258e451bb2424c0f185231c9238ec71f838d0a86013c090806b0db21b7ca7cc7490f1e0d842d8856aa9cf539c7208e3d042a392aa7bcefb1e16085478054f59eb608447955009a0123b225dcc529071a077c5dc870d0e2242bc3c7862b09e615b2a09d4f50436504aa7acf31041a3d3a86fc61721bd53ce2a18ff89beb37d410b8de8a6bb00f49ae54f180560f0c00354efa9de3bec10c8f26a9df084c1078f00a9db15b4966806a9edf082c95590490a2e14e47b754eba05215b27b7c20b212600ac0238f6f035607340f18495042e3d9c9218f1f0a86013c967856c892b3cc47978f2b1e22518c1c68543092953a63328992a4873d9c1c68f5a9edf082c9218f6ea6433cbc1098f4c9edf412429985391edd490e10582171e66412429993209edf3dbc9218f66a9cf539c79882131e9d539e10f82171e4d3d1ea738f470cce3daaa73c6630cc23d0a990cf250cca3cba09cc07f027149b69908b38a40f122c903521d891619349364435a43a30c419292d7023205d421a8c5f09ea318c87486b918c2526c326904b053e535e5bd866ea43b10d462f84f5230b1b046314435a1d204641348c3114463084172843502de09845a8937d05e640647934435986213d463194e3028e04644a588b5117210d44c79185170510d6511811f086a315c5ac8e690092039a2e8d4d724ed13d690e84b921cd10d608f842901f603c461890e91842539c0a180f108de0b9488584c7228a1bd43bd84350a4e1bc43e98731116622dc17a83311762318c33e8a730d7a0b1416185990c3e18ac3e084f50ba2190c35654e79da20be45d8513f86020a8c89f54e5898e03c417d82e50fa145462479150a9c71b0c35e8c60a9c31aec61a477d87621df2a6fc2e9068953760788434a9b7133c5ac86351cd21a6c0249266a9b318d424091caa9af1ddc3b4924aa9ab0bd4906c649241941de0c59076a9a7131ca1151678306459c22894d082af131c07881568b07160ca5d50c98c924322a68c18322ed29ce26a84c7083e050c377867d14e5533e26784baa99b122426684e70c6a39a45ac80f5073619baa65c10d02f24ddaa64c1870bf14cce0c39332a98f07e479354c5a1fe472aa61c07f026953062d283b6a97f117c1d254bd8626174c33e86aca977122c1d55461833a066414b451d849e1aac57840078a3a5182001c00700060a2413994b989e60702a5bcfed1f96090c75f4ff9837e40a42b44e0b9ff20e347054ddd80623772a44c5c12911135e1979134892f0ff48f743df8e021dbc37f84d706ea02c424b83de8eb70ab407880630eb529ee17a920d14f54fbe18082fb18e90b7e0ce819b05bd2a66544835d151d29f6212828094f74fbc53e8a9905f229ea53ec2f705fe29f29f9c7510dbe019a450c4dd11414fbe17d93ee977314a49f9428d857e09041468bb8a96b)))) (q (q (q (ReplayFast.packedGroup 6 0xcc49d249d3882253221efcb4f086613341968b4702ba062c85691eb068e0f7a4b8c59b27ae42ea49cd2e725511976219919501fe13b2272cfc11d72090c7f143df8cfe133495b913a865b2d3c4b8832d08662da450091af13ee11dc26684e513f61e7ca39859323be274c49c89fd089e04148b491330b8e0bd459d80b102ce0f7c4fc865d08d90cb65a78b6916a60cf4133832c92e32da421984cd173e280c5ba8a7512e2477a5bac79f086525c6219844f08fa12248998b9712e20bd45b6cd7f06861d1a5b4c6c716a92d6e2cd85ea8a770e8ca5d853b2509156e85a855a80df11ac1ae83f106ea01ba5a7c4331697446c06d92e096870a8c88a4377827a1f3a0b1c13d06ee43cc0b14a6b853a07b60f692fe92d7044414e831f0f69258e78e81dd1df119de0889303026d15ce32585730ce902162319057010a19dc838445b820e50e2219cb5112c62d1c21991b88493133c2108e690c6a2d6433790f106aa14c4024942108b6192c32380e70a2a0e4c1244963886609a45a88b570d7e2d4a439c5030cae21ae140829a900f0bb418f834e887f133c240863516d510ce21f8b4704d210fc5a3918316862d44219843f168e2d4c40389f50212057417a813d12da10045a540758102462403a812f02164bba403d34b14d510fe21f91d316a110fe5a891b3067a10fca2c848f065a201a21fc8730c5210fc2f0843316a2258c4b582d9122a21ac898496b81e227d2439c43f10e3184c337443f96a248ec8d9443388662d3c5a8843f23620c8c9a584cf0cfe13745d1886b05221ee61a3815c892b130c09e9241237510fe5b68b5488672d44324923b0b8e10fc87891d1239625ac2458b750f722e548b68b81092a10cc5c547b98c9210fc87891cb09162dd48e8896b0d96100c5a39291064629c459e8b6913fa130c3dc443fa47644d417a843f0c6618bc31a8b9510e621c43659269168e2cf45c5918325220c8c5ad8a7116d204240a28169170137c61518dee8edb4afc3b64def820e37ae3779141234137861fc92b496ff061491b411d8036009408e8f7a96e752ac7014809868a43e482e48078c9248ec40388092262184c3364433898210ca24ac49516e60ff45bf4dd9830e516a6bfc13d08de515a6adce690c6a133c7ea92009a730714986865322d130260ba817308c612e43b143ad838a4c240e1850500160eb25d1c021004a05449414b858c5244ea5becb890d722e125bccb7d0d722de25bbcb990d722e523e2d2f521561a723e1d25f06891d360c592c68e8f131ca2a471f8d8e1b045d14719973e1af45d046cd827a4a8a2c9c41b23290a46267867f0521148627285e1094e48e227dc3f3225110fe31a843e892b12541fb91e2892b2ddc1f98b70887713042714433a85a492a1b1c13d25690d8624391d48493167434d424787ee47ba0cfc44f23bd0236026838d00d24b342b7406797aa2fe436486c317fe48ec6004007833e0d8c10b80671c7216bca7b8007068e030469c80d51e0e18141348bb2800f067c1b1821700ce38e40038f051eb616bca7b820b0119037e3618994811b01146bf8d7d0b2603041798e9b019e035415b86851bca3c1c026808d1e1a092426788770d2e02b428b85311e1e3d1c00e8f090c0a037c07e8ef91d8e00b41234249808a02420fec53124310236046824b07aa1c7c0fe4247848e09241b080691e121b7c30186650f1e15ba1b0c61303d609aa124c385071e3c2429886131d3d091e0e681e104d6184c78442418dae019206fc54303ae01441218ff880cf001c1b1821701be3dbc722806701aa3d5a033c20b042e39149a78f5900864aa47af85210c06030411d949d1d4a078c6f78f1b071e019a06fc00706c608542d7820b29ce3d2429f909a80cf150c0ec856b205241fa003c0df000e0d8c10b819f048238e47ad8f0900ce3b1c09082471df22dec74d86cd009a00c4291838b27e6479a123cec70242085c71c80310a46013c0ea80d51e0e0e2ca7e91e680cf067c1208363042e38e406f820b01823a6c026803122a6047c12387510dbe0354033838b1e0d091e01885230e8d090606f8061000e10cc1b182170416064c72480430482412427d823b03c6091c8a98f1d1e863ce4144806106b648b49b48c09071603547b0424781d22e349d980f7058e48cc9de42418416010c9548f6b1e8601841ad8ed5025e04842158f470481064e105909281bf001c1b182170416037c0c98dd9269e37ca0c9c20b03e6033c72440df833e37940cf819306c5001e0cf8363042e091c003838d0712037c71c4247800e0e241c6843306c6085ca4e80df1bb109064c9843b1319037e06780d51be1001e06f843306c61c6410b820b000e08ec0d5949d035a002c6ec84f7038e38ec0ec8494800f085c105823b0482390c1a3826b048e38ec2a182431c4e031c6ec8031000d091e1238e27049639342ab86151ab6071a123c55f06b6031c0668dd9074e391c1b08e3e8483090412482471c76393480d8e268e33037c2af835b06c6085c0cf8e39019e03547ad8de51e0e0e9c1b0c1e12255001e0ec80068327085c3e140df86c6085c0cf80df005200c40c98e39019e37920c9cde10a8607342918217041607bc9548deb0e9a37e483f866529d5037e38c854309e60d8c10b819f0416378406f81e31e2a38ec02192a906c23c8206fc19f06c6) (ReplayFast.packedGroup 6 0x5ae22082470fc61fec360816b10011f8e285850f0a26141427e87e1267d04e60bc81388fc305f488d44fb8882091c15b883d0fc213646ec883f099a2e8c33f86c11095110622084fb056e1f8c247833d08460d5c361884b0c9222849f247e3888213ec17d81450d861b2c3d187e30e862e423f1c96d02024dcc46247a3915a0fbc1fb891526aa243a3a1c3570846123c4508649067a0adc9f244fb848e11043f088ad06aa13ec73486c30ff2200423486490cfe51143f444fb915a0fec48a87fc88831b0c46286cb048e22b41aa84410ffa1f7c734891513fe48ec17287f90fde171c3f491ef0f2e1e8c3b487430fee475c92587e325621fd2220c10d26e5091e27d880309be091c0808441020e214c45888d113fa2d342458923121a131ca06842e916313ec4018247020e214c080850f0a2613f42858505267e1b0c45886ef21fa1e648f78915126627fc60848b189be2e443248f7b090227fc4674247848e4d24458483986aa39a449242478a1e144c27e850b0a0a22b427d8803267e11bc41c828513fa122c42982e502861f3c37780f1098e37ac31486f521fa10bc15686ed0f3219bc0928b7d0afe24ac123890e96fb217442c838b23dd214e41086c316fa209a41cc50f0a2613f4285850509f6200c99f8b8b101e0b940a187cf1bd618a415182ad242a214a401c11f090e27f45b48a03100620e45c38b8b90462ddc6084b8789c21b040b5882716ee2e2a41cc9250d8224a40b5c64902d62812401c48713fa13840808107140a304432486c11715105620a8b8689f72e8415b84fb100613642668ba30cfe2e44a7288269007142c28785130a0a13f499f880317025394410480386aa39a489e907d0f2e200c4088925122a44a2401c14505f60414a72896d122a208a21dc3f3087513ee4568ba106aa212c33f8e6909ba20e415b880317461bbc26690fd107a20dc3cc84fa97431b0c3608b9f107a0d8441f4b9f8d82047c5cf848716d22e844fd91d512492e868ea8822973f1b0c41089fb17012e6e20c8b8697230d54734892897030d545c04b8b925e237408c8b4e970339a4491481186aa004c0128021003639a44084b7d80260094010801b0b460cc489a4b7980c6384a5bbc2a31bd52dd6314937a82d744d40b5911a96d30d54009802516a703dc99b4b4f8c9a281259dc68516752d36240864d1ef504768e0921102392cee26f814b25052b96176868506aa004c287802509fa1a7c07b93370c7529de90b8a758cfe2e8a502c4d9090e3dea500d41329ed13ae0bf84ea93fb19344bfc4df02323dea4bec50f0a2613f42858505267d25ce2678436895b12c4256846492df0ff462545b58b2214942da9087202125a67298e6b04223a0a3c8ccd90b9a2f623aad29f0d411c863c887208da34c847244661a69225ba233c5c12325111e33089690652111c5fe87db29a21e7c5f8848508fa30045f08bf717ce468c509444792d22ec40bf922323d61f6c26a8661064a446ca68879f099a119c27683ef088e30445ff8bed17e62f745f181070c8a107c1ba835d0da21e042b88755257a4fa2223c4d50d722efc5ef8be517de2fd4083864506ea429420f84468cc325a4330817f065225fc4bc911b0f3e25f435c897a92d30ca45db826912d125be2408d5a92d31afc5d9475d976e1c6635d8bb48cc31c64214810d02fe19843ae848f225a04dc03b91e91127009407e475d976a1d746058bb08ebb0ca435d8bb68cc30ca444d86610046004438c8429021a05fc38fc0fd22591c665d7817f021a252c192832909be120c38c887d12c11c661aa8e690cb1198644b86bb0d72223c3cf88928cbb3cf476781211bd904e6086813889d70c84176834e88671dbc9254407865e4ffa1efc6350d3d0e4633f93cc8313534ca6e852727e1049e3268487248d03fe21989fd09d61af45a386610866133407f89fd07be46b45bc40ff93fa0f7c0c486bd140a10cc4fe865b07be062438f871901fe1af45c893e11732049c15887db14ee27e459d418988661334093811f13fa0f7c32e81890d722d5a0c4c0ff169a10cc2078b52824f03fc4fe83df086613340c48973024e1af432e418993fa196c1ef843309124c5c2738b470e3e1af49ea8718824f27f41ef843312e625a435c840f12dd03fe0c480ff06ea27f423b83df0866101c502812717421b1c2b083f9168e0e440c5875723d615c45cc8b8901e249da093c3df080e28140c480ff13fa11dc219841b232a2e6426380f129ba1dfc3528b9b024e1e7c53b440793fa1af45a386b90312047c1ba83850cb60f7c21984cd0cba0fbc3ae8a0114ea062c8f5840716ee1f241318ae48ebb27f435e8b9a831327f41ef8433031225cc35e86b9168e19844b74189a38e10ca07fc9fd086603fc8f5818909d70f7c5ab41898d7a062c5a340ff81fe27f41ef8433091206241ae8b990d7a13342754189886627f41ef875d031210e45a3475da95e10ca07fc9fd07be10cc07f8b9916ee1af45a38661899a42b207fc35d0cc203fc53a9187086519864fe83df08731af4625412381e2131c23b875d0872199c33081232226508a3aec7570eba15c4352917894eb27f41ef8b7c94070604a2d49fd969e2d52275cb47086613ac98b80fe8a77121c8bd84150afa4474265866f08be14ea4fdc4c701e20c24a3c83431afd27e61828d7e93ef)) (q (ReplayFast.packedGroup 6 0x1fe68d787f78d7a24ba3f6d1af10411fa62118357091a228435e86c9235e24ba379c179021a462221bc65f04da07240b5843708ee1bcc2118357090a1b1c3f487ed0ffa22841ec47eda9ca1af441f89330caa25fa3f4cc110d7a24cc3f687fd020e2e2a379c6c7104510de32f81c9086e1b1c492443784da072432f816b002611fc1aa84cf086e009407b86bd0de61b1c49946f3856e1fa423b465f82d6142c287850509fa414a196c3550026009426780f7086d09b6196816b04da072423bc97d12621b24495432d82d609b40e4832d0fda11dc36384d9056e0d540098025104a1ffc266867f1746439c46c82a3020e37ac5a9892688ef0adc48789310fd2208c23b87fd16d2249432f8918865b05ac13681c9065a1bca3fac10d0cb11bce49883d98d7a24ca196c1c902d60cb43608936865b1b1c0e4426d839205ac136832d07b20adc36684d90de51b3641286bd104d0f663fa841b299246549b083d90d9a1fdc35e88008fef1af432f89288feb136415b86f38f3e1fe232fc4c90cbd1b3626493610ffe249c32fc35d085d10e62e080fe87b310e448d432d84da072440c841b299246543fa890b29ca1e7c41a426d84ce09b40e4816b115a0cb44968847122205141fb891b0762130477a8898865b09b40b584fd0a0a162c0e486c9121a21742b382af056e142c01085050036082444881c7017e1392136c16b09fa14142c581c9056e22b42858021003609b436486bd121a217449789ff0ace082444881c711a206dc7d981f904c20cb2136c92d10ca2444366847107ee236448d882526e20a8426082e50de6138a0e4c3d910ae05ac48080130a0a13f400d81c911f6471c3f982b304da23cc2c580870ace2de2136d1af26c907260b5935102d6240427083d9115a197c48081c9106609b4479837508e619fc47b843b0f2e41f43b4922724525064464426d8392215c48092db08321fcc40182b311ee0fcc7a041c990ae2404282801b04da23cc96d84190fe60acc4ff88f71192072444483f31f7d09b627e8505070a162c42b89010ace006c4ff88c9039209b444443d984ce05ac48083d90fe6471c32fd33d11f90f661aa87f711fa4ac4479816b115a197c4088889119223f418589010556041c3208375102e23dc1d883f10f3e23ec89487970e561da4149922904a20f62408c79f11f61b364ff93508cbf1fdc47e816b115a20cc1aa92b111e60dd4480847b09a62044464865f11f64d441fb86550cfe5114444465f820a11ec20d9195102e23e420f80f111124e5c18886ff0cbe1b32408c833020a05141ba847b023e134c1aa864105560c3491392a310221bfc07788030f0623ec20f933711f120461558641020a0dd423d84d3244e1bfc6c287828ff3133453a47f78ff217cc0b582b7115a142c01085050fee0e149e18889041217ac2e6900503f209645a3480f828a4a2a401c4e103191fde2f9816b0fee24023fcc5f302d624042b087f791e64d9499e47ed856e1fa626e84cd0cfe45fc5d147538d72240a38fc355232a4cec7494395a88a2232123c9251736242a0b5c395048e05ac1aa850b0a1e144c28284fd0e3e23ec3f98817267e23f448a8b9b1cd21d4c47947e38f2e10ea3a9c8f901e24cec917471f848e142c28785130a0a13f499f8269117919e673480fc8cef4cfc411463d8a16143c289850509fa4cfc41f45a381fe0f4e82a8e4e872b123c123816b056e22b4010801b0cf206143f687e30ea60e541e9863d0b46304445589fd107e225405f8d6c8b470bd40c28013004a0084282801b26b619dc46585a308e20fdc38f8101021a20b43d1d24124c91c7e0c28355002644b473488928c7b09a4287802518220444326886a87a7123c9d787f718210e563f688ad02d6091c33c839504c60a14282801b03920adc285802104d209744308209112a3edc43c4395915a05ac12386790fda0e541348838872b0e540a1880e872b1d4c17a8247115a05ac33c87e30fda0e5433e863d00c210a4009802501fa11a420f8185115a44b49278101202a1c7c2af83d30fd118f621481850026009431e471f8f4625b21cac429048e22b40b58679030a004c01283950c7b03f40974395915a05ac1238679050a1d4c0c280210a0a006c03f808103920e5442c8913012e20d405f888b01623db21cac4290c7a06142af8013004a0e54080871e8c7b06140098025202a03f4927439587ee0184234841f072a18f48b290148ea7091c45c43d38c8a0dd426983950ea61e0c3ee878b07a61ab233bc48f0c9a440433b896b22dd1fde247924908c62dfa3f1c7e31042131c5c047ed848e25f23f4c185025e4d3404088348fc7130c25f88108e8719fc324850b0a0a4d6233cc50b0a1e144c28284fd0e8623ec1aa8e6911f2107c40b81430fc21da447b92510cf2492a3f0c8fb07ee47e447c474391e64d6c27dd33f11f9091e886816b115a0d541238e69099a4b8427d87f311f246b420d881711e6468c47e46798cf219f42e39239120513ee0c5911a8883209c49489332346244a123c16b2236062c47b416b848e1fb4886816b09f6110412388ad0ff61f843f18743125d1f8e5c0867d07620514269850b0a1e144c28284fd098a207437e933f20a224ac468864d219e4d6c8e8855f121a18a403747e18882245a0b5c441048e05ac3f187e111711f8e3fd8a030ff9) (ReplayFast.packedGroup 6 0x48c2f8892a87b30c84043812326da24aa091c12306430c843ff80870a16141435a85e707b211043a186b9104d1d0e26687ff010e22b48c584cd0cb6004c0128b6901f22b9448187f311f217240788ed88883133432d88fd18162b921ecc08708820f6235ac3210a16141484885eb0c7b113c8b443218642021c36388bc88831b1c043432188820c843ff80c5010e22b447e88fb0ea6205c32d84d3238223243208109238e4d945b487f311e623e49628375083e456c90f4441810e0c8422085f18d9223f2220c6c5010d0c8604383210d76021c19087ff06461b1449943218ffe0c8c2208321031624ba220c18b12550c8635c808682fb1aec44e4123a67a021a062c087024620ac062817d064223ac2f888f1088223840c191870d7223b2220c17d02460c8406288eb010e20ac22085f1902a1fc490b88e10562137c1ac8423099a2da433f90e711d212ec46384c701e204ec90f91150dd618a487e89652275110635e88f08643031445c83211055105615591d8865b118c908417d9056137c043865b021a05f4196841509121f9432c4415865a20ac0be90c1018a021c3fb88fa865b20ac3f3817d9056031409188eb091205f4848812311e2021c19686bd11c10cb626f848902fa196c19684a9262d0316062882a848f1904083878082d7133c59d40c5810e196c09188ad06aa0d5c364816b11c24d440a5868516760cbc90886b311ee133c22784630b8e0fcc82c8177018a1e7406583a482d7021c35d812309d64d2c478408782d620ac12384cd010d04760c59222810f047404388c1048e121c45684e7082a23e4a39841b082e1fcc47e881711e6468c47b4415a692230208ec8c120ee091a043c2471182048c456811d0c7a021c47884d911561fc45a7810116d22054474812728622212093c46f098e1bf42b88b752845021e31e88c1048e136408e88ab115a021c2f985f1123a2004970841716d217cc220408789b222ac1aa8013003647044008933082a049c48e891310d2021c1f880630836465499c8e1e8c7b230412386c106c222f21b1c4d906b2108c2669356823b2304123816b024622b400980250042006c08e88c706c6234c2f886c111b917c63a188c086c7105446688cb07e217c446e864914f6519450285c7110204041b188128be337645cf87ee897b04f40b2449181fe0e562669488823b21fc00d8505039600840b580bf06020cf4456850f004a02c408e828306663acc75682891d6d047645680b1067a006c282802102d602fc456850b023a17c419c84bd1189047612384d91182121c32487431bb20472190c4cd167505ae0b588c1237a22e2123c8b902d723040b5824706420e5426b88c4872b048c45688f109c2142c28785130a0a13f41ca88e317361fea1cac3f32922171c91d4321915a23040b5824702460c84270850b0a1e144c28284fd267e23b45cd88e30fc6174c4424321918205ac12388ad072a1b0c2e98320872b1b0c45684eb0a1e144c27e84e10a16141499f835511fa39a45cd88f324961da43f0432189d62222123c12311ca091c26b891c848f048c47288ad0a16141435386c311ee17c444685d302fe0c848748f55111a0c64466416b89c2142c28785130a0a13f4123816b267e24620b5c8c1048e1d0c456863d02d624cc1f984451129091e4608123115a2e6c4848247072a124441894471096174c4144491915a048c4608b9b1212091c24886b5288e200c48184451111200ea2386c311891ad65cd88e511c611c421d87970ed23ee4058888489232e6c40191110d6a0c9c471888505ea231c1ba847101621244a3a480397362044238880308761e5c3b48fb9016221fa401c82d12390e565cd8803101620742389491072a20b6222888c903b2e6ca23881192261114445480b9736202a123cb9b1212048c45685c71006091c405c837292220d2123cb9b048e241c2388909115a142c28283950d4e17c21cac91d0c921a2c1ca42479736242445683551cd217cc40587690f2e10ec8f78471048d202e2e38b9b24964b2c445479d91e623e4925879d23dd200e47288e30fc711c492587690fc51ffe09188a4888b02c42e9831d07ba111231ec4e10c791ff623192488ff74cfc47647f98ba63d523f6c0f124f117e620d85f88fd3041409e9280897b174c18c8ec482d7142c28785130a0a13f425e412382d6048c46041c9831647aa091c1c9115a1fa43f681228feb130c8cb465f89ba197a3f6c47309c2142c28785130a0a13f499f86bb104624cc9a59183107e2254608849507e62462091c7e9039205ac45687ed18161fe43fe8823056e0d54009802516d213343fa80f9124a24cc5ce883f030613b42c783ef2786243c0788ed31daa0e3409147f9856e1ae43fc87f5104d1fe65b486b9056e004c01280f9099a1fd4400892901e2062c2c793c31226158476a47f5899a136453b47ed94961fa613481c88cbf4d2c53a447f87e6206a21bc0b110150cb6196832920f50cb689387f484db280407f41c98cbe09b40e484370d921fb43f4832d235e4d6c3fd432d88fe047c3fc832d235e248a3fcc2b11bd6041c8d788d088ff1234242847f0d921fb4468940b0ff637bc49147e98fd21b243f691af0ff2195426e87fb0ffe11fc49194e513fe20f23ffc47b0562050c1aa8f7b12fe040441e8deb05f64fac49180ef12e5))) (q (q (ReplayFast.packedGroup 6 0x76c57485d3161d019622a84491b7e19d43338d6717ad000e2e384af08a6000c1f640598d5636e41a58d82806f0e3458f403580b2350401b8d79006a00046d7805703d2370c0f68dbf0a3e0774a3e85410e221e3c03286951b8217d486e40659b7e11542248dc50ce6199457f4059806e35e40008daf08ae112403081db024204d44ad805903d6371422a84491b7e19cca744059806e35e409081db006a00046d786951b825044387874f0dba01946a9805925f235ba02ccdc10332108c2138059011e009c0228dbb1006030c6de406583b61a546e094110e1e1b74224803708ae018409a8d790242256c0008daf043a205407f8d6f04b62dec4c886011b7d00de2108427000a354c01980fd01f600ec024811f1a8236ec0ed852b034e1c3c36e88151ade019434a80371b8901966dd852b1aa600cc0ed81a70e1e1d3c0008daf1b82518c5bd8dbe806f108407d811f084e03f401d8d4103b601246dd852b000a354c01981a70e1a1cbc8578663056a4bc414281ba800b01048234001839e1084002870f0dba000429585250a52147c6dd8dc11b8a36fc997839f1aa63504019804f00d201941c28121266a35e2001c0c91b0500060008d53000a01ac6dd80370e1e1b740e780cf1a82013c06a8069071636f2000c1cf0002001438390a90daa1c3c0358dbb006e09bc0c78003043203846bc81530686068a070c03b208d000e6da8d8306a20d240968d7904e206d422a8457053a36c4144800301c21e8436782b700a205b46b74271884a109c9a0412d8842109c01d812c84df00140358dbb006e1c3c36e81cf0842350402786e700ca35e408f80fa837b10841b5406b8e1e1b740358d5304de10840de82711a820e748fd42718066073c2108427009e1b9c0328d79023e03e20dec06b1aa600cc0e781bd04df00fc0248d411af2013c37341bd9b7a1c443c7870f0dba10840de8dbf0a863fcc1c2836a837b10841cf836f1a820e140d0c04f00d101ae388878f0e1e1b740e78421008a06f46de81a11b7e0e7c1b78d41070a00bc027806b059a047c4188d78837b0114210839b1b7e4c9c1b585431b8a0e14332856c834310849978dc1008a150c301856b0ad20e14332924d1b89001600281cf08420682000c1cf0842000438a8709037a068629585250a5236ec6e08dc5265e354c0d082190d2a36d20dec0010e2a1c24002d47b005200bc01a8d411af220dc6c140019b720a2c0e78421000a1b543838001220a07046df84f128f600dc0178dbb073e3502000c1cf08420004027947b28fa35042958dbf073e36ea0ddd4411b61001600281bd1b0500161388db51b720a2c22a8457036a0a7c0e784b3096212bc25184f304de36c413990b9000a06ec18982f90622301c1a686b10b022a8a137c45508ae06d414f9440837b09c46da834d1b720a2c22a8457036a0a7c0e78425084e06f40e0800504de09fc6d8426f9b720a2c22a8457036a0a7c258826f06260be43588c7c84e336e4145845508ae06d414f81cf096612c4212842705c20b6c1418db1057209bc1388005297120de2108427025b04b407c4835a8fa1c443c790dc9063108421393f68e2f11249d146e783a200bc090931b28f510161e0840481670f5493f87170dce02ca416c3c71ba520ae27b84f90bd11dd61e28dd48e9711ac8c0471d9d023a0c1e08e7e866f0ccc9e7833685a7165c12292750e3a07ea168c2d305a1015e0f48056880b200c1c5874b0eea1012414ce8f1f460874820481da4d248ea40dc24b28fd20660188fd8902b00ac97c465f8646197a037c4c500dd204e1948c08902311bca6e480b8caa52b2401c52323cd200632494a08b7314942dc47ff80c237723fdc46f29a51fde1d994a28fe313348cc47efa6be021a3f2c233269d08f611e90068fc3027c9ee45ab813e16aa3d1d27d010d1e769a980868ea741d428090828e87021c8d2472da806505a38fc04701ed1ad6325855120291a3626187a28bf34a4c2fc810d00fa0d1c0ba45f985da309c32d89950bf23054155875d06160d1c79f45f985da0464192817525ae21cca4a93ba8be326540788a288bcf1ae43638c3684ef1a3413b42cd824201aa02bc05725a903b616680ed209511061a384408b03137c25d845702e111069be844088ff319435d8c5e888305cc0a48200886f04649dd436393be06dc50a428d9ea63cec798828d1e3d0c860c385f882fb123c0bd923082c303f4013810f12c1048e96b827b1e6d0316058830502c9021e3ff80c5010e22b419083630246205c410832302fa209c23f844482470d8c1908123018a021c456826902c105f6191817c82c323ec47b847307620fcc21d87970ed20584058888882c348ac0b043d984d223ea1b1c32102461ffc45684cd235e0e5407f901d215a106c40b88f711e602941f8871e864322b404380c50ffe048c19083d9099a46bc20d9473232a0d8c35e8c4b122620044948105056243521b1c3210246106ca59844f099a1ffc342836309fa45a489982cb2592403c35043d98d0a0d8c09d91af103620641ba83f1083652cc22786bd104e10dc9314321810e0c8436487f68643048c3ff80c5010e4704364882111a222445de813d0c824144152872d0dfa41f442e85710e76537c43a82ef0b82410c34e84cf122e18a4491887b27d2160448641238ffe021c19083d90646) (ReplayFast.packedGroup 6 0xc3c5d2431986260c6460246e38d7e297a370c6bf18451b6e35d8c248da743fc8e846cf8d76264a0e0c00d16bd03b60e080ec8d0f0074332c00f015918f617880fe8c470d741fe922e81db03b425d45f59db61a5476b45b99e8a3bfc07f8007043a418471f45818aa24c0c2c045b78b6e258c78a45b78b6e3d0c0e78f088b6f074c0eb8efe8b2f18f48bb4587820a11d4346458182222e0c837858c8aeb04240b4456d8d7e30421cec5032179048e79f839d0245149696b811902ea10dc4399074895b061403b812e87bb0fec05883dc88cb1b2c4f743ab881a17aa13ec27d28e2188c8e8408ba262022a169c2ad129908962ad829c83f7289c1728c24837b4fbc55082f7155d053e10285ab0406053c25d40a98646080a053c0a701523e0410b8e56815308741088e6e814f3a447d2820f1fe902664b48217043a3df2045c48b0c922d2201fd06924ed00a623284ad0132032423280cd018e108484a81bd002200a40538d3f1b1a35f41e28d93201600fc0008b7b006a022c6c08d9703a20b4a053c421212a029a014c0c908ca026421090950052029e6be820f043a00048058d928053032406680c7037a01240148421212a029c80581fb0f661b8c0548d7d1b1a364c6b8852502a616dc6c48d97044a4cc20fdc0a70192033406381bd0052108484a90850db634fc1d5836909ee13e4841825920ea07ea1d5c421212a0eac5bd81fb9b0215b46be41bd88424e140de40a7818e03242109095000203340fd80a68adb013c0e880691bfe0e1428b8368814f022c69f8d7d1b2600ac05386e50da616e20fdc08b0842425499693e7007e0044014838516f600d405386e30dc21b6c38d8d8103f635246d5804f03a201a20fdc597048a07ea2b5c20f0426367204cc0c9019a119404c8d8c816f13dc98a409988ca026425680cd0946031c1d280c909d202dc69f8d8b07160f0c6798cc30d9633c205bc465013212b406684af0946031c1d280c909d2098c12e8d3f1b160e2c1e18cf3120a2c6c5b88cf119de02dc1f2928f2036001c6c08d9303b200d46c744ad818203246a64099819211940608d4d095a119404c80c7019a0e942b584a304c209a406484e9031e03fc2b68d3f1b26362c003838b26621abc297456d819203346c6456b818203342518269019213a4063860f0c2e1abc6a68d8d1b160f0c297838b0712351a297ccc319e21b0c67b409988ca3dec256826104ce422406080cd056a15ac01f8099000214bc10b820f1b4d15ae25784250842184c30b853101320da41b885ad002215d204cc421019a12bc2518261019212cc998809926fa420c1f284f906e2002c05f817105921a82297cd651a9e084407f45298c5e189a28dc02b2791108e2118bd317f21b1c5fd44f3800e392c798820f1e1513c629981f10b11139e29981f10b0d108e2118bd50d922ffa211c6c50d962f5a1cfc48b074906460278191071e00b4389439d85123c621cdc97515ce0a9c5d240798d0e1a24897807886df002c90741e583ca380a1a4c1df1e010b6e2b98514859b120416686370cd90a0e228828323510b36298852f22950ae60c2811123110ad613080fe850714bc33a41e583ca3f2a139c675202a121c0c642718486092c7e7426f8d9630420f2c1df1ee907062138a7c8377123c8b7418f831e20b46eb41b589621a820d9c2891821068e0cd84250846168429c8514807f10842298449265a4f9c01f83aa831f0f0c3ba416d88424252096c1e52605038625893d881870f1c40c40378842109ca074001806e09640008d9b006e08d411884b109461a8c6d980c31a8200046cd80370466354c1188db508ae11249fd8d79026a054c090893a806f00046cd80372156030c6a080011b3600dc9558d79005a07340f181f11b5e36cc6df804f0a8603846dd838d059a1b5c85481c1050a0a240d98db081c300048ba8d9a806f030c0008d9b084211542248dc501c200dc0f88db31b7e19cc33290951b7e350422984491b760ea41c68c3e806f00046cd80471b8a35042298455089242240d78dbb1b6614cc6df8673075219940f0803681c336cc0618d411af200b40008d9b0842115c2248121026a03840e681e303e236bc6df804f0a86146c332949f1b76425c1c294ec81c3030c6a081210002366c21090891b7610ac4af81d503c236bc6d68dbe818700046cd81ef018650140008d9b03de030c9fd84b1094608c411a86a2818700046cd803d03de030c1188235273e12c425186a2818735e46d980011b3607bc210845508924d740f9908909ee14f46df8dbb1b8a19cc2158665165a075c9818dae806b152c01a408f81b6139a035c4a308924a32032ca2501e23162000c0011b6500d621284230a5a49ba001c03f265900060008daf0332109421180031b86155c02b8d41006a166c28a852d0a6a14dc6df8dc51b7619945dc4035806a016625884a30d41000e2e380351b6a00046d784b1095e114c22a8449000601641f68b7b1b7e077435786750686199c2fd8b391a7a09946764059800601642e380011b5e12c422a84490d5e019498185511b7e19d40ee86671671019601a8db50686171c25884550d5e35040ed8b1916562bc42e68269166d01660008daf039a07a40f58d411b7e00bc28f854128fa1c443c790da8007016401a8db5000236bc1a1800300ca15440f593031a82)) (q (ReplayFast.packedGroup 6 0x2864052871c8e1f02f4209826705824b7c1f4919b0f620b1c25283b3089a117c1bf80e70e1e53ec98f861c8e1f43fc5b546e782c61b9613082f28a9b153493646cf8d9e1b243618c028d9f2ff435e8bfa8d33438ca7194e118611a465808af50d862bea332c0bd0826178496f832f226d19460b187db0ca1026604c8fe512d2083c7cb4657a6ee0bca328c8a7116a1b0c461449d817a104c1f487b1096e127208bc0bd004e045c9a380ba8c631cb482645f9a82a2c5a2a6c6c90d7a2cca254c68725e50b7625482dc87fb2bec57b83fd15f114962df8e6922be01245b1926689e74e84954869c88ff002c00a80ac88b3013c2a192d085b70b6c31d4447829a0b72046c03101190b061ac82c088830d5c1ac83e5010d10d61ab8359010e104c21a44378d0a16a221ac3e5266216ac1f343ada2be19d21ced26b035d0afe15f89f487370bb49104347898a1d2a175c4cf0d0218c434f42c186ae0454043429b996a28bc3fd899e852f134c9e5428187fa1a3213ccc53189231843f18c3e840f12d4728839282c70bc402080fe814f03eca1080a68293097407f411b8842533a073c6950d22039a08ac41307cd03b6008802301f9039e3138702814f0e4c14c407d891e15cc87f943323a1010613482eb057e03b40b1834d0082264435380e722361afc4c7404185da058c08a831904c60d1c35382eb069a0bc46058149050204bc919807d264a01041cd91d1091e18d409b810b01f901f660582ed02c60c6403e82f1014e1a543d391d104f2046a053c0a708b2081c2d48201001a02740e09047299d0a0617882630292302c1768163022a0d1c1a680cf01b202041408f910f4e16a4100820309f214042c482971cea11fa14bd01529b60704927428198160bb40b1831900fa029c34a811b04f219bc8e8852d0a9a162208dca910d7e2a4a08ac263068e0afc07681630d4e01f4175834d05da0bc4a3082c1023613dc28085030a0a195c08a8557260e0a0480a8c0b022221cc00e89610c7609e47a38a9484f3058c35382eb069a0bb418a839a82375184353811b0a1e19441ce8279050204449dd9303038e04bc005801502c10a064a6897513220c540fc85cb1fed046e08a9303038e005c08d828129360a6c91980e6822b0a5c08a93b30c9a493c07342c18402080c00a801d0a0214240e38281052d0afe0b1834d04d2289435f86b91446446c51341638f72058a0b8c017001603f20b1c07d05d60d3417682e1068e28a407689951816318c54b817104f6305413e8109061a4a9c0b18f3f01de0a24097924f1e324c4480a427b891e45bc08891010f6a526a0b8cc6904d24a4a0a4c1ab280a12b2091d15f0ce103b6076811f069a0bb4178812302920d1c3dc8f9104922ebc07d80f11da23b643558bb6829305241a6812301da047c175814305e20b8412480fb175e03c43e78ec91c6218a4107866f21263b1a0a4c34d000e048c076811f049203ec0a4813b1dad052608f8123049203ec1a6911b00fa0bac34a866f068e1ee430b814902af315c0a8cc5d0d7e31620a4c0a302860d3417682f1083e131c07881571ae235cc7688ec91aea1bc485b82c10e720ebc33281510d31048e0768bb501da01f453c834d05d6048c3dc8bb682472e7435d8bb123d62eba076c7b905d607e403e834d05da0bc407683471e521e9c38793251ea63c0c10e8e4281db0c441898a9680fb0d1c03e40e7927626544ba89930cfa0c4c83c863f0e661f5c35d86b9297a263c4c887f1131501f6076807d26960d340b880e7131e1b3c4ca40e785e20bb41a682eb01da05c496b934b01ce05cc0ba814902320804091839a81cf0bb4175807d01da0bc49be834d02e24b5c9a580070736048c15f912702324eec073871f00822dec13d84f287373ca40fc875d20310afe17682f126fa0d3496b934b0246046429293bb16f607a49d3827b8d2a3d1c3724171899a4abc06684ec824709ec79a8319275631a2076c2f105da0d3403e824908820d1c96b911b26960bac076843704f605c418c81231e523cd40fc839a82474b5c21b826502461b9a076c34709be0d3417682bf224e449408c8525096e12e4a4d81eb01da19ba15fc19905e20bb41a6807d049211041a392d726960bac13d83ad02e207ac18c866f000e1a547a94255817a4e720b8c0fb1452265462e80f11d963b2415f8ed082772ebc50380f112e901f61a6807d068e05f408680c702e901f60868c0b26960bac1a682ed05e217e409d844702ea01f45da413b82761c4419284350a4a1afc35d826518c904ee189810d0e0e07e433e82e1050a0d1c96b817102ea3f8413d813b015e3f5c16282890e6a1c9c12a45f9a6960d3463185f918d11c466078c150d76304a383c20126fa02740b742eb85da0d343838a8505d630849a58c270d7e09a461142eba696446c8c382ea8e0f0bb450b813d05c21c1c38886fd21fa4ca460d470785da0b841a68a170e0e029460d4707980a460c6138707183e1c4c61084cd215a41dc61186b918491c4e09e84c702b643f43cc8c050d761afc6128c23223e306424b8c1a8e0f460c61391eb28961c1a36dc6db184d1c4609e831b21f64e4c61341f3807a07cc954866e8e1b133c8ba870c8e1f080c10084f9213d1c3649c914a8e0f1b6c61046e78ada303a372cbb5062631a2305c59b0c16432a18cc319174e) (ReplayFast.packedGroup 6 0x171c1ee8c42833f08849f68075061a0be433f91af033e4f3c2e38c430e3e313461c81050d19123617f830515390f7683e87690cca2b2c9258aba85f30be41828aa884434fb453f8be9099a46bc8ef8bdb089e44cc8b482f50b8e4aec380876f04410f3635e8c5c8743316c0ab879f02a20cb63648c56861f0dd493183f11885067e266819f27c90c2e66d830b0d7a195c697430b9a5a1b0c69a415782ae316213dc2e901fd08869258c4282af316c3638151985e01d6510826902ae01d4191815080eb09a403a415782ae302c62b407598b2055c03a8c0b0d7e315a03ac07502ae302c9a581511a5d01d603a86a702ae310c605830b196634ac38e827b04410c2e0ab8c0b030a01d435386bf061609ec12e833b172601041a7430b98161afc35c8d2c80eb055c03a8c0b19662aa465b8bc31962460c1ee8c7080eb310c03a8d332306088639386fd21fa1cd412e8b9480eb055c6058c4300ea2b3c56a8a7f0802460c54e822104ba29c203ac1571816310c03a8bf71a5e100438e827b04ba323c1108b9880eb055c1868c43074201d4400923b04ba0cb47c880ff05ce16c40fc87b91fdd01d662183a1230601d420086c5191a088412e8b9680eb310c0ab83a102ba0bd48c18c0b1242248c645810902d2346403a822104ba2e4a110c0a505ce16c40fc82210e461c943988767079a0c2a03ac157030a310c1f7830f091a02041bc80748743460c5dd92270dfa43f439a825d167901d62bd8074861f10041ff8cfe82af288413483a102ae459c1d082b702ae133418789bf0bbe41dc35c89c0861f055c1d08c43099a0c8c0c592230e9a41dc8f283ef093e15d4327830f24961c4c3b887050fd21dd224fc49f0f1e346c2e58be8861f2b546998bf7061e4824388449fa58634ca1d0c15707421e7c0ab83a10306446c90b849f19661ccc65b449f82ae0e8490b8183223613342c7849f0ae91c4e5f986b917e915d63898d00893f310c90b818322361f6c32783b109a617b40a191e5099215d43ae867d0f1e492c6ca849e8ebb34cc5fb85cd01aa39322bac0a502910e8613483a102ae13342ba874d136d15d61d0857502ad193e3278d1c8e27341435c8d028aeb13340c5907724461d3468d8cf91a3a158432791830722321c1558f428743055c2668c4307620e844cd8aa9196604141fa818b20ee45dc65a844f0d7232dc33f920b01622f0a1d0c30d02ae1334621871312a626fc2ba907707411c4e621830d02ae13340c5907724461c4c3ae877524361bf487e873502911d7656a8d051a6604144078bf68e27062c8bb844f24460f3c621918302ba165c17a875d0b8e492c3b88705263a1c4c568478f8ba617245f94575a30605744cb82f50aea25da3bacad10d722b4a3aecd0115762f6c08281688d1b0fc495a430d827a050c554415784d20c341918156861f2fdc3f48d1e861b288460f898d18ae0c349a5875c861b315c23a8c430eea2a3c34682f5061e0c340ae8c8e8eeb460c3aec26902a11d3e25284b50d3d1a3654781050d1a10041348c588e6b050ca0e43a187422702399c6b91969193e68d86b91a3d01e603c864e8e271ccc38943158b5248e2187c30f062a2a72399cc0d187231345d78109101d1cbe088848f1706193488090150ce21ed4535472d836e3eba286c50d004d09ee247916f0c5e09ea2c0c08126cd09ee32690cf0222123c0c293af225a09ec2c094a505391c9e608922715a11c7e33f90e7151d1c7638e86c50d7e34d238ecd330d7634c2389c67f0e251c6e15194de86170c2c83c47138ec62a3a388c0b123c10f76a1486bf196e0f743628cb487bb4d0c40088e911ce48ec31785c724d20f746564697985e1b0c62e46518d2e1942387c3ed010d1b9e8e08ce68caf1b9c36186568dcf337c35d8ce08d2f1b0c66e4665820a0c14932465799c21b2469a4651a85e3382318cc590d9630ba2efc9c30646266a1d2c119064a193414f949b224e051c0ba904b29ad01d603a83a4865b09a491d825d21750b46196905881371a2c0a584df013505ce0b982d11f3e087c72e42d18436087474541739d323eac10c903a81bf1f8416840ab81be263a01cc03902e602aa2dcc5df285505ce0bf80bd08261f6c307861707d21ec425a844d08be428c33a8698807302ac01c80bd082605cc06882610c26424c1f485ab0b4512de50c8985185630c46148c2f07a703c4311423b9c663bc410b8ee482e702ac01c841301a218741308267251e045e07f87c507a502ae01c80bd0826127405582610c1e4a3c08b826c82df43fc34e41179f26010c06e41159fbe090c75a40ab893a178401c80bd0582104c08b80ab08c2046408a84b5096e05cc3ca8269066902ae20980bd0582045c24e85e102de12dc08a845f02ea09a49b58f64807302f40b1869704c2195c08680bd02c61a5c130865708c6114424e86130cea02f434b816304c2195c2308115096a129424e860f04ce1a6c20980bd0582058c33286510d2e045c005849d0bbe071c01c90e90232412c0b7829d096e117c08a40398c6202ac01c803d04c2183c947871081570374055823b0c1e16e234bc1630cca194405e82c102f21b9c19580d104c2099c342870f0bbe176c3078613251e1a5c9c4869b21fe18c4388c09901fd1a5e05e832b082619943ed86970cde18c433780ff013245d487194e31856))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e08684df091e05e49ba8225028e4a5237bc6c10ded1c4600a81ca8def1b2c5fe46d382321a3636086cb18c51a264c889fb152519ee07889908ce30ba45a8466585ca309a2cac5951391193e97086c10be246f420b84110c9e265419fcb6d067e04f426381590dea1bb423787d106824712327c95915922b048d18acc8c23256456481bd1581043e0878071026d165656d94e5197509d654c8a8a81c7187c23784d5098e107c0c4862b0cf61f0435686d50b2a09d4071878a8bbf04342479231225a01dc076833501690896086848f0c9a4404a4c86f3084e03a411245ad9976272468487731665163e33890bf0ce915de88492768a4311bc3f641bd820e0a8c86a4119837a4ccc08c427985de4ae208cc577023209e433f84c7067a2a5409e8bb50a421b2c632905f18a614246244521823215dc3658c650a420ba41308b548a4309e408c8a95027a4704609905120fa1cec2bb8bb50d9631948eb82670a4115de08c8c6084f3046463086cb18ca19fc0de81790fce428c6128c530aee03bc866924f22d2171c13c457788d20464263914521fa1e6421d8c488aeb1b2c632452182322bfa284c3b107e63bd2281cf1704863c9a24fcbbf20ba2a0214dc37507e21f220dec119037a264a137c0b106ea0fe493141bd88de06f41378119098e127c28484cd231e46b417a829b0e8e2abc55f842f06ba2b1a14dc26f023210a417082e522762abc3148503221e0a6a284d1c10379140ea7286651791127e4ff81bc891b060427a41bd8232264c08c946701e209bc263848d239e06f48d091d90dd618a487e913b05c20bbc0aa815901fe04f40528ac6891b046421480fb28ce03c4766818104dd06f608c91cf037a127c3a3848c897315c493b449f82320b841728c7505462e1488a426f8232264c137833d0cfe127c32a8119097206348e086b103f60bd45b682d2897319fc873849f8232264c19e811928ce10a407d826f01e23b340c683d704c207ec1798ee8891b2a845bb8aae879b1e6421d426f891a04641e6826f05ea2db424f426fa31e123408c826f079a44fc24fcad90d962b72246c9ff02320f5c246449b898e46848898810891b12341378df1079909be1378c9087af0b4406483d6891b32f43658cb8886345a42de917c87ef0cbc5c743db894a16b21ebd211065e118c90243cd938e1b2c4e543318a42021c9dc411982320cc433f92390c92184c80a433182320cc433f9239090e21bc30892e086630464198913505ea2db433f92390bc2192488e89ad131e25d44c5898701620fdc1ed4331823244d41e691c106620f5a1eec2e515090f5e19e818d07ba2534169c42901f60cf40788ecd1d9e0b4c179825b14c90f3608c816909ae0f741eb83cd0cfe48e42f080870fd644c21eec67f2472178404382e105ca228c898886c87af03c426b8649223a26b433f92390bc2171c26383cd0c5210c488587770efe126c0a187690d4a49e46378c7307ae31aa1e6c67f10e248e20b4c42901f60cf40c6894d01e23b341518a8282330464886816882ef140c0bb4237846e03fa1d0d15524710c361508afa82d3046424784dd098e05a41d0867f065a0c3491d83cd0222514c45590cf03762d04314862f0c661604934813501de4a843bb877f20fa1be48a28aad195e2f1c09e80c4879b44d4186833d06650c362348649247647046088a93176622ec45e8495188e0fcc1868c508743317c0b4c6cb0232123c19e867f226a05a4a5a8221065a0ccc86781bb168218a43198581026a03bc17c432d8cfe4d0c3198139091e192433a86f3247d0c3e8a291cd23ad0be654882f9184105a689a82f50cfe48e432487e723822ec445c88b51522303c09e8109188a05a4627830d8bc6179436942f9827a131c0ac911922150a7e8f98c0e84430b946104119844246f41108119053e1b2c4c842ad891619b214fc119131d05de28485ea8233192490881770d960a7c08c8c10853f1b2c078846f098e041c1519279222a37ac8b086eb0dda18a487e85710f3619fc4088ca90876188c1e18caf194605548a782e1094a1a7a0bbc649055a046608c833113ee439c25c868902ee0a7c05e8dcc855b11bc3249211098e19fc89a923b05ea0ab4639814305ca10bc3e786292396122c63f835d19050ab6078846f020e0a8c93c91151bd61bac37686290ae21cfc1a282e10d3e1a74252859b194e49dc650848b229e19b42bb85ea8443088415682f9061a254454d8107054644546f5867f24764b842668629154e104489d869b05de25c2186c98929ca44fc5b694d518d90be6243864923820be44a88ac5154e11bc07886ef02860b9488586f70cfe48ec97084cd0c521ef42e383ef0e890be64c494e516da0c145e042ad84420ab456186cb15890ab689a82f516da26c436589b2844308844a682210cfe192409e82ad25c20fbc208897513160ec405892630886482a156c9910d96263a110cb4b226a0bd45b680f1067a088456b8623157a0be41998aad243a1bbc1728a6921fa0ab439e834485f303c43118abd0916470460882a314da4452110d13505ea2db43658a90833f316c1d0815102ae067c4a98977027a1af44e186c9137a4fb433f84cd235e26dc8ef89ab0162113c187419f82a20cb40a882b10742055c1e693ed0442067c8e0848d099a46bc1ca91df01fe113ca6f91690e76) (ReplayFast.packedGroup 6 0x20ec21f41038156002462b833d0d2e310ca358087023102ae004810329b206e436180aa837353648c28c5e832b0c044044189810e104c220416b890218dc2bc416987e247f209cc6c118b904d62648c4281cb3ad4128902681571b2c6334023a37a02ac004813502d21b0c01184df01ca04340bc894b02aa303a072c02316b239a41aa8635099e120421084df229a50844cc801701ca193436089c516c61d0c16694db0826081a011c6c300460a1418186a7067a092409c8179061a0cd479f402382d6008a0b4c009015604d408f8248826b1b0c62b40aba37a002409a8b9118ba1084240863516b239a4024802301560922011cb591cd2012426784210312008c0b4942083132d6431a84cf0842137c0a58685016a1a7c34d82ef0b3a14941b24169821a05e44a584df02961a1411280b9097614341db415b821a05e492a4155a8a622ac4b0413f80960e9a09ac00929b2310c081879d18ae0466a35923b0b8e22bc626808b0fc630e2081c33d0c62315a07ecc1117f206dc59740e387ce021a055c13902f206ec05540b58d0a536a055c4df067a0cd41a893b1016a3c6446d889b036e219a029cc05174e06dc579400980a6471c0044085898e15da004c0091326014c26691ad01c60cfc05580e300120cfc07e86c115ba03c4029839504f6021407f40fd81c6002408c8ae1067e273a071c0530fb651dc071879f00a6002408c917f01fa1b0465e8d251a2a272c1d88a7281fb34f44e78c4b1a52468c68640e380a6034e0c084cd22ee13b422880cd26ed02ae0558009108a21044ab8aaf1be229cc17e867d02860b9437786f10e620b142cc87cf0586187c37a877b0fa6131c237842f0a4e135431581890f82190c36a86ad2902151408194b08157002408c8cc1139e53945704085957e0214563405380a61b0c004811918d1014e63080098372014c6ec8008810b029401f4009810a014c00481b9027e1b0c11080fd027a135424784c7184219f4055864d0222433c0dd911d0abe18a461d82f901de04d403080d3188902ae1108c0f20ba43dc83e80ef0e7602ac0718afa827f021408c81b90012014c36180fd0612131c45a88b9027e193486781bb00fa44742af8629187631143a5806f0eee313c83e84130bb60ecc1a984bc827f22e445a80fd027a123c214833d181e417408486fd0dfe43f48b1813f05c20ba45a8948904f218cc317833925c607fc16d413f981e131c0ac80ef01562bec15087bf1761038e8eb8bb0810b014c00481b902320212069c4c7083e0d743a587790eee1dfc39c86f90776056a042d10d098e021432681bb223a18a46318c4118961d2c8368496810b318c54b848f0ae60cf419c8085038a3054580943f02aa2eda042c469249248540428c15176e31044b7849481571ff424794c280a706e4004811900a6034c055836101c5034e4ca80ab81560d84a7280d30d863082069c0ab29ca03c41b0859501a6193488e813e81570d840558169067a0d840c683dd05a502ae1b08959015606542ca40ab956225646f88aa280a706e4004811900a60d84139830916da02aa139c36101f905a6361895481fb1b0c548405384e603f4326911d132a014c62540fd877203f4270816884e710a419e857f242a03ec2f8862906be19341398ecd06820d0c7688ecf05de0b242fa800701fd0d7e1af83b9932a44fc60a435f92b22d0c5514353815e0fa219fc0f1067d03f656d8aa30a761842004c11901fa0022042c57f01090d4661382f718290a861868c0e851f0dd41f8877c81fb10a419e82a102f204342478133246203b403b80fd004a0a3a150c2a129950c1e10e8e40854305e424780c724610a3e0a385de82ab0a840db8fbc80db15bc966806c801306e45018008807f00fc0aa405398821d6c580400983720464029828f0d8600244c7428f932a002600486c30012034c0cac665032a18a43e78143184d065632680f1242a2d8c09f85ad164e1dcc67b413f9956188c65240d388de131c33280d3028637c421787cf190a0d7431494431901034e0788c770c9e32aa004c13f0442002431487cf02863082004c009085203ec0ca85c10c9a11bc07884c716c64854147830714e610bc1de83b9077e0d6c76b849301a638da183cca10eb62c1a0cac2210c9a03c426380ff032a1bd43bd87fb0c522d8c90a828f24ee30ea147cca719e21dcc5914195a28a05540528ca6801308840048c0e828315f4245908e801337c40048ca6827f32ec0a182e51be21f3c64986290c9a0c1a029c1b90232119c02980e38d86263a029c1190372119c3618689023206e423388b71166303c0718bb0801311bc07884d5098e107c5a181070a420a8c3228303037a126c37486eb0d4a1e141a8852706be1cac3e990fd051e4dfc0ca8159236a187c0298549028204fc35680090f1a173c1a94467932a119c344c32b019243a22d6c6231881119e2d682e105d230545ab8467168516b663185f10b5a3054327c1070a420a8c24d91610dd60f0c75845ad990a17c421480fb0a421bb439f8be705460bfc38d8b8905de3ba2183cb63242a16b20dcc1b9221a0c1c32781190d12319a327c1b9023244343274307a37a06e608c86d318ce1b0c0dc4225817a532a0dcc6d318bd038e18386450a420a8c5a181071be21ba437586ed09361cac3e985710a4e4dfc14781b901c5)) (q (ReplayFast.packedGroup 6 0x8868e083d7153d06f605f80390ce1061e7a882451e4d02fe0c3814b037a002406282b1023e00e4011833d0d8e1b245d888b9116a2a4462f89f9017e067a0dec33d004600e40c389ff0d31061e00486c90072303c00486c90d8e03140c382e50072317c17b810705622ec41a286410e761cac149825b053d061e0de80090d9200e460780090d921b1c01c8c210072317c17780c500120ac408f80232086061c13c41bd80121af436480c50562047c01c8023067a339c65d8c9304f252240c3c629099e44540cf40c5850a002435e80c5030e0ba401c825916a103160de8187018a00e48e08220818b031409e803900122c0c6078afb292e2ec20c3c2a5018a06f40c3826705bd061e01c8009055e061a16fc039030e0022157c655238245b401c8bc500120b7c1578afa85bf04f401c87c3176202c462742a5818a02e601c80b9181d031601c8a9100121af406241ff810e02f416087ee830f1b1c62f40c5850a031207ec1bf280e1752062c0fd018a06f40bc84f50fce05e417480390012082c19e82f3030e3cf207ec28501fa27fc0dec03918c503f606280ff0072318c0bc80090d8e096407e419588da1db492540fd801200e40c38d391e2a098407e4187854a303a0a5c039004607fa09acf1503a23bfa062c0090d92263c01cc0090d8e002435e82df004600e42669473033e04f419f84cd235a26544c8898727da262c4ba80c51311040e2638134817300241528194807302e401c40d3a4ba034a01cc4cd28e600e2069d3e70d3500e6004803901a61b1c54940d3801200e426692710fb6034c081867f21ce06042cb85c709da0fbc36382df0046055c26384cd001230446f889af137626cc1ba835d08da48d43af4103899a49c416f802302ae002462586c7139a342c1ae810281a7060401c80d30cfe439c2038009099a49c416f802302ae1b1c4ce8c11194606f465440d38072002406982fa80731e7c8c391af030e052c01c427581e202120a5c2df0046067c4a68275020500e68c381870f3e00e49f682df0046067c20f91af00122a144a68a89151a470426983751506052c374852080730b7c0119187030e067c3cf85f3099a2564558803901e20e5413d8c4b05f200fa17dc6c7197d0be66258adf014a1242062c0c5016203ce079870085bf0024363859308fa132c05c8c67011e424216dc44107d50b5687483a4806300c420241198bfa0462081c4c702050b4e1349136857f0bc415f42cd8c8e14a2141c46305050b262638810858b00c440142c380ea28da14cc40b0fed0a1636480088047196c01142558bc20fdc12a84b5093a05fc82f4249a47617642ee946b010e43fa123c635291907ee105948282d314b4a54414b88f6091a09cc1d51e45046612585d6820711bc21740f38ede05a205cc6bd001100e68d68ac08013002401180390172067c2449177017200240118039030e067a05cc03900f347ac06d91948073008c630828500f2052c08681791296120c01180b9023204e40798039010e040c47789608207052c03c8179021a04644a58483027203cc01c80870206008c03c889712c1040e01180790296040c2418139017205e40868119129603cc01c808703f648dc011813901de130c9ba88d7061e218a0a5c33d020602e41998023023209243ce88bf283d040e01180090206052c56989ff0012008c19e86568297008c05c8009020632d40a18bf51886130c08c833d0d86142469a91371a39040e03c811102320cf4081879d0caa4dac05f410380461b0c63440b980460cf405c91c10d3102e605c86a7049102e603c82850232008c08180b902962b8464a813d20ba1bf4267948921fa03fc9fc82988297130c142811900461a2c3ce814b027a512414c84cf25da522407f93f90de241f482e849f097a235c28480af19124f142dc83b321410a660118c488297008c54a40b98906137c086814b02f21f9c4a581390cb202e416a8935232105a61d88168850b008c0048c5a8493008c0ff4079804601e40ffc33d0d3101e608c80090046067c03c879d067a22fc05fc65522d217742ec867f23820a44a00829880f304640ff82850f3a0cf40c680230012067c124867f25da0b0c199913700f2247c00c801f108602c405f8ea285870024011819f04920cf48268f3f04c203fc1748f3d0592001c7a285070543524c30c87a2850b008c08c8009033e09bc0048023033e1e74011833d117e09ce372829084df1e74345832f02960b7ca0f424985ea0bfc46c88d7283d081e17780fe83ff008c5da41b984b203fa0b5c35706b21c3a09cc10d02f204ca08cc103004615d2081c02318c102ae8138fdf04963ad2053c63516b2133c8b586850a4a1a6a011c0a706c2029c01194cd0492008e053802300124b84055864d099a46b42088a8f18b204e409e867f020502ae053910d014e4b842668023001246b42088c43151e31643608c5d247602ac2e38119132e26ac4db905d2412492a08cc13d0df61c0461c84331899040e61c8c4d04de2eba055c2f505f60c049068c70814f008c05581030902133c31a8b591cd245ac8d383550092046432681bb02d62d8c92d80a68233046426181b90d8653645ac80ef182a230c87b82e10cc106e608c94d903721b0c42441b99cd20d5421f411982322d6407788b5181e198417090f70992311208cce6906aa) (ReplayFast.packedGroup 6 0x345c66686c31a250aee2da845105750ece0568117076617f41ddc9e308ca27b21d9c5c907d603642ed82bb8576293a1a0c33903ae0b0215dc0091999045e08b82bb04461f1215dc69d022e066c05682bb068209241d9800916262c341308ae901fe127405285a9161a19fc35084cf094a114474493b707e61edc58743418d220aee34e8117033602b4130843501fe127430882bb0492202c14883bb068200245e681b718f10eee22883c51faa4a1215dc61104c203fc1dd80090c1a0aea308c61b01b20792306c61303ca035c13742bb893a0aec5e6842f018e17222d4c615019a10ba15dc2bb0c390eee1f58a53077628ca15dc45105760f162d4919f0c1a07447d083c51ca9183670d83c51bb5175606494e6822f09840568116893f334466586bb199d0ef601e939e834b00245d440ad834a089c17e80ad0182035406880cf0b5a0bec2d584f907d236842ea8aed165e2ca41de83f31649069606881a504ba0d4a0d2c0cf01a203540568577041608cc2ea826d0cfe1a7435084cf034a16d4233cb15001227ba0d2d32704da033c0688339252e48ec85983851bda3c5c7808f49009e06921fecce300122962160c3b300122c5458986c5162d09b61dc8009162a2c4c35f8b18815b09b411382fd0182035406880cf058209a430e82fb0fca024c30e819b015a0114233857d220617242a983fd0779119e9c5860d08ce127a306c5d50a8909b613693a90d3917f60048af484db0344130826c8bf3016c86c45ef8aae4c340e38015238217ba2face071c36085c6ed45d7a02639e410e8f8e87d7075c2e480d905760fac2eb45df8bbe40ec2fb903c8bbf17ec30090408bb7175c3028fa11f9a073c81245d7a94e40822d2c54b0bda17a441585a5240642ca2d4c5a91c2d175678b8ded03a23c022e7c55507cd17361218fee8b9317245b98fba8b9317240e894ab1f2917266fe81cf1c2116d62da90370c0240d22dac6050c0e40ea2d6c5ad207217dc81b45ad8bfe18148204583a246160a231d03f2099075e23181d72046073c7cf45a99f3a07447e445a3a0663f1c1288eba877b0ef47e4459da0763fb410b8e8a8a4f1674817838f1c290fae1f5903107d6149a2cec3890716386208ac1151f75166613780fe83a739540e98e8a8b2b146428f8fa08937126c81d45038a063a822bfcf011e2e074c7a6457984c215de06883528aeb378c1218e06842337f470d82111c0d075e0eb84628ae7034413d43bf877e40da2a6c54d1f3e37f40f08f948a9b15340ed81dd1c31154e5748af10d862baa2a6d02303be38422a4d03d1fda092c75f41d783ae074c7ca45458a9a17e2203c4071cc914ee7478e6d049638b2294c271030f03240c3445187d640dc2288e8c8a4f0f0c7464525a0623a1c10b8fe888cf113ca5f41e588ce0792290d03d04a23afa286c4d30a0f0d2c13744f59d8238b410e8ea689ab3a1c10e8f9a89a73e64815821d1d09132606d826e896b070c0e28015265510be203842f043a41041288ec0893f1abca3285a8862b511c18a449d88163f3224dcf9f04223fb2233c46703a607646fe449384963b0223ec24b1ea111ee7038e1d0496378a233cf9f1c3207447e54187830e3c5a231cfcb1eea07747dd4451878640c2219c0c904dd10be7d182511d4d102e732821d1ee9101e74782511c5908fe11f85a2880b40dc1fbcf9d043a3a221f5d3db078a0f0474343dd96f615449818ec11c3601341ea881a84e309c47e78faf04963aaa138c3dd04e2091476143dd9fe2094475743bf9fd608447ce43bda072094475e43bb8d8629321dcd2e513c50ede51f83b70d921b0c53143b794b61af452e43b393e2278c36489ec874b28c451e8a33058611b451a42098a9643aa06fc7e101be08221cec6b914250e56367930e86cb152c2a9867486bf33344d283338666407a1a9c27b01fd0d4600a8204868b202c3d2429da0ce0a721a0ca5114661b24526433fa6a224bc47d86bd125903f62a380fc86670cfc0908332867f3bc471983c71ddd0c3651d830d14bd0ce65ae8ce68667376c70d83c71c290cbe87f915f0cea11342ae430f8d762982186c6c90d7a29641728a608613373c6e3842b1af50c1e76185b51d810c0e2cd822906031e9c342814e85ff088c2d3839c85fb169c17d4277a1a615440f581990a5a16843d792e9264643fc13b42fb844e4a2217cc60d21750bde29c823526b90ba629b921885cb13349cd42df855e17242e58a0c85633e2467d83ff1a1d06f615885cb03790ac669185cd17f90abe5308a130b9a295a152ca5306ba291a149c5a1275a082639b8208851b001c146427b800e3d3a13cce7d1f2a083c7ef426f9e9e0c1c780425b9cfa3e5410e902484433b74778821d1c6506f62e48bea82eb18b40d58047025d052e61580c586ba30a205fcfa31d1e083c7f8405580aa05d205ccb59185d00e601c85cb0b922f3a01cccd50ba62f52011c5cb0ba63142004c0bf04f60a140628023020a02fc00482b10072052c33f865501fe1ac417a926520fa1ceca6f40398172008e142803917620cf405f822105e603fc00486c7037a031408f80390046052c33f825b181e22e445a8c2118be0a446f8819e84b7202c873818d298e2aaa110c039176202fc07f80090d8e0314158811f0072008c0a5822105fe537c39f86ed0a42067c548826f18bd))) (q (q (ReplayFast.packedGroup 6 0x2dbc0f692fd1d3e005415c8201063e0d3c06880db06de13d4414861f0c82134c2d682210242094c4bd403184c217cc01080c316de1d4c07f8793096a202c0b781ad0062187406a82690832039427a817306da045c26a41ad8aae51a4947416f89ee13e41a881c6822f0e3429783c71caa077c07ec5450cb60232072cb6f01aa036430f4031818600843a9879301fe2dbc30d92fd002a081472c84f901ca11fc27a882907ee00c405684d481cb008406181ed01fe2dbc07e861e81870084061823f03c6045c0d680e504b640ec0b780c31fde008411f81e30bbe0a1470d825d03561842142d04104ba031c249806682df09840b741ab83c240920b7c021018608fc0f1816f0aae06aa0b7c0ff0186008411f81e3211214940728fef02de40ec820861d04d2036420c80cd1c363b041c6824b17960024505416f83c6184c30d9041206e36b410583dc81cb008407280c3047e078c08bc557038e002c08b40e58042030c11f81e3050a0a2c0b785df035a0974308825d0bbe039411f81e3060e078405580cd214e0aea183c6590a910a2e01080c3047e078c14585df060e097407284c90c9e11ea183c23f01fe1274096d35d09ee04b2145c285018608fc0b78020850b0084061823f04c203fc6d6861d01b609ea0d6c0c3004208fc0f181ad0357071c00581aa835b08fc27b81ac82df06642a8853316f605ac273875507260f6c0b7425b8042030c11f81e325fa002c3ea41b38caa34e2061c1b30186008412d80570af2035406885b5050a09641a942858c2209ac1198281850237b212dc0c304b6150c06785df0c220304068826b00ce08cc23d828186923d3208cc7210231096e06180d50c39030e06181b38ae60522061c02103d6154498180c301aa034421a40c3818600840f580fd04b606cc3098610836703fc3f2802116f606cc1838ea684b71f940688f0103b63cf20d9c0d101ca11f479340fd81a237b2072c2610c61030e01081eb041611fc97e40ad90ee1a82036c471050100ae0048c32804306cc0108fcb1f9a02b40e6802b1cca096407f840b03de380c34e8fbb25563b8c09080c322ea3f1a015c28b004306cc01085b501b60d7a010c06d015a096407f81b3039a0ccc01080c7019a0324998937d04de3d343278f4f009e146407e802b08b20e3c1c6917520590086056806d0666099c1318631033609640d981cd04b607bc072903b1d82386c81282510cce4104186808d0b4e4a3c3379031004214f414283ac81cb02b40d9826704c60964036833304b607bc072928f001a13ca072c631015a0734290840701ca119428c802b0cce11641868385071a19bc2d18635212d096e07f81cd02e610bc12d433384ce030406882fd0c5a3a82036c0ad04b203fc0d9806d0b6a0354199406d815a096407f826304ce06cc0e686310a8608fc0f785d500d908ee7f590d11d1101b607f859d047e15d408a8667061a19bc955823b024201b41c691750a49150e12c8576861b0c340048ce881fb14642a18e8f1cfa3e3407e85690bae1ea414490a9220919660648f4c8baf39e41678e8488cb38646f18e111c3a1464028866704a253ca217c0ff09ea01442ca85430cce53cc2b48465085e1ea42698f9121520b3c88282890bad12766ed82171c0d06ce05681f10366096407f849d0517034478b41b3815a06e405681f10cb207d414581cd04ce098c0d9845f81923d3a0d9c20b1d1a08fc70d902503661994947854b21d635747c8865d0d160adc10591ab09ea013c06e83b5031a117c08f86b1102a0b3c36b85d721521b5414494b9217119962d6865d81b63d3a0d9c20b0c621194217902b0a9643ac7c882cf101606cc2eb46598516195e0688f4e851702b414581b88c9f03246f646439d7a090c7f54631941e00245ea428b815a099c0f8820b0c6208fc0cd828b0bee20a4947854b0b4e4cc46ae8021013e4e0c34e816f145918de10580a8851707c4320823f0416099c31b854b21d63e444058c1105120a2c2eb82cf09a519067ca821d1cf918de0f8843303e210bc31546318c6218dc17e80d50b5918de05681f10c62181406a83be8c63030405681f10c620bf40688a008c6302b4133862d01a23a82316c62b04a203447a8462b84c6019a30fcdfd043a376a2edc2690a89093e8b4854481fb1644355824f01f9173e027946c8b334cfc43044c9807a045e9cf869c815b045c056845184ba1f12199c0db29cd02b60568333022e05741a5825d0b310fae0ea90248667045c12e87c5022e097407f80ad0992045c12e833283a7074c73243338f8a0cca1d9c6ab18010cce07f80ad0666134c24e823f076614741f588288667045c12e8332839f3c0478b81cf1e790cce08b834b0d3a0ecc0568333211214f49fd845126ba04bc32e89b3136a1afc4d84333815a0ccc08b451d8b5617b487593310b9d141e0d681ab09f249aa232c24f049a20a499884f487d71474355824f07d62f9a1d9c269022d0cce28380fe850b12042459096822f0ecc08b80ad0d3a14f49fd90a7036200f42ed80db06660a121afcf4d0c023d3a199c12f06be0024615833313090d7e50c84650d960ccc4a1428586be0a12308c3bb00122c521afc12f06660d7c00489448c1b2f6435f8bd28bb7114414284650b530024615446594661b2c5264285949e33341428d12886b3d2c3028f4e878b) (ReplayFast.packedGroup 6 0xe8c31a800285f7028c13280210b360454054826b0b86073c2f282350452079419382ad8c220eec1588009055a2ba20e7c0e30bd61d0487f835e8187040c0718021022a02a413585c3046a028c2cd854b20e617ac245938306f212943a780c30c6a00449c280d7039e080a081c021022a02a413582350146036417d81e50206080e42a885f0d96216a081c021022a02a4132826b046a036405182fb03ca0fbc2e1859b0b5e080c2f2841d060e122c1bd86290c6a0d6c1dd800902062c445868b13161e10b41d891ec8407008408a80a904d608d406c80a305f607942e1859b040617aa17dc59b0a960eac8394203881a07de17d848f0902080c1dd411583ee03040fb80cf022907de18181f7019a03241ab80a906933d2c7a68f3d0c0e199c1be430384b20d2401041f786ae02a413284dd0042028c12c80ff06b2045417b80d702e63d2c7a68d891e7a181c333830306fa1a4c3374115822a0d5c010828703ed0456054836f08460d641ab94b7055a181c1be866702290df6674800914bd0dbe1ac825904ca028c0108649201e25c429a8ae306bf1d3ca04435981b209641ab80a30042403c29c81f686af00840518259228d0d4e00486c70d96296a1a8cf131a0e344c1f88d2086930d4c05142ad8c863f22054c021014609941a4825d04c6166c0ae80a906960d4406080cf0b920d5c28182ac86af008412e8353822e42ea1a8c26502ba0d2c01080a30692097407f859b015205ca1a4c25d0a7242ea19cc59b0a9641cc2f583e3073d0ab65778aed0d8a2baa150c6490559048e87f812284cb0a8413280210146166c2f48259016d0cce3478716865f40d470b838d20590c9e2cd848b20d652ec2aa82fa861b0e4c313905a860f021c20e915f05590ac667782b085f70c1c336862f0b3243fa150c2650042028c2cd82a105f50c06703820f1bf90bee17d8265014600841808539046a403a180c1d704d90bee010860b01450a8612e80b70bd109c687f8b6284cb008430780a2840700244ae8b0d16162c4c1e98b1083a72c843618b1c8227044ca1e40e386ae0d6407140a383a6008405185a1045209c429c82652732080a138d00b02d616840cd917d28ca4de2132c0210146066c2d081d30452402c0b5826501c2137413893790d1647041358315029e1a4c0fb80d700fe118c79e4271814600840e9819b05410996296948a845b168418041d381460084805816b03a609c42d0819b04ca098c3e3822d03ae2cd2132c0a30042402c0b581d304e216840cd8ce7045b045c13241d38042028c0e9822d0a72427c09541d3804216fc13880a30b42066c30c844103a60996197866e83a7402c2e080ff0b42074c13282fb015a0a2c20341d384d2170407f854503ca033c14581d284e3008405185a10452437a051c27104c6028c1428020860f191c2cc915e857708d484942718042028c138823504ce4bd215cd33f08ee23f20c4c189044d0a2e1db8009014a127a142c23525e9028e051826704c609c6294806684b7181c2ff903c84a700042b58d56815b0e5405682a0844f259c8b441178a6a5212051c117014609a4294822195d62bb436286bf15de48ec57841ad9f3e3a2c1078fec830f033c0b9d4ef1c81045e2e480d7039d02b644788870d92225a051c0ad0146061c03340fd8b8610c2051c02101fa028c00483b924760a8442d86c910c503f605680210c2e031c0f2818715d1030e87f91fe815b09c4056806780ce108c91d86f70c1902b601080a30aa6213415040a38042185c0eb408d8a6600c60729322805f023475040218042030c01880ad005e155c8758259068900be010803103d207ac0e680c316de177c12c80ff014620a40b985410b2a00bc01080c316de00c412c80ff03d6177c056826307fa028c21981730b2a20a42a0869d0c5216ac31581e9039a190430f85910cce0c342b4831522461eac3c486350b6619441fe8469105213d41f6808d1a6e0f542e98765014a2982051c03104b2008406182fb0a02028c405847f0395028e010803103d6177c056826307fa034406a8f4d0182030c12c85ab07d2028c34e862903d2073467393c11a6e18d489194bb095219441e28f13247a26b43b28e170177023475e402f9f42409470d802f106902b613380318042030c0568221015a00840618b6f00623e846e48dcb0176097425a816f01ca40ec2ef902503ba2bf2072c55125fa01742fc40bb815a00c46e48dcb004209ac113855125fa4c8c02e805b022d02b601080c3015a09840d640ad8be600840618b6f00623e8413482610ea61e4c25a816f1d82202c056903b0c3a036420c8e1b06da077c07e9030815b00840618261096a16ac3a9818904d200c46e48dcb03da186c97e80bb002a016c23f820101ba0cac0c680ad0afa1934247855a815b008406192fd002a396400b855102de1e4c0cc858b015a0df2018c021018600c407282218aae17bc87540e58062039411082278bbe097430880210186089c5b7854d2606036427b855922d2339c34e8635250a0aea110c0e5006200840cc855116f607b497e932302d6002c02e805b04ba0ce4326869d252e1d5431a866b1d3e128425183992709045e94b90d881cb00c401080c316de1d4c07f826b096a0c9c07285df022e13d4414850d04a60eca08bc02101861e4c39440e582de12d413580ff0ea6)) (q (ReplayFast.packedGroup 6 0xac33f92390b8e4b8420894d907de287449d8a1b143e2884262847906ba492c096876b0b5e15c4909869a803f286400f8195144d007e26691ad005619fc9f6841b23be164c970844f22d2171c00f82f30b821a6c3148a27143a286c50f846d1441007e01593ed099a51cc8ef844f226619fc22484d922d2176406f85dd0b8e106c97085930f3a46b48e0820705de0b2c16387172982003400f809501ce1a6c31492a9074a00fc04c41958d8e28920b5c35d08d60dd40ca412d86ba13140ee4129a21e0d1a08ac13d04e900ae5a5802a815313348d6403f807e24ea042c2a700c6116c9438128807f0a8c50a402b82c600ac0b5800905c2333c67684cd28e646b44d38cc5007e337c8ca91eb083610440c0837d19ae2adc852813d0ed61dc487e87052652486c5a382ef193900fe00491ad198a51cc4d38ccf01e2002401f87db19ae00842e8403f810a04f455b402b82c613340b5800928e600fc0cf91950836075c015403f899a46b4a39816b00120b8408a803f198e26a407881e919d6468c66c87db157204b405441e980121e7c55c813d010900fe00486b9186613348d6947300120b843cf81e103ca021401f813d02860294a138aa483cb0024078898483c3002461441158012312c4d086b9199a1e7c08a8ab282d705ac51341dd86ea1d7a0b5c2bf02d628620ebc6b9186d074e0048a2683670514515418780124e440518a8682d71af45144115822a0dda096c66306ed045633180a281cb2ad400489da81774e4482640ad827a2a92055c4f925b900e601c8790815326a455c80a3820a04f426380f122864682033c5d3137500be0cf82c2804336a45eb4011948a018c4a340038022031c01780110042402c00185c10145000e033802f000600445bd80ab203602a4064828104d902ae01780110042402c12c80a381fe0304064817280cf09a4001801104c641d4010825d016d00be001802103c60a1200dc527065d004600181990042028c008823d01aa033c071822f00ce02ac3078269003602b40c3854908f6077c12789670bb5006e05580210c1e000c00880d501c60664113865b0156008430780030146004406a80cf01c6019c11780d1047a0664330932f050217cc00d854908f600bc08a40ab8042000c0518011047209ac05d80d5019e038c033822f047a1534110854903ee07a2033c1990aa214b497e86170b12434c02e839f048e4cba00dc2690aa5004600181990042006c0b58067044e008403380a3003602ac13080e501fe185c0018011015a15142a6812d26064c043d785b906560edc14580091c5a3a2c7c68ab70162335a008c02100ce16ec051801b0156098407280ff0c32185c0b5800303321984a1980110cde19d488e85b90d261a3c92e84490896053c8c681b301ae05ca0d9c54d0a4e074c87040e5a5ea0082055c26900cf006c05180030152006c0b580a3000600840728ce704da045c1358067045208d42de80ab036615240ee8187830e3e8a0d9c1990aa21624245812281cb006c05180030042097407f80e521a62cd4985812d0f8e1ebc25a854d01ae201a096c549015607840ee847b025a02fc0c3cea704963dfa072c25d003605ac001802101ca06642d08277025616ac04e81d681cb000c051825d0f8a006c010811701fe06cc12980bf03ca03940d685fb03d2035c0c341e98a9a2bf20f2cd9f193e36da0d9c25d0146000c01080b7038902a60d991688037008430780030042028c05d8021000609ac11a8557038e006c2cd85e9261a19549528057033219fc2e1905b0d62109414a80e50152153416040bb8aae166c2f491832619028e00181eb014603540f28021045e099c13180670a9207dc055866704b207a40cc80b706fa152423d80e3039a008408b91230b06004490c8d3b022a0d4405d41f784b617ec81c4115822a40ca0f2c0a301aa038c1318267000607ac00185570042166c06880d5033200441a441d7822e19bc8af8693066619d208acebb04963fa2051c26704c60454033816b04b203fc00181e903d6078c0e6802103ae11ec13c80bf035a14ec33385fb01460e142b787ad0dba51bc0e5ceaf041e3a9a051c021000607ac133826304b204540b581d7016e0664051853706da44849f3839300162d640e593cf19cd075e05b81990b421ebc10280110dce1c42051c2590042099c05b8263022a03fc00181e903d6078c0cc8279017e06b433385fb06fa05ac00891230b3e34ec05183512319073e1808dda822b000c0f1825901fe07ac13385570042166c2f48345035a09e433385eb04c6403c33f85370a6a045c34f874f099e4e0c1be8353199e337c6628a3d06ba02947434103998e1aec66240c3822e0e82054d15f21fe0c32051d20722464dba008d0ff0cdd000e05180030c1e0082001c0210152045400880030681004611a826a800704540548021014609ac11a800301920334063801103ca080c19380c30c220ac47a540c38152045410180210b860994051859b0bca07da008c0c7019a008408a80a904ca09ac2e1867f0146166c2a59073067217ac24580c300224f8c43b83de81870d540518021022a41cc245854b04ca166ca62400380420454054826b046a030c00181d70405000e061810300420454054826504d6170c11a82290146166c0e785550bca0bec06b80030afe0ab2001c48b0542) (ReplayFast.packedGroup 6 0x3dc03e813d06460bb4015817f0006042402a8185091e09741a78263021e03fc17a87c5038607ec4b680b50d7e040a05acbb315fa06dc77c821903b638ec0678de680ab008c07b832302fe00ac010807d00ea01546338995176e11a424a831707f6100c9898c55188247c45804055804201f409e86bf063619ec02a407d952602d435f911100f903de011807508d20084270831f23820bb44038003030a034412e826321ae036c07d87c5016a04f407b8c670be2040c3e582191dc1040e2008c4a81ef1afc5d9867b063a38d410c8ede816b2a4c35f8a9680fb1b141918ae08077125c8368346804709a4011803b1dce309201dc023007601d403e8c23226a0bd4324867f237e11a405a93431002228c4528c05174e04243179435103a307205ac469180a2e9c4c184952626100c5799345183101f60118021150901569698c468077061c011c4e101320522010c05500461f9c010803b001230da010c0230042002401d80f70d4e1aec35f81030de602d446f807d1935040e9a888ff02b5015607b803b0189008601186f309c2008c01d80f70d4e015435d800902220434081822500421f8c0ac410d80761a9c00488a70219044601d80090d76333c353803b001223d408640558012237c02a410d8012008c01d80f709c2015408680ef185e008ca6580af044a00ec0048111185a174c61485d1185504465e78bcb051e2f3202ac00900aa3262086c48f021a05e4a6580c7026103de07b803b0012229a03ec4cf0c6a39a48b5835500f903de08884e10076098407b4133891e09248e541118076002408886c518650446088803b004600241968c348223138401d8ce7056e015401140f7856e0bcca12800281db2d042c7405581da123c0bc810d246204cc03b80f7066a015207bc02506aa19e2076c10d02f2252c26f81111156051a01dd34b01ee00ec01190c10db6196c07640f78076138412f819481db43040bd810d04be1c1c4528c2511462d1403e817d03e601042dd8a008017002c00b80f6807700ac011848f021a137c883817d0076411c0ec81ff01da441c24781dc81db13fc076858121e9079ea6c8c2e832b026407f41878dc2309a0bfc56d1829026602081868057138494e40238132008c33f8009130a00ac61a86c521ce30cc05d8c0704aa30b41eb81070012229c4548c2b07e645841398c2e805702640048985004619fc32490e7180e5364617802b044e30b48b68c33017b1004615402b8056041c0049161245e0b64153862915ea43240a54099804619fc0bf832904d202643b1881305a21acc3128653017a1adc92285eb0b360a340a4409993fe008e0f38203032a008c27080090d3230dc0048c070c8a229c454843f0012301c083802b08ea130c27084d1185e12dc20c857d2886122c314809906e5080e344819509c21a64326819503ce008c00488a7005608146178203185a08845b1862905b2089e1f98c2a8443065400484e1096d080e0ca8009114e22a4326802309c202f42dc8203096d0816372866084070a6413841e7832a00244c2419584d2008e01180091866008c05cc009010b1afc61b402b801203bc07880b88047079c0ca84eb0056319c0ca81e709d600ac6088645020e11d40bf84c318462ecc18c81430cfa008c05e826315fa021422d8c3d22c641943ec944c804719f45d9847509a217b462880231b2a52f43eb87d90fba1e1c3c1914907a243ba015c6bf0d8a31a435f84c3184e30540838203017a00ac620840d091647c483285a51602312c5b382a708022d92015c40322521e6487e825d00562d5a101c6bf18aa0fec894879921fa00ac0a441e793221afc4ca419582fe138419290e90c720b542f681e72616065463386bb06261fe4a1b41e78d7e1b14634402b85ce00aa0b5c3f102d500e62f98038811b079c046403f801200fa096c3f1025907de4c093908177519c05d41e985620d42072c07501c9078634082cc82c3007c89d40f782c203da0eec17923d105562608508822304440aa4147a8a6051a0ecc64b0a9d075e0ec851a832307640c84195997e1aec65e418785ce000a0acccd90d76335a015c14309861cd40ac8b610055049620f80f105921e041c38124822b0cdc8e14055821a015487640e79042002447d40d3827a25b2051cf771fa20874733409b9f220c52015c02b18850266030919c812b04f43fa402b82861fd200fc163003e00ac1708095237a4434a6c913505ea002404d8c2e812b471c00f802b01320b8403c84cd235a19fc004815701f60794051811503c202541ae80e70176034c77540e7a31e0bd404d409580120254559409b8012026c54340a3899a46b41c8848d01763bb461993d11869026e3a38984812b00244d080a30e8e0aac04a4099813218f404d811f01ce007a04dc01f01360d8408ac0091869026e00f80090cb6026c2c9802e818b002460b409b8136007c17080c501ce002408a91af18510316015801f001202645a3809b0cb62a1c21480fb03ca19fc00490e7017613348d785c10d3649740628eea813716a400f40998082133404c848723bd026600f8009186a007c170802b04160bcc266809b0132039e0048321130902668e0811f0b26061c0cf4095a2e231e200fc02b0cfe007c0c581c9099a0bc4134859722361d344b8869b25b217ac27b92ac803f1334a3991ad003e)))) (q (q (q (ReplayFast.packedGroup 6 0x115c09b40e981d23eac106900281d3086c10a8f8681031014040821b043e396a073c1cd1dfa297c2b28a4481c74a3c11f40af956600244ec40a38466078c6d040979f16086473b40819f52086474b407783f609ba038c38d03ad00c60f5803080db368c6d284ba80cb007c89c4061800e3d8a029c4390d3900ae11c81630056230c8c1889f10fa002c3f5825d01fe066c0cc826310a206dc1538e62805709a43538025032a1ae40c5911b117d009601580611322014c549802518be007c12e80ff030647ac8b38c23144a03ec03282e71d9d01860298a93004a45fc62f40538056289409e80531322289412e80ff004a317c0e4811d18b2019461e846f188e0d7405287cc80a700946058c5e808313dc537402580560094611825d01fe138404c8a24804b0094619832318ce1aec632945f00462892015cc33004b002451240198026066c94c4015834a281a005c25d01fe010400a802b004a098c1918269030a13840ba800b00a6065400c4053819e05ca00cc01304ba0c8c34281f301fe0104270812f0206008c17580f5171a111a005c01900e2002c0974025805600540f98269030a097403b84830e1a098c012810f0385009612e80ff008207cc04084e100a628940128a15140e285c4ef806d1ee607e4030405384ba03fc27080970132014a04bc25d01fe3be4788820d1e2d02060cc880d10a2227c43e88a305ce07e4396407780560054134818504c6008c4ef825d01fe285c50381f903e60d8c50a802513aa0c5c4068a250082138403081c3260204c2030c25d01fe3ec47d7833b02ea398c7b881d9043609f40f0923b26c605a47da402b802a07cc134825d01fe01040c285ab04c6141c25a843700c202040388077019e0364063802b04023e443d3809d07d23544789811b0146008c036c363140d00ae009825d086e16ac0cd84e106460534081802328be046c2c6802a80c3097421b801504d203fc020818509c2018403682010646040c102802280db061412e80ff0082018421b82630a0e16ac049809d1aa2046c0e0812e80c309742d5812b0f4e0274342812f0382120c22e811a802b004c8e38097002a123c45a80af04ba03fc02080e303ba098c0ad8bb1053e05c43e28afb069e09a462f8a2300c204dc919806d02164054631815925e6172c073860b06ca43ac11f40e79c0a3f140ed8f7880c3004c8e38097002a123c45a80af04ba03fc02080e303ba0d3c134826315f6317c030808118761594073867f0c9203b49b140e781de056462b91171889038e00991c7015e025c00a825d01fe01045d8834f05ea098c247810f04d2317c45a9107225a04bc256924f15220404230810b0506020406c8027202a42cc61d83b52476288c62781bd027a3782057d1c7010d025e0c28086802b471c00a8c5f04d2021e6188009144500568e38a2318c21b1c618801500db097407f80410646000c1738c2080ab08647c340158be61c2a005c013002a002a012c4e100aa03dc04b8a28802701b446080250026021c2089194804b004c036850b0a1e144c28284fd267e009412d892b0d76133c32f8932804b09a43ce80248027004c3ce8013015e09a401240af8026021c9f6840f099a46bca59848901ce07fc043840f01c602bc8568187102e23dc47c88f3106647d407880e881cf01b400486cc804b01b419f401380262464285850f0a26141427e933f01ce1ae401284cd0cbe2472073c06d12350096036891b0d8e23da009c4fd0a0a01b4289850f0a16039c99f8087099a10242c2825f04c2002448088f30ac2274c03683550026009407c8187033e03c41ae8ef284c301b441286c7102d097e043817f899a1d32073c0e7010e24ac266882300121d3447e40e780da142c28785130a0a13f4270933f04b6008c411406d84be01b407383550a1e39a40bf425f81ce01b412f40e7810e1044970406d810e104c970887f0f3a07fc073826104ca09b413488fb1066205c18e810500d909b6073879d04d90996073879d04ca09b6134890284cb039c1ec80e704ca09a43f9426584c2039c043887f0f3a07fc26d88ab04d220cc40b88c9063a0424036c06d11ed09860738b9b04d223ca073c33d04c21b0c073426180121e7441341878fe600243ef417f82fe142c28785130a0a13f40c3425f8a16143c289850509fa097c00484fa84bf143c0bf425b8a16143c289850509fa0ae212cc00913aa0c1450342558cfe0f7a129d4d90045093e66580091499092e0048a488473229c004880c845321540048804844b299c00489d084432ba400489dc840b133c3504203840638a410f8ea88407086c10c8e2e83f707ec10d82191c9507ee71c821f1e1507ce134918309c21c2ca258023020500ae0158d9082e753bc7f3817283b328541548a2681d312e437e400f801e0094074829c838b26e40588978832b230c45a86bf1175061e99f8023125505fe27e85050a26142c33b4103820628a2033c06712f505f61ce8a0e82f7133c9e341799452008463141718d6a07120adc8070e5d0566a2f944b0675051e314803a826305c409741118b7a416c8af944e821b51744f44055a6960152081ca2301ef1afc51240b587ce0fa41bf90ea80fb2cc401089f080ab015453186e314b5015602a8a5d0d72296202ac6c5061d00ae73d8aff18ca159461f402384d2008c03a802109c2) (ReplayFast.packedGroup 6 0xac0078009067a138436186c9000628a451384d70492044402942078012082c10341d380121b1c0e9420b80121b1c8de8a26840f1b2c51141e78226288a0e9d2e1144d044e360815f004901ce4a5811300e507062678254833b18dc0a44063833a188403140e5899603920bcc2df0049057e1b0815e82cb02c4079415f8d7a074a079c0f327a503d607a86a082ab129c16e41478ae2198c3fd4133998a0024522405f80be009a092ca3d0042339208ac00913da1b244f84111818a0b9c1718a18821f3d2c72382191e0d039e83e87970e021dbc21d843d23b502f62458110814f17cc20083fb049623541fd8cc8812b08dc0fd9168807f48ec2f185e501ce472a007c01f001e058c043400f807e058c007825b0042091c09e8115003e0b84103869923820254603400f822a00ac0928025014e0494012803f02c602f461b801f04b60084007818d048e04f408a82e1040e043c6179451037630a40a38c2a824b00fc0b18085017b058c01f81e704b600841238163007e04cc6038109027a049405e80248267470408a40bda26a0bd405e896c824b058c01f808a801f0454007825b0042091c09e8163007e0b848e08c07040e02565d480952851003e0b18115007e00ac61b8125001e029c099412582c60552007c03f02c604541038c3704b60084123813d05c2003c087cc070636025637e90fd265230aa007c163007e30dc12d8c2f0d7e00942348021048e04f426882e10c9a003c4c28105012a1d1c3e786f10dea1aa431486ed0ef60494105400f8c9a00ac2479101293220bc867810f03824bf4007411582c600fc08a82470263008450c4115807e2ea40988c350d7630dc33f815f022a00fc60b8311143204c461a86bb186e11cc0b284bd20fa1e5c36280250bc230b421d8c2a82cb00fc0988c350d7630dc0588c2d05a6056e3628024826300fc0b18131186e056c35f82b5004905162348297079904ce35f8024826300fc0b18261130a05e412e8145005604cc01294d9185e097c25f8469226a0bd4015896d09c604243cb8c0720fa06ec0b28ba90c6618bc0588131185909860b1803f175209740b18179007e0c44045802504be161c50c425f82c600fc05e408b8c9200ac91d916d0116171c6168c2b0fc630a212ec2470042096e01f81631431082e5b18c2882f300fc0b18c1682ab007c34c403f807e007c08586c302f1042e3648009144e00ac91d85c70d960094a35808b143e286c3f18a1c807f082c19e8015048e002401f8a17028a1b24513810b001251ac50f8155143900fe004803f02171b0c514403f84b61b240048a27005644d48e082c7007e042c105425b867a091c3648009144e0b848e08a15002a523c3658a1f28d60092123c01f152200ac0b18a870d961b0c3648025152e2a5491d808b28d6171c5448a8b0fc62a32062c0c5142d082e365802481c7082c07140ff841610da009c01301fd044608880fe8137082c04d42398416451a11ac20b0a3905be105816e845b082c116423384160be207ec0fd01fd04ae105812a8123082c04842318416220a111c20b08fd02de10580b6829f082c0a7420584161a1a100c20b12e107fe10590ba83f7082c80741f3841616aa0f5c20b2741078610587a683bb082c9c741d9841636b20e1c20b1ba106de1058f90835f082c99841a5841641220cfc20b20c106661059088832b082c3c94187841639620c2c5bd01fd060e11a80fe82ff082c84e417d846203fa0bdc23301fd05d611180fe82e3082c0d7416b841609aa0b4c5c301fd056e10582f28223170c088415984d20044385414d82c6114209bd319034d004e009817a8223004c08840c38026030a091c0130245029e00980a681fb004c07e408b8026022a098c013103904be009870280e7004c039411d80260a42085c01322a10406009824681f3004c9ca40f7802649a207ac0130725039e00990fe80cf004c8be406380261452013c013004d00460c5801f0016098c134801102fe047407380f500ce03e407b8cfd1652018c080858d1a4a159c70c80d923c90406134818b003e097407f91dd01aa036468880a51bb503de0c5911b01ed03e60c5911b04ba03fc00882e7039201d4005826902fe039c07a806701e20474263826301ee33f46938d25165232bc2b384cd056618fc8ae86290cd103de00881c900ea002c134817f01ce03d403380f1023a098c07b85d31a162cdc69e85670536345a07bcbdd17fe2bb42b3829b17c5019e03389cc81eb039c08e826902fe17b4008818b2236098c134858d04ba03fc0e4818b003e47949db80d501b23da47ae8df71c9a0e340528cf281cf0474134817f0bda004413181c90316007c88d91e5276e035406c80e72236163412e80ff1ed23d746fb8e4d071a02942b18cf481cf16342fd8f4d0bf6163412e80ff1c9217dc10c93211ece095c7844011831603e4080811d01ee09a413181c900ea062c00585ed223647942c680e701b2042c07a85cb0d72004471240f594be290c52780f514a9042e0be8a10820303dc131826913de27742e5811d13ca072403a818b04ba03fc4f385b1025a27a407cc41123c903de08e81c900ea002c4a4846f04d2298413189f30316097407f8a4700c6159452982a5098a0ffc2d883970eae1d643b087bb079218241d785c7055e104493d84ee81eb174c0b540ed8892)) (q (ReplayFast.packedGroup 6 0x179c63486c11869019e2cd8066807b00f409f408f8422059410d820d1c1d01ae004815f13e5017e0078fde80b3035406891e48097007c2668053273500de01a867f0056121c324867515c648e45a0859b024500d600f82e480530c74079400780760092002c18b00050006210803700ea12c4251800100520014a4e80c2800b00a40688029000a00d4076802902f6000401b842104ce08ac00380be806b00a408b84af08a6128c224803509d2431c0f48d8c806b0354014c4a30052007c00081b48053108408b9097006e000402584af188600d4255845308aa115c224841d00520fb402c854b09e1016622b844908a6115425581170842425c0008037095e310c01a804b005210741f681170842425c01a84a3083a065c258842508aa112433a8ce7270e03da025c421188600d425884550892185430d86af0cea0c2c25884a3003e1a8201ac18f1abe35941e08d60800300dc21084550892060c17b8059006a185c03580030cea012c133814b04ae521c000802f04263552025c0350c2e1154229860f0a72065c21280a3012900d601a81830a720a140bf804b094611240474035806a339c0c18455089204b201ac0370842065c22a844901c200d433a815680b3060c29c84550892007c34a81930ce6017c14281e30306064c0cb842508a611540504037832e1094229845500b2060c142819303c600dc050c60f012b15740974037806e01641428539030605fc025834d08aa11240c986950ce6007c02fc09519cd00de02c82f7006e521c02f80a1026235346b88d3f1b12361c0a98121068624f2098c05300b1028694d805880bf01640c1853903f601640c1805f001a010c095803700b2060c29c8421022e425c212845508920004050863b025b064c33a40a18612084c6af812d1a95017e02c82f7030614e40cb845308aa05c40f881e30aba068c06480d1096612bc050805e825b10ac6b54059801e016208bc16d08a6112408b83a9032605f40c18058822f12c425182f703de52741de86a281874efc35140bf80ea268c0048940809710840d4804b008e02fc03a81350842109422a84490c7607c433a40bf808e010c6a68d71001e36240a9812680a702fc1a5834d0186014c0a4826904c6036c0ae814d004a051c04b85ff2319030e06185a1022e052413485c4818716840ce8158817f098c0a480c30b4200ec2e282870a6a02fc34280650b420674296814902de045c2db8e5e817f07840a44097812e02fa061c0c30203098c0a640c382c605240298172812f025c109820d1cc1014e067929b045e030c0a48269016e058c11180d504c603447d681c723ca04041918053026207243038b09013227ba080c163029209a406a80d123ca088c13180b7038e030c0298b348187052413480b70462058c08b8101025a07fc061801101aa034406083e90292072401281030046072e62783f5188907160e28954826304c47a641ad9c46386410a8e0c800f001c9d341359b1635c42158d9880a71724029813503b606b20e4cf2d1e96083478341bb9e12392410c8f4c80bf115c229842700bd06b677c81d51bc9059e1df8167042a086c7c24167a00208347d441659bf60854700415b9d2e084c800413b839604ea0a5c539008e05c2098d3211e5e3924106823d1e1101560d68055042604c20a3c82b03fd051629a81fe828337246b282191b4d04ee7158e29041a38b2098c20d1cb904b62cf874f0a6a171203dc01f099a01ea074c0e90935049e0858a188177446c911858c80ab015473940a5840613d2045c00f000501ee07f86a080a737a41068de48077042c134803b150e1e7c0988c30807709a40858a19001e02ec0858269186200ac029808b186e00ec614811100f630b4113844480f715f4245866116ce050403d93fc8077042c134802b00a6003c05d8c31011619846178c37185600ec31184970c5207943cb81bb20fa0c6c603408b80a602ec134810b011630c2029c0bb04d204f40078003021630c40158c350d3211cc08e8c2b185e014c0a980a5185200ec1e58629185a1a7407cc5e1031102960858269001e00ac05d8699186230d408e8c2f027a11cc61580f9185a10ec0a283f30f2e1264058811080a7042c134800f005604746178c2b0c4630a407c8c2d07e61f2c16c80a50c52014a07cc0f9094a1eda05dc2690216106c1909195185628644c28c2f027a079423780bb186e0d8461a8b9d018a12448d780a502961f3205dc02b0662042c13480bb182e4fb46168321130a106c8ca8c2f143230d408887e906221bf40a38d7e817709a408593ed185a0c844c28a190836465461791c10222301c3f483171afe049c05d4111822225d400580148223047c0888bb102162ea40a481c90022062c5d7921708de29e49118bab175a0d74503813b014a4fd2088c015001e00ac09681110cc2008c503412d825a2e9c0a484e10132281a096c15b176a009488886bf176d0446007802b0e322edc503811d0045039e1d883f3060a02c4073816725d6110ca1d410b801204440858a228223002408889d503ce04b40128321127628749f68a1f235e286c12c8165140d04b600481e70cfe003c36586c71446289c0e984cd2476070420884170d42171c5108a1f143a286c2d7812c8217042c0f3c00914521b0c0f34111840e009400481110f3e288a088c207004a) (ReplayFast.packedGroup 6 0xc042802100ea034c89a82f50c92130c33f80a7010e33240578bcd027a0502069c01709160042043c401010e000c0108a86810f000c0428075226a0bd400b848b29b21924261800b0b8e19fc09e808717a205040088cd2810f130c89a82f5027a213c8f787970ed2456400180170916004409f407580ea021a005c00300ea021433f91c324724f3c17a80e119d2333c0928c7b0802002c55b810901a6055a03ac0fb00e9014e0858086802f014c00b810b010e03ee3628006810f000c61a4075800630c2029c003010d005e001810b1862042c02994d9002e000c25b40178006042c003941b00a648ec247801100ea0d9491d8177008247043248b5b1aba005c0aa81b080eb000c324801523a1014e0018084802300ac01f400b8006536461a400382020044001832300a6002a011cd4b043235da005c269004a052400580d101aa04d417e8e74801700441348103002205240b280030736133c03a84a509d609a4012800b004601dc06480db014a08d405a8081038a06f430280fb01e23bda00dc457029d003e007801a839f003c2fa413b801e04ea051c00f0145025e00780968247003c0914055801e01520ddc00f0375043e007810e835b003c0d6408f801e023a052c00f0149072600781ce838f003c36840e9801e03a20b3c00f02cd0556007815481c7003c0714081801e0202009c00f0025070600785c8836b003c13d41b3801e0baa0d8c00f273506ae00794ee823b003c08e41a9801e413a0d3c00f1ad106960078d508347003c8c6419f801e39920cec00f1ee9065e0078d588323003c6ab418f801e3a2a0c6c00f0d3d062e0078e868307003c75d417f801e3fa20bec00f1e9105ee00786a082f3003c7474175801e3b0a0b9c00f1f4505c60078e5482db003c7cd4165801e08fa0b1c00f1bf9057e0078d4282bb003c6a2415b801e40d20acc00f1c31054e0078e888297003c6ed4147801e39020a2c00f1d55050e0078f16826f003c6f64121801e3afa07ac00f1d4d03ce0078e2c81df003c7f840dd801e3aba04dc00f1cd901761f381e88007000c029805d000e4c14612405d8006285c02e82531841000e001805300bb003c0a4805d0d39000e007800302920b9c13191831a72026c0038a230d8a289a04dc00f2306052404d80530d3a28540038a1d28e204442d880f28167063402d409981323ff41068fa68133086c10a8f82811b003c0e4405d802200ec38581030c6a02640118c2080af19fc02b405b801e05ca02bc1430b2d0146582800913c1011e04a802480671c240d3402d83e6495a002c00f028e386c0a58047005a40ec0028fa102a63b0402680db206e056c74680330a3e0e3c09b4047801e00b481d80051f42077c0b1402d801e00147d080471c3600b40ed9024805b003c016815302b600140238e1b0a6240c428b8e8d1f4200cc760815d00970e2c1e18fd328dd011e007804b008e4102025c00f02a6036401681f501ae00ec020800320c647742c64047801e00b4298903102b63a3406c9037078607b47e681531d8200ec12885ff17c500b6007815b000a08fc01d8dc91b9600c47e68047039a06e402590410412152c0718d5d0af600b42c2404b801e054c760815b1d1a02240254047801e058c00781531d82372c6e4803b00623f340028fa102b63a3404481d1008e4104025c01f02b9011e00780050076056c11f8209216200b601b8002800b003c01d8dc91b960014299808d005a3f32002c00f000a3bc4023903b009600b47e681e30361012e00781531d82051c70d815f02b63a3429f9031071a51bc36c874929e20572016c0dd001e00140ac401f80a209440594005801e057c01d802d03c6007c00280d900ae413c0a28466800b003c01681e316de007c81d8fef02b63a340af81531d8200ec6e58e1b0296001406d816b206e03d41c7904128de4b5436c805b00ba1d24a78804b206100b6007815d001e3f3401680dd83720592016c00f1f9a051c70d815302b60fbc06e800501de057c760803b02d607c4812903b02420644016824304a209347f7904120560b3c0db4147801e051a0b2c00f028a057c0a98ec1007605ac11081750b99057e007815f02c7051c70d415f801e057c81d801f07d63f3200fc533032e007a0afc00f0355057632e903682b7003c32b401f8aa2003c00f800282b306947784153801e117a0a6c0091481012e84c909500960f820a5c00f1e9d051e06b8f4e828b003c00880028287003c2668065230e05149cd40ad801e3d3200ac00f010a19fc324913505ea00ac91c862f0c6603dc0e08511024e00240108015015a04fc5438141909e4f7a09fc009185901de00780768273003c0a0821b043e353a00cc19b07ca0b6c1c08018826b003c5004131801e064c11f4119801e539a07ac1192115012e2279258803f007c26680f48023012c008412f8c324652096c01f004a17b404b8039001205e2070c0e11471048e11d815b043e08547384117833e0fa2079c1f9201a3f6c1448fb4805b409477890131f9a386c09c802d009e0902075c42124c102b60758143015903ae0d989d6802f510426e802b01ee09fc00b80eb0705038651e86c514750216012868d010a0382076cb13001227b2070c0b91471030e007869c8173030c05c80091861030e5a580948147386c2fb8e1c8143035406884ec812b))) (q (q (ReplayFast.packedGroup 6 0x4b840b08046803b00ec2e2859f03f60fbc012804d07fe0fe402f83e907ca03249c04019809e014400c80312132008402c801d019e00ca02cc1c3026100c6028816501660014047838b071e03a40fe8098804307c40f7801d800a00840d68031071608547fd40198076012c00e8001003206dc2d38685254a053a00ec01d0126016200ec03b009e0fbc02581a5003206bc07181b70b4e027404f8685029e1c5ca59845300b9006601d804f00b2009402883f907fe0fbc006801d013e006402fc24b01a50166025812680ab08b40bd404f802e0fbc8db404d87de00ec0fd8025014e495c008c05100220ffc07c404b899a005a024c0d100c101167498ddf1d2a0e9c084403f80d603ec07881508067035c08c40319c460e2c8224021871e0e2471082151c11007e6b0821900d9003e9da818c800b001402c808a800b008401f8049000a00c4019804b01ea0224027804d001e068c2968045033a07fc04b801f039a02b2022c03f0042012c0b68045009e01340d1838b00a2001400780b721a5013601f804f009a00c2025c04b009f00140248054809700c410780450096076c02f404b80620114019803f0276083c010817f0a561ffc02581a3009b036c0d54033800a402c018803f019206aa018c021006203cc0198b7b009900ce01880f3004200cc026c0cd001d00ce022803f02e2067c0e8804f000a00c4079900b013600840c5852b00921ffc02681790a8e09140df80330e29013629681fe806301ec022803f0042062c00280490ffe003c0a9838b0a5a01340c8819701c200c40e6819f00d208e436b92f702f100160248045004200fc3ff800500ca01dc0078081058a0e2c3a886df014602ac052804d00e201a2055cb7b01c2067c0e681a08147001416287510dbe0e2c10e80a3014a2dec070819d039a173a051c52300e2012a03bc03f00ed01ee06d814680e307340704065831608740b64049807e01240b2807b011501260108048807f0084032803f0093186430b800e807f0194010803f0176003a01fc065007e0114010818b021e063c1c6811d00a100fe0328049008a00fc038810f004201140248065007e01c405580a3016f122ca59808a8147028c04540ab83e214e405b40718042003c29c80cd030604840a29253046601c406e824502e900fe02280650a72012401080ab021a003c06d803f0466050c0898251048603ba089c1d7038d00fe010803f001d0436032810d021f14e40f8811d016d043603280bb83e202b604592e103b902ae143806580ca022a01fc0db007d019603d8064814707c42c684e7082e1214862406581160114010800500ca028c0f880ab015a036c05d40ad80420114002806502460e2c09280508157001429185f30c36048c1e0808b09c20b5a051c0210146003a032c18b042e05fa024cb6f00920194051c0db0369019601081d9001d01260f1802101c2076430c800e808b01140e481cf0042012415d800e808b01140ae815f022608b202ac08b276a03fc032404981b604da022c14b000a08740b1804503e214cc17f80a3000d01160ac80050c02001a010c08b00aa106c8ca805504ce01240228021033205940e0819502de0dc2022c41b008a0344912908106d50156024802500aa011406a80d101164204086881f000a06a417e81670c0603a202acf6f004a0124002816501561a140db85f700a901de06d80768157012404584cd02f501560bc821d02e501267b78537015a17140968115025e0094087804906ce2d6402880ab00a6158402a410f8226043c9334015802a068a096c537015a494a08ac537022a0da2056c12d015a4f9a097c11505d104b6097808a814f029c0e54127830e05ea092d1b7011500b60d7802c823b105c04540b7816e162208ac10f02271334045410fa35a022a056d1af011500fe09b80ad071a05f2007c3a7001e0142001c02500a2033c06380d901ae06e40fa81bb0006043c2b081f303d2014c1f380b5089a00fa086d081212904261c6805080cf00d40b085352266019c8e140bd949e002405e4085927e002404240b3819e0592001c0030165040e001813e8203000c09640b9800602e204ac003012903ee0018126815f000c05740a78006029a062c003018903e6001824e81db000c0fb4039800600e2073c003066d0386001816a81a7000c66440c3800630aa05ec0031999021e0018ce0810b000c4d0407d8006325a03ac003180d01ae001898480b7000c4a740478006011a005c03b0016016c0b080350a6a00ec01b81810fb6165c0bb863a80b706048f54051800e000c035813300b601440048a47006e005a035c6c700a1016e0288113002d01460018c288043016c001806b00120ee402d800b000608840018021044a01ac00489e700b603b4073811528d627a2010c00300d6016c076822901161b2403e802109ae0b8c028406b80062bd202dc0030bfa000c4f1805b13e200dc08989f280b7000c4f1805b00d6000c4f391af13ca08a40b08035023a062407c8629021a27aa02dc00313c61b1c23340218872092406140178076002a00ac0db00b50046001941b0802100c0a6400b8216000c618802b0006021400b802101c2122c0088003010a00840708a3b14661004504800b002e05dc51a807509ae00540618201017901d600194d9058611a432484010cfe51144eb4021804a) (ReplayFast.packedGroup 4 0x5a002c0030a723dbc17b8193253607fc000800f0022014400e841d01b62d2c2cb80468007000400780110096005c05081a30202036c02b40018002012c07f822f02f5000600a8287009603fc00a8003000a07cc095809d001a16840128001001e004400c80db0036053c08d8005208e042c9c6803f0045006e26e81a7021600e200cc12b013a03fc0f9804b00da007c10c8d630459000e0f9812b013a1c5c2d0900b01c2066c06c80d703de020c03f84e90006137c00d8072802b012c07f817a8003004402582fd036e169c9528685029e000400a8081027203640024015801e0104929400f8096136c00a80ff0032008406c8005004e169c0a78001001e04e2013c021019a005407f81f309b6012c1f6845300a9008600a801901fe0384008804b00420324063900b005a0014040909903e2011410f8f62804307cc26d80b507ce0fa42f18453029d00660f980c101aa045a00ac01501aa088c06084db0096081411880190002010c01382db01220ed4341867f06fe17a200cc01501aa0344008808c802b0384008801903e2005200cc0190822005a00cc02501c200440d181ef00320de4960801680330064028856100a64b8400b401d800a006402282131c1500660ad8e9504263ffa008c0190076013c02883ef0096009400e80110a6a)) (q (ReplayFast.packedGroup 3 0x18a42af806f01ca021c05f80b10051002e05c8024800b00ec0018009017a133400291c113fe01f405791c7010a46b4082880f00a1001601d80b90179000e01d80250006005c26c8005017200dc0298001099a058401a867f0a6a0614005842123d646540d9802b00ce004c07e80f71682155c06f91ad00a21584a3980cb01da1392005c0b9006e17cc0ab80a900a2058431484cd0012002ca39805b010a04a4a14400d8012030a005c107023e00240b080370c52014c20a802e800b002403a4003801602e2000c03b0006000400880050092048a002c0030002035406d81188007000c0f58193000a00f406d80052446) (q (ReplayFast.packedGroup 2 0x3ac1498005001a00dc029856107fe17942088063202e056c15e8ffe8017000c00491c10189002601d800a800b040c00b8007000a0f3c00185f30012470433f8161006a463c4ff853501ce05dc03c863a80130254002c0370172000c3268037090e0014004802508360c8450191f7232a447c0288b3f0cea) (ReplayFast.packedGroup 1 0x7d8111002e00240038037099a46b402885f30722000c32a9169000200d40c2816902c219fc00582b709b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28686 : (runProg 6 (evenMask 217) (s28686,get4 s28686 0) p28686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h87 h88 h90 h92 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,Z7619,(R u1 Z3 1)⟩,⟨(R Z1089 u87 87),(R Z5098 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2063,(R Z5583 u87 87),Z2063,Z2063⟩,⟨(R u64 Z2851 64),Z6789,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4376 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1305 u90 90),(R Z5232 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2271 107),Z5679,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6995 u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨Z1578,(R (R Z5351 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u113 Z2511 113),Z5803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z7298 u16 16),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4979 u26 26) u90 90),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u107 Z1828 107),(R Z5482 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R Z6238 u16 16),Z2673,Z2673⟩,⟨Z3716,Z7415,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u78 78),(R Z7735 u92 92),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5603 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z6865,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,(R (R Z4424 u26 26) u90 90),Z244,Z244⟩,⟨Z1418,Z5255,Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z5720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7059 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z579,Z4674,Z579,Z579⟩,⟨Z1601,Z5389,Z1601,Z1601⟩,⟨(R u49 Z2527 49),Z5843,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3525,(R Z7318 u16 16),Z3525,Z3525⟩⟩,⟨⟨(R Z904 u26 26),(R Z5013 u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1880,Z5505,Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z6320,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3763,Z7457,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4241,Z7791,(R u65 Z66 65)⟩,⟨Z1159,(R (R Z5157 u78 78) u102 102),Z1159,Z1159⟩,⟨(R u43 Z2214 43),(R (R Z5624 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R Z6923 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4460 u26 26) u90 90),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1481,Z5284,Z1481,Z1481⟩,⟨(R u45 Z2331 45),Z5751,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3273 64),Z7141,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4915 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u64 Z1632 64),(R Z5428 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2576 49),Z5978,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,(R (R Z7356 u16 16) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z960,Z5044,Z960,Z960⟩,⟨Z1955,(R (R Z5534 u87 87) u102 102),Z1955,Z1955⟩,⟨(R u126 Z2775 126),Z6434,(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3842,(R Z7526 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z141,Z4300,Z141,Z141⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5189 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2239 107),(R (R Z5644 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3063 64),Z6943,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4516,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z5311,Z1519,Z1519⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨Z3372,Z7196,Z3372,Z3372⟩⟩,⟨⟨(R Z746 u16 16),(R Z4952 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,Z5453,Z1754,Z1754⟩,⟨Z2645,Z6078,Z2645,Z2645⟩,⟨Z3672,(R Z7383 u16 16),Z3672,Z3672⟩⟩,⟨⟨Z1009,(R Z5077 u78 78),Z1009,Z1009⟩,⟨Z2038,(R Z5558 u87 87),Z2038,Z2038⟩,⟨Z2821,(R Z6732 u16 16),Z2821,Z2821⟩,⟨Z4056,(R Z7589 u92 92),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u78 78),(R Z7690 u92 92),(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R (R Z5105 u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2080,(R (R Z5589 u26 26) u90 90),Z2080,Z2080⟩,⟨(R Z2863 u24 24),Z6811,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4384 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,(R (R Z5238 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2275 107),Z5690,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),Z7003,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 Z531 43),Z4596,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,Z5369,Z1582,Z1582⟩,⟨(R u113 Z2515 113),Z5810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7302 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z822,(R (R (R Z4983 u26 26) u90 90) u102 102),Z822,Z822⟩,⟨Z1849,(R Z5487 u102 102),Z1849,Z1849⟩,⟨Z2677,(R Z6258 u16 16),Z2677,Z2677⟩,⟨Z3722,Z7419,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4200 u87 87),Z7771,Z35⟩,⟨(R u88 Z1125 88),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2155,(R (R Z5608 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2946,Z6886,Z2946,Z2946⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4432 u26 26) u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1422,Z5262,Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R Z5728 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3218 64),Z7078,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4692,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1608,Z5399,Z1608,Z1608⟩,⟨(R u49 Z2531 49),Z5851,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3553,(R Z7324 u16 16),Z3553,Z3553⟩⟩,⟨⟨Z925,Z5020,Z925,Z925⟩,⟨Z1887,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z6336,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3793,Z7475,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1163,(R (R Z5165 u78 78) u102 102),Z1163,Z1163⟩,⟨(R u107 Z2226 107),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3031 107),(R Z6927 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4476,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1494,(R Z5291 u102 102),Z1494,Z1494⟩,⟨(R u45 Z2338 45),(R Z5761 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3283 64),(R Z7175 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4920 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1654,(R (R Z5434 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u49 Z2591 49),Z6018,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,(R Z7363 u16 16),Z3633,Z3633⟩⟩,⟨⟨Z986,Z5050,Z986,Z986⟩,⟨Z1964,(R Z5539 u87 87),Z1964,Z1964⟩,⟨Z2795,Z6586,Z2795,Z2795⟩,⟨Z3859,Z7533,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4312,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5204,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u43 Z2243 43),(R (R Z5651 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,Z6960,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1533,(R Z5330 u87 87),Z1533,Z1533⟩,⟨Z2483,Z5783,Z2483,Z2483⟩,⟨Z3432,(R Z7248 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z750,Z4959,Z750,Z750⟩,⟨(R Z1778 u102 102),Z5458,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2650,Z6092,Z2650,Z2650⟩,⟨Z3680,(R Z7389 u16 16),Z3680,Z3680⟩⟩,⟨⟨(R u88 Z1021 88),(R Z5081 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2046,(R Z5566 u87 87),Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R Z6766 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4068 u87 87),Z7598,(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u78 78),Z7700,(R u65 Z22 65)⟩,⟨Z1102,(R (R Z5112 u78 78) u87 87),Z1102,Z1102⟩,⟨(R u72 Z2084 72),(R (R Z5594 u26 26) u90 90),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2872,(R Z6839 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),(R Z4404 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1384,(R (R Z5242 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u45 Z2299 45),Z5699,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3193 126),Z7012,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4612,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1586,Z5376,Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z5819 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7307 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4987 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z5493,Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R Z6276 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3737,Z7439,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,Z7778,(R u1 Z39 1)⟩,⟨(R u88 Z1132 88),(R Z5148 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2178,(R (R Z5612 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u126 Z2978 126),(R Z6901 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z320,(R (R Z4448 u26 26) u90 90),Z320,Z320⟩,⟨Z1432,Z5267,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z5738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u128 128),(R Z7118 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z613,Z4712,Z613,Z613⟩,⟨Z1617,Z5409,Z1617,Z1617⟩,⟨(R u113 Z2551 113),Z5857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z7328 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R Z933 u90 90),(R Z5031 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,Z6406,Z2750,Z2750⟩,⟨Z3811,Z7493,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4262 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5169 u78 78) u102 102),Z1167,Z1167⟩,⟨(R u107 Z2230 107),(R (R Z5634 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z6935,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4496,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1506,Z5299,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5767 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,(R Z7180 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z665 u78 78),(R Z4929 u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5438 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z6044,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,(R Z7367 u16 16),Z3641,Z3641⟩⟩,⟨⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨Z1997,(R Z5545 u87 87),Z1997,Z1997⟩,⟨Z2805,Z6616,Z2805,Z2805⟩,⟨Z3875,Z7553,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4346,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1276 u26 26),Z5216,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2247 43),Z5657,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6965,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z472,Z4552,Z472,Z472⟩,⟨(R u126 Z1560 126),(R Z5339 u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2490 49),(R Z5791 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7261,Z3451,Z3451⟩⟩,⟨⟨Z773,Z4963,Z773,Z773⟩,⟨(R Z1782 u102 102),(R Z5473 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2654,(R Z6170 u16 16),Z2654,Z2654⟩,⟨Z3688,Z7398,Z3688,Z3688⟩⟩,⟨⟨(R u88 Z1028 88),(R Z5085 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2050,(R Z5571 u87 87),Z2050,Z2050⟩,⟨(R Z2839 u87 87),(R Z6773 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z4080,Z7602,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4156 u78 78),Z7723,(R u65 Z26 65)⟩,⟨Z1112,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1112,Z1112⟩,⟨(R u72 Z2094 72),(R (R Z5599 u26 26) u90 90),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u88 Z2882 88),Z6851,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4412 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),Z5247,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2309 45),Z5712,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3204 126),Z7027,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4636 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1590,Z5381,Z1590,Z1590⟩,⟨(R u49 Z2523 49),Z5838,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7312 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,Z5498,Z1869,Z1869⟩,⟨(R u49 Z2700 49),(R Z6286 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3759,Z7453,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,Z7784,(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),(R Z5152 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2204,(R (R Z5619 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u126 Z2989 126),(R Z6917 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4452 u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1467,Z5276,Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z5744,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3269 64),(R Z7132 u92 92),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4906 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1623 u87 87),Z5416,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2555 113),Z5865,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7348 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z954,Z5037,Z954,Z954⟩,⟨Z1944,(R Z5521 u87 87),Z1944,Z1944⟩,⟨(R Z2759 u62 62),Z6418,(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3825,Z7517,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5183 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u107 Z2235 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3047,Z6939,Z3047,Z3047⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4504,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1515,Z5304,Z1515,Z1515⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5773,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,(R Z7185 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z694 u16 16),Z4936,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5445,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),Z6068,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3654,(R Z7378 u16 16),Z3654,Z3654⟩⟩,⟨⟨Z999,(R (R Z5065 u78 78) u102 102),Z999,Z999⟩,⟨Z2018,(R Z5550 u87 87),Z2018,Z2018⟩,⟨Z2815,(R Z6715 u16 16),Z2815,Z2815⟩,⟨Z3883,Z7583,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4356,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1296,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1296,Z1296⟩,⟨(R u43 Z2251 43),(R Z5664 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,Z6983,Z3105,Z3105⟩⟩,⟨⟨(R Z507 u78 78),Z4568,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1574,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1574,Z1574⟩,⟨(R u113 Z2507 113),Z5796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z7293 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u72 Z808 72),(R Z4974 u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1815 107),Z5477,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2665,Z6182,Z2665,Z2665⟩,⟨Z3708,Z7408,Z3708,Z3708⟩⟩,⟨⟨Z1044,(R (R Z5094 u78 78) u102 102),Z1044,Z1044⟩,⟨Z2055,(R Z5577 u87 87),Z2055,Z2055⟩,⟨Z2843,(R Z6777 u16 16),Z2843,Z2843⟩,⟨Z4100,Z7612,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4124 u78 78),Z7623,(R u1 Z8 1)⟩,⟨(R Z1090 u87 87),(R Z5099 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2066,(R Z5585 u87 87),Z2066,Z2066⟩,⟨Z2852,Z6797,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z186 72),(R Z4378 u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1306,(R (R Z5235 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u107 Z2272 107),(R Z5682 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6997 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4588,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1579,Z5358,Z1579,Z1579⟩,⟨(R u113 Z2512 113),Z5804,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7299 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z813,(R (R Z4980 u26 26) u90 90),Z813,Z813⟩,⟨Z1833,(R Z5483 u102 102),Z1833,Z1833⟩,⟨Z2674,(R Z6242 u16 16),Z2674,Z2674⟩,⟨Z3718,Z7416,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4176 u78 78),(R Z7736 u92 92),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5604 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6874,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,(R (R Z4426 u26 26) u90 90),Z247,Z247⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z5721,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 Z3209 126),(R Z7060 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4676,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1602,(R Z5392 u102 102),Z1602,Z1602⟩,⟨(R u49 Z2528 49),Z5846,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,(R Z7321 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R Z905 u26 26),Z5015,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1884,Z5507,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z6326,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3764,Z7458,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4242,Z7819,(R u65 Z67 65)⟩,⟨Z1160,(R Z5161 u78 78),Z1160,Z1160⟩,⟨(R u43 Z2223 43),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R Z6924 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4466 u26 26) u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1489,(R Z5287 u102 102),Z1489,Z1489⟩,⟨(R u45 Z2333 45),(R Z5753 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3274 64),Z7142,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4916 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u64 Z1638 64),(R (R Z5431 u26 26) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2579 49),Z5994,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3619,(R (R Z7357 u16 16) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z983 u87 87),Z5046,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1956,(R Z5536 u87 87),Z1956,Z1956⟩,⟨(R u126 Z2778 126),Z6438,(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z3843,(R Z7527 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z161,Z4302,Z161,Z161⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5191 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2240 107),(R (R Z5646 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3065 64),(R Z6949 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u1 Z423 1),Z4520,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1521,(R (R Z5314 u26 26) u90 90),Z1521,Z1521⟩,⟨(R Z2457 u16 16),Z5779,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,Z7206,Z3375,Z3375⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4953 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨Z2646,Z6080,Z2646,Z2646⟩,⟨Z3674,(R Z7384 u16 16),Z3674,Z3674⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5078 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2041,(R (R Z5562 u87 87) u102 102),Z2041,Z2041⟩,⟨Z2827,Z6739,Z2827,Z2827⟩,⟨Z4060,(R Z7592 u92 92),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4136 u78 78) u87 87),(R Z7692 u92 92),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z5106 u78 78) u87 87),Z1095,Z1095⟩,⟨Z2081,(R (R (R Z5590 u26 26) u90 90) u102 102),Z2081,Z2081⟩,⟨Z2867,Z6812,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z200 1),(R Z4388 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1365,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1365,Z1365⟩,⟨(R u107 Z2276 107),Z5693,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3147 109),Z7004,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4600,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1583,Z5373,Z1583,Z1583⟩,⟨(R u113 Z2516 113),Z5813,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7303 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4984 u26 26) u90 90),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1850,Z5488,Z1850,Z1850⟩,⟨Z2678,(R Z6266 u16 16),Z2678,Z2678⟩,⟨Z3724,Z7420,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4204 u26 26) u90 90),Z7772,(R u1 Z36 1)⟩,⟨Z1127,(R Z5138 u78 78),Z1127,Z1127⟩,⟨Z2175,(R (R (R Z5609 u26 26) u90 90) u102 102),Z2175,Z2175⟩,⟨(R (R Z2968 u26 26) u62 62),Z6888,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1423,Z5263,Z1423,Z1423⟩,⟨(R u109 Z2318 109),(R Z5731 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3220 64),Z7086,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4696,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1610,Z5402,Z1610,Z1610⟩,⟨(R u49 Z2532 49),Z5853,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7325 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R Z930 u90 90),Z5023,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1888,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z6338,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3794,Z7479,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R (R Z5166 u78 78) u102 102),Z1164,Z1164⟩,⟨(R u107 Z2227 107),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),(R Z6928 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z388 72),Z4480,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1495,Z5292,Z1495,Z1495⟩,⟨(R u109 Z2356 109),(R Z5763 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3284 64),(R Z7177 u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4922,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u88 Z1659 88),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2602 113),Z6034,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R Z7364 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R Z988 u87 87),Z5051,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1965,(R Z5542 u87 87),Z1965,Z1965⟩,⟨Z2796,Z6588,Z2796,Z2796⟩,⟨Z3861,Z7534,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4318 u26 26) u90 90),Z165,Z165⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5209 u26 26) u90 90),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u43 Z2244 43),Z5654,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,(R Z6961 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4536,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5335 u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R Z2484 u128 128),Z5785,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3433,(R Z7250 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z756,Z4960,Z756,Z756⟩,⟨(R Z1779 u102 102),Z5459,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,⟨Z3682,(R Z7390 u16 16),Z3682,Z3682⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5082 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2047,(R Z5567 u87 87),Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R (R Z6769 u16 16) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R (R Z4070 u26 26) u90 90),Z7599,(R (R Z4070 u26 26) u90 90),(R (R Z4070 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u78 78),Z7701,(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5114 u78 78) u87 87),Z1103,Z1103⟩,⟨(R u72 Z2085 72),(R (R Z5595 u26 26) u90 90),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u88 Z2873 88),(R Z6843 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4406 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1385,(R (R Z5243 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u45 Z2300 45),Z5701,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3201 126),Z7016,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4620,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1587,Z5377,Z1587,Z1587⟩,⟨(R u113 Z2520 113),(R Z5828 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,(R Z7309 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4988 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z6278 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3738,Z7440,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,Z7779,(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),(R (R Z5149 u78 78) u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2201,(R (R Z5613 u26 26) u90 90),Z2201,Z2201⟩,⟨(R u126 Z2983 126),Z6908,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4449 u26 26) u90 90),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1433,(R Z5269 u102 102),Z1433,Z1433⟩,⟨(R u109 Z2324 109),Z5739,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u128 128),Z7120,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4720,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1619 u87 87),Z5411,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2552 113),Z5859,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7330 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z934 u90 90),(R Z5032 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1930 109),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2755 u62 62),(R Z6410 u92 92),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3813,Z7496,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4268,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R (R Z5171 u78 78) u102 102),Z1168,Z1168⟩,⟨(R u107 Z2232 107),(R (R Z5635 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R Z6936 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z394 72),Z4498,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1507,Z5300,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5768,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R Z7181 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z688,Z4931,Z688,Z688⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5439 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2612 113),Z6050,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R Z7373 u16 16),Z3651,Z3651⟩⟩,⟨⟨Z993,(R Z5058 u78 78),Z993,Z993⟩,⟨Z1999,(R Z5546 u87 87),Z1999,Z1999⟩,⟨Z2807,Z6630,Z2807,Z2807⟩,⟨Z3880,(R Z7578 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4348,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1278 u26 26),Z5217,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2248 43),Z5658,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3102 u92 92),Z6966,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z489,Z4556,Z489,Z489⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2496 49),(R Z5792 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,Z7273,Z3452,Z3452⟩⟩,⟨⟨Z774,Z4965,Z774,Z774⟩,⟨Z1784,Z5474,Z1784,Z1784⟩,⟨Z2659,(R Z6171 u16 16),Z2659,Z2659⟩,⟨Z3690,(R Z7401 u92 92),Z3690,Z3690⟩⟩,⟨⟨Z1031,(R Z5087 u78 78),Z1031,Z1031⟩,⟨Z2051,(R Z5573 u87 87),Z2051,Z2051⟩,⟨Z2840,(R Z6774 u16 16),Z2840,Z2840⟩,⟨Z4084,Z7607,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4160 u78 78) u102 102),Z7725,(R u65 Z27 65)⟩,⟨Z1113,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1113,Z1113⟩,⟨(R u72 Z2095 72),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u88 Z2885 88),Z6852,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4418 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1409 u92 92),(R Z5250 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2310 45),Z5713,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7053 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4640 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1591,(R Z5382 u102 102),Z1591,Z1591⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7313 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,Z5500,Z1875,Z1875⟩,⟨(R u113 Z2708 113),Z6298,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,Z7454,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4234,Z7787,(R u65 Z63 65)⟩,⟨Z1138,(R Z5153 u78 78),Z1138,Z1138⟩,⟨Z2205,(R (R Z5620 u26 26) u90 90),Z2205,Z2205⟩,⟨(R Z2996 u90 90),(R Z6918 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4454 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1468,Z5279,Z1468,Z1468⟩,⟨(R u109 Z2328 109),Z5746,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3270 64),Z7138,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z618,(R (R (R Z4908 u26 26) u78 78) u90 90),Z618,Z618⟩,⟨(R Z1624 u87 87),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2556 113),Z5867,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R Z7349 u16 16),Z3614,Z3614⟩⟩,⟨⟨Z957,Z5038,Z957,Z957⟩,⟨Z1947,(R Z5526 u87 87),Z1947,Z1947⟩,⟨(R u126 Z2762 126),Z6422,(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3828,(R Z7522 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1240 88),(R Z5184 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u107 Z2236 107),(R (R Z5640 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3052,Z6940,Z3052,Z3052⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4510,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1516,Z5306,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5774,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,(R Z7186 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4939 u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,Z5448,Z1731,Z1731⟩,⟨(R u113 Z2617 113),Z6070,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,(R Z7379 u16 16),Z3656,Z3656⟩⟩,⟨⟨Z1003,(R Z5067 u78 78),Z1003,Z1003⟩,⟨Z2020,(R Z5553 u87 87),Z2020,Z2020⟩,⟨Z2816,Z6722,Z2816,Z2816⟩,⟨Z3884,Z7584,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4358,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1301 u90 90),(R Z5223 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2252 43),Z5669,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3119 45),Z6988,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4572,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1575,(R (R Z5347 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7294 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z809,(R Z4975 u87 87),Z809,Z809⟩,⟨(R u107 Z1818 107),Z5478,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2666,Z6198,Z2666,Z2666⟩,⟨Z3710,Z7412,Z3710,Z3710⟩⟩,⟨⟨Z1065,(R Z5095 u78 78),Z1065,Z1065⟩,⟨Z2057,(R Z5578 u87 87),Z2057,Z2057⟩,⟨(R u64 Z2845 64),Z6780,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z4104,Z7613,Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4126 u78 78),Z7624,(R u1 Z9 1)⟩,⟨(R Z1091 u87 87),(R Z5101 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2072 u8 8),(R (R Z5587 u26 26) u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u64 Z2854 64),Z6803,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z187,(R Z4380 u87 87),Z187,Z187⟩,⟨Z1360,(R (R Z5236 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z5686 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7001,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4590 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1580,Z5363,Z1580,Z1580⟩,⟨(R u113 Z2513 113),Z5806,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z7300 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4981 u26 26) u90 90),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1837,(R Z5484 u102 102),Z1837,Z1837⟩,⟨Z2675,(R (R Z6253 u16 16) u92 92),Z2675,Z2675⟩,⟨Z3719,Z7417,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4180 u78 78),(R Z7737 u92 92),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5123 u26 26) u78 78) u90 90),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5605 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z6875,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z267,(R (R Z4428 u26 26) u90 90),Z267,Z267⟩,⟨Z1420,Z5258,Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z5724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7061 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4680,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,(R Z5393 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2529 49),Z5847,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,(R (R Z7322 u16 16) u92 92),Z3533,Z3533⟩⟩,⟨⟨Z906,Z5017,Z906,Z906⟩,⟨Z1885,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z6328,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3765,Z7464,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4243,Z7823,(R u65 Z68 65)⟩,⟨Z1161,(R Z5162 u78 78),Z1161,Z1161⟩,⟨(R u43 Z2224 43),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z6925 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4468 u26 26) u90 90),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1490,(R Z5288 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2334 45),Z5758,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3281 64),Z7149,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4917 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5432 u26 26) u90 90),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2587 49),Z5996,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3620,(R (R Z7358 u16 16) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z984 u87 87),Z5047,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1959,(R Z5537 u87 87),Z1959,Z1959⟩,⟨(R Z2783 u102 102),Z6442,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3847,(R Z7528 u92 92),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4304,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1245 88),(R (R Z5195 u26 26) u90 90),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2241 107),(R (R Z5647 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,Z6950,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z434 65),(R Z4524 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1522,Z5324,Z1522,Z1522⟩,⟨Z2479,Z5780,Z2479,Z2479⟩,⟨Z3380,Z7218,Z3380,Z3380⟩⟩,⟨⟨(R Z748 u16 16),Z4954,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R Z5456 u102 102),Z1771,Z1771⟩,⟨Z2647,Z6086,Z2647,Z2647⟩,⟨Z3675,(R Z7385 u16 16),Z3675,Z3675⟩⟩,⟨⟨Z1018,(R Z5079 u78 78),Z1018,Z1018⟩,⟨Z2043,(R (R Z5563 u87 87) u102 102),Z2043,Z2043⟩,⟨Z2830,(R Z6764 u16 16),Z2830,Z2830⟩,⟨Z4062,(R Z7593 u92 92),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4138 u26 26) u78 78) u90 90),(R Z7693 u92 92),(R u65 Z20 65)⟩,⟨Z1100,(R (R Z5108 u78 78) u87 87),Z1100,Z1100⟩,⟨(R u72 Z2082 72),(R (R Z5592 u26 26) u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2869,Z6813,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4392 u87 87) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,(R (R Z5240 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u107 Z2277 107),Z5695,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),Z7005,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4604,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1584,(R Z5374 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2517 113),Z5815,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z7304 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4985 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,Z5489,Z1853,Z1853⟩,⟨Z2679,(R Z6270 u16 16),Z2679,Z2679⟩,⟨Z3733,(R Z7434 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,Z7776,(R u1 Z37 1)⟩,⟨Z1128,(R Z5143 u78 78),Z1128,Z1128⟩,⟨Z2176,(R (R Z5610 u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z2970 u26 26),Z6892,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4444 u26 26) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1430,Z5264,Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z5732,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7087,Z3237,Z3237⟩⟩,⟨⟨Z602,Z4700,Z602,Z602⟩,⟨Z1611,Z5405,Z1611,Z1611⟩,⟨(R u113 Z2549 113),Z5854,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,(R Z7326 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z931 u90 90),Z5024,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1889,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1889,Z1889⟩,⟨Z2731,Z6340,Z2731,Z2731⟩,⟨Z3799,(R Z7491 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4258 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,(R (R Z5167 u78 78) u102 102),Z1165,Z1165⟩,⟨(R u107 Z2228 107),(R (R Z5632 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),(R Z6929 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4484 u102 102),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1498,Z5297,Z1498,Z1498⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5764 u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3317,(R (R Z7178 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4924 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u88 Z1665 88),(R (R Z5436 u26 26) u90 90),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2603 113),(R Z6038 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,(R Z7365 u16 16),Z3637,Z3637⟩⟩,⟨⟨Z989,Z5053,Z989,Z989⟩,⟨Z1967,(R (R Z5543 u87 87) u102 102),Z1967,Z1967⟩,⟨Z2797,Z6592,Z2797,Z2797⟩,⟨Z3866,Z7535,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4320 u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,Z5210,Z1254,Z1254⟩,⟨(R u43 Z2245 43),(R Z5655 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3099 u128 128),Z6962,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u126 Z1549 126),(R Z5336 u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R Z2485 u128 128),Z5787,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3434,(R Z7252 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨(R Z1780 u102 102),Z5461,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2652,(R Z6108 u16 16),Z2652,Z2652⟩,⟨Z3683,(R Z7392 u16 16),Z3683,Z3683⟩⟩,⟨⟨Z1025,(R Z5083 u78 78),Z1025,Z1025⟩,⟨Z2048,(R Z5568 u87 87),Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R Z6770 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R (R Z4072 u26 26) u90 90),Z7600,(R (R Z4072 u26 26) u90 90),(R (R Z4072 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u78 78),Z7707,(R u65 Z24 65)⟩,⟨Z1104,(R (R (R Z5115 u26 26) u78 78) u90 90),Z1104,Z1104⟩,⟨Z2092,(R (R Z5597 u26 26) u90 90),Z2092,Z2092⟩,⟨(R u88 Z2876 88),Z6849,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4408 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1397,(R (R Z5244 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u45 Z2301 45),Z5706,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3202 126),Z7022,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4624 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1588,Z5378,Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R Z5832 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R (R Z7310 u16 16) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4990 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,Z5495,Z1862,Z1862⟩,⟨(R u49 Z2693 49),(R Z6281 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3756,(R Z7444 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,Z7782,(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R Z5150 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2202,(R (R Z5614 u26 26) u90 90),Z2202,Z2202⟩,⟨(R u126 Z2984 126),Z6909,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4450 u26 26) u90 90),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1437 u26 26),Z5271,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2325 109),Z5740,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3262 u128 128),(R Z7128 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4726,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1620 u87 87),Z5412,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2553 113),Z5861,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,(R (R Z7343 u16 16) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z936,(R Z5035 u102 102),Z936,Z936⟩,⟨(R u109 Z1931 109),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2756 u62 62),Z6414,(R Z2756 u62 62),(R Z2756 u62 62)⟩,⟨Z3817,Z7497,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z5174 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u107 Z2233 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),Z6937,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4500,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1513,Z5302,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,(R Z7183 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z692 u16 16),Z4932,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5440 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6062 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3652,(R Z7374 u16 16),Z3652,Z3652⟩⟩,⟨⟨Z997,(R (R (R Z5060 u26 26) u78 78) u90 90),Z997,Z997⟩,⟨Z2006,(R Z5547 u87 87),Z2006,Z2006⟩,⟨Z2809,Z6638,Z2809,Z2809⟩,⟨Z3881,Z7579,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z176,Z4352,Z176,Z176⟩,⟨(R Z1279 u26 26),Z5219,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2249 43),Z5660,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6967,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z500,(R Z4558 u102 102),Z500,Z500⟩,⟨Z1572,(R (R Z5342 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R Z5793 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z7279,Z3454,Z3454⟩⟩,⟨⟨Z775,(R (R (R Z4966 u26 26) u87 87) u90 90),Z775,Z775⟩,⟨(R u43 Z1789 43),Z5475,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R Z6172 u16 16),Z2660,Z2660⟩,⟨Z3691,Z7402,Z3691,Z3691⟩⟩,⟨⟨(R u88 Z1034 88),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2052,(R Z5574 u87 87),Z2052,Z2052⟩,⟨Z2841,(R Z6775 u16 16),Z2841,Z2841⟩,⟨Z4088,Z7608,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4166 u78 78),Z7728,(R u65 Z28 65)⟩,⟨Z1114,(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),Z1114,Z1114⟩,⟨(R Z2096 u102 102),(R (R Z5601 u26 26) u90 90),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2887 u128 128),Z6853,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4420 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1410 u92 92),Z5252,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2311 45),Z5714,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7054 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z559,(R Z4648 u102 102),Z559,Z559⟩,⟨Z1592,Z5385,Z1592,Z1592⟩,⟨(R u49 Z2525 49),Z5840,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,(R Z7315 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5008,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z5502,Z1876,Z1876⟩,⟨(R u113 Z2712 113),Z6314,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3761,Z7455,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,Z7788,(R u65 Z64 65)⟩,⟨Z1140,(R Z5154 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R (R Z5621 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4456 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1471,Z5281,Z1471,Z1471⟩,⟨Z2329,Z5747,Z2329,Z2329⟩,⟨(R u64 Z3271 64),Z7139,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4911 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,(R Z5425 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z5870,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R (R Z7353 u16 16) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z958,Z5042,Z958,Z958⟩,⟨Z1949,(R Z5527 u87 87),Z1949,Z1949⟩,⟨(R u126 Z2769 126),Z6426,(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3829,(R Z7523 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4296,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5186 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u107 Z2237 107),(R (R Z5642 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3053 64),Z6941,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u72 Z401 72),Z4512,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1517,Z5307,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5775,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩,⟨⟨(R Z697 u16 16),Z4942,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1742,Z5449,Z1742,Z1742⟩,⟨Z2626,Z6072,Z2626,Z2626⟩,⟨Z3660,(R Z7380 u16 16),Z3660,Z3660⟩⟩,⟨⟨Z1004,(R (R Z5074 u78 78) u87 87),Z1004,Z1004⟩,⟨Z2021,(R Z5555 u87 87),Z2021,Z2021⟩,⟨Z2818,Z6724,Z2818,Z2818⟩,⟨Z3885,Z7586,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z181,(R (R (R Z4370 u26 26) u87 87) u90 90),Z181,Z181⟩,⟨(R Z1302 u90 90),(R Z5224 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2269 107),Z5671,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),(R Z6992 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4576,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1576,(R (R Z5348 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u113 Z2509 113),Z5798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z7296 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z810,(R Z4976 u87 87),Z810,Z810⟩,⟨(R u107 Z1819 107),Z5480,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2671,(R Z6234 u16 16),Z2671,Z2671⟩,⟨Z3712,(R Z7413 u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1068,(R Z5096 u78 78),Z1068,Z1068⟩,⟨Z2060,(R Z5580 u87 87),Z2060,Z2060⟩,⟨Z2846,Z6784,Z2846,Z2846⟩,⟨Z4108,Z7614,Z4108,Z4108⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u78 78),(R Z7689 u92 92),(R u1 Z12 1)⟩,⟨Z1093,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z1093,Z1093⟩,⟨(R Z2075 u8 8),(R (R Z5588 u26 26) u90 90),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u64 Z2857 64),Z6809,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z191,(R Z4382 u87 87),Z191,Z191⟩,⟨Z1361,(R (R Z5237 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2274 107),Z5687,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3143 109),Z7002,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4592 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1581,Z5368,Z1581,Z1581⟩,⟨(R u113 Z2514 113),Z5807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7301 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z4982 u26 26) u90 90),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1841,(R Z5485 u102 102),Z1841,Z1841⟩,⟨Z2676,(R (R Z6254 u16 16) u92 92),Z2676,Z2676⟩,⟨Z3721,Z7418,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u78 78),(R Z7738 u92 92),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5124 u26 26) u78 78) u90 90),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5607 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z6885 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4430 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1421,(R Z5260 u102 102),Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R Z5727 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7073,Z3211,Z3211⟩⟩,⟨⟨(R Z588 u16 16),Z4684,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1605,(R Z5396 u102 102),Z1605,Z1605⟩,⟨(R u49 Z2530 49),Z5849,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,(R Z7323 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R Z907 u26 26),Z5018,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1886,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2720 113),Z6334,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3773,Z7470,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4244,Z7838,(R u65 Z69 65)⟩,⟨Z1162,(R Z5164 u78 78),Z1162,Z1162⟩,⟨(R u43 Z2225 43),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R Z6926 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4472,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1493,(R Z5289 u102 102),Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z5760,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3282 64),(R Z7173 u16 16),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4918 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1653 88),(R (R Z5433 u26 26) u90 90),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2588 49),Z6010,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,(R (R Z7360 u16 16) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R Z985 u87 87),Z5048,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1962,(R Z5538 u87 87),Z1962,Z1962⟩,⟨Z2787,Z6574,Z2787,Z2787⟩,⟨Z3854,Z7532,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4310,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5198,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2242,(R (R Z5649 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u64 Z3070 64),Z6953,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4530,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1527,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1527,Z1527⟩,⟨(R Z2482 u128 128),Z5782,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3388,(R Z7238 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z749 u16 16),Z4955,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,Z5457,Z1772,Z1772⟩,⟨Z2648,Z6088,Z2648,Z2648⟩,⟨Z3677,(R Z7388 u16 16),Z3677,Z3677⟩⟩,⟨⟨Z1019,(R (R Z5080 u78 78) u102 102),Z1019,Z1019⟩,⟨Z2044,(R (R Z5565 u87 87) u102 102),Z2044,Z2044⟩,⟨Z2834,(R Z6765 u16 16),Z2834,Z2834⟩,⟨Z4064,Z7597,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4140 u26 26) u78 78) u90 90),(R Z7695 u92 92),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5111 u78 78) u87 87),Z1101,Z1101⟩,⟨Z2083,(R (R Z5593 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u88 Z2870 88),Z6814,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4402 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R (R Z5241 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2278 107),Z5697,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3189 126),Z7006,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4608,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1585,Z5375,Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z5818 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7305 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4986 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z5491,Z1856,Z1856⟩,⟨Z2680,(R Z6274 u16 16),Z2680,Z2680⟩,⟨Z3735,Z7435,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,Z7777,(R u1 Z38 1)⟩,⟨Z1131,(R Z5145 u78 78),Z1131,Z1131⟩,⟨Z2177,(R (R Z5611 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u126 Z2973 126),Z6897,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z300,(R (R Z4446 u26 26) u90 90),Z300,Z300⟩,⟨Z1431,Z5265,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5734,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z7098,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4708,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1614,Z5408,Z1614,Z1614⟩,⟨(R u113 Z2550 113),Z5856,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,(R Z7327 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z932,Z5025,Z932,Z932⟩,⟨Z1890,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1890,Z1890⟩,⟨Z2734,Z6350,Z2734,Z2734⟩,⟨Z3800,Z7492,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4260 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R (R Z5168 u78 78) u102 102),Z1166,Z1166⟩,⟨(R u107 Z2229 107),(R (R Z5633 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z6933,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4492,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1503,Z5298,Z1503,Z1503⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5765 u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3325,(R Z7179 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u109 Z664 109),Z4927,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5437 u26 26) u90 90),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),Z6042,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R Z7366 u16 16),Z3639,Z3639⟩⟩,⟨⟨Z991,Z5055,Z991,Z991⟩,⟨Z1996,(R Z5544 u87 87),Z1996,Z1996⟩,⟨Z2801,Z6594,Z2801,Z2801⟩,⟨Z3868,Z7536,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4336,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1275 u26 26),Z5213,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2246 43),Z5656,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6963,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨(R u126 Z1554 126),(R Z5337 u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2486 u128 128),(R Z5789 u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,Z7258,Z3439,Z3439⟩⟩,⟨⟨Z772,Z4962,Z772,Z772⟩,⟨Z1781,Z5463,Z1781,Z1781⟩,⟨Z2653,Z6118,Z2653,Z2653⟩,⟨Z3684,(R Z7393 u16 16),Z3684,Z3684⟩⟩,⟨⟨(R u88 Z1027 88),(R Z5084 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2049,(R Z5569 u87 87),Z2049,Z2049⟩,⟨(R Z2838 u87 87),(R Z6772 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z4076,Z7601,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u78 78),Z7718,(R u65 Z25 65)⟩,⟨Z1105,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1105,Z1105⟩,⟨(R u72 Z2093 72),(R (R Z5598 u26 26) u90 90),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u88 Z2879 88),Z6850,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4410 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1407 u92 92),(R (R Z5246 u26 26) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5709 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3203 126),Z7023,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4632 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1589,Z5379,Z1589,Z1589⟩,⟨Z2522,(R Z5834 u102 102),Z2522,Z2522⟩,⟨Z3505,(R Z7311 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,Z5496,Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z6282 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3758,(R Z7449 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u102 102),Z7783,(R u1 Z45 1)⟩,⟨(R u88 Z1136 88),(R Z5151 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2203,(R (R Z5616 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2986,Z6913,Z2986,Z2986⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4451 u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1466,Z5274,Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z5742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z7129 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z616 u92 92),Z4728,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1622 u87 87),Z5414,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2554 113),Z5863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3601,(R Z7345 u16 16),Z3601,Z3601⟩⟩,⟨⟨Z941,Z5036,Z941,Z941⟩,⟨(R Z1939 u102 102),(R (R (R Z5520 u26 26) u87 87) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2757,Z6416,Z2757,Z2757⟩,⟨Z3823,(R Z7512 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4276,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1238 88),(R Z5177 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u107 Z2234 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z6938,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4502,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1514,Z5303,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5771,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,(R Z7184 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z693 u16 16),Z4934,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5442 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3653,(R Z7377 u16 16),Z3653,Z3653⟩⟩,⟨⟨Z998,(R Z5063 u78 78),Z998,Z998⟩,⟨Z2017,(R Z5548 u87 87),Z2017,Z2017⟩,⟨Z2810,Z6658,Z2810,Z2810⟩,⟨Z3882,Z7580,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4354,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1293,Z5221,Z1293,Z1293⟩,⟨(R u43 Z2250 43),Z5662,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6968,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4560 u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1573,(R (R Z5343 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u113 Z2506 113),(R Z5795 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7287,Z3455,Z3455⟩⟩,⟨⟨Z776,(R Z4973 u87 87),Z776,Z776⟩,⟨Z1807,Z5476,Z1807,Z1807⟩,⟨Z2662,Z6174,Z2662,Z2662⟩,⟨Z3707,Z7405,Z3707,Z3707⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5093 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2054,(R Z5576 u87 87),Z2054,Z2054⟩,⟨(R u64 Z2842 64),(R Z6776 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨(R Z4092 u102 102),Z7609,(R Z4092 u102 102),(R Z4092 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4168 u78 78),(R Z7734 u92 92),(R u65 Z29 65)⟩,⟨Z1115,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1115,Z1115⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5602 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6863,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4422 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1411 u92 92),Z5253,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7055 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z565,Z4662,Z565,Z565⟩,⟨Z1599,Z5387,Z1599,Z1599⟩,⟨(R u49 Z2526 49),Z5842,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3524,(R Z7316 u16 16),Z3524,Z3524⟩⟩,⟨⟨Z883,Z5009,Z883,Z883⟩,⟨Z1879,Z5503,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z6316,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3762,Z7456,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,Z7789,(R u65 Z65 65)⟩,⟨Z1146,(R Z5156 u78 78),Z1146,Z1146⟩,⟨(R u43 Z2213 43),(R (R Z5622 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3005 43),(R (R Z6922 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4458 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1477,Z5282,Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z5749,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3272 64),Z7140,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4913 u78 78) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u64 Z1629 64),(R Z5426 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2558 113),(R Z5966 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,(R (R Z7354 u16 16) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z959,Z5043,Z959,Z959⟩,⟨Z1950,(R Z5529 u87 87),Z1950,Z1950⟩,⟨(R u126 Z2771 126),Z6430,(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3830,(R Z7525 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,Z4298,Z139,Z139⟩,⟨(R u88 Z1242 88),(R Z5187 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u107 Z2238 107),(R (R Z5643 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3059 64),Z6942,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z406,Z4514,Z406,Z406⟩,⟨Z1518,Z5309,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5776,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨Z724,Z4946,Z724,Z724⟩,⟨Z1749,Z5451,Z1749,Z1749⟩,⟨Z2628,Z6074,Z2628,Z2628⟩,⟨Z3671,(R Z7381 u16 16),Z3671,Z3671⟩⟩,⟨⟨Z1005,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1005,Z1005⟩,⟨Z2022,(R Z5556 u87 87),Z2022,Z2022⟩,⟨Z2819,Z6725,Z2819,Z2819⟩,⟨(R Z4052 u78 78),(R Z7588 u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1304 u90 90),(R Z5229 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2270 107),Z5675,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6994 u92 92),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4578,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1577,(R (R Z5349 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u113 Z2510 113),Z5802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R (R Z7297 u16 16) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u72 Z811 72),(R Z4978 u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1827 107),(R Z5481 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2672,(R Z6236 u16 16),Z2672,Z2672⟩,⟨Z3715,Z7414,Z3715,Z3715⟩⟩,⟨⟨Z1077,(R Z5097 u78 78),Z1077,Z1077⟩,⟨Z2061,(R Z5581 u87 87),Z2061,Z2061⟩,⟨(R u64 Z2848 64),Z6786,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z4112,Z7618,Z4112,Z4112⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28686 ok28686)
