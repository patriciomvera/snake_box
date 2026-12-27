import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17605 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150395804158429397038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 9002776801278559600660) (lf 131403519221903) (lf 131403519221903)) (lf 778271) (lf 900827138058944536)) (node (node (lf 43432789794827) (lf 139650191573046) (lf 43432789794827) (lf 43432789794827)) (node (lf 846776247694688404) (lf 1044926379994841126) (lf 846776247694688404) (lf 846776247694688404)) (lf 69826438094895) (lf 86871082516496)) (node (node (lf 84122774184073) (lf 1044926379995062310) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 1062952874743267388) (lf 69823216705591) (lf 69823216705591)) (lf 70926889558077) (lf 783709903146827800)) (node (node (lf 57728185999397) (lf 6125057699778824273932) (lf 57728185999397) (lf 57728185999397)) (lf 12101460469257547055112) (lf 3391821) (lf 837756397747126302))) (node (node (node (lf 10000343173) (lf 11677630510) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783057) (lf 8781695095570539806740) (lf 106114751783057) (lf 106114751783057)) (lf 1990819) (lf 1597484)) (node (node (lf 9346855575561) (lf 9372062984415078187066) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 1098971775351849002) (lf 66524279136309) (lf 66524279136309)) (lf 68727597867093) (lf 9150395787665754980368)) (node (node (lf 2080563215) (lf 6125057697579801018376) (lf 2080563215) (lf 2080563215)) (lf 140200686117023) (lf 17114775790) (lf 102264782405656)) (node (node (lf 8560081976655523119240) (lf 765688906225369100) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1495254455082844172) (lf 3424599) (lf 113260301500446))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 8707628904894762926116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15638257831) (lf 1144021520219095098)) (node (node (lf 792713258540826760) (lf 109959484899400) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015911276715) (lf 846774590507515954) (lf 105015911276715) (lf 105015911276715)) (lf 17114800375) (lf 105562780467216)) (node (node (lf 1368227) (lf 801715504221143048) (lf 1368227) (lf 1368227)) (lf 70922862567481) (lf 3391773) (lf 927825094444171288)) (node (node (lf 24741897609229) (lf 1062926485121597452) (lf 24741897609229) (lf 24741897609229)) (lf 696403) (lf 3178869) (lf 11274911784))) (node (node (node (lf 1155085) (lf 1144013269855338548) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 90168543871012) (lf 31339638464533) (lf 31339638464533)) (lf 1117020815994978472) (lf 10939760724)) (node (node (lf 3691192343) (lf 17046683724) (lf 3691192343) (lf 3691192343)) (node (lf 8389107765) (lf 107760730013752) (lf 8389107765) (lf 8389107765)) (lf 113643749955258445950812216) (lf 139647641436176)) (node (node (lf 8486285992611741450374) (lf 1071931486695702536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505183301) (lf 3506487) (lf 86867056099358)) (node (node (lf 90673421238059478307602444) (lf 1098955283483230220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1630359) (lf 3408255) (lf 1144014369366392876)))) (node (node (node (node (lf 1335429) (lf 9371765740242601426990) (lf 1335429) (lf 1335429)) (node (lf 131404458746023) (lf 6936777493816350752788) (lf 131404458746023) (lf 131404458746023)) (lf 1925349) (lf 107212585271320)) (node (node (lf 87420906365063) (lf 9150485882748046737466) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 91268055498790) (lf 1499191) (lf 1499191)) (lf 140203773452463) (lf 810727101253910544)) (node (node (lf 10268885128) (lf 6124949611188743929864) (lf 10268885128) (lf 10268885128)) (node (lf 69823216672815) (lf 1044942874280263748) (lf 69823216672815) (lf 69823216672815)) (lf 14020102025499227619388) (lf 6862999526919656341528)) (node (node (lf 57727649128457) (lf 738667308461096972) (lf 57727649128457) (lf 57727649128457)) (lf 13490495625) (lf 3359055) (lf 7379562407478526738462))) (node (node (node (lf 11074117765) (lf 7084369478396991160372) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912512144) (lf 1098959681529741332) (lf 864788446912512144) (lf 864788446912512144)) (lf 16443580645) (lf 107214463991860)) (node (node (lf 1140957193) (lf 927847081589702720) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 8707908131370195288106) (lf 66524279136297) (lf 66524279136297)) (lf 112434528969722038816768052) (lf 9150404794865009737744)) (node (node (lf 12751986838) (lf 738665109437841416) (lf 12751986838) (lf 12751986838)) (lf 105015911243935) (lf 140204243271870) (lf 7379562404179991855128)) (node (node (lf 58827831894059) (lf 765688911057207308) (lf 58827831894059) (lf 58827831894059)) (lf 12322848423038629232654) (lf 3359067) (lf 1116979577060229150))) (node (node (node (lf 110511187370119) (lf 12080218164) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579237) (lf 8560081973902582349860) (lf 31339638579237) (lf 31339638579237)) (lf 16577781927) (lf 1144021520621748288)) (node (node (lf 3556974613) (lf 136352864600136) (lf 3556974613) (lf 3556974613)) (node (lf 1548349) (lf 7231970451485188653106) (lf 1548349) (lf 1548349)) (lf 16577880247) (lf 109960827043856)) (node (node (lf 29140078370853) (lf 1098953083654176776) (lf 29140078370853) (lf 29140078370853)) (lf 96718788228421268288241712) (lf 3522845) (lf 1143997876692221976)) (node (node (lf 59926403964941) (lf 8707709956493916209164) (lf 59926403964941) (lf 59926403964941)) (lf 12544308436063486623812) (lf 3449251) (lf 136350717116456))) (node (node (node (lf 42334217707533) (lf 864791189114060854) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524299813) (lf 9002857874867945439268) (lf 64325524299813) (lf 64325524299813)) (lf 16040943787) (lf 16644595832)) (node (node (lf 10268893319) (lf 13825441870) (lf 10268893319) (lf 10268893319)) (node (lf 12886450362) (lf 1099008059235991608) (lf 12886450362) (lf 12886450362)) (lf 136905708437736) (lf 7084261376612771282968)) (node (node (lf 26940786663461) (lf 6493893502061884063756) (lf 26940786663461) (lf 26940786663461)) (lf 109964384813188) (lf 3440955) (lf 1144001175226777630)) (node (node (lf 61026184060971) (lf 6936723447322287325198) (lf 61026184060971) (lf 61026184060971)) (lf 8120901717) (lf 3539327) (lf 12885426220)))) (node (node (node (node (lf 1597575) (lf 864786791067549742) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 1062930883168108564) (lf 35737416622121) (lf 35737416622121)) (lf 1925351) (lf 13087522846)) (node (node (lf 96217938911367) (lf 1144016568389828666) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 8707908129171172032550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1076488969238724782) (lf 1116971880478507024)) (node (node (lf 3959676955) (lf 8707493781512778776584) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405487) (lf 1062977063999078504) (lf 106115691405487) (lf 106115691405487)) (lf 2089087) (lf 810731504132325400)) (node (node (lf 97318121824393) (lf 738667313292935180) (lf 97318121824393) (lf 97318121824393)) (lf 99740291179273090748661770) (lf 3375445) (lf 864777998195752990))) (node (node (node (lf 13221798021) (lf 9371765743541136310324) (lf 13221798021) (lf 13221798021)) (node (lf 102816619602099) (lf 6936723459416915230756) (lf 102816619602099) (lf 102816619602099)) (lf 15906676901) (lf 13087719478)) (node (node (lf 79724190736521) (lf 12885590080) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279119913) (lf 846773490995888176) (lf 66524279119913) (lf 66524279119913)) (lf 136355885498548) (lf 837748700628860944)) (node (node (lf 253969) (lf 738665114269679624) (lf 253969) (lf 253969)) (lf 140200551833759) (lf 70926889590849) (lf 9150449835259330035736)) (node (node (lf 1053944579064422562) (lf 8781442889593360089100) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13893165199) (lf 3539291) (lf 139648580960286))) (node (node (node (lf 110511187435657) (lf 113261777895476) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834773) (lf 7231925407792333471780) (lf 33538661834773) (lf 33538661834773)) (lf 13282196222757367775272) (lf 1597516)) (node (node (lf 99516071190675) (lf 9372062992111659581512) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860085) (lf 882808885621522488) (lf 68723570860085) (lf 68723570860085)) (lf 9372063017957968363702) (lf 79173159321616)) (node (node (lf 1026919682362613922) (lf 8781496930589865377800) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12953567420) (lf 3522847) (lf 1116976278794076184)) (node (node (lf 33538393350157) (lf 8707745985290935238668) (lf 33538393350157) (lf 33538393350157)) (lf 12544308434414017740820) (lf 3391869) (lf 819754091852234796))) (node (node (node (lf 79174300680324) (lf 900819986133090358) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702859460787) (lf 9003074047650059616292) (lf 134702859460787) (lf 134702859460787)) (lf 15906717924) (lf 684626311150501904)) (node (node (lf 12282224791) (lf 16643981396) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 9002893916859104002108) (lf 35738356244535) (lf 35738356244535)) (lf 16712106216) (lf 86871619387416)) (node (node (lf 31339370061863) (lf 7231763265011608305676) (lf 31339370061863) (lf 31339370061863)) (lf 15503794375) (lf 3522881) (lf 810734799445983262)) (node (node (lf 61026049810471) (lf 882783600880680974) (lf 61026049810471) (lf 61026049810471)) (lf 8120901657) (lf 864780748316999696) (lf 139646433067052)))) (node (node (node (node (lf 1335443) (lf 11677564974) (lf 1335443) (lf 1335443)) (node (lf 35737416605713) (lf 8707709960891962720276) (lf 35737416605713) (lf 35737416605713)) (lf 1990891) (lf 92369916493864)) (node (node (lf 7600842263877932630150) (lf 136351925076026) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107989974220161174) (lf 801734195918815274) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443662515) (lf 9150368766067990708240)) (node (node (lf 172045) (lf 6936615357632695353352) (lf 172045) (lf 172045)) (lf 106115691372703) (lf 115457138711704186097745982) (lf 9150404799263056248856)) (node (node (lf 128104447385737) (lf 8560036924712169029644) (lf 128104447385737) (lf 128104447385737)) (lf 1495254455082893380) (lf 3490133) (lf 10603823134))) (node (node (node (lf 11208351879) (lf 864790090139303988) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 6494019616045590200356) (lf 133603213631667) (lf 133603213631667)) (lf 9003074085041038983332) (lf 12483584058)) (node (node (lf 11879456911) (lf 12885917760) (lf 11879456911) (lf 11879456911)) (node (lf 94300641436780481776779288) (lf 8707709976285125509168) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8523817079) (lf 9371783738148436525072)) (node (node (lf 532505) (lf 8707610875103090622472) (lf 532505) (lf 532505)) (lf 9371810785588751483038) (lf 3457297) (lf 1116976278525280280)) (node (node (lf 33538393350187) (lf 801717708076236812) (lf 33538393350187) (lf 33538393350187)) (lf 1695945) (lf 3309923) (lf 7379481348182792060968))) (node (node (node (lf 9597722763) (lf 98964368687156) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 882795691481956388) (lf 64324987412501) (lf 64324987412501)) (lf 1117020816129425608) (lf 688163)) (node (node (lf 98966248267922) (lf 688204) (lf 98966248267922) (lf 98966248267922)) (node (lf 4362575925) (lf 103362683437112) (lf 4362575925) (lf 4362575925)) (lf 70926621122617) (lf 9664364560)) (node (node (lf 30239724216359) (lf 8707908112678497615880) (lf 30239724216359) (lf 30239724216359)) (lf 614467) (lf 3506485) (lf 810734797835304990)) (node (node (lf 59927477723173) (lf 8707908114877520871436) (lf 59927477723173) (lf 59927477723173)) (lf 680007) (lf 3506557) (lf 12080021548))) (node (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 792724797640802342) (lf 103915996881045) (lf 103915996881045)) (lf 1941732) (lf 9371630615761105649680)) (node (node (lf 1677893641) (lf 139654620758136) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956087) (lf 9003056046445689634876) (lf 69823350956087) (lf 69823350956087)) (lf 8255266875) (lf 837753097467297816)) (node (node (lf 57727112241161) (lf 6936642381429482881036) (lf 57727112241161) (lf 57727112241161)) (lf 40136939708425) (lf 3424585) (lf 810734802667208734)) (node (node (lf 97318524510351) (lf 9002749779680795328532) (lf 97318524510351) (lf 97318524510351)) (lf 1007643) (lf 107212048400400) (lf 16643981356))))) (node (node (node (node (node (lf 1106053) (lf 810743598760230958) (lf 1106053) (lf 1106053)) (node (lf 105015105904783) (lf 765693309103718420) (lf 105015105904783) (lf 105015105904783)) (lf 843877) (lf 107212584878104)) (node (node (lf 43432789794823) (lf 1144014369366966326) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098981675319574692) (lf 1062940778772758566) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 140203773485263) (lf 9150296708473952649232)) (node (node (lf 84122707067016) (lf 1062957271447396420) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823216705583) (lf 1098981671762296892) (lf 69823216705583) (lf 69823216705583)) (lf 70926889492541) (lf 95667712540696)) (node (node (lf 57727112224777) (lf 6272631652368769122316) (lf 57727112224777) (lf 57727112224777)) (lf 99135754527523827993837576) (lf 3440973) (lf 102265185058846))) (node (node (node (lf 11074084997) (lf 136351119769646) (lf 11074084997) (lf 11074084997)) (node (lf 106114751733905) (lf 1062930884510711828) (lf 106114751733905) (lf 106114751733905)) (lf 8929278100447367282850) (lf 107214061338670)) (node (node (lf 1140973581) (lf 1144016568390221882) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558569) (lf 8560136020396645777450) (lf 35737953558569) (lf 35737953558569)) (lf 68727597867061) (lf 810727106085814288)) (node (node (lf 86441664369572064459407374) (lf 6272631650169745866760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 105015911309487) (lf 17114775742) (lf 9150422813661565763608)) (node (node (lf 1044931881915957384) (lf 6936741460621285212172) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1695823) (lf 3473751) (lf 9150512888952648220702))) (node (node (node (lf 40134926082057) (lf 9150485879449511854132) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 765702105196740644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16577847527) (lf 12886237248)) (node (node (lf 12013707411) (lf 113263120072776) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 882803388063350834) (lf 855787295844221098) (lf 855787295844221098)) (lf 16712130791) (lf 9150449830861283524624)) (node (node (lf 1400995) (lf 846751500763332616) (lf 1400995) (lf 1400995)) (lf 8657575997) (lf 3440925) (lf 9371873814539030609944)) (node (node (lf 59926403964965) (lf 76974404337676) (lf 59926403964965) (lf 59926403964965)) (lf 942163) (lf 3375481) (lf 92367298854952))) (node (node (node (lf 1140957195) (lf 102266795671606) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864357) (lf 7231970443788607258660) (lf 64325255864357) (lf 64325255864357)) (lf 7315742763) (lf 13087244372)) (node (node (lf 3691241495) (lf 139646433460300) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 1062977062656868408) (lf 8389107757) (lf 8389107757)) (lf 113643491687329514818043960) (lf 1116971880747565072)) (node (node (lf 8486322021408760414342) (lf 1098953084459974664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 42336097181701) (lf 3277113) (lf 10603560990)) (node (node (lf 1433647) (lf 6567779558648170446862) (lf 1433647) (lf 1433647)) (lf 2023575) (lf 3441023) (lf 102259682132012)))) (node (node (node (node (lf 1597573) (lf 102266258800686) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 9002812830075578630164) (lf 1450033) (lf 1450033)) (lf 1990885) (lf 900827138461597726)) (node (node (lf 96217938927759) (lf 12482871354) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 7231970444888118886438) (lf 31339772796967) (lf 31339772796967)) (lf 140203773255855) (lf 837748699420786704)) (node (node (lf 10268868744) (lf 6493884492663606050824) (lf 10268868744) (lf 10268868744)) (node (lf 69823216672799) (lf 1062957272789778500) (lf 69823216672799) (lf 69823216672799)) (lf 14020102025499227553852) (lf 7084360455804573614104)) (node (node (lf 57728185999369) (lf 6936714439023520940044) (lf 57728185999369) (lf 57728185999369)) (lf 15638012041) (lf 3408207) (lf 864777994974527518))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 6272640672762163413028) (lf 1466419) (lf 1466419)) (lf 15638241477) (lf 107214464319540)) (node (node (lf 3288473613) (lf 12885524544) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136281) (lf 1044928580629102634) (lf 66524279136281) (lf 66524279136281)) (lf 136905641320629) (lf 819734305340571664)) (node (node (lf 12751986830) (lf 6936714436824497684488) (lf 12751986830) (lf 12751986830)) (lf 140200551866543) (lf 70927023841401) (lf 864774696439644184)) (node (node (lf 90068884478223274941366282) (lf 6936768482219049484300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12322920488879339945998) (lf 3391835) (lf 86869740781598))) (node (node (node (lf 84122371432581) (lf 1116991671688069172) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638579221) (lf 8707655926492527198244) (lf 31339638579221) (lf 31339638579221)) (lf 15503777959) (lf 109964249694280)) (node (node (lf 5704458261) (lf 13422788680) (lf 5704458261) (lf 5704458261)) (node (lf 4362575931) (lf 8707709977384637136946) (lf 4362575931) (lf 4362575931)) (lf 17114783975) (lf 900799098633388048)) (node (node (lf 125906229469349) (lf 74775381082120) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 3359007) (lf 136349643374616)) (node (node (lf 33538393350181) (lf 8781496932788888633356) (lf 33538393350181) (lf 33538393350181)) (lf 12544182333624451366932) (lf 3539321) (lf 11275305000))) (node (node (node (lf 5167751181) (lf 864791189650931766) (lf 5167751181) (lf 5167751181)) (node (lf 64325524299797) (lf 846766898489557028) (lf 64325524299797) (lf 64325524299797)) (lf 130857723322538) (lf 1597564)) (node (node (lf 12282175639) (lf 139651802185806) (lf 12282175639) (lf 12282175639)) (node (lf 12685099188) (lf 1099009158747635768) (lf 12685099188) (lf 12685099188)) (lf 16712122612) (lf 7379409281792660979736)) (node (node (lf 31338833174565) (lf 6567680478356856487948) (lf 31338833174565) (lf 31338833174565)) (lf 125357547602052) (lf 3506491) (lf 95668115193886)) (node (node (lf 26941189316623) (lf 6936741461720796839950) (lf 26941189316623) (lf 26941189316623)) (lf 5973385241) (lf 878285499884830736) (lf 13422362668)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (node (lf 26941189333009) (lf 1098959680723943444) (lf 26941189333009) (lf 26941189333009)) (lf 1990887) (lf 89620801880094)) (node (node (lf 113810124955783) (lf 9150512904345811009594) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642742935) (lf 1044926381605847078) (lf 105015642742935) (lf 105015642742935)) (lf 1144045712696787118) (lf 1143993478645383184)) (node (node (lf 221197) (lf 9002641686692668473352) (lf 221197) (lf 221197)) (node (lf 106115691405471) (lf 1071984263253835880) (lf 106115691405471) (lf 106115691405471)) (lf 70927023792239) (lf 7084369463003828371480)) (node (node (lf 128104447402121) (lf 6494001588452941152268) (lf 128104447402121) (lf 128104447402121)) (lf 42336231399437) (lf 3391829) (lf 109961766567966))) (node (node (node (lf 9597689991) (lf 102266661453876) (lf 9597689991) (lf 9597689991)) (node (lf 100617462112403) (lf 8560036937906308562980) (lf 100617462112403) (lf 100617462112403)) (lf 16443547845) (lf 100066497888310)) (node (node (lf 9731956877) (lf 1116998268757901376) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119897) (lf 1044931877552980016) (lf 66524279119897) (lf 66524279119897)) (lf 134706416615604) (lf 102264245534736)) (node (node (lf 532511) (lf 6494001586253917896712) (lf 532511) (lf 532511)) (lf 140200551768223) (lf 3252619) (lf 109961363914776)) (node (node (lf 1053937981793255562) (lf 792710508821479436) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16040714383) (lf 3318163) (lf 1116979577328959518))) (node (node (node (lf 110512261243017) (lf 9150512901047276126260) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325524299827) (lf 9002812838871671652388) (lf 64325524299827) (lf 64325524299827)) (lf 13282196222757233557544) (lf 10939760716)) (node (node (lf 99516071190661) (lf 1144024264971616328) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124077) (lf 1044938474622779448) (lf 4094124077) (lf 4094124077)) (lf 2039929) (lf 1143993478645645328)) (node (node (lf 1026913085091496068) (lf 9002857859474782650376) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115624304816) (lf 3162411) (lf 1143997876692549656)) (node (node (lf 59927477755949) (lf 8781532961585907662860) (lf 59927477755949) (lf 59927477755949)) (lf 778329) (lf 3416479) (lf 837768490630152236))) (node (node (node (lf 9664831626) (lf 109963377180726) (lf 9664831626) (lf 9664831626)) (node (lf 99517816152213) (lf 1062939680603734052) (lf 99517816152213) (lf 99517816152213)) (lf 15906717924) (lf 7084234350616960499728)) (node (node (lf 6715326495144419672198) (lf 1015892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244527) (lf 882808889648119868) (lf 35738356244527) (lf 35738356244527)) (lf 8523849851) (lf 711652312329994264)) (node (node (lf 57727649128487) (lf 8559928838321111941132) (lf 57727649128487) (lf 57727649128487)) (lf 8486430125394151096454) (lf 3547567) (lf 810734799982854174)) (node (node (lf 91277957943850287122137102) (lf 6567779561946705330196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1007699) (lf 878307490117713936) (lf 13825065004)))) (node (node (node (node (lf 1597587) (lf 95665833738286) (lf 1597587) (lf 1597587)) (node (lf 35737416572945) (lf 9002857866071852417044) (lf 35737416572945) (lf 35737416572945)) (lf 1925315) (lf 1144006675268616232)) (node (node (lf 7600842271574581174410) (lf 12483264570) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1107986125593821334) (lf 9002812842170206535722) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16577880243) (lf 6715425569931664982032)) (node (node (lf 499733) (lf 6272559592575707807752) (lf 499733) (lf 499733)) (lf 140200686117047) (lf 115457138711701987074490430) (lf 819738703387082776)) (node (node (lf 128104984289417) (lf 8707610877302113878028) (lf 128104984289417) (lf 128104984289417)) (lf 1495237412451287052) (lf 3539285) (lf 1116979577060163614))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 765702100364902436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040927463) (lf 13087752250)) (node (node (lf 9731940489) (lf 139650862661696) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550665754) (lf 8707718983484380266544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121147447) (lf 7379562399781945344016)) (node (node (lf 532497) (lf 747672313524437000) (lf 532497) (lf 532497)) (lf 1581121) (lf 3375385) (lf 83571205832728)) (node (node (lf 26941055131661) (lf 846753699786588172) (lf 26941055131661) (lf 26941055131661)) (lf 1695889) (lf 3260777) (lf 95668786282536))) (node (node (node (lf 11476770955) (lf 136351522422836) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1044925280483213348) (lf 33538930286629) (lf 33538930286629)) (lf 1117020816129425576) (lf 1335380)) (node (node (lf 98966046916740) (lf 136347495596108) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311925) (lf 1062953972912341048) (lf 68723839311925) (lf 68723839311925)) (lf 66528306077753) (lf 79173159387152)) (node (node (lf 100617059377319) (lf 1044909888931430408) (lf 100617059377319) (lf 100617059377319)) (lf 1614019) (lf 3359031) (lf 819741997224263710)) (node (node (lf 59926403915789) (lf 1044912087954685964) (lf 59926403915789) (lf 59926403915789)) (lf 974919) (lf 3539325) (lf 1116991671687872556))) (node (node (node (lf 25840603766799) (lf 12214501430) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 6936768496512700645414) (lf 134702859460773) (lf 134702859460773)) (lf 1957999) (lf 711647908914774032)) (node (node (lf 3825410069) (lf 17046683772) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956079) (lf 1044938476233752636) (lf 69823350956079) (lf 69823350956079)) (lf 70926889607285) (lf 83567984345112)) (node (node (lf 31339370061861) (lf 7231790286609372577804) (lf 31339370061861) (lf 31339370061861)) (lf 57729259986953) (lf 3457353) (lf 9371756724247253647390)) (node (node (lf 131403519221931) (lf 738671711339446292) (lf 131403519221931) (lf 131403519221931)) (lf 12765696389844098957338) (lf 878300893584719896) (lf 1015852))))) (node (node (node (node (node (lf 1138821) (lf 100067235512366) (lf 1138821) (lf 1138821)) (node (lf 131404458746027) (lf 792714906867990548) (lf 131404458746027) (lf 131404458746027)) (lf 106994141370981130044981282) (lf 107212584943640)) (node (node (lf 43433863667727) (lf 105565599039546) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675319574676) (lf 1071947978161717286) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 140203773485231) (lf 9371657637358869921808)) (node (node (lf 10268885140) (lf 5239505895649074839560) (lf 10268885140) (lf 10268885140)) (node (lf 69823216705567) (lf 8781532989073698357310) (lf 69823216705567) (lf 69823216705567)) (lf 68727329366077) (lf 9150368770466037219352)) (node (node (lf 31339370061833) (lf 6493992581253686394892) (lf 31339370061833) (lf 31339370061833)) (lf 12101532535098123517960) (lf 3457357) (lf 9150422816960100646942))) (node (node (node (lf 13221568645) (lf 11677958190) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961000) (lf 9003083046053221351444) (lf 105564995961000) (lf 105564995961000)) (lf 7852630117) (lf 13087653934)) (node (node (lf 1140973577) (lf 900825483691229248) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558553) (lf 8707709972986590625834) (lf 35737953558553) (lf 35737953558553)) (lf 66528305913909) (lf 9371756716550672252944)) (node (node (lf 105014031999119) (lf 6493992579054663139336) (lf 105014031999119) (lf 105014031999119)) (lf 105015911309471) (lf 17114710206) (lf 837753101896597528)) (node (node (lf 1044931881915941000) (lf 8560054939110678544396) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 61028197556239) (lf 3490135) (lf 9371873817837565493278))) (node (node (node (lf 84122371432583) (lf 900818889842688052) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 792723698129174564) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 13087801408)) (node (node (lf 97866602414227) (lf 9150512912042392404040) (lf 97866602414227) (lf 97866602414227)) (node (lf 103366643826858) (lf 1098976173398360114) (lf 103366643826858) (lf 103366643826858)) (lf 16712130743) (lf 864770301614358544)) (node (node (lf 1466531) (lf 1044909887320424456) (lf 1466531) (lf 1466531)) (lf 4362543153) (lf 3473693) (lf 10201235480)) (node (node (lf 33538124898317) (lf 7231970430594467725324) (lf 33538124898317) (lf 33538124898317)) (lf 679955) (lf 3408249) (lf 113260972589096))) (node (node (node (lf 3020038157) (lf 9150422830154240180278) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 8560136017098110894116) (lf 64325255864341) (lf 64325255864341)) (lf 16040960235) (lf 139651063988308)) (node (node (lf 10268893331) (lf 13825114190) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187765) (lf 1099005860212703288) (lf 106115557187765) (lf 106115557187765)) (lf 113643749955257345633878072) (lf 1143993478646038544)) (node (node (lf 8486322024707295297670) (lf 6051171644292049518604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 3359035) (lf 1116979577059901470)) (node (node (lf 26941189349415) (lf 6936714440123032567822) (lf 26941189349415) (lf 26941189349415)) (lf 16510402710) (lf 3473791) (lf 12482723884)))) (node (node (node (node (lf 1138823) (lf 9150422825756193669166) (lf 1138823) (lf 1138823)) (node (lf 35737416622125) (lf 801722106122747924) (lf 35737416622125) (lf 35737416622125)) (lf 1876163) (lf 107212987531294)) (node (node (lf 96217938911371) (lf 1116994970222952506) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796951) (lf 8560136018197622521894) (lf 31339772796951) (lf 31339772796951)) (lf 1144045712696983758) (lf 79169937834000)) (node (node (lf 253979) (lf 6936606350433440595976) (lf 253979) (lf 253979)) (node (lf 69823216607263) (lf 1071964472044535876) (lf 69823216607263) (lf 69823216607263)) (lf 14020088513050675347516) (lf 98966247473176)) (node (node (lf 97318121824421) (lf 8560027917512914272268) (lf 97318121824421) (lf 97318121824421)) (lf 1044945627757707400) (lf 3440975) (lf 864777995511398430))) (node (node (node (lf 11074183301) (lf 9150404814656219037748) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 6494001601647080685604) (lf 32439284441139) (lf 32439284441139)) (lf 15638241445) (lf 107214598209590)) (node (node (lf 3288473609) (lf 105561438388288) (lf 3288473609) (lf 3288473609)) (node (lf 35737953542169) (lf 9003074050948594499626) (lf 35737953542169) (lf 35737953542169)) (lf 136905641205941) (lf 9371765723749927010320)) (node (node (lf 104464276177038) (lf 8560027915313891016712) (lf 104464276177038) (lf 104464276177038)) (lf 140200551866527) (lf 70927023841345) (lf 864774696976515096)) (node (node (lf 129205167055019) (lf 7231916387398939181068) (lf 129205167055019) (lf 129205167055019)) (lf 12322920488879339913230) (lf 3440987) (lf 136350046027806))) (node (node (node (lf 92919001325701) (lf 98964368621620) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864371) (lf 801730897383931940) (lf 64325255864371) (lf 64325255864371)) (lf 1908841) (lf 13423370312)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 9002857882564526833714) (lf 68723839311931) (lf 68723839311931)) (lf 17114783927) (lf 9664299024)) (node (node (lf 125905424130181) (lf 8560136001704948105224) (lf 125905424130181) (lf 125905424130181)) (lf 106115624304816) (lf 3440927) (lf 10201563160)) (node (node (lf 26941055082509) (lf 9002857861673805905932) (lf 26941055082509) (lf 26941055082509)) (lf 12544308436063486623764) (lf 3187075) (lf 139649252048936))) (node (node (node (lf 79174300680324) (lf 105565330604086) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 8707908128071660404772) (lf 64324987297813) (lf 64324987297813)) (lf 68726792233005) (lf 17047249022)) (node (node (lf 10671546515) (lf 1117005965608026190) (lf 10671546515) (lf 10671546515)) (node (lf 12886450356) (lf 134149009473592) (lf 12886450356) (lf 12886450356)) (lf 136905708437736) (lf 711652309108768792)) (node (node (lf 22542605918217) (lf 639588116658765836) (lf 22542605918217) (lf 22542605918217)) (lf 5302198343) (lf 3522875) (lf 9150368773764572102686)) (node (node (lf 61026184060967) (lf 6936768483318561112078) (lf 61026184060967) (lf 61026184060967)) (lf 8120901705) (lf 878288798419763216) (lf 113254932774956)))) (node (node (node (node (lf 1335435) (lf 109962840309806) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 81372450848788) (lf 35737416622097) (lf 35737416622097)) (lf 1892547) (lf 107212987924510)) (node (node (lf 113811198828687) (lf 12482936890) (lf 113811198828687) (lf 113811198828687)) (node (lf 855784546461073558) (lf 6936768498711723900970) (lf 855784546461073558) (lf 855784546461073558)) (lf 1144045712428351662) (lf 7084333429808762830864)) (node (node (lf 499739) (lf 630578723212591112) (lf 499739) (lf 499739)) (node (lf 140200686117051) (lf 1099005861018108008) (lf 140200686117051) (lf 140200686117051)) (lf 115457138711704186634747998) (lf 819738700165857304)) (node (node (lf 97318121808009) (lf 6936723446222775697420) (lf 97318121808009) (lf 97318121808009)) (lf 59928551710733) (lf 3424597) (lf 9150485867354883948574))) (node (node (node (lf 11208302727) (lf 837768495059386420) (lf 11208302727) (lf 11208302727)) (node (lf 102816485367955) (lf 8707610890496253411364) (lf 102816485367955) (lf 102816485367955)) (lf 16443547813) (lf 1144014371850010678)) (node (node (lf 97316511015049) (lf 105561438453824) (lf 97316511015049) (lf 97316511015049)) (node (lf 66524816023593) (lf 1062946276330897456) (lf 66524816023593) (lf 66524816023593)) (lf 136355885383860) (lf 9150422809263519252496)) (node (node (lf 2080579601) (lf 6936723444023752441864) (lf 2080579601) (lf 2080579601)) (lf 7084410014100092207262) (lf 3293443) (lf 9371846792941266337816)) (node (node (lf 1053944578863022218) (lf 801717703244398604) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 131405532684431) (lf 3514795) (lf 1144001175227432990))) (node (node (node (lf 7379454313395251101828) (lf 927840487606960180) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140480991253) (lf 801730902215770148) (lf 29140480991253) (lf 29140480991253)) (lf 136904835915977) (lf 13826023502)) (node (node (lf 810731505810817156) (lf 13825065036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860077) (lf 1062952873400696888) (lf 68723570860077) (lf 68723570860077)) (lf 70926621139049) (lf 113259361976336)) (node (node (lf 8412526037914533249156) (lf 846751505326768136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953567408) (lf 3457325) (lf 92369580261406)) (node (node (lf 59926672416781) (lf 9002893890470824935436) (lf 59926672416781) (lf 59926672416781)) (lf 974937) (lf 3441021) (lf 98961147199532))) (node (node (node (lf 9463480452) (lf 12214435894) (lf 9463480452) (lf 9463480452)) (node (lf 134702322573477) (lf 6936741474914936373286) (lf 134702322573477) (lf 134702322573477)) (lf 1941738) (lf 684626313297985552)) (node (node (lf 1253401) (lf 17046683732) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 8707908141265799938108) (lf 69823350956091) (lf 69823350956091)) (lf 8389615675) (lf 9371657641756916432920)) (node (node (lf 31338833174537) (lf 8707502790911056789516) (lf 31338833174537) (lf 31338833174537)) (lf 1646665) (lf 3375433) (lf 98966650126366)) (node (node (lf 97318524510375) (lf 738671706507608084) (lf 97318524510375) (lf 97318524510375)) (lf 1007691) (lf 10939924496) (lf 688172)))) (node (node (node (node (lf 7158066364012550996100) (lf 113261375242286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783081) (lf 846758102396534804) (lf 106114751783081) (lf 106114751783081)) (lf 1925283) (lf 5100634147)) (node (node (lf 7600842271574581174406) (lf 139650460008506) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737953558581) (lf 846770192461004842) (lf 35737953558581) (lf 35737953558581)) (lf 135256306770098) (lf 810727102864588816)) (node (node (lf 499725) (lf 6936642379230459625480) (lf 499725) (lf 499725)) (lf 106115691307167) (lf 115457101795695841518534718) (lf 9371765728147973521432)) (node (node (lf 792726454291169416) (lf 8781397853597086302220) (lf 792726454291169416) (lf 792726454291169416)) (lf 1495254455082893324) (lf 3359063) (lf 86869740716062))) (node (node (node (lf 11208417415) (lf 9150449850652492824628) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 6936741473815424745508) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16577798375) (lf 1116994973108994106)) (node (node (lf 11879456909) (lf 1116998269026631744) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550600218) (lf 8781532981377116962864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8523800631) (lf 864770298393133072)) (node (node (lf 352291) (lf 765686707202113544) (lf 352291) (lf 352291)) (lf 4362592313) (lf 3522841) (lf 1143997876692156440)) (node (node (lf 59926672416811) (lf 882782497342423052) (lf 59926672416811) (lf 59926672416811)) (lf 1646737) (lf 3285391) (lf 98967321215016))) (node (node (node (lf 11476787339) (lf 12080611380) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1062939679261130788) (lf 33538930286613) (lf 33538930286613)) (lf 1049465172316979368) (lf 688195)) (node (node (lf 98966248267908) (lf 16643981388) (lf 98966248267908) (lf 98966248267908)) (node (lf 8389140541) (lf 1044942872669356088) (lf 8389140541) (lf 8389140541)) (lf 70926621024313) (lf 136349106503696)) (node (node (lf 6715398561535624495238) (lf 9003074032256896827400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630403) (lf 3408183) (lf 837756396002181150)) (node (node (lf 59927477723149) (lf 9003074034455920082956) (lf 59927477723149) (lf 59927477723149)) (lf 103367511432038938879508502) (lf 3359103) (lf 100060658843692))) (node (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460757) (lf 8560081975002093977638) (lf 134702859460757) (lf 134702859460757)) (lf 69826438324303) (lf 7084261372214724771856)) (node (node (lf 3825410057) (lf 1144050653250683000) (lf 3825410057) (lf 3825410057)) (node (lf 69823350956063) (lf 8781713131959281877052) (lf 69823350956063) (lf 69823350956063)) (lf 70926889607277) (lf 10200907800)) (node (node (lf 57727649128485) (lf 8707529812508821061644) (lf 57727649128485) (lf 57727649128485)) (lf 57729259970569) (lf 3244363) (lf 100066161770526)) (node (node (lf 97318524477583) (lf 6567806583544469602324) (lf 97318524477583) (lf 97318524477583)) (lf 778319) (lf 878301993096364056) (lf 17046683692))))) (node (node (node (node (node (lf 1204357) (lf 9150404811357684154414) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 801722101290909716) (lf 105015105872015) (lf 105015105872015)) (lf 1892581) (lf 13087473688)) (node (node (lf 87420906365067) (lf 109963645616186) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098981675319459988) (lf 1098969576328593446) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 140203773452495) (lf 92368640737296)) (node (node (lf 84122707067016) (lf 6051162634893771505672) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638307647519) (lf 9003056050843736145988) (lf 34638307647519) (lf 34638307647519)) (lf 14020102025499227619436) (lf 9371729699350954491928)) (node (node (lf 57728186064937) (lf 6567779557548658819084) (lf 57728186064937) (lf 57728186064937)) (lf 15638012103) (lf 3490125) (lf 9371783745845017919518))) (node (node (node (lf 10000375941) (lf 139649654702126) (lf 10000375941) (lf 10000375941)) (node (lf 97318457376912) (lf 1071938083765469204) (lf 97318457376912) (lf 97318457376912)) (lf 15906709733) (lf 95668451377198)) (node (node (lf 3288473615) (lf 109964048269376) (lf 3288473615) (lf 3288473615)) (node (lf 66524816023607) (lf 846770197024440362) (lf 66524816023607) (lf 66524816023607)) (lf 68727329169461) (lf 100065222246416)) (node (node (lf 10671538318) (lf 6567779555349635563528) (lf 10671538318) (lf 10671538318)) (lf 140200551866551) (lf 140204243271870) (lf 9371783742546483036184)) (node (node (lf 32438747504683) (lf 8707628891700623392780) (lf 32438747504683) (lf 32438747504683)) (lf 12322920488879339946054) (lf 3539287) (lf 10603888670))) (node (node (node (lf 92919001325703) (lf 9371846808334429126708) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538930286643) (lf 6936768495413189017636) (lf 33538930286643) (lf 33538930286643)) (lf 16040911015) (lf 107215269625920)) (node (node (lf 1220629) (lf 13422461000) (lf 1220629) (lf 1220629)) (node (lf 104466155454634) (lf 97865125265458) (lf 104466155454634) (lf 104466155454634)) (lf 17114783987) (lf 9371810759746200797200)) (node (node (lf 1351717) (lf 1062924286098341896) (lf 1351717) (lf 1351717)) (lf 8657575993) (lf 3490077) (lf 83571205898264)) (node (node (lf 59927477723179) (lf 8560136003903971360780) (lf 59927477723179) (lf 59927477723179)) (lf 64327135043605) (lf 3424633) (lf 11274977320))) (node (node (node (lf 5167521805) (lf 9371783759039157452854) (lf 5167521805) (lf 5167521805)) (node (lf 33538661720085) (lf 8707709969688055742500) (lf 33538661720085) (lf 33538661720085)) (lf 15906726059) (lf 16644333688)) (node (node (lf 10671562903) (lf 136353267253326) (lf 10671562903) (lf 10671562903)) (node (lf 105565801365684) (lf 127551939608632) (lf 105565801365684) (lf 105565801365684)) (lf 136905775554793) (lf 6641539518842936737816)) (node (node (lf 1384489) (lf 6124958620587021942796) (lf 1384489) (lf 1384489)) (lf 125357748953282) (lf 3391803) (lf 86869740453918)) (node (node (lf 26941189349391) (lf 8707601871202370748430) (lf 26941189349391) (lf 26941189349391)) (lf 5973385289) (lf 3506559) (lf 1144016568389681196)))) (node (node (node (node (lf 1204359) (lf 9371783754641110941742) (lf 1204359) (lf 1204359)) (node (lf 26941189365777) (lf 846758097833099284) (lf 26941189365777) (lf 26941189365777)) (lf 1876131) (lf 107212987596830)) (node (node (lf 113810124955787) (lf 102262903504954) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 8781496947082539794470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1144045712696983726) (lf 9664036880)) (node (node (lf 483355) (lf 8559919828922833928200) (lf 483355) (lf 483355)) (node (lf 106115691405495) (lf 1098986069808808004) (lf 106115691405495) (lf 106115691405495)) (lf 14020102025498824900668) (lf 9150395792063801491480)) (node (node (lf 128104447402149) (lf 8707601870102859120652) (lf 128104447402149) (lf 128104447402149)) (lf 5302231115) (lf 3457359) (lf 105563719991326))) (node (node (node (lf 13221666949) (lf 819754096549871668) (lf 13221666949) (lf 13221666949)) (node (lf 63225878470707) (lf 747687701855387684) (lf 63225878470707) (lf 63225878470707)) (lf 16443613413) (lf 12215148598)) (node (node (lf 10035244958226898321416) (lf 113262583201856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 66524816023605) (lf 1062942979138617386) (lf 66524816023605) (lf 66524816023605)) (lf 136355885498596) (lf 7084387473004291375120)) (node (node (lf 253977) (lf 8707601867903835865096) (lf 253977) (lf 253977)) (lf 105015642808479) (lf 70927023808577) (lf 105563317338136)) (node (node (lf 837765199679471754) (lf 8707655913298387664908) (lf 837765199679471754) (lf 837765199679471754)) (lf 16040714439) (lf 3490139) (lf 10604216350))) (node (node (node (lf 92919001391241) (lf 1144013269854945332) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 6936777502612443775012) (lf 33538661834789) (lf 33538661834789)) (lf 66527500509225) (lf 109962102538312)) (node (node (lf 5704687637) (lf 1117002667073142856) (lf 5704687637) (lf 5704687637)) (node (lf 4094124085) (lf 846774595070951474) (lf 4094124085) (lf 4094124085)) (lf 16577781943) (lf 1116971880478769168)) (node (node (lf 810740302977712260) (lf 8707709954294892953608) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115624304816) (lf 3473695) (lf 139648178307096)) (node (node (lf 59926672416805) (lf 846753704350023692) (lf 59926672416805) (lf 59926672416805)) (lf 102762974708232082422267924) (lf 3375485) (lf 11677319212))) (node (node (node (lf 79174300680324) (lf 9150449851752004452406) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025198314593337364) (lf 1044925282094219300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15906717924) (lf 139651063988348)) (node (node (lf 12282159251) (lf 1144027563506499662) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 8707746011679214305340) (lf 1564735) (lf 1564735)) (lf 16712122600) (lf 7600770210677578252312)) (node (node (lf 57727112241189) (lf 6936615359831718608908) (lf 57727112241189) (lf 57727112241189)) (lf 6912811079) (lf 3440961) (lf 783713204902936606)) (node (node (lf 25841409253391) (lf 8707709957593427836942) (lf 25841409253391) (lf 25841409253391)) (lf 5973286937) (lf 878304191582781456) (lf 622636)))) (node (node (node (node (lf 1597579) (lf 927837185985052718) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 7231970434992514236436) (lf 35737416605737) (lf 35737416605737)) (lf 1892515) (lf 13087604776)) (node (node (lf 6420178585566483398790) (lf 1116994970223018042) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220161190) (lf 8707655929791062081578) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9372022478413690945710) (lf 95667175669776)) (node (node (lf 1812111373) (lf 6493893499862860808200) (lf 1812111373) (lf 1812111373)) (lf 106115691372719) (lf 115457138711704186634616894) (lf 100065759117336)) (node (node (lf 128104984289445) (lf 7231871351402665394188) (lf 128104984289445) (lf 128104984289445)) (lf 59928551661581) (lf 3473749) (lf 9371846796239801221150))) (node (node (node (lf 10134610055) (lf 9371783757939645825076) (lf 10134610055) (lf 10134610055)) (node (lf 102816619585683) (lf 747687706687225892) (lf 102816619585683) (lf 102816619585683)) (lf 15369543845) (lf 878307492936286266)) (node (node (lf 9731956873) (lf 136352327729216) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023577) (lf 1071953475719856176) (lf 66524816023577) (lf 66524816023577)) (lf 2023543) (lf 837748703850086416)) (node (node (lf 204817) (lf 8560036922513145774088) (lf 204817) (lf 204817)) (lf 9371810785588751548590) (lf 3547567) (lf 10201169944)) (node (node (lf 26941055131685) (lf 7231925394598193938444) (lf 26941055131685) (lf 26941055131685)) (lf 130855776862350) (lf 3228003) (lf 11274649640))) (node (node (node (lf 2885804043) (lf 12080283700) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 846766893926121508) (lf 64324987412517) (lf 64324987412517)) (lf 136904835670185) (lf 113260637421646)) (node (node (lf 83572884127876) (lf 113258019799116) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389107771) (lf 1098981670956531768) (lf 8389107771) (lf 8389107771)) (lf 70926621122665) (lf 9150512881256066826256)) (node (node (lf 1026919682161262724) (lf 8781532959386884407304) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12953551024) (lf 3457327) (lf 9371702681051725103134)) (node (node (lf 33538124849165) (lf 882782501369053196) (lf 33538124849165) (lf 33538124849165)) (lf 729111) (lf 3473789) (lf 98961684070444))) (node (node (node (lf 9664831620) (lf 100063880249398) (lf 9664831620) (lf 9664831620)) (node (lf 134702322573461) (lf 8560054953404329705510) (lf 134702322573461) (lf 134702322573461)) (lf 15906717924) (lf 83572547584016)) (node (node (lf 31337759301641) (lf 16644014200) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356211759) (lf 8781695117560772362300) (lf 35738356211759) (lf 35738356211759)) (lf 8523833403) (lf 810731499300421656)) (node (node (lf 57728185999399) (lf 639588121490604044) (lf 57728185999399) (lf 57728185999399)) (lf 57729259987013) (lf 3408201) (lf 9150395795362336374814)) (node (node (lf 105015240155307) (lf 6936714443421567451156) (lf 105015240155307) (lf 105015240155307)) (lf 614427) (lf 13087408144) (lf 136347495596076)))) (node (node (node (node (lf 9463472261) (lf 9150512897748741242926) (lf 9463472261) (lf 9463472261)) (node (lf 97318524493969) (lf 882786899415564308) (lf 97318524493969) (lf 97318524493969)) (lf 1990851) (lf 1335340)) (node (node (lf 1187857) (lf 1116994970491748410) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 1062942977796014122) (lf 31339772813337) (lf 31339772813337)) (lf 2007157) (lf 98965710602256)) (node (node (lf 1279055281267048460) (lf 8707529810309797806088) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 140200686117039) (lf 140204310388927) (lf 837753098675372056)) (node (node (lf 1044931881915957412) (lf 6494019602851450667020) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12249124496039062568972) (lf 3408215) (lf 1144001175227039774))) (node (node (node (lf 13356032135) (lf 864790092823658548) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 8560054952304818077732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257863) (lf 1144016570873266234)) (node (node (lf 11879456905) (lf 13422395464) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559979) (lf 9003074054247129382960) (lf 105016045559979) (lf 105016045559979)) (lf 16712130803) (lf 7600923328666862616592)) (node (node (lf 1351843) (lf 8560054936911655288840) (lf 1351843) (lf 1351843)) (lf 4362592305) (lf 3375389) (lf 113259898847256)) (node (node (lf 33538124898341) (lf 1044912086343680012) (lf 33538124898341) (lf 33538124898341)) (lf 13826064528) (lf 3482023) (lf 105564391079976))) (node (node (node (lf 93468018966667) (lf 139650057355316) (lf 93468018966667) (lf 93468018966667)) (node (lf 64325524332597) (lf 1098968476816965668) (lf 64325524332597) (lf 64325524332597)) (lf 1117020816129196200) (lf 1597524)) (node (node (lf 1237015) (lf 1015884) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1098986069003108408) (lf 4094074925) (lf 4094074925)) (lf 113643749955258445950943320) (lf 9664692240)) (node (node (lf 8486322024707362447522) (lf 1062924287440945160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 46734412161093) (lf 3424567) (lf 86866519228446)) (node (node (lf 90673421238059478307651596) (lf 1062926486464200716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 2023623) (lf 3383707) (lf 12214255660))) (node (node (node (lf 43433863553039) (lf 12214829110) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 846767993437749286) (lf 134702322458773) (lf 134702322458773)) (lf 69826438291535) (lf 711647911062257680)) (node (node (lf 84628054252196339615170568) (lf 846754800841752590) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576148511) (lf 9003074060844199149628) (lf 34638576148511) (lf 34638576148511)) (lf 70926889558125) (lf 1143997876691894296)) (node (node (lf 31338833158153) (lf 666609719254876172) (lf 31338833158153) (lf 31338833158153)) (lf 12101532535098123534404) (lf 3375437) (lf 9371765731446508404766)) (node (node (lf 131404458762415) (lf 765693304271880212) (lf 131404458762415) (lf 131404458762415)) (lf 1040479) (lf 878307490654584856) (lf 98967723868206))))))
set_option maxRecDepth 524288 in
private def p17605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ba046c08d012200725e0c04f02152efe26085208b7b013c084449d8472127221bc4bd0b790dae21b836a8af70a042bd8286977b0f8c0844b3986be2ce41e54b7b96f60f325bacb750bc92eee02c80709773033425383cc976f0cb4291454f8b1e153a5d5c3df09dd2e4e1fb839e9707178459e85b096eb163c1d54b3784e20a521c2c38504672cdc1e440ef81de08ca5b0c36d075100960128368874f2d841d3471986be0f2c1cc85df8b0a165a2e9c0f9128d156e2ad87188b930d7c5ba83ca8b7f12e42dec4f30a2d08ce11980c4896b2dbc1e444b1896a102c25845b9966e0e02202c59d0b21000600084048b6b13dc28b45b189ea0b5c28445af871e0e9a2d6c231052915ce1358baa842f085c5c941ab842e2e0a09ec13d03550f3e1e083ce87530ff41d443cd87820f321e4c3c107910f461e083d08a2f0ffc28b41238802048a28cc3ff0a3114561ff85148a3b0ffc28e43ad87fa0eb21d3c3fd074d0eae1fe83aa8adb15cc2b645a98b6a16a22cfc5b50b3d151e2da85468b0b16fc2c245558b7e155229cc5bf0a7116862e485a08b47174c2d145818ba616022d3c5df0b4d15962ef85648ac716f42b144058b7210121fdc5b107f516ae2d683fa8b5316bc1fd45a78b520fea2d1c5ab07f50f762d183dc8b4b169c1ee45a18b420f722cfc5a507b915f62cf83dc872315f41c8451b87fe146a1e9c4bb07a508ee0a2823a88f3050423c4157827e055a0aac13f02a90d9e1ad836682a304fc0a84153827e054a0a7c13f029d058e0a0816282cb05040b241af828606ba0b0c14102c1057e0a0815e82bb05040ae436986b60da21b9c35d06e506c60a181b0836b050c0da41b3828606ca121c145048508f60a2823c847f051411f4bb581d604225d9c4c709390dc61b883e49647022c194812a8997132c5914bb187c604125d7c49f09d92eb6082810b07c60104276844d07092eae132826d14ad2cee2538b3a975301445d3c0e70211161e2ec85b50b0d2cee1e082e116752e962cc85d8974710b422e410781d6041a59dc509019e2cea5bacb3706fd2d7e5b784e287e30fc45ba45d18b8a137a2c9c4b90a5613cc1f484a109c217142e985930ba22d7a5abc6fd01961fd22b7c56f06912ac609f8b56868f0d1c55845798b9215e22a4c5730a912cae27b83ff060212f428b45679656159a5d0c4c509dd2e7e27b83010e612e761988b0e973716242ba43cb87820f2a5cbc44f0fd52c261af8b088b6704fc1414535898213aa142c283172e0a12000c0010b6614d25c4c32717112e660c58930972f00b40a94b9587c2040a2ccc5b50b3116262ef85889727086c3474b91803e01b25c7c13b0d1d119e0a1846685230f5c1ea8290971b0f041f480cf094a0f325c5c3e309d52e261188b1e970f13042914b85865a112a5c1c2110f9d2e0607381270212041404380d116d9155e0ac829083e707cc2f285bf0aad2dfe2708297852e17425bec3f10782032c25083cd16f72dbc2704b758782032c5ba42978ba6171214ac29507c60a5a5bcc5470b6a1762168c4f509460b442844b7787822dd625083cc96e70c9c587409b8766026a5b8c05102112dbe22885c496db012c022801c96d712e4597455d8aba2da62e9856696cf0f041af83c896cb13cc5a0455b8bbe156a242c48516c516762ef859d07b92d8e26384cb084515c62b9857096c317942c7c5bf0b1d1c6625d82a10e312d7e1e084a10a12046c1e64b5d87c604a2398c22d0e612d6e196812896b313142754b57885a05425aac3e316a70c4c09445518ae615425a8c127016e04222afc5c90abd2d3e19685288477030c11d4489890a12242114b4d895612b42114b4b84620b0a166c4f5059a1422598c31916612d260438126968f2cac2c9446788ce06ca2eec5df0bb92c7616e8b1c968b13140788b4384620a6217cc3ff097a0be428b4b4187fe12f41858516967f12f417c8b2e967b174c2e84b3b8baa2cd41e645958b2a14242e485d496730e1459bc5930ba615da59ac5c90b292cce1928b3181e204a2597c3ff09e614b458e8517165b1744595c5d30bc12ca62608b27862a148a592c0e702092c8e21d8520964303ac08245418ba6150258fc0eb099a0a6258ec52d163713cc284444b81ce04a2224c44b08920f92587c4cd0a4516de217847680ef016c2db407380e6001403b4241828a030c13b82408b9b10a422e4453805e114a29ec125012d14de29b853c86d70d6c1b5403f807e0f922e0c43b08b911e601c8160888b04fc23c403b86ba00ec1da844506e510460c6813f03ea10440a9840708122c3a208c003000a058420881b28aa717042e685529633119c2394b0f82c200340d94241893209022dbc1f7035d153609f8031086e054a299c5330b6e101223cc23b047a001c205815688eb11d420484788a97177c2a5409d87ba15342e485a08137026c006809c95bf2b7c26e8b0e90df135c27f88f68b8f068c0ce842d08b115ee24c8429095d15be2e385c90add11862df857a88bf1184203845e905b11a4248445386b610cc1b544518ba6164a201c453080611422a1c5950b92150a24ac38f0735124e24a841109251cc608782cf05751c66116828e87a70fc415584e0855b0f041e983cc854b0ab4152886f053e20f2156c7310e320a7438742a5855a0a94416423f818608fa58bc02700dd) (ReplayFast.packedGroup 6 0xf60ae815f007a11222e9c91f0ba52dde1f48b76991311b43fe4c878e920d7c39a4b0f86362c3a58acb97162932162048419095d31d625d8c74923f03ec07e891e990713d4279889c9423102c20c846e8ba7174c5084bd188022f42640c05b00e108d6227835f046931fe18a852498fb12c450947478e8e1c425e4cc7905aa069c5e44c7989ea31e263dc31506a12b865708aa897932f2415e45b5860a16d263cc2d50a7531de2368069073931d625c8880978f12ec5e34c738942128c42b4c71827e0a02149c317052531be0d382bc98db31b415582b3105531b638682a10e2d31ae16d84a30a112ffe0018005012d12de25b8bfe8433085c10c87b6978b2f142854c6988da226a633c05b00392bb6525843f152d20fe41f84a3094220e241fc83f094a22d2570ca9f09b62ab225ac35d07c908d61f484b4818b08d407280c489cb05140a0829a80ab2bb450a83c715c1007e019801f00a90dfe1e085a2846708cc1bf44b5896a13925e8c11117a1185607585bc8c27184c30a801c809303a4024810298cb11b43b14c6381e20cbc09644e38552138a59cc3e7167130ee1328c3a887f06dc21f4c5d8a5e317217cc4f305f1082601e8208926f11a449b4bb987d62ee203bc14300ed2d4e0738b52879f09fc1e74c5d89ee0bd462ac4b90a2d2dfe25c8b7f16352ba61ae84c107c918ae3158ae904be09a452e4ae995aa2bfc1318a6694e32c1c335462b95d229c412d8afe8c53315431484a10c55315625284a30cc52e2e027845c8b2b129c2ca83cc960f1944236862095bf178459e8b1a8a33317428c83bd081a105422c841f095e0d6c33486510c9a19ac32f835f09422b7c583451998aa002c00d8415081a146462e83bd08ba088c0278bc106ae042406d827d1715146662a841f081a13bc27883e309660414084827d0a323172630c4c109dd317e5d2850e98bb04c42fb410182020f92247c48f076d316e0ca815298b319b462bc4810c493156097860687c30f840844c53828e30940ec8c30924b152408f45cb899a172a490c35d098a172e07583e48673172c29041859242249419c8a5b030a24b219cc92514910be629682f886570cac291415b8672056c14d4c51832e054a625c1af036200146254c4f80b6119a626c00900e9312e20481529893016c0d74c478882057a231c42d0332008c0a941638326110401a8162827b118c09e4c4591f6120447440ef81a203ba621c03902b931060108054987f00d40b04c3d8ce604bc33e4c3b84ba09845344c1b82621d92503cc1b140e099c5264c1b84a2093c4fa455d853e1572601c31d1805146605f8356888f120428c429384420d32104c3e30a42148c223820905260592092c12506a92eee00f80b11775172e232846e8b7f14ac2df442f87ce172a213c427085e13a2271c4bb089e138a4a2c9ab148e076c55c493783f606ca499c92514b628cc0ba892c924b24940b5817f126d24964a2816d15012486492817d02e606244904925924a060c0b78932924b306c4924c3988d22fa261bc69700ce20625cbc7b7172e1fe261ac2871867030c1214c25986630944d181c3131530960e48c249867272453381c1154930c661881c503ae2902618c9a7037e263a617c0050026035a616caab037e29ba615c9bb09ba273a614c43502a1309e03580650d6130960ed8a3c984700a40a74c2183f6307e23481b0983b0134023801c983705e45164c198026036a60bc4a516bd305601380da982701ac08f45b5897216d2047c093011e0072608c41508361242607c40909213036001806e981711240b24c0986120e9e240836d071e0e9c28e4c0789ea14222e4c0590131121629184850a4915de1b685c906fe15dc2c0811909290f861f0838c81db03b4094428f84a60a3a602c31302550b3e27082970a1d09be5c680cf059e08b41374567973e159c59543ab871e0eaa601c08b0255300660186e096bb0c845ae8c00980714ac36f4c018642148a5ffc47b0a412f9e097877896bf0fa45af83cc8bbf15b42d245618ac20db42cf440586da10121d6c085075a048a2e5c35f0bbd15661e6826f8ab209ba29dc46d0a150b4625182d08a6f06dc0e781cb154910fe0df81c315710f3e016837b886a055a1bcc7ff1066069c3ec40ff87820de42c8859b08a2167429b85c501fe0dec271437987820ab41e7837901fe14ec29b859d0b962f9a1bcc37906fa16742e184e2870f0e1c1f2443d887e10f41f24bfd897212ec35641358e1e04d43bb4bfb86be0f2a5fccba516352fde25c84bb0e3904d609a86a097eb2cd42ea850c97e711b457f4bf186be2dba5f7c3e909422dea2acc5990ab11d1e25284a30e8d0b465bf82d08abb03841168301097a2e7c2ae828e81bb151c2b540d981ba001c06c4bed8942138238cc44102c908e611c8231096514ce1f38718872314cc1c8454f89e62cea1d6c54f07592fae27b83030a2d2fa602d81b297cf0ddc2714be5863e122c2934be38052055a5f0c21d069d2f7e22b84ee97bb121c241842297b7033c2e44bd9803a2f5e047812686e70dcc1f24bd586be2c2a2efc3c90bbe0e825b7c4950bbe0f2226fc3c916de137a5e9c5a70afd2f4627a85a6979f038c5b28bcd897a16842f1443388660d9a5e5c2bb179315b42ed4bc7854213825e2c3f507392f0e1c785a6805700ac1b4409186da)) (q (ReplayFast.packedGroup 6 0x2de65bc811e97a70fb42508bf08fbf21d43ef806b10ea31ac440886d10fe13cc65e83ff077a21ec1dd887307822f4c43c4cbf84420d5265ec10d021e218e3be8b5310c531ae6358cbd16ba21b221ec429087a117265eccbd02761a9a65ecc6b01ce2d6c431810f10fe13d443a83bb10f20e3c1fe80e7077a21ec439812706fe0db403c858b075131ae3be8c6b026621b2635c77d10fe21ec43a8cbd1056033c2538c6b10c62ca463f887d08f604c435383bd077621cc2d7887898d70f0409886a7077a0eec439887918d602c265ec87510f60f0443f877d021a1004647886309ea04c435383bd07761f7c439887900d62f4e1af838f17a61252647c2e518f531ce06f810498d70e3c5e8859089d310ac2744bad880e10ec25984e896d70c0c24084f70a392c4e1d9849284e709cc11d4b0d828a050414a496192c22c4c1be8b0c967312941b547ab89422daa03ec4c5174213ac214807c8ee7014c084457981ca0344082455b97622ef4063804116710b0e1af83e70bc2178c22885790162031c5d6428384620c3c2d6828305850f5e3d5877285a313d415784bb18d60b442e783d70ab52d16099876292d304cc34048db894e236a3bcc7ab0eed1dce3b987788f571eac3d984a70f511eae25184a50f55242e05280a312151dce25087729167326446e483f839228e241ec83f117a22cc253883c922f245c0548968948f31cc47b885b094e23c2192c325168928f65b98c1f0a4110fe51e8537087e2a5251eca4714ce06f451e4af9894216c45d28b769583019406e4a4d800e090a26dc4db09ba136457c44db9606136c57d457382fe05d451844e589ca15cc647426984d22932129c2531289095e12b824d04c6293a12bca5704ae2b0265dc19715612dd61af83848b7713bc21485348077130407383e5177e00ec09345638ac616ea28ac48100fe2dd428a4cb9898a0a6265bc46d0fe932d6172831117c10a0e1418411069931be172830f04620b0c2d681f5069930c6172835097972c845da802101b52d0e2368a18959b0b8c553c46d13910eb61b683ac94d3161c2864a5388da01ac23a89de848303ac2628b59164213bc5da8241070e10a421e829b03261172505c10f05a631ba15dc4f505aa31ba136c4f505ae043c15d409d88020db4042809d074d09ae2628b4284cf13d45e5850884ab2c0453581c3154d06d60d9831103690946128825504ce09a41278a0a84a309b41288a6904b2293a128c25104d6294a136c9f313ee094c4fc426784aa282412b8a1a84ab09b41338255159930966128c3103ba071c4c14cb38a5a11fa658c5910161321e0638b2081bb037408f4b5181ce2d42604c0e90112049a506ca0d04c209545634a0d942a09245064bfb802e002c038421b8d2e086c4094b5f801e004c04c40498006003c06d8048924b24942cd4ac589762d7a52fc1a5033e00d40b24155804610b40aa4a4580ba06ba17fc7bd089e2102091c4990479044608880e305fe048a414c0050131072e0e58828928b25145298acd04b62b124a2c94514d2092456b4945848e093c52f4173948a296c0b98a2e83972fec4a281cb039a27224a2cbfb135e075c4a24bfb83b2076c0e789aa90532fec414898503ba2512414c1d310512fee525898f03a2299a1b9c44906e527d6643873c87e7039c093430789760aa4183409d87f20fcc04e8122825b039c09644e5941e284c13489f4899f0f5459741918532133c084834d006a06440b044e381d6131427244c987da138a24ec4c9093902c61f38bfa803f02c400f40ff87de03fa5edc4bd18112f3e1f38bda93170ffc5e7438587ce0e1240fc4f50a1909d613a807d893212ca03dc07d00f6207a414c1d513151c4e283825f0a1511fe279850a810320a438582a10e250006040847f0001134622184d0990300a46404caf88da0e72638c14518e1149e266831b0a4d329e65385e0995b09f40854cab85be304a060c0cb0799018603080c0995304bc3974ca796d20af2106c703041a1bf2652c0c717611186016814e818b034406240c1818201e41d4438382660e0c45c43db818e2f021c1c133115604cc200838309be0f0425083e9077a0f6c1af886d0792038c25d85910b3a0db41dd88ae87b704cc4534383994604cc075861507b60fb426f84a106be1efc1e4844f0b2e042423080410705137e09988b087b7328c09980eb16e2229a1c1c3ed09be0f6c1c1438186da0e02651c12f02661cba2abc0eb16e10c1e07183070aad2f1e2518bc6994316441e44c9f81c616725a3c5bf168e2dda64ec22306992fb61f48bec9937012c08546db8942138414b82cc8d971b6c365835f0da1013602685a981a6042a2b5c4a10599056e0ad8298843316a42b54217842e08643434bc588da1f7a2d7c35f0b5e02422edc5450a9216142ed8bc4993322fc22787c0875f0ebc1f245af8b5e323264bc35f191b0fa41e442cf89760b3a26fc3e909bd31ce6468c7310b920a615982ab10513256066859489c312ec15384e099270e3c1bf4c91894214225e4c4f5179116be2c7859687b30e3c2c485a707b216ba647cad704ce297a503ca0714ae2b0412a8a0e991b31cc25288f296f7105420f84d109691166206841508b1123e20a835d0836123a1b5c3e916f500c6018836a99170e3c1b68c358b4216aa417c2b3055620ba48fcc350505) (ReplayFast.packedGroup 6 0x145417c85e106fe197a43fc4f709ea19ba40ec0e715d1202e0708bcd165512d6005801b164206ac06d4155833205521eec4c501e212d21c8c02d04f2053a13ac43504e90dbe016815286430db41b7839085870c74410831d104a0f044058321063a0f74161882709ee0ffc34b881510320ee408782d7186e20741c785a70a7e04dc08f87030d4f031c59245af87fa0e3c2d385ae85870c7419082c3104d0c6624f855a858721fc40583dd063a0b0c34b8319104614ac4124319904a043c40c81370e06039c2ad8109093e01045ba42c387ba0c64353831d104a0c741ee869710162cac43f82ef058615d441142c38bc22cf42d88819026e127c161870290ff0c74410480b86260c74405482980b230342e445b381b6000c414438186da0d7c1c7838117360ea22bec585073515d629585bf09422e0a1eec5b306320c7419083bb0e2e0384413881d07fe12f441083bd07820fac065881510321014058406187fa0db41e0835f0afa16741ee85810aea163c03045b3863a2d4438142858b660a1238cc719141e03f448e471981f603e44a141a5833a1c640d2487981ce16f23aec5e50b1e024233dc08d024d16e60b58ab28a830d7c4eb432f865e112a29ccbcb046e32e2096c333011604b2215c43306ce10ac27842838fd60a0c29c85410fd204ec2a087e902661d8c5d4868e8a832d4c3b183bd0ecd14e63f58283034614e41de87e50d1e1fec08782d702621d8c5ae80e716621ff438b8b2b0bc2150408280c70fde019c08f45af8afe0e722a2c38b09e114e63f583bd171e1fa2293c0e70252049c045833687df1d7429a42cf87d2128416742838fd61bf41de887e83570b9414140618702010403041a38356068c29587fa8347068c3fe41e987de16e41e541ab8a4e1fe40d581e90b5e1fa20f4c1ab16621fec27987ef0e2e07a437e81370d1e0eec1de8c030fe61fac5ed87ce83d306ac59887fb0e2e12f43f784f316a2039c5a9844b0d1e049c08281090fca0bbc18e806700f2031c020810f05ae1f3c08f80af8a7e15142b285dd0a720af428e81e9015d149e3fc85270ec5171e24f8b6e8a4f1fbc0d583ff026204343478527077a0eec3fd84f30fea1fac3f983c106be0f9c2ad838f0b4e127c650452783560ffc1de83bb0ff613cc3fa8b570fd61fcc1e085268b5f14b43fd4527871e169c65841a38a2206ac0d188790fd10dce2ce8591192d068e1b9851103560ef43f787eb0fea0d7c2d786fd0346117c2658223009e16f410485c683470ef431085270a2206ac56e8b970446013c2de8209034518860178025021516be5ae88808a4f19ec2d785270c421bf450bc2ab0e2d18865ae87630b5e149c38b82a90a421edc1f187730b7a18841df45af8b5e19ee28881ab0ff116be23d867b09b20dcc3f983bd0fde1fac2d787f48cf72d743b1862187761d9a1b9cb5d17e106ae3f7867b0ffa06ac1dc87e903561fec16e86210c3e14d426084ef08521fac1b982ed0fb22efc5ee849908661fd41af80cf15a22b2450b8249079e298a1b9c1ab0c42187c29a84c109de10a4255834797ba2efa0d5c1ab0fe9089601f837283571fcc29a84c109de10a4226849f0fd208cc3f5845708aa1edc30f8621170e2efc5a284ab09121f3c11281ab068e2dcc38b8c4702b20a8c53c43478fd21fec16e82e9068d2d16259841909220ccc5a2423387ce0d7c1b682328cf72f6433d87fd16ba1d745f8c7670ec5207e098868c8ecf04c4347475d98c22efc5c3831f099613042dd83bd077611742488223178210641ab827d096519ee5ec849f0ffa13045948b5d177e13bc21d84290dfa19ec09787608cf70fac0608b350baa04dc33d83bd08ba088c1ab82c9025e1d9c3ae875f18ca207a33dc12f0cf52f6629a87fc967707e45224569973e033c2b48b3501610c5e1888354850f0c5c61f41ad835a0b1a121cc3304860a1c0038c50965f016458b426f894a0a8413740f38022006c07984b482fb2a040be8a7894f70f9c1e649ed8ae624d237cc6f9025e1d720f7ca7b13da07bc54a402f805e0da2440c12f0ec521fe09b868e90f712ec43d487d826e1b6243dc0cf182d21e63fd85310ff121d605e807290e7008c62d486d80d61b32431c06500d619d2415c06500d61b3a023c0e7009a1dcc0848105077e011c0688bd88b13162405845cd8116318a2c6c4c517421734275406186da0e3c03084948523162c2c684510abe0a441e64805871e31da194c329089514ee171853a8797032c1e5471790ea145438b887b019621fc35383bd10e60eec43c838f178a14ca2c4c5910b1202422c3c5870a151df6006806e8d4f145438b81370d4d18be2608bb68a2b21ec635888110fe13cc28a852d0c5e20ac16c8b3b094e0f540998b2f0efa1f7e177844a8c5f145431786310fbe1a9c5c081330ef91f7e09d851590ea1454439886310fa21fc3ef86a700ce21ec2508bf08a2b21b443a8c6b10c621f463a888110fe14ac3ef86a709e60ee443c838f0a2a2014098877d063a112a431c7df0d4e31ac440886d10fe13cc65e83ff10f60f0443a8067194a21cc1dc8879071e0fec2a48cc1018e047c09882d710c533060858bb1071613ba652c7df0d4e21d4033887b10fe156c24f8bf1978a10ba2adc4f109d611342ad4b7586be0f9c03383c9085e2dd42cd8503089a15242778ca5023d))) (q (q (ReplayFast.packedGroup 6 0xa6a1bdc0cf124a2e320e0c02d193503e60e080f901f624f20e0c91b01fa27fa04bc0970381099608784f7034e0c0c6538bea8047008c231837b09e1096613289ff1542096454c426584ca28041258a9a84cb099412689fc8383070431481db107d18a64c281c3133d14a6506852913f500160028c188c2f10d45f14611831e2ac2306c023029d182638b83010ae911062208c3f1769064607585ad04620642303c4f315be315224dcb6904d9048e11e8123093613aa2d9cb5f0b65013e30a804f0b7a088c5e080e901ca069401680db04f20d5a302cc1d0215040e07381028bfb0b0c22541c1812e292c54b81c1135d17ee112829a8bf30c4c618453d885a065c22e403787ca00dc29e445b885a065c22d458787ee0fe42c3839c8bdb1eb4097874a8bd71d1409787a68b7704bc3ba45b98eea04bc38644ff92a6255427f894e8b2710d452f458181be16f2294ca610496295210cc38f04321cc228dc0cf01921cb228ccc3d026e04c437442b382621b0a066c2b3019a129450944e589ca2d62274c4c10b75139621484ee894704cc3d6448f96da040a23ec10f16f216c222cc1330f5d0f6609c86f287970c8c1354203840629121d4c4f5021e086415e43a7917622e429588b687130e2401242638a5e098a0cfc19f02d21eda1b9c0cb10ad073e25384a30fed07363ed84a10fad07260dc89c8836f06dc0e4899f038e26aa0e4c1dd03922a520dbc9af152e071455c4097812e07340ea81bb1481025e04b898f036e269a04bc1bd039e260a008c011002e025a1b3c3e716cd0d6e06380b0868b23e4131c52d11ed097e2988bee84af139412f8c3b13ee098c50d425384a6095c4a2426981d60a6a007c00f0026025a129c25304d1097e2728c3b04b6097c4fc433f86ce10cc274432d8942325a168c53105a10a1e1f583ca830f133451e40c187d603020bec48f00a905ee1dd8054800311f4000417387fa0f620b1c44103260a1c0b1417189861104277416982f605a40b9817102ee29220bdc18702fa05ec0c08a7c830f28bc5168187146505a60b4816f0b71026625188da80ab015404c83a8856f0fa41e083fd06da0dca04cc51900ab0e9c31d861116660264308851b056e01545ae832d0c1204dc2fc432d8cda1c5c32f86070556164a02ac2b700aa146c30642b780aa195404c86110a3617ac1f183bd164630445a78c590c8a134c005841f0036103418984af01ae0adc314832d15d617f415085fa865b18a457580fb14490ade269845905ca327436d8a2102362bda02ac0990a360adc19685ed09a60d6c005841f0036103406b8581095e0152196c6110bd60f8c20d8415081a0cb4294812b092211bc1008a71067e0cf41a28aba867f2ad419f8ada8bdb14c4297866e8bd718445ad85ea856f0adc15385fc8bd702642698b7a8b0304e4302451b8c22026426980e70b02146c3088b850b030e9c31d451b96662dea246c48105f6146a1eecbb707c62d6a14bc4a10a6212e414b8b1c822f02442c58581071e0ff41af858906fe045c1cd40998132184428c83a98266191216dc2db103902661ee83a902760e9c2f78099027217aa1eec3a90bee0f741d3863b16a604dc30343dd8be60e9c31b80990bd90ea633483a9074e0f7424686490c5e18da246cb5d0cd90f761d3865508361054288848d0ca20f74591863a87bb315c312863b07ba0ef4318835b061219345ed84f30c8e0c4c331835f16090ea633483a70caa106c20a864b0a2212341ee863b1646315c3188625075221e443f82a30c2d21fe008841507ba059443c887f0c2d192e1d3866d0c76192c334487f82b22a12325cb230c950cae260832a862f088418b464b898230445a743fb85ba32ca04cc01700220fcc1948098874f0fec1d386688b570e3c44043a7874e0fec32a85ab0c96181c335852b0cda2d7409786108c97184c335865f0ca218441c781311102192c32645ab874e19541fe810f10fe19ac27a865f0cca0f0457c85b1018e173c59085dd0b4e1c5c1c78b2b0b5619b243fc6070cd6182c32f45ab96ba16aa309cb5d1662184a36dc64d089e185a332c65f094219aa325c3bd0bed18b614b856a8b9712842e843a7874e0ef42e54297852e2fb2311c13b0db1172e3118644874f0fec32283a706ba193433483ed0752172c33587170cbe14c436d43a98272181a1d3c3fb0c8a1954326891d0cda19a409c860718ba17942c784b905ea13dc1b680e716f619441c783a70752189403c8c628c4704ec2fb461381ce2dea307c08b07e518362f685f28c17032c57c45ed826e17fa2e8c509167a17421a7c31f069d14566298c2484d3251428a826904ad14564a2825f04ad0fee28a83fb0c8916ae28c860c87f70fec2d585190c2116ae00b80110896039c5d3831d024e02dc04c43fb8a2a195450786450ca2181c1fd860f16ba0f7443f86650c5a04dc36c83bd1806192c5ed862287f719441e08655141e181c1c783fd0016006c00b801107f6184c08780cb09ea16ac59a8137016217b41de860a87f7195428a86450ca2181c5ae887f07820e3c1fe810f07f616ac2a48b350cd6032c058810f05ae304c1414a0f8a2a146409785fe8a2b145448ec1330c2122061e0835f07ce2f442bf8591073213fc1e445158272195428a8606903b129c59f4515903a21fc49083fd021e19b4328838f0cd6) (ReplayFast.packedGroup 6 0xeec1ca810f05ea02d400f871710a20e1c424401f82f62e040a0801f07e50e5631c871717020b6c419439182660e443d8831187760c421c8c1330f620cec293431181ce13142718b2117962ea406185fa84d705a413581390e9a04cc09c84f30a5a1c8408782f50de21cdc1dd83110e7e1c5c1c3c0750bc20be2191c39507f50c461dd85cd0e7e1c0c39b829d888e01d42f0426b843e07ce09c874e833f0d7c4664169843e04cc1888169098a2ccc0758b210c2a09ac5b880c705de0c8c3d782dd0f6214b405a87750f2608c41f3829b053211045d74169862204cc0b4819f11f61ebc0bd833b07760fcc43c84931886007c38b87cb104a23a442e815909020b641768a8e833f05a40998b230f5d05a6188813302d2067c0f94291826607ce38b879905f2178459e8c6507f5067e279852d02f60eec59183f3089621e403c8c4305de007c05a87bd10a21c5c3ff81590902111c10881f2816b14b416e84a7099e153a00fc87917022ea45d3840f082e04fc0a1841d016a007c237845d012e067a0b4c31102660e1c3d8817b07760fcc225887900f2310c17781690e2e23843e6882710be23ac14e8159019e129c1c78291077a2d84466416990f22e045d48ba7081e105c09f861b016a11740b4438782660da659187b0862304cc09c831106c32ccc3784311826604e43a6874f0de20eec59184f30e2e1c0c39b873f17b60ef4399429997f20f32149c4c501d601f414c421f843e0c4414984a306630cc4225429386d20a4c10f836085270a4c188821f07760ef45a887ad113223dc46e88e70b5623221b1c4fd07310a4e1b1821f06d20a4c3fc88f7104622640878bc911b90da6188821f170a128a1b1c311043e128c096836182761b72189c35f0f290a4e149886505ee2032188c21f02721d2a149c2f305e2201a10fc29302760c44260821f0a4211ec4b483bb077a04cc3ba87990f421e4c168c0cf0b11087e188833b043e25a2163c413058d09de24580550911087e26084ef09d214d45c383bd07761484265855f08ba2ed4085810905a209dc13f8209033a087c19a882d05890c4626080e700760f941c38baa85970b2c16e889a85270a4c183c139027619da149c2930c5e0eec1de8bbf08f604e4390873f0e661d3439b84f5022d0b4613e8534858f10642484293852604e409986ec852704cc2608139077a14d427783bb0dd6127c22682330ddd06b6199844a81232f5c049801c8107000404188b1035a208414982c70c4623c445888f50a5e12e441083bb11b22394331848d0bca163c04883bd118d0b1e47888b10c46039c5ad889511e60bcc32f865b173a1c5c1688b8110ad0a4e45881330f4d06b600088b1010606b43d3860f0c4506b600084de8107000445881390e89000647985eb000206b4594829316a61e9c47a84f302621b6418b88d9077a020a149c1ad0bd611e400041ad835a0a4c16388f30c6e17ac0008b5311b232dc3d388f510ae073c38b42c78526000417285eb16a60d441ab83110b7a17ac31b804b077a0eec11180bf06d2117c331849312c2231a149c5eb000206b464783150a460d5463f84c7046f2ec4002823f126e0b1a0d6c8d90bd600040c884b1096a2c845da802101b608dc075830f052a11240d686d900ce00140378b5308ea0c3409889dd07ae1ea20d6c30f052a2ed459081910962127458685570c2a188422f8c3f052611d41c88439035a108a0b9c1a7041e267a057c49b0bc1000644a810f0bd6000407388d911e60b5c27a8b5d166223d438b8301097a19542258b25174e1b6416180c70082019c093811f00f202ba025c04b0b5100062de85eb060e19243d383bd0001020e1dd864c8003231c44a88f30a22320c46c8313048218841dd871711ca23641c788f30cba196423a87f5196e01ac1ce857f0a9605cc5e8811107860f14481808306c60d84000431391e60b5c28888f10c6e16d42f08b3d196e142a183c5bd06260c1c47a43ad81c60eb2183c5eb0f4e208420083bd07de013c46388f1161e1f1c22f83ed007a0eec38b844f02b20c1c47280e3097624042b04313862616f62de86d8862718c447a412980061df2092c3130252301405c81248cc723d433188e4861b32dc479409d861a0272337c31506a919b618e80950255198e24088208cab13d45ae8b3107760ef4601864d11e9192e2608be48bd71d142f588f311b2192c43e84f316620eec1de8c030c9b1c5c47288c717b62082325cb5d11e9109e2608339884e0ce2324c10d021e1e02323c2d7021e2b0415d463b858604aa31bc8f311e214ac47a419198de0b9418781908c630c7c65f44e389c624845c045bd82621e9a2afc051171514e6216843509d914de1db805488f30c3c135c0eb04d614e2103c20708f10a3e147853714ca07744c6453783b2076c4e3450788da22ca147c9d914da075c57a41cf89e612f4071830b168217842f18b3d0abe141c2858713051d037e06f85bd0f9507360e781cc82df05bc53f443f929205e454341d3800e30520e8c43f03a214dc0dc81d3148114de52581c71471074621f853703b22bb20e4c0090032035c63841bd802a31320dbc3fd071e043c27b85a680eb0ff46494013836e004c03a81bb039101d60098aa503a2269a009c1d303aa06f44d140078026001c03a41eb83d629d2314c0cf171a150c655416382c6)) (q (ReplayFast.packedGroup 6 0xfa4250829881db08ac05a80ed025a07cc3b78627100618945c041f381da04b405a87af01120bec026852f0456039c1dd844b1812049c02a807903e62ccc1068bb517522e04020864f0ca6195c1888660841b216441a8855069221320f9c3bb01121444115804d06760cdc0f98879018a310c16587fb082e107432986570c6618640de832283e712e42978855109a0bf41de8844825b02d416d40ed84d602d6026808904020b740418243067a1eaa044c133011203b43d78b51016903b609d80890dbd02d613580898266013429883c3027608ac04480b501da04b419781f3042d04b616e804d0a6208340968717054e0b3c6328798841b01343408b85059a1c5a076c089078604e4026813b01da19dc2e686f081db19dc3788b23073902d6044804d0a620f0c250813b01da083415780eb0576185405a88e1046a1d5a106c20d04be183c3bf82d90f0d097e1b4820d8d0a1ab45fe8329054e0e5435c40ed81120f0c09c813b0cf2097c59185cd064d0226026853107860224076820d05e62e7410bc2170f050bce1e1808901da083409c8b9d0de10836026820d05e61c5c25d82a7072a1e0a179c04d0e2e14c425084bb054e1a9c1b542cd89760a9c1ca86b2841b04e41ce804c81db02241e18139027608ac0768361170a07ce5c4877481db0b7409c804d0a6212840768b8503e61c5c25d82a7041a0dac0638bc10eaa08443b5420d8a6212841f483a505ee1daa0f9c04d02720b740768b850d0103b625083e90e2e083429883a505ee1c0a044c04d0a6204ec1e181f3011203b415d80b5042e1e1a05ac04d078608ac1dd8055016a17642cc8c8716ed02d6026853109420b3405a863f17010aee35c8217990e2be2076c1f3078604e402687070e4e043c1c882f30b9e159415d86fe81130b74026853109420fa4115833b064e085c19b808909760a9c1d2836b072a0d7406387870c7e190407682f881131ab43bf88310c6a0fcc0768088874b0a9c1d241f3809a14c41e184a102760fa411582af03e60f1427085c508a2238419686e1056b0ef446642af8786013429884a102760a241e58b3301d61a1415788e1046b0ad411a8b710f2d0f2e599825e878b1ab43bf88310c6a0fcc0628088874b15bc270439d8e421c5c16cc4bb05b10c9e026813917ee1c7439382d9854e0e5212fc1390de908ae099825f04550abe3ab86150efd097e02682af040214bc25c8387010508ae1158201074a0cec12282e70962013416c82af15ad08ae100804d073a0e9415782d904be020c1f480cf171a1564228822b0b8a1ec43d78531178e1c5c1938b1e84bf01341ce82af170a2ccc1e180cf11f631d412f43c38402020a1d2c245148d0e7602682010106033c25282af048a0e6606c8c7c870f033c59c4359870e1de214bc4c509c9090e14b804c8403134c026409b840202e404d404790f2011a11ec24304790c861ac8320872b14c431643918a6215aa1c3c4d307ad0e061f58c9486bb1ae410a880e864b2c6c2d8878680f701ec3b6807f0f450bf6240875d09190be60738b49091d04f6212813d0aa612a217ac35d0a6d0a8e2b3889a809b013409987a7009a04ec36c813916a21d1210fc565173d03be240875d088d02d641b85b110c1013605a804d043e0d1205ac04d02761b7417c804d016a03bc17a83bb1132208c46e834911cd03be17e80b501de04ec17c804d064a183c35a8567065e1aa205ac0ef05f2013417e8381054602d447b438185fa0ca4192c04d094503be099813b02720be402680ef0d421ddc387860f07760c944294349821e13dc14e43259002120442580e7020a031c2c48ba9108503be1928133009a1eb4026834905fa04ec10f80ee86230f9c1c040ef8676112c19b80ef06210d2602681330f5a0bf409d804d0c1e1b72192c2fd009a04cc3d6804d018a04ec1884323892e0564035848113390c4636e866718120b2a151c2ef08960a8a17ec139009a1d2a17ac2fb05ea2032044c0890597039c5a483bb00aa0b2a17cc04d043e23e2178c3fd17850b2e5b6801d01a6040a151c2fb05fa1db2136c10d021e1e1210cc3a50a39085e10b886705e6202210bc2f705e2203a0a0c3e70a9d014e06780cb0e1901160748045021101360a082db0276087c0a08053009a0c8c18882f5016a14b41838c83067617d42fb869f0d2e04cc2bc868101ce2c942258ba700420cdc13685e1088e1b540488126809b087c02982cb02820864188832302760bd405a852d0bea17dc34f81330d02013419786870e2e0a8c17c85e90ae2085c1a4432382761b82188c13b0d6509b65da80eb098a0bd45b48b3d04da2c74115849f053613b40c98440809b039c02685790cf5014e0a0805305b704ec36f40538432050410f813b0dc2014c34f82db02661c5c599868080a725a406285f70bea1b8419d832506520fcc0738b250e2e1a5c5d380c701a60be404885e10daa124c228848106221b24029868704520a8c1088ab6862302c4366429181d60f2a135c1390e9908660a0830682d304dc3704141843e05a4135814104320c4422c421988b20f041dd801f11f60ffc44d885d11be23a438b810f05ea13dc10c414184d605a410f83c105ba04cc1c883ff09e605040758b2116e2031c1888783021e1e643c980b10b22166c59a85a70a921754191811e82830e4414884f302f6) (ReplayFast.packedGroup 6 0x7de0fb835080ef0a5463f80770a49070e54e8ad50386295a125c24b13da29fa125c24b02da15cc52b424b925605ac4a1421184222bd2124c21b149e092c4fb421b84920984504415f94ca24ac0c58a568147028c05489188007057c0ae84070006054a109c9ef12de076c4f2421194ca070c551420988d210ec2488205170d07ae21d844309dd00be01782110436084c360402f8d0e00bc3df41a588262eb201fc19d034a082401f41e7902614c4412400d801a06ca0f2c1e713d607944f441e783ce07aa156c35f0e650a8e397852d0e990a7e36086e10a5a1b7a14bc3a704c7098c1a2853111f50a560fd8c3883330e2c21d81991745084619d8211043501861f380608527022c199812a84d71e6c18987a884cf11b4186835f0505090e39c812f0f3508e623688e0842b019403586d083e71eb4304878283ab01940358c27105619fc182857483a712e427985ca8377013445b4163917a0e0c3c840af96560c04057414f9376032652b81db15a9001e043800704ce0324043800701ea013406c826b10710326043800701ea032406c8a1c827701ac4e44127809a04bc3c74087824e001c09d82ed0002032c07a80d905d616ec602813702c62c8c04380b9016628140a7897e82c701cc34e806b12fd049e09382ed000e0bac06480f5166603640b184b1145204bc1ac4163861e13145ac84ef052e08e429486110529049e0938006829f07540dd8a2308ce280a093c0c901ea036450a829f0e2d00b6306814f005a042a04ec1710b19008e0ac8992800f058c09d80070046049c0e98131000201f404e81f3077a188442e8475109221042368bd483e71a8c34e869b09e62d94596853a813b000410a83bd077607cc12183170e2e237c46588e9104a038c25e83e7013907ce067810d0a9e07cc1f385cf0bb217742a38b65182621c210ac0cf0262043436686df00d611b42ed8caa83a7074c0008293077a085442e429382621a7a0e9c10d0002074c1de82ad11be18a447b41d38002033c09886dd025a1b7a093c70d0002036423a8299019e288a011c2a30526049c3ba84750045049e3ba8b5305d621742588475148e2fcc424402381ce2d4c5928ba70896049c17581d30046080c28a429385260b2a166c6210a810b2e3d78b531662090a149c001019e13cc2a781f307aa173c2ec85dd0a8e145c177844b0f3201ac2368292855b033c2a7812d07ce2322151c00101b211d414c8b0114460bac08c80cf13be1b9c03980b318090a663a6846d0e6d073e5d2832c800f058c09d8007009a0bb423a826f05460ab41768299009a0b340e788b5115a033c0358a1903a627220e7c10d09e6142c0e785d90a8e0b2a166c615176a2c845e58ad50c1a030c533824915950b2e026886b10d2033c65542a3809a1c2c06c851b1431001e09d8133009a1e3c176804d054605ec23a826f055e01ac00389c8855f013445542a385da0a660268073037a11d44e4826f917211b4455424d914e0d7c45541bd809a0932003c1bd000e074c17c424d80ca01ac35e41638276058c08681390e9e0004098824d0d4a218442783bd08da211c310847517a9093600088fb019e23840358c1308da176a106c46d085d080609886e082c7217c09d813902c6080400080cf041a0904175812315b22874567824d04922c0c1e78a6a841b0a643a9420182c604e400082010f6a23f44518b3104de220a100c201019e083459882ae85331cf4035846d0bb60a4e2c38c1282c704e43a78b530f6104ee09d812f02760a8c3fe8163052601f400087fb05060f9c2a787d50fa2156c5b2849f15bd0a4e09d80010ff60a0c0e683e71636153c14c85cf018e17745908b650fa1085642d84f3097204b41f484a1018e17445e082fe82c70a8c10a87fa80fb03ac2628bb5052601f40b18ba085772be444e42af91f21c5c63a810285470134151883a855b013441d42a3809a0a8c09c8133117203ac098804d0d8222c45b8854f07ce229a153c04d02621b02151c139009a22e438b8b650bc22cf458d84a70455099e07a82a284bf22bc2408812845b013409b86c0827704ec116825f04ce1dd2151c00101b209ae0658a1c84cf097c3d7825f0ed213cc1c0800084bf03d400080d9019604dc12f885f0d3e0eec6018493144e1ffc240885084bf1fec00080cb026e0fac2a785951772129c1fc859b166a28a42a485d5023e143c34983bd0866287c1cb87f084870a8c38b423589e613d4450422d8276013441d804d117204e42798381045701344584217809a22e2077c30301dd050602686c082771fec02687e9042e0a0c0a0800116a604ec1f3854f0fb105063ac876902821d8210bc04d0fd21bfc10ac6f705060504000413b809a1fa4598813b0fc108361e083250b9e17642cc82ad16ee0f443c2826d09ea11f42d383930f35080625384a511f907ce2538b1a835301343c7413b90be04ec0d488fd11462c945d3822d02462d44002802111c61b940378067137106a600084a7113a043c11687df04cd04ee25d8103000104e602688ba82670134397410385420e1a076c3e9089e0d7c2bb40b589f206a415e4089818e040a017c2150f750096012802f0205013609980b50f5e04ec05a80ed009a183c36f404d816a0f6405a80ed060e2c8c09c83bb0402020c02680890e821c9408784f718ba178403a873a825b)))) (q (q (q (ReplayFast.packedGroup 6 0x8603080210db906f60718c3482e7043c096416380c206ea06fc04d01960b2a030c06102c605cc1de800101be06f41dd836b11f6128447088cd0466135422782b70b021f320dec0df0e9e058c0b98001037a0b2406f806111c20ad41968b350baa12840d1846d072a04820dec0df02c605cc00083bd00c2238c4698753037a12c41838860837b0b2417288a30346056e087812081bf058c0b9800107820ef403084b90a56056c1dd83a7119623a41af836d037a21745238bcf056e113c06f41bd85ca226c0d1810f09ee06de035819e82b70184295874d02c605cc03083a702b60364258852b0002033442e415b8a5600041de82e502b5067e178857f092905ce0108c0100c1058e14b80608257036425880cc82430d7c09640618592001c095806102420b941de800111f623840b182bb191211d4063810b023202ec4ef4163839e0c9c23682fa825b032c14385431825048609c806182560b24003812d05ca0ef400083e900c213cc0fa84a103a6324430385d90bae0bbc2cc855506aa082c111822119322e5c283806b065a07840ef88870302069c3dc4061825604b400083bd0592001c17284b90ff6058c1dd862111be01ac465835f13ae06f405980bd11d21ebc4f8812100c1058e00083bd11be056e1dd88cb0e9a0f0406580b10b22226c0db88e8825b04ac1648217010613cc026812d1922032c2ec859902b60d641de816282b70134395832d077a1ca2095c02100e604ac372869314a61b4a095c0210db20b24010800702560b940ad807302e613cc09684a11922031c06585d90b320d9c6468475033e2c94133828303aa277a0cfc47500e619c414c886313bd05ce01086de82b71b4436c86b103e6182c33a412b8592013401086c70d7a1b6402686c509e60f040968c9109420bb406585cf0bb20bbc339859908960d9c19e86bb021a0ee417886be820b13d45fa832c81a30fcc0738bbb0211024622583f301ce0c742d98104804300840ad819f02560bac5a980908043083c033815b033e000404f8073059a188401081a30a820a0a010c15b033e0b3404f80730256083c0338021012304c43d6407985e22312010c2e507e6039c3098ba7164a05cc03c80410042034431e809106210b3604f815b00e60b941078067033e04ac1ba828302621eb40b98898841f04ac46e41fd82621e6a0cfc12b026e1d2a06ec10f01ba2e7a0b9c44b07e617f41a5820302e504ae0ad809f059204ac000820f094207f425880870a56238403383330002112c1f980e7063a041408485b307122eec1dc819f13a907f60ad812b041e07f42958333034614ac172844b0bfa2c9417780c70c8e22720fec09f0256056c03982e50002083c25082c9064a019c0fe828306ea0b32192c4a103e61fc4448806508fa031c0988b250f3d083e164820f010e056c0958001064a019c1328b5310ba226c087837a84cb04c41cc420f91f6056c095820f013e01cc1728001064a019c25c82650c42232c1af89bd026213641cc89d5074b09f459242658772226c47484f7021e04c403a83990bc22dac2fe420f8ff6027c03982e5064a019c164813104ca1ed422585fd0696083c4d942658ff612e423a89df18d21ebc13285fc864b0b244718325074e021a192c4b905920b9444787fb074e09942fe81310f3904ae0958137072104ae095808302b6027c164800705ca01cc1d28325094207f419343a5813e0b24039812b01060cbc27984a10a1217642cc832d050607f603483a4825704ac09b873c825704c446c815b025614ac1e1412b8592001c09581370dd904ae04f807305ca12e416483c3094204b41c380cb05de1c7c37d812b06aa099418088630e021c544f081fd166d0f0e09b873a874f14ac46f41bd87e600945d38bbb13ad056e0268297013e1fa40de807302b50e9623689e113be32142db439d821e0bc20adc47504de277a04ecb59098a03ac138829b02b60272134c4c504d103fe1fe80fe87331eb43d7852b0f610e561fc850c8727014c6368a12854b12c43888747054a033c50943918e9a14ac3a743878a56181a1c0c12f0d010dae474852b11d508b6026822d0e5d0da6236879886c313dc15e4311912e2224446831111250d7633b8737100a1cfa1acc35919210bee25082fa86b317642cc86a716ed0d263538af8868b0134357433d809a19f2152c82f054907ce00084a1025a181c06381f2866704c43d8432f826e1d320f9cb2516421c5c18581f2864f1bfc30587e6864b04dc3a94323816214cc59a83f50baa142a18bc3ff10150c4e50b872e854b1c44150871a8103020415242f9809a0be2186c2f70dbd03be60d8690815b1b8c09887b2815713dc07740a7814e242c48b40a7815a029c0558904860f036406642fd907a0e6217cc2f90d810bee62f83f085f304c43c742f782621eba179c4810e7d058e1c181630f121e343c584f305e5026604c884a839f1c9c39a86ff0e92073c63c42f3839e3242176c6c50db213cc2df8b2d192107d625083e916fd00360fa800d16310b764bc89c5078e27320edc1db139d0b6e3d7812f0e9900362038409001a058216ccbbd09dd07be026869483cb013440940a583ca07ba051c0a312de0294486429590e6118c14a42cf932a26ec0ba890c83ff13045df81ff0a450b2e28d870a852b10d4278413b88da04ea130c04d0f7d) (ReplayFast.packedGroup 6 0x10ac23a807313a231943d74093803e1e62030c1310092007c3c94053806a0084000835f009210ac03989d703460c6406040498092018404984f3006a008400083c107720ef400f82c90d021b3436a8677021a33041788053018e14fc2c885cf0d3e047c25380ab8a1a0e5c1e8409380c20ef436f406180f201842798049026200d4010800107720dd400f82c90f421bc40298775094e0a0c6328a69100901e600f81310f31018600f82f680a7330413e84f109d60e2c5de4049826e007c1de838080671e6409886cc803f007c029803316a21d3a019c04900a6007c01a80211662000403c80930cda02ac3a78ba708960fcc592803318820d2c1d88101098612fc03088cc815702ac01a802100f20124029801f000210ac039847519120344592827d0ab62332068c67913ea019c4e840ab803e23ea049c3bf00f3014c00f874f006a112c18e802116a22c941f983b900f216ca029c0350002007c02482c911f6014c1de80cb191223341af853306460fdc09681a280a7007c0b4404991c2007e00f82eb0092049401a401f80920eec010803518060ef4598800107820b24172842b08ea014c00f87370e9a13cc399835f01222c2c0d1806b0e421cfc087819e81230a6437e405387820fac04880cb0126014c1af80b10b2e166c2c2854903a6068c3e787e501561fca029c3ff05061c5c4618815110e0c04029409381961fec03588cb06be02c4090859707ee15f2048c3ff012213cc45f888b0e2e12f407083010126068c46a881906da177c5054093860213cc21b83170bc20db45b4881714161fb2048c3ff11ae206c43b88c10ff6223c1b68309034e12f4070810f0b4a15b41b04049806a2cc400080490122024c06880dd0d3e1c5c36485690d65037601a809101ba2d4c33b40dd8592024c0438091009200d400086cd01ba1a7c07d86c881bb008401a809301ea036400080cb0592021c048804916621aac35186cb0aba1adc5aa807303460cfc10a897a8127024402480350042000416482e5012603443648677074a156a068c0910d99024e00080cb01261b34364835f0162165c2cd85850a92074c34740938da21b2c35b81730ff50246024803500422cc400082c90122021c1df866d026e03ac03380f10e2e041c5a983f301ce009459280d102460ec404980c707ca130c0b280dd06be26f44db828b132d037642080dd110d041e399870d01f7129c0ea40f1806a00840008b31009202441df866d026e03ac033874d08960fcc073802501a217f41a583b10766024c1f284c302ca232c1af89d3135a07b44cb40eb91be1c5c42488bf0e6e033c2538b5314f6222c10f85908123012401a802100020b94215807308ea024409b80eb08960fcc592834b040609f413c855b012e1faa075c06708ea1bf414c82ad13a1024601a847500e60b9409b873708960fcc592834b040609e404b87ee80a70e3c0d383a8809300d400083c106ea0ee40298049012203ac279869f0cee1b543668bb9071e16442cb82f10b0a0a0c0898cae8093014c1ba802100f201cc23a828301d61b34035846d009219da075c6df00a700d41dc8375000203ac04880d900a603ec033813700e611d407840fb826e1cda078c283053225f2075c03500420ee41ba83ff00020f04172807905060cbc27981370e6e1cfc1ae8721071e15fc08785a680c3156c2738593096501264e080fb01fa25f40308910806b013445d804d00420b2401a8087009203c40758107039e0eec1de8160820f049c15140eb853e04c40d44049806a0b9c1648087009a03c441d804907760ef45998b2304be124c45880eb054622e41f98879004a129c05c80b70f7e093445388af04662af40c489568093013401a82c9010e20ec07882e7053e019c08383f301ce0ca458988b10092033c45c84a7049a229c1b385970b3616142a4839b07ee047a024c04d07721dcc024825f0452172401789b0820f04dc15140f182c622b201ac04d006a03c4083817107760ef445581618f1e22c408683ff009a22e42798717097a038c1e088a702c222ba0b8c03501e2041c17c416187ce322a083c04d0042112c1f98ba7164a01e45dd8033016e09f413c83bf188213c404a819b066e0afc3f48475012d03c601a804d045a0eec1de872f01d7013445883eb07820ffc0268717049a229c45784bd01c21014143409d80ce050201ac021098a13bc275827104fa03c40758107164a0a6c0c9803502e20584148838b013903c6026872f01e2049a0f0c04d0a3103c601084c509d609c4078829b045a0eec1de8224839f0ef45d08b5901d6185421e41638a5a22aa03ccb25174e018613e85448043073c0b1802100020ef403082c900f2021c47b8a47119207560d180c180d6083203cc079039e058c0108001077a01841728475018207541af81df034601ac236874b0c420e844e8858301762cd41ad810a83bf00041af874b0c422c2c23687f883ab0ef446440c1878223f4467889f0ff60eec1af810f09ee01ac0cf88ec80f3073c0b1802100020f04030807911ee291c060812f0b221eb41dd8125046a239c1ce889880f3073c0b1802100020ef403082c905ca01e43fc41d380d611b45c98c1280f301ac065807906be048405883f7021e165c44f858508da0e7a03cc0cb0782233c468888909e6043c609853f077601e20e7c06111b9)) (q (ReplayFast.packedGroup 6 0x170460f803f008202ec04b8283070a0d7c37d812f0ebd00d6011801f00422efc5c3831f069601cc29a827b18c20dd41dc8455050620b404b40338042008c00f831b170d008e010802300020ef400f8b5d00a62c3c019803507760f043d6885b148e232438b88e70802033c1f3836701c60db42c48591096e167201ac01f0042008c0298033161e00041de8b5d0776012452387170f5e232c01a88e88093008c024801f0042013c0298033096200041de8b5d094201f422f81a3162901f625080c10126210408686288093007c0108053161e12c40008b5d01b2012415280cd17cd012601080d9003e2c3c00084a1072500ce46e8b0f00020ef45ae8033009e326402487c3109a21dc158887a809301244248717019e0a84562404f8c62013a019c033010d018625d810280a700840118001077a007c5ae82e500c2014c2f680f507761884318804f012223dc035826d08ea00041e0846d013a226446488e70b56077a029c06100420b940118001077a007c5ae82c900fa0eec3108631009e024402988cb11d203b43e5409188be068c1418b971611014e25083c100d6024c23680c1021a221c02988c280fb00041de8b5d01220b6c236807d025e1e0c0ad879280fb128439081050e65018646e8021004600041e083bd003e2d741f4806107762c3c3cc88df117e235438b840109420db425d80e30b3a170c2c884c916ee0f6c3e040618042007c5ae8799006704bc39b402380660084011801f05d60c541aa801f00422c9c2638c7f062a2c3c11b40338042008c00f800116ba01cc03083b90c4200cc03e80ef08ea01ac055846d11ed02ae03989d104d60d7c09886c880fb01f40d1828306be275c033868e80fb024c09886df00fa1b22049c7930f5e01f625080c080f3207c3af406180420b9400083c1003e2d741df837505060184415809300f211b4056407984da027403e8078813b1ecc3d180530f09024e0fe86ce80c3008401183bf06ea0a0c0398475003e2d74019806b00c211b4186406193be270426e84d913b227741c58cac8067008400f8b5d0065008e010801f16ba018401186f080c304c40978676804704dc3404021803e008402682e716e6008c1ee8061170e2efc19582ef08f60eec1de878f021a024c458804d1076229c16888ae812721a445488a5075a2042040c04d195206a2030c3dd16e601341dd83bd107a020c3c788b71156229c38b8035115d008e00f802105ce008c31782f880470084173801f0046024c17c402396e601340408083009a037c17e4021813a007c0108023077a06ec6308bbf0a6a13a42e0827d1781008e010809d003e008c030853509d212ac13e8cc1009a04c42f885f3068e0efa010cca3009a00843c7409d89a6020c02682af013a0ef410b84a1114e03043f4409d854e134c041804d00461e3c5a883bd003e2e741dd809c8133032c25d82ab0131027602688b90e5e0c4c38b88af114e128406584bb0133038407f4023809a1e3c00f822d174e06b41f98b9d055e02745dd804d0c8a190c0238c4304521c5c0f287bf005e008a043c4d30ee2021c3764093803e2e1417340918ff612840d18283065a2cd42ea85b10df1021e07a812a80fb01f409886d680fb043409885af09ea1ad203cc1310dc5018602682b2809323642508098806b12ec07182b68043007c5ae83dd05d1007e1648021006a0124000807900fa021c470801f021a04bc03083bb11f623ac1af83c1071e1d3c2ad849f06ce16442cb82f10b0a0d8a00fc035003e012403c807d11c200043da877b094e03043b4407d80f20dd401a802100020f04024801f05ca10ac03083bb08ea01f41af8091021a04bc0498c891616068c060806b093e13ec2ad819f0e85024e1af83e711de1fec3a9806b015502463da87870ed21e9427a810f036d01f602488e080f3012415a80618092007c10087b080a713d42d74049806a0b2403c8091010e000403e810d0092018427980530776068c1af83c100d603040cf84a710a101861648079006a0084000807d009204bc0868091010e018404983bb034601ac1af83e701ba1d32055c5c70ab5024e35180cf0162166c2a48cab0345012603e810d006a00041e082c9012201e403080490d920eec05584f31082230c06784a7012502ae02488ca81270bc429f85910b9e02ac08f409180f201840248021006a0b942158001078201f4086809307ce0d7c097847500a60eec06880eb03462c2c04887f304820db44c58bc481d713cc1af83c100d603040cf849f0ab61cfa068c35f07ce0f043fd806b01a203762ad849f16de23a2068c74101a21c92029c079006a000403e804900c20f04049812f0dbe19dc029806b0d1d034627b819e81270434141806b0d920eec46584f308da16bc461407d804200d40008049085601e400f82c90f260d7c03e84750f5e319458581a301820c64378407d86be032c14385970b3616142a487af03a61d8a03cc06107fe008401a80dd012601e4366800107760f041f3812f11be212439b88d5019e129c03e836d14f61c5c068859080f3024c08680dd00c20ffc010803505ca00041e083e7025e1cdc12088df09e61b341dd888b0e2e2354182807881bb012445f40d1897a327a03cc4bd01c60db42d285a1186a15442f1821902210186098806100f2019c04f8049006a00041af801f0042) (ReplayFast.packedGroup 6 0x226a060c1030091007600e8257048a094c508823e803b095c00e8027048a03cc129806105820d440058257048a03cc129801d004e0184160862b047e106420583e3003213ac0608049011a098c13740078092091400340c38396012200ec24504ae094c061801d01a902ce0ec81dd1311007600582450032095c12980c301d2001400e40a381460502055c0fb015605d407540ab929605b4530409d88e211945df408d811a29ac4c881dd14e5023604681db160102360ec81d713bd021e1b487ae80fb31a4445406580ca21b2038c06f00c101b603e824880d307440244019803e108409f80190012103c0a2806301b612cc128406380922174031870d003e03641b982e3109211d45a1406380c61dd400f804d10760fcc225804916a621744248203063a11d423682e306f22a92031c10d0092018c42f885d10ae212423684f3078201ac09885af0d3e0eec428406380d2018c34f4069877a210442b8849009201a442d806b077621745e9885080d3018c34f804d10762d741f785b880c7013441d8b5d01e101562038c0e803702340438a4d02a5005e034846d08ea01cc4e44011817a0182003c2df000d002e026866b00361944322840d083611bc00f841f002212bc005801700922c1c57f82d500aa06cc55681b9038a2afc4ee80bd00e10156206841b08de05ec024801f083e004420684af00162fec4ee806300d2055c0a98cb50bdd006e00886650cd100460bd8011013a006c02685fe8037004409b804d0be50046206800b0156054c04e801b01ae0004008841b002e06cc036804900aa11c4059819710e60ee42788a71093e174c301860110c610ba055c41b002e002c036840d08e20402008c0550cda033c005801700da1034055811f0166004408c411f8836103423940ab883610340558471023d02ae00b800b083606d420680ab02a5047e005801700da040208cc1530203007c03140cf802e2ca402a864b035e1304005806d0836103400f84710166018c11380b5832e13ba059c01f0025004610e8010813b2fec04e805508361054206801f01a211dc1dc8063052a14f416c409d809a1912031c0490836005c03081cb020206ca009c0130091018628a804982320274031847500921fbc14187fb003e01343f481a306be01845798b0b01660b5c6328c050fc90126141837508560122031c28306ea012408c801f034601cc031835f08560182031c049009a1fa4039809d02320a0c1f3837507821fec00f81a30c3a1d7c3468b5d16621fc43ee83ff09e6153c25e87d50bf20d4421587e305de0b0c030810f16560b5c05783650bc2179c4e78ad9045e0a345b485a30b3e018c05a8320813b013414183750fd2012408c801f03460d5c2158767017a01841af87ee80c32bcc08e89d68093068c02487fb00c202ec3ec406180c2012402687e9003e1fec0d184b1039a2c0c098811d05c20b5c34489e10fa602f433740618092068c3fd8061000e02ec04e82d70eb22ccc3e9406180c201343f480cf161e1d6a067c04d16ba1fa2030c049009a1fa4144809d023e01343f480490512027406781a300c20462067cb5d0eb102763fd804d0fd2068c00380bb05ae1f4c3ed875916a60492024c0490ff2048c0928717013a01343fc80490246049406781270fd1033e00f804d0fd204641ab87170ff6033c098868b191e1a4a067c04d0fd2068c11180bd019e1eda04ec04d02321fec3f4809d024f1d8c5a987e4813b0c2c04e41258e2e04643fd84a1034604941e986fc824b046414187fb0b8a114419683f10df5048e08c87fb0942068c16b8af90b62031c2ec8b5702320a0c3fd8599065a13d45928c730fba1fec08c84a107d216641e482830782068c25d85d106ee167c2008762823f2d743b2404980921fe43f287fb0232068c3058af9018e2c8437e4049809a1fa408f830f0b5a007c118804903220d340d58411008204866428c2f0365047e0268c6f0fd1046e18f80788233013400087e8822709540898a73038e290a089c1bf03b22aba088c04d0c85041e083896503ba279a083c1d903ae25d2082c983134206044d240f981f2174c0e387188207072c62481d0820307ec0fc82f480fb281c03e825d048e27ca07fc2f30e0503ee544893b02fe28da07ac43f15c903ce129823b04ad03c6098877481df03bc0ba817f1526116c51b40ef9276256c0b5845b126103ae0b5893081c729bc573817f12b5037e09b80dd98021b72068c01f06ad033e25d82a917de046408d89ba819b140c4ae40c196c6148a05dc2e1000d0046008817c815b0bfc42d409d89420272055c01f17c102765a3811b070d025e48a89c30316276a04ac4c306e1024e26d8ad881230e443a5408d803e247a043c01f050901f612d821a80f3007c1a84053803e0722027c01f18f5012600f8b4a8083007c140403f85ae0ea201ac441188d00ce18f8b868047007c2bd4021812a0154046401f8046008400f803316520baa019c023003e109c0108b2916ba318429a844d0002127c13d827d00660fbc0858b8700e601045df834b063e307c04b8283070a0d7c03c40338042008c00f8427007e01cc29a827b095613a459484c116ba00cc0798b87006a0efc1a5831f177e2f7460f80970c3d00fe0118021003e14d413d849f09d20004630844d165213045ae83bd170e18c41a5831b177e))) (q (q (ReplayFast.packedGroup 6 0x13c0d881af004630bc204841915fe18ac11e80410ba602b203ec4d301be0242028c049003e02c4039808d09b20254269807d0532008c07e8051042a244a058c01f015f01cc030401d803a084204ac0af0129023e047809303ba071457040238962048401140af811a0a3c26e809f816627040eb8a5c812b02341478c2b09ba0322049c0931342071c4e040938126071c4ec84dd13bd024e4d284dd1351023e04984db15a6135c56b408b88ea01cc4318299139102260838212810f06c40344039828600e2029c66f001900660298018804f051424c8026810b110c0d2407b80f61b5c34180850d31015e0e180571476076454f4057837e071c52e405189fe0144066896280a31404282895e807310ec047402f89ba0df415c8563080500b660f8bbe80571b6435d835f0d79008601c8c0a80170084378800b0e9e2d740994021826219dc3a6804905c6007c1de87450e6e11d414c873300d60d7c4e4802b15dd002e2888007802e085c016804d002e001c00580891156019c3c78111013e04dc3978b250af20fcc59780d3008e00840178229136500b60988006801704c409c80510f1e0a5c11583c10272044409b872f042e0fcc073844b09e622ac033800b174e007c1c48bbb138a09343b980950716098410389c7132a05dc4dd400b91560fcc16b82e10a06045444280630b5e031459280d3001622ba003c017000e00b40a08139045601443c783bd114e0f9c1dd88af06da22ac1c783ff0782085c27981170a26097c59185cd0c1e221438b8133021e038461a40518a5a085a016c139028208ac14b821709e614b40868ca311560f0420083bb077a073c45788a70e2e0e3c1b683e7097a06f2003c087002e0504026802d002e04cc45d8007117209140288717115604bc3c783bb115e13cc1ff84d3003e0e3c05888131646022c442810f05ae2cac05783010bc208bc5b48b3d0b460dfc15e853b180e11fc47f8057027902c61dd88af09e62f6c1de88a680a322c427988ab025e1e3c1dd8b330b9a22bc44281e5021e0c0c14e402d802e085c088804d117622ac2798089005a22c43c780bb0e2e2ed45908051018e229c0588b350baa02da05dc8bb09e622ac5b285e1167a02de29d8048811302ec0314007800e018a043c017042e05040dd8139010e0e0c04181330352112c1f982ef016e02245a3408789720ef404184a107760134455824d114e22bc5be82b706da03dc0f44017801a01f400b8137001a0196024806505c61b7a032c04900ca007c03986cd08ea2a9c36f407d80e60124032801f08ea01f43668acd0dbd01f6039804900ca032c23a8049003e2724098808716a617f41f9807d03c6069c52289a28197012417180cb019d005e0068049003e1cdc33b874d05c6005a065cb5305ed02e639182d50ea102b638482d50e21023e23480268017002c04740ab80161812025c00b0909011e0058046808b002c5ee404380162d3201ac00b16c500b60058b80804f002c211400d80060344110822307760ef40068027005a00d446187c50086007c02480bd017e2354035890c806b00b400180d104420eec0068027077a088c00f8049006a23343e68043017e23ec23a8239129d00d600180d104420eec0068027090204bc3b580b90c7500b600683bb01a2088402482e3188a2092013c0ff0e9d00361de83bb0002000c024800d05c6232c3a688e911be032c2c4400d877a034411083bb0926088c00f8003009202f405f84751396254457e806b053222fc02187c08007007c23a80d1017a088c00180490f960b8c09d87c0800701240558003008a042c0688221176a059c0ae810901ca2ef401a801f049611d4025800d004e00b40ee8a5d146a05d4497404b83b2012c4a3816b1271012e0bf816d1505003600580ad001a05d452e80b3038e012c51d400d801628d40ee81c7001a012c51540ad801624bc0ee81c7001a248c025c14318cd00d629c836e805b00340ec891102fe2702006c907130205d44c440038156007c068822102ce01240018001176a0ef41dd803d08be24cc06a80ea800707040258167001a02ac00f80d1044201240a98409086210d45da8003017a00b407a8035015a2b8c4df81dd15a502b64378179128d00d6540886f150500b601a818b02ea00b201ac03502ee24d408e8908809703440b38cbb085a012c0a9403592b225340ee81c7121e2fa449f402d951a2a440ee81c713322fa453b401d803a29b40df8aa8803b07640e38a3e801b003402580ab003e03441108167009200d40a98407086210b400e8afb16222b9c0e380ef08222aaa00ec16701a2088400680ab006a15340258153085a0f8402480bd012e01ac459400d801a02ac00f8167009200b4071815f02920074569817f129900760b3802d003a02b2006c0e3001a02ac02480ed01d20076055810b003e155c1f08b7108a6007403140ed82ce01242a68461172a0e3407440e382ce0ef422f400d8156007c068822102ce012400680e3184629ba071c14703b230b46278b10801b059c024802d051e038c0e281d7147e24b452d800d02ea28ca075c0eb030205ba075ca3102ee295a071c167138e26344df81bf02d604140068998815702fc068403582ce02ac01a80e301d606040c1894a81d72e6453040e982ce0b7c05640d585c623dc46588df01da23a2067c2e305a6) (ReplayFast.packedGroup 5 0x21d4030800104460eec0a882c7095e006a000c01f0092308423a8061006221cc1a8831f00022c3c5ae833b000a089c0b38197031a004c1e78273011e0044415804500f625b44b9896b120a25dc4b3897101fa0a2c0174013821603e40458863012602e2008c01f00c200c4002808f176620ac13982dd021603e405c4005803e130401c8013000a2ca40198227005a02d4274809d015d001626080110072004c01d8229177e00dc27484ef08ae0cfc29a8483090e010c01380b500520ecc031801f0082001458b80a30096014c1278929131229840158a5880a726d44a08ac3158e00ae05483430055012e123825b124e29544c38a5113c602841a0802a808301b4503403b83fe004a01bc039002608a42608bdf077d00a60cd84ee802700e429a80110982007c2138bbf002612ac256804509de082402540138a6a014c61484c100a600ec2138bbf010a2e1c02a8039003e00a40098205105a00dc0538140807705542774037840a0ed402e803680531304277803900a62efc0c784570052122c1df40298072014c014806f00b214d413a801f19020b145c3805500ae00ec026800b026e01041a24057866a09a40f04053884e2efc0428b8700aa00e429a801f018601a4029805b172204a41028087105a2dcc1dc816500ae10a40ce85c080af06140d0826080ab130419c8b29006600b401c801f009701cc009403980ae034421380570a6a130400f80390c5e0ef401d829307762efc16380550966012c13f84ef0412066402480f90015012e02980868073109c02b801f0072012c034808d170d012e01c8535002210d40258081011b08145df40818a6a10d401c842700ae004400f8013010212ac13b8bbe8103185c29a403987762e1c21380570a6a130400f8081039e0cd429082c700aa13bc01c806904ea0b1202bc4270982007c05e83bd07762efc0ff82c700aa13bc0f580390a7a0182029c46908ca01a2028c2d71171010636281ef05ae0292008c143027e007c008842700d100460a1813f003e010421380108083007c0a1813f0012005421380708047147c268401d93b227040bb899a801b008c006801d0082012400f807708ea015a011c01d0092007c23a809f029d003600f802300e6007c006805306a60c7c23a80c080830034039401d803a0342011c475018500762698049003e008c1de800d0442088c027845f08ea0254624801c804711d4011401d803a137408940238046007c03981f700c1008e2698049003e089c0588073012a02340cd84d900a2008c5d38bbd008201f60278c210a41010613280dc80470124113801f00e602540cd808d00fa0124269801f030e)) (q (ReplayFast.packedGroup 4 0x12c4023800e804f0014041801d0692006a011c0010c85007e0008884803b0f74000804d1109006e0028001037500660268001114d005e0008216802b007c4ca4013803e2bc2008c01f1515003e0008260801b0134004c0011155000e02680511109000600b8475009e046c004800300020f7c5ae8049000a007c06080b1148a01dc61083b70112003403d4009809e046c000800300e6133426383df16ba001400f835706a200c40118227032e06541c68bbd077e0edc5ff8b3b001e035c0094003800213345ae8049000a007c1de80d10006088c110845f007a11d443a80bf00121f2400c801d059e005404b4009809203440008875099a131c002801f06a2008c23a83bd0446117c027801104420034625846b011e10d401a40018002101c00480d10442102429083bb092100660358242801301e4000801f0812002423a80af01a20c6c18f8475003e00042048009164e2d74024800500e60064113801f085a10d4047814b032a111409a80d901f2096438281a70e45004e024801f0025006618f840f0812101c5ae85210922026c11383af00be052c0a680e501b602aa00ac50311ed0026593807d069e06c2000c01f00020054004813f0286004423a80708023000c00c4001803e0d5c23a8b2716ba001400f8351161e0c7c2908c210136) (q (ReplayFast.packedGroup 3 0xff41d181e3009a003c0738b8508960fcc00f8001002e0bbc00688290106043c27a8021071e019c1e08075002a00fc2c581f107550026026800900320ee40094009800e0dd4004801d803604c4011400b803604dc005401b80ca000e00b8007003600341dd83bd0006006400e8bd300d60122011c04d001d000e026801280030004001401d800208aa009c001115d00460008812801f00043c740098002013445c800100120014041804d0032002c00d84a1026e1b045ce83bb0e2e0264457400980020014041801d05ae013400c80e70662009c01183f3035a0084012800906be00440dd80010942079c009871702b2) (ReplayFast.packedGroup 1 0x4d0016001c00e8001035a0042000c00700022e7400e4001803604c400380050016002400d807f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17605 : (runProg 6 (evenMask 217) (s17605,get4 s17605 0) p17605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h86 h92 h102 h108 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u49 := Z2488
  have u113 := Z2489
  have u40 := (R u104 Z2049 104)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have good : Claims4 f s17605 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5518,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1184,Z7225,Z1184,Z1184⟩,(R u45 (R u43 Z2395 43) 45),Z4088⟩,⟨⟨Z315,(R (R Z5704 u56 56) u120 120),Z315,Z315⟩,⟨(R Z1354 u92 92),(R Z7526 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2807,(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z593,Z6381,Z593,Z593⟩,⟨Z1585,(R Z7793 u128 128),Z1585,Z1585⟩,Z3171,(R Z4971 u102 102)⟩,⟨⟨Z1004,Z6932,Z1004,Z1004⟩,(R Z1859 u40 40),Z3672,(R Z5262 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5573 u56 56) u106 106) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,Z7284,Z1235,Z1235⟩,(R u113 Z2519 113),(R (R (R Z4356 u56 56) u86 86) u120 120)⟩,⟨⟨Z354,Z5751,Z354,Z354⟩,⟨Z1417,(R Z7595 u92 92),Z1417,Z1417⟩,Z2958,Z4835⟩,⟨⟨(R u16 Z729 16),Z6779,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1608,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨Z1038,(R Z6961 u92 92),Z1038,Z1038⟩,(R (R Z1969 u40 40) u46 46),Z3719,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5621 u56 56) u120 120),Z141,Z141⟩,⟨Z1305,Z7419,Z1305,Z1305⟩,(R u113 Z2605 113),Z4552⟩,⟨⟨(R Z400 u80 80),(R (R Z5794 u102 102) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1503,(R Z7688 u92 92),Z1503,Z1503⟩,(R u107 Z3031 107),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6829 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1638,Z3452,(R Z5040 u126 126)⟩,⟨⟨Z1101,(R Z6997 u92 92),Z1101,Z1101⟩,(R u45 (R u43 Z2103 43) 45),Z3842,(R (R (R Z5393 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5652 u126 126),Z247,Z247⟩,⟨Z1321,(R (R Z7452 u92 92) u128 128),Z1321,Z1321⟩,(R Z2680 u120 120),(R (R Z4686 u106 106) u126 126)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5834 u56 56) u102 102) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u14 Z1538 14),(R (R Z7753 u92 92) u128 128),(R u14 Z1538 14),(R u14 Z1538 14)⟩,Z3075,(R (R Z4900 u56 56) u120 120)⟩,⟨⟨Z985,(R Z6882 u128 128),Z985,Z985⟩,Z1743,Z3578,(R (R Z5216 u86 86) u106 106)⟩,⟨⟨Z1121,(R Z7036 u128 128),Z1121,Z1121⟩,(R u107 Z2239 107),Z3882,(R Z5453 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,Z7239,Z1192,Z1192⟩,(R u113 Z2507 113),(R Z4116 u126 126)⟩,⟨⟨Z331,Z5722,Z331,Z331⟩,⟨Z1360,(R (R Z7530 u92 92) u128 128),Z1360,Z1360⟩,Z2831,(R Z4800 u86 86)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z6717,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1590,(R Z7826 u128 128),Z1590,Z1590⟩,(R Z3181 u46 46),Z4980⟩,⟨⟨Z1008,(R Z6936 u92 92),Z1008,Z1008⟩,(R u104 Z1876 104),Z3680,Z5268⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5588,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1252 u120 120),(R Z7292 u128 128),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u113 Z2550 113),(R Z4448 u106 106)⟩,⟨⟨(R u16 Z364 16),(R Z5761 u102 102),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1422,Z7623,Z1422,Z1422⟩,Z2970,Z4846⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z6783 u92 92),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z1612,(R (R Z3263 u111 111) u125 125),Z5012⟩,⟨⟨Z1057,(R Z6970 u128 128),Z1057,Z1057⟩,(R Z2018 u40 40),Z3733,(R Z5300 u106 106)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5628 u56 56) u102 102) u120 120),Z176,Z176⟩,⟨Z1309,Z7429,Z1309,Z1309⟩,(R u113 Z2616 113),Z4588⟩,⟨⟨(R u14 Z471 14),(R (R Z5811 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1519,Z7698,Z1519,Z1519⟩,(R u107 Z3041 107),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z894,(R Z6846 u92 92),Z894,Z894⟩,Z1647,Z3458,(R Z5046 u106 106)⟩,⟨⟨Z1105,Z7005,Z1105,Z1105⟩,(R Z2176 u46 46),Z3861,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,(R Z5664 u102 102),Z263,Z263⟩,⟨Z1325,Z7459,Z1325,Z1325⟩,(R u113 Z2720 113),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R Z7764 u92 92),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,(R (R Z3099 u108 108) u128 128),Z4927⟩,⟨⟨Z990,Z6889,Z990,Z990⟩,(R (R Z1779 u102 102) u106 106),Z3593,(R Z5221 u86 86)⟩,⟨⟨Z1152,Z7086,Z1152,Z1152⟩,(R u43 Z2245 43),Z3886,(R (R (R Z5469 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5543 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z7253 u92 92),Z1206,Z1206⟩,(R u113 Z2511 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z343,(R Z5731 u102 102),Z343,Z343⟩,⟨Z1385,Z7557,Z1385,Z1385⟩,(R Z2836 u120 120),(R Z4810 u86 86)⟩,⟨⟨(R u45 Z634 45),Z6727,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1600,(R Z7845 u128 128),Z1600,Z1600⟩,Z3211,(R Z4989 u126 126)⟩,⟨⟨Z1021,(R Z6945 u128 128),Z1021,Z1021⟩,Z1913,Z3707,(R Z5275 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5597,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1281,Z7402,Z1281,Z1281⟩,(R u113 Z2555 113),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z380,(R (R (R Z5775 u56 56) u106 106) u120 120),Z380,Z380⟩,⟨Z1428,(R Z7643 u92 92),Z1428,Z1428⟩,(R (R Z2995 u106 106) u126 126),(R Z4851 u102 102)⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z6792 u128 128),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,Z1617,Z3277,Z5018⟩,⟨⟨(R Z1090 u86 86),Z6979,(R Z1090 u86 86),(R Z1090 u86 86)⟩,(R u104 Z2029 104),Z3741,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z5634 u56 56) u120 120),Z185,Z185⟩,⟨Z1313,Z7437,Z1313,Z1313⟩,(R Z2653 u56 56),(R (R (R Z4636 u56 56) u102 102) u120 120)⟩,⟨⟨Z488,Z5815,Z488,Z488⟩,⟨Z1526,(R Z7734 u92 92),Z1526,Z1526⟩,Z3047,(R (R Z4881 u102 102) u126 126)⟩,⟨⟨(R Z931 u86 86),Z6853,(R Z931 u86 86),(R Z931 u86 86)⟩,(R (R (R Z1674 u80 80) u92 92) u128 128),Z3467,(R Z5054 u126 126)⟩,⟨⟨Z1109,Z7018,Z1109,Z1109⟩,(R Z2180 u46 46),Z3874,(R Z5431 u86 86)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5672 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1340,Z7484,Z1340,Z1340⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z4736 u86 86)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5857 u56 56) u106 106) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,Z7780,Z1573,Z1573⟩,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨Z994,Z6894,Z994,Z994⟩,(R u107 Z1818 107),Z3619,(R Z5239 u102 102)⟩,⟨⟨Z1161,(R Z7157 u128 128),Z1161,Z1161⟩,(R u43 Z2252 43),Z4010,(R (R Z5487 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5562 u56 56) u102 102) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1215,Z7261,Z1215,Z1215⟩,(R u113 Z2515 113),(R Z4306 u126 126)⟩,⟨⟨Z349,(R (R Z5747 u56 56) u120 120),Z349,Z349⟩,⟨(R Z1409 u92 92),(R Z7578 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2928 113),Z4823⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z6739,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,Z1604,Z3235,Z4999⟩,⟨⟨Z1031,Z6954,Z1031,Z1031⟩,(R (R Z1964 u40 40) u46 46),Z3713,(R (R (R Z5288 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5611 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,Z7411,Z1293,Z1293⟩,Z2574,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u104 Z389 104),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1438,Z7656,Z1438,Z1438⟩,(R u43 Z3005 43),Z4858⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z6802,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,Z1622,Z3395,(R Z5033 u102 102)⟩,⟨⟨Z1097,(R Z6991 u128 128),Z1097,Z1097⟩,(R u112 (R u104 Z2080 104) 112),Z3773,Z5331⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5641 u106 106) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,(R Z7446 u92 92),Z1317,Z1317⟩,(R Z2675 u120 120),(R (R (R Z4677 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R (R (R Z5824 u56 56) u102 102) u106 106) u120 120),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u14 Z1531 14),(R (R Z7740 u92 92) u128 128),(R u14 Z1531 14),(R u14 Z1531 14)⟩,Z3065,(R (R (R Z4890 u56 56) u106 106) u120 120)⟩,⟨⟨Z941,Z6874,Z941,Z941⟩,(R u49 (R u1 Z1697 1) 49),Z3569,(R Z5209 u86 86)⟩,⟨⟨Z1113,Z7027,Z1113,Z1113⟩,(R u43 Z2216 43),Z3878,(R (R (R Z5439 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z5689 u56 56) u120 120),Z300,Z300⟩,⟨Z1350,(R Z7502 u92 92),Z1350,Z1350⟩,(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),Z4750⟩,⟨⟨(R u16 Z576 16),(R (R Z5870 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1579,Z7789,Z1579,Z1579⟩,(R u45 Z3125 45),(R Z4955 u86 86)⟩,⟨⟨Z999,Z6908,Z999,Z999⟩,Z1841,Z3654,(R Z5245 u126 126)⟩,⟨⟨Z1177,Z7200,Z1177,Z1177⟩,(R u45 Z2311 45),(R Z4044 u126 126),(R (R (R Z5503 u56 56) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5519 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1188,(R Z7226 u128 128),Z1188,Z1188⟩,(R u49 Z2490 49),(R Z4092 u102 102)⟩,⟨⟨Z318,(R Z5707 u126 126),Z318,Z318⟩,⟨(R Z1355 u92 92),(R Z7527 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2827,Z4781⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6637,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1587,(R Z7796 u128 128),Z1587,Z1587⟩,Z3173,(R (R Z4975 u56 56) u120 120)⟩,⟨⟨Z1005,Z6933,Z1005,Z1005⟩,Z1861,Z3674,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5581 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1244,(R Z7289 u128 128),Z1244,Z1244⟩,(R u113 Z2521 113),(R Z4400 u106 106)⟩,⟨⟨(R u16 Z355 16),(R Z5752 u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1418,Z7600,Z1418,Z1418⟩,Z2959,(R Z4836 u126 126)⟩,⟨⟨Z750,Z6780,Z750,Z750⟩,Z1609,(R (R (R Z3260 u111 111) u125 125) u128 128),Z5009⟩,⟨⟨(R Z1040 u92 92),Z6962,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1996,Z3721,Z5295⟩⟩,⟨⟨⟨Z161,Z5622,Z161,Z161⟩,⟨Z1306,(R Z7422 u128 128),Z1306,Z1306⟩,(R u113 Z2612 113),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z5798 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1514 u125 125),(R Z7690 u92 92),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u107 Z3033 107),Z4865⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6839 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u16 Z1641 16),Z3454,Z5041⟩,⟨⟨Z1102,(R (R Z7000 u92 92) u128 128),Z1102,Z1102⟩,(R u45 (R u43 Z2114 43) 45),Z3858,(R (R Z5395 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R Z5659 u56 56) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1322,Z7454,Z1322,Z1322⟩,(R u49 Z2688 49),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z5837 u102 102) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u14 Z1539 14),(R Z7759 u92 92),(R u14 Z1539 14),(R u14 Z1539 14)⟩,Z3076,(R Z4901 u126 126)⟩,⟨⟨Z986,(R Z6883 u128 128),Z986,Z986⟩,Z1744,Z3585,(R (R (R Z5218 u56 56) u86 86) u120 120)⟩,⟨⟨Z1148,Z7071,Z1148,Z1148⟩,(R u107 Z2240 107),Z3883,(R (R Z5456 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5538 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z7246,Z1201,Z1201⟩,(R u113 Z2508 113),Z4220⟩,⟨⟨Z334,(R (R (R Z5728 u56 56) u102 102) u120 120),Z334,Z334⟩,⟨Z1362,Z7532,Z1362,Z1362⟩,Z2833,(R Z4802 u86 86)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z6719,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1591,(R Z7829 u128 128),Z1591,Z1591⟩,(R Z3182 u46 46),Z4981⟩,⟨⟨Z1009,Z6937,Z1009,Z1009⟩,(R u104 Z1882 104),Z3682,(R Z5269 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5594 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z7398,Z1254,Z1254⟩,(R u113 Z2551 113),(R Z4464 u126 126)⟩,⟨⟨(R u16 Z367 16),(R (R (R Z5764 u56 56) u102 102) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1423,(R Z7626 u128 128),Z1423,Z1423⟩,Z2976,(R Z4847 u126 126)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z6784,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1613,Z3265,(R Z5013 u102 102)⟩,⟨⟨Z1065,Z6973,Z1065,Z1065⟩,(R Z2020 u40 40),Z3735,(R (R Z5301 u106 106) u126 126)⟩⟩,⟨⟨⟨Z178,(R Z5629 u102 102),Z178,Z178⟩,⟨Z1310,Z7430,Z1310,Z1310⟩,(R u113 Z2617 113),(R Z4600 u106 106)⟩,⟨⟨(R u14 Z472 14),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1522 14),Z7701,(R u14 Z1522 14),(R u14 Z1522 14)⟩,(R u107 Z3042 107),(R Z4874 u126 126)⟩,⟨⟨Z924,(R (R Z6847 u92 92) u128 128),Z924,Z924⟩,Z1653,Z3460,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z1106,Z7006,Z1106,Z1106⟩,(R Z2177 u46 46),Z3864,(R (R (R Z5413 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5666 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1326,(R Z7460 u128 128),Z1326,Z1326⟩,(R (R Z2731 u101 101) u125 125),(R (R (R Z4716 u56 56) u120 120) u126 126)⟩,⟨⟨(R u107 Z548 107),(R (R Z5849 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z7766 u92 92),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128),Z4928⟩,⟨⟨Z991,Z6890,Z991,Z991⟩,(R (R Z1782 u102 102) u106 106),Z3595,(R (R Z5231 u56 56) u120 120)⟩,⟨⟨Z1154,Z7098,Z1154,Z1154⟩,(R u43 Z2246 43),Z3976,(R (R (R Z5477 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5547 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1207,(R Z7255 u92 92),Z1207,Z1207⟩,(R u113 Z2512 113),(R Z4246 u126 126)⟩,⟨⟨Z344,Z5735,Z344,Z344⟩,⟨Z1403,(R Z7560 u128 128),Z1403,Z1403⟩,(R Z2837 u120 120),(R Z4812 u86 86)⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z6729,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1601,(R Z7847 u128 128),Z1601,Z1601⟩,Z3216,Z4992⟩,⟨⟨Z1025,Z6947,Z1025,Z1025⟩,Z1950,Z3708,(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5604 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,Z7406,Z1283,Z1283⟩,(R u113 Z2556 113),(R Z4506 u126 126)⟩,⟨⟨(R u104 Z383 104),(R Z5776 u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1429,(R Z7647 u92 92),Z1429,Z1429⟩,(R (R Z2997 u106 106) u126 126),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z6794,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,Z1618,Z3322,(R (R Z5025 u56 56) u120 120)⟩,⟨⟨(R Z1091 u86 86),(R Z6981 u128 128),(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u104 Z2032 104),Z3756,(R Z5310 u126 126)⟩⟩,⟨⟨⟨Z187,Z5635,Z187,Z187⟩,⟨Z1314,Z7442,Z1314,Z1314⟩,(R Z2654 u56 56),(R (R Z4642 u102 102) u126 126)⟩,⟨⟨Z499,(R Z5816 u126 126),Z499,Z499⟩,⟨(R u14 Z1527 14),(R Z7736 u92 92),(R u14 Z1527 14),(R u14 Z1527 14)⟩,Z3052,(R Z4882 u102 102)⟩,⟨⟨(R Z932 u86 86),Z6854,(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R Z1675 u80 80) u128 128),Z3517,(R Z5056 u126 126)⟩,⟨⟨Z1110,Z7019,Z1110,Z1110⟩,(R u43 Z2211 43),Z3875,(R Z5432 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z5676 u56 56) u120 120),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1341,(R Z7485 u128 128),Z1341,Z1341⟩,(R (R (R Z2783 u86 86) u102 102) u120 120),Z4741⟩,⟨⟨Z559,(R (R (R (R Z5858 u56 56) u106 106) u120 120) u126 126),Z559,Z559⟩,⟨Z1574,(R Z7781 u128 128),Z1574,Z1574⟩,(R u45 Z3108 45),(R Z4935 u126 126)⟩,⟨⟨Z996,Z6896,Z996,Z996⟩,Z1833,Z3620,(R Z5241 u106 106)⟩,⟨⟨Z1173,Z7191,Z1173,Z1173⟩,(R u45 Z2307 45),Z4012,(R (R (R Z5490 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5564 u102 102) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1218,Z7263,Z1218,Z1218⟩,(R u113 Z2516 113),Z4310⟩,⟨⟨Z350,(R (R (R Z5748 u56 56) u120 120) u126 126),Z350,Z350⟩,⟨(R Z1410 u92 92),Z7586,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2934 113),Z4826⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z6751,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,Z1605,Z3236,(R Z5000 u126 126)⟩,⟨⟨Z1034,Z6955,Z1034,Z1034⟩,(R (R Z1965 u40 40) u46 46),Z3715,(R Z5289 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5613 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1301,(R Z7413 u92 92),Z1301,Z1301⟩,(R u113 Z2602 113),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R u104 Z392 104),(R (R Z5785 u56 56) u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1489,Z7663,Z1489,Z1489⟩,(R u43 Z3009 43),Z4859⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z6805 u128 128),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,Z1625,Z3432,(R (R Z5034 u102 102) u126 126)⟩,⟨⟨Z1098,(R Z6992 u92 92),Z1098,Z1098⟩,(R u112 (R u104 Z2084 104) 112),Z3797,(R (R Z5336 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5647 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,(R Z7448 u92 92),Z1318,Z1318⟩,(R Z2676 u120 120),(R (R (R Z4678 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5825 u102 102) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1532,(R Z7744 u92 92),Z1532,Z1532⟩,Z3067,(R (R Z4892 u106 106) u126 126)⟩,⟨⟨Z967,(R Z6877 u128 128),Z967,Z967⟩,(R u113 (R u65 Z1714 65) 113),Z3572,(R Z5210 u86 86)⟩,⟨⟨Z1114,(R Z7030 u128 128),Z1114,Z1114⟩,(R u43 Z2222 43),Z3879,(R Z5440 u86 86)⟩⟩,⟨⟨⟨Z308,(R (R (R Z5694 u56 56) u106 106) u120 120),Z308,Z308⟩,⟨Z1351,Z7503,Z1351,Z1351⟩,Z2787,(R Z4769 u86 86)⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1581,(R Z7790 u128 128),Z1581,Z1581⟩,Z3159,(R (R Z4958 u86 86) u102 102)⟩,⟨⟨Z1000,Z6910,Z1000,Z1000⟩,Z1847,Z3656,Z5246⟩,⟨⟨Z1178,(R Z7201 u128 128),Z1178,Z1178⟩,(R (R u45 Z2312 45) u46 46),Z4072,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5528 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1189,(R Z7237 u128 128),Z1189,Z1189⟩,(R u49 Z2505 49),(R Z4100 u106 106)⟩,⟨⟨Z320,(R (R Z5713 u56 56) u120 120),Z320,Z320⟩,⟨(R Z1356 u92 92),(R Z7528 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2828,Z4783⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z6713,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1588,Z7800,Z1588,Z1588⟩,Z3176,Z4976⟩,⟨⟨Z1006,Z6934,Z1006,Z1006⟩,(R Z1863 u40 40),Z3675,Z5265⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1249 u86 86) u120 120),Z7290,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,(R u49 Z2527 49),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R u16 Z358 16),(R Z5753 u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1419,Z7601,Z1419,Z1419⟩,Z2962,Z4837⟩,⟨⟨Z767,Z6781,Z767,Z767⟩,Z1610,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z5010 u126 126)⟩,⟨⟨(R Z1041 u92 92),Z6966,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2012,Z3722,Z5297⟩⟩,⟨⟨⟨Z172,(R Z5623 u126 126),Z172,Z172⟩,⟨Z1307,(R Z7424 u92 92),Z1307,Z1307⟩,(R u113 Z2613 113),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z5799,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z7695 u92 92),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R u107 Z3035 107),(R Z4866 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6843 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u16 Z1642 16),Z3455,(R (R (R Z5043 u56 56) u106 106) u120 120)⟩,⟨⟨Z1103,Z7002,Z1103,Z1103⟩,(R u45 (R u43 Z2115 43) 45),Z3859,(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z5660,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,Z7456,Z1323,Z1323⟩,(R u113 Z2708 113),(R Z4692 u106 106)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1546,(R Z7761 u92 92),Z1546,Z1546⟩,Z3078,(R Z4903 u126 126)⟩,⟨⟨Z988,Z6886,Z988,Z988⟩,Z1745,Z3589,(R Z5219 u86 86)⟩,⟨⟨Z1149,Z7073,Z1149,Z1149⟩,(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),Z3884,(R (R (R Z5460 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5539,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1203,(R Z7247 u128 128),Z1203,Z1203⟩,(R u113 Z2509 113),(R Z4224 u102 102)⟩,⟨⟨Z340,(R Z5729 u102 102),Z340,Z340⟩,⟨Z1363,Z7534,Z1363,Z1363⟩,(R Z2834 u120 120),(R (R Z4805 u86 86) u102 102)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6722,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1592,(R Z7831 u128 128),Z1592,Z1592⟩,(R Z3183 u46 46),(R (R Z4987 u56 56) u120 120)⟩,⟨⟨Z1016,Z6941,Z1016,Z1016⟩,(R Z1887 u108 108),Z3683,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1255,Z7399,Z1255,Z1255⟩,(R u113 Z2552 113),(R Z4492 u106 106)⟩,⟨⟨(R u16 Z370 16),(R (R Z5766 u102 102) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1425,Z7628,Z1425,Z1425⟩,Z2987,Z4848⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6788,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1614,Z3268,(R Z5015 u106 106)⟩,⟨⟨Z1083,Z6975,Z1083,Z1083⟩,(R Z2021 u40 40),Z3737,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨Z181,(R (R Z5630 u102 102) u126 126),Z181,Z181⟩,⟨Z1311,(R Z7434 u92 92),Z1311,Z1311⟩,Z2628,(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z475,(R (R Z5813 u56 56) u120 120),Z475,Z475⟩,⟨Z1523,Z7703,Z1523,Z1523⟩,(R u107 Z3044 107),(R (R (R Z4879 u56 56) u102 102) u120 120)⟩,⟨⟨Z925,Z6851,Z925,Z925⟩,(R (R Z1672 u80 80) u92 92),Z3463,(R (R (R Z5052 u56 56) u120 120) u126 126)⟩,⟨⟨Z1107,Z7007,Z1107,Z1107⟩,(R Z2178 u46 46),Z3866,(R (R Z5414 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5668 u56 56) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1327,Z7479,Z1327,Z1327⟩,Z2754,(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R u107 Z551 107),(R Z5850 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R Z7768 u92 92) u128 128),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,(R (R Z3102 u92 92) u108 108),(R Z4929 u102 102)⟩,⟨⟨Z992,(R Z6891 u92 92),Z992,Z992⟩,(R u43 Z1789 43),Z3596,Z5232⟩,⟨⟨Z1155,Z7109,Z1155,Z1155⟩,(R u43 Z2250 43),Z3984,(R (R Z5481 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5555 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1209,(R (R Z7256 u92 92) u128 128),Z1209,Z1209⟩,(R u113 Z2513 113),(R Z4248 u126 126)⟩,⟨⟨Z346,(R (R (R Z5739 u56 56) u106 106) u120 120),Z346,Z346⟩,⟨(R Z1407 u92 92),Z7569,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2838 u120 120),Z4816⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R Z6730 u128 128),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1602,(R Z7848 u128 128),Z1602,Z1602⟩,Z3232,(R Z4994 u102 102)⟩,⟨⟨Z1027,Z6950,Z1027,Z1027⟩,Z1953,Z3710,Z5282⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5606 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,Z7407,Z1286,Z1286⟩,(R u113 Z2557 113),Z4510⟩,⟨⟨Z385,(R (R Z5777 u106 106) u126 126),Z385,Z385⟩,⟨Z1431,(R Z7648 u92 92),Z1431,Z1431⟩,(R (R Z2998 u106 106) u126 126),Z4856⟩,⟨⟨(R u16 Z782 16),Z6797,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1619,Z3325,Z5028⟩,⟨⟨(R Z1093 u86 86),(R Z6982 u92 92),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2041,Z3763,(R Z5312 u126 126)⟩⟩,⟨⟨⟨Z190,(R Z5636 u126 126),Z190,Z190⟩,⟨Z1315,(R Z7443 u128 128),Z1315,Z1315⟩,Z2662,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5819 u56 56) u102 102) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1528,(R Z7737 u92 92),Z1528,Z1528⟩,Z3057,(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z933,(R Z6855 u128 128),Z933,Z933⟩,(R (R (R Z1676 u80 80) u92 92) u128 128),Z3531,(R (R Z5204 u56 56) u120 120)⟩,⟨⟨Z1111,Z7020,Z1111,Z1111⟩,(R u43 Z2213 43),Z3876,(R (R Z5435 u86 86) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z5683 u56 56) u102 102) u120 120),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1342,Z7492,Z1342,Z1342⟩,(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R Z4743 u102 102)⟩,⟨⟨Z565,(R (R (R Z5859 u56 56) u106 106) u120 120),Z565,Z565⟩,⟨Z1576,Z7787,Z1576,Z1576⟩,(R u45 Z3115 45),Z4936⟩,⟨⟨Z997,Z6897,Z997,Z997⟩,Z1837,Z3652,(R (R Z5243 u56 56) u120 120)⟩,⟨⟨Z1175,(R Z7192 u92 92),Z1175,Z1175⟩,(R u45 Z2309 45),(R (R Z4034 u56 56) u120 120),(R (R (R (R Z5495 u56 56) u86 86) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5568 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1232,(R Z7264 u128 128),Z1232,Z1232⟩,(R u113 Z2517 113),(R (R Z4337 u86 86) u102 102)⟩,⟨⟨Z351,(R (R Z5749 u56 56) u120 120),Z351,Z351⟩,⟨Z1414,(R Z7588 u92 92),Z1414,Z1414⟩,(R (R Z2942 u105 105) u125 125),(R Z4830 u102 102)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z6755,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,Z1606,Z3237,Z5001⟩,⟨⟨(R Z1036 u92 92),Z6956,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R (R Z1967 u40 40) u46 46),Z3716,(R (R Z5290 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1302,Z7414,Z1302,Z1302⟩,(R u113 Z2603 113),Z4542⟩,⟨⟨(R u104 Z395 104),(R Z5786 u126 126),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1490,Z7670,Z1490,Z1490⟩,(R u43 Z3018 43),(R Z4860 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6808 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u16 Z1631 16),Z3439,(R Z5035 u102 102)⟩,⟨⟨Z1099,(R Z6994 u92 92),Z1099,Z1099⟩,(R u112 (R u104 Z2093 104) 112),Z3823,(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1319,(R Z7449 u92 92),Z1319,Z1319⟩,(R Z2677 u120 120),(R (R (R Z4679 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R (R Z5832 u56 56) u102 102) u120 120),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u14 Z1535 14),(R Z7749 u92 92),(R u14 Z1535 14),(R u14 Z1535 14)⟩,Z3070,(R (R Z4898 u56 56) u120 120)⟩,⟨⟨Z983,Z6879,Z983,Z983⟩,(R u113 (R u65 Z1720 65) 113),Z3574,(R Z5211 u86 86)⟩,⟨⟨Z1115,Z7032,Z1115,Z1115⟩,(R u43 Z2225 43),Z3880,(R (R Z5446 u86 86) u102 102)⟩⟩,⟨⟨⟨Z309,(R (R Z5702 u56 56) u120 120),Z309,Z309⟩,⟨Z1352,Z7507,Z1352,Z1352⟩,Z2801,Z4774⟩,⟨⟨(R u16 Z582 16),(R Z5872 u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1582,Z7791,Z1582,Z1582⟩,Z3160,(R (R (R Z4962 u56 56) u86 86) u120 120)⟩,⟨⟨Z1002,Z6913,Z1002,Z1002⟩,Z1853,Z3665,(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z1180,Z7216,Z1180,Z1180⟩,(R u45 (R u43 Z2393 43) 45),Z4076,(R (R (R Z5505 u56 56) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5529,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,(R Z7238 u92 92),Z1191,Z1191⟩,(R u113 Z2506 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z328,(R (R Z5721 u56 56) u120 120),Z328,Z328⟩,⟨(R Z1359 u92 92),(R Z7529 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2830,(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6716,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1589,Z7825,Z1589,Z1589⟩,(R Z3179 u46 46),Z4978⟩,⟨⟨Z1007,Z6935,Z1007,Z1007⟩,(R u104 Z1869 104),Z3677,Z5267⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5583 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z7291 u128 128),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,(R u113 Z2549 113),(R Z4414 u126 126)⟩,⟨⟨(R u16 Z361 16),(R (R Z5757 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1420,(R Z7604 u128 128),Z1420,Z1420⟩,Z2965,(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z6782,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z1611,(R (R Z3262 u111 111) u128 128),Z5011⟩,⟨⟨Z1044,Z6967,Z1044,Z1044⟩,(R Z2017 u40 40),Z3724,(R (R (R Z5299 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z175,Z5624,Z175,Z175⟩,⟨Z1308,Z7425,Z1308,Z1308⟩,(R u113 Z2614 113),(R Z4584 u126 126)⟩,⟨⟨Z459,(R (R (R Z5803 u56 56) u106 106) u120 120),Z459,Z459⟩,⟨(R (R Z1518 u77 77) u125 125),(R (R Z7696 u92 92) u128 128),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,(R u107 Z3037 107),Z4867⟩,⟨⟨Z883,(R Z6844 u92 92),Z883,Z883⟩,(R u16 Z1644 16),Z3456,(R (R Z5045 u106 106) u126 126)⟩,⟨⟨Z1104,Z7004,Z1104,Z1104⟩,Z2175,Z3860,(R (R (R Z5404 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5662,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1324,Z7457,Z1324,Z1324⟩,(R u113 Z2714 113),(R (R Z4710 u56 56) u120 120)⟩,⟨⟨(R u107 Z545 107),(R (R Z5847 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z7762 u92 92) u128 128),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,Z3080,Z4924⟩,⟨⟨Z989,Z6887,Z989,Z989⟩,(R (R Z1778 u102 102) u106 106),Z3591,(R (R Z5220 u86 86) u126 126)⟩,⟨⟨Z1151,Z7078,Z1151,Z1151⟩,(R u43 Z2244 43),Z3885,(R Z5463 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5541,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1204,(R Z7248 u92 92),Z1204,Z1204⟩,(R u113 Z2510 113),(R Z4232 u106 106)⟩,⟨⟨Z341,(R (R Z5730 u102 102) u126 126),Z341,Z341⟩,⟨Z1383,Z7536,Z1383,Z1383⟩,(R Z2835 u120 120),(R (R (R Z4809 u56 56) u86 86) u120 120)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6726,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1599,(R Z7832 u128 128),Z1599,Z1599⟩,(R Z3184 u46 46),Z4988⟩,⟨⟨Z1019,Z6942,Z1019,Z1019⟩,(R u45 Z1892 45),Z3684,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5596 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1267,(R Z7401 u92 92),Z1267,Z1267⟩,(R u113 Z2553 113),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R Z376 u40 40),(R (R Z5770 u56 56) u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1426,(R Z7629 u128 128),Z1426,Z1426⟩,(R (R Z2993 u106 106) u126 126),Z4849⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z6789,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,Z1615,Z3271,(R (R Z5017 u56 56) u120 120)⟩,⟨⟨(R Z1089 u86 86),Z6978,(R Z1089 u86 86),(R Z1089 u86 86)⟩,(R u104 Z2028 104),Z3739,(R (R (R Z5308 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨Z184,(R Z5631 u102 102),Z184,Z184⟩,⟨Z1312,Z7435,Z1312,Z1312⟩,Z2648,(R Z4614 u126 126)⟩,⟨⟨(R u14 Z478 14),(R Z5814 u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u14 Z1525 14),(R Z7704 u128 128),(R u14 Z1525 14),(R u14 Z1525 14)⟩,(R u107 Z3045 107),(R Z4880 u102 102)⟩,⟨⟨(R Z930 u86 86),Z6852,(R Z930 u86 86),(R Z930 u86 86)⟩,(R (R Z1673 u92 92) u128 128),Z3464,(R (R Z5053 u56 56) u120 120)⟩,⟨⟨Z1108,(R Z7008 u128 128),Z1108,Z1108⟩,Z2179,Z3873,(R (R (R Z5427 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),Z5669,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1330,(R Z7482 u128 128),Z1330,Z1330⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4732 u126 126)⟩,⟨⟨(R u107 Z554 107),(R Z5852 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z7778,Z1572,Z1572⟩,(R (R (R Z3103 u92 92) u108 108) u128 128),Z4930⟩,⟨⟨Z993,Z6892,Z993,Z993⟩,(R u43 Z1792 43),Z3616,(R Z5233 u126 126)⟩,⟨⟨Z1160,Z7141,Z1160,Z1160⟩,(R u43 Z2251 43),Z4008,(R (R (R (R Z5484 u56 56) u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5559 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,Z7258,Z1212,Z1212⟩,(R u113 Z2514 113),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z347,(R Z5740 u106 106),Z347,Z347⟩,⟨(R Z1408 u92 92),Z7574,(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2839,(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u14 Z676 14),Z6736,(R u14 Z676 14),(R u14 Z676 14)⟩,Z1603,Z3234,(R (R Z4998 u56 56) u120 120)⟩,⟨⟨Z1028,Z6952,Z1028,Z1028⟩,Z1962,Z3712,Z5284⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5607,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1292,(R Z7410 u128 128),Z1292,Z1292⟩,(R u113 Z2558 113),Z4516⟩,⟨⟨(R u104 Z386 104),(R (R Z5783 u56 56) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1432,(R Z7649 u92 92),Z1432,Z1432⟩,Z2999,(R Z4857 u126 126)⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z6801,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,Z1620,Z3339,(R (R (R Z5032 u56 56) u102 102) u120 120)⟩,⟨⟨Z1096,Z6985,Z1096,Z1096⟩,(R (R Z2048 u101 101) u111 111),Z3769,(R (R (R Z5323 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5639 u56 56) u106 106) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z7444 u92 92),Z1316,Z1316⟩,Z2674,(R Z4666 u126 126)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z5821 u102 102) u126 126),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u14 Z1529 14),(R Z7739 u92 92),(R u14 Z1529 14),(R u14 Z1529 14)⟩,Z3063,Z4886⟩,⟨⟨(R Z934 u86 86),Z6866,(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R (R Z1677 u80 80) u92 92) u128 128),Z3540,Z5207⟩,⟨⟨Z1112,(R Z7021 u128 128),Z1112,Z1112⟩,(R u43 Z2214 43),Z3877,(R (R Z5437 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z5685 u102 102) u126 126),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1343,Z7496,Z1343,Z1343⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z573,(R (R (R Z5869 u56 56) u120 120) u126 126),Z573,Z573⟩,⟨Z1577,Z7788,Z1577,Z1577⟩,(R u45 Z3121 45),(R Z4953 u86 86)⟩,⟨⟨Z998,(R Z6900 u128 128),Z998,Z998⟩,Z1840,Z3653,Z5244⟩,⟨⟨Z1176,Z7193,Z1176,Z1176⟩,(R u45 Z2310 45),(R (R Z4036 u56 56) u120 120),(R (R Z5496 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1233,(R Z7277 u128 128),Z1233,Z1233⟩,(R u113 Z2518 113),(R (R (R Z4354 u56 56) u86 86) u120 120)⟩,⟨⟨Z353,(R Z5750 u126 126),Z353,Z353⟩,⟨Z1416,(R Z7593 u92 92),Z1416,Z1416⟩,Z2946,(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z6760,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,Z1607,Z3255,(R Z5004 u102 102)⟩,⟨⟨(R Z1037 u92 92),Z6959,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z1968 u46 46),Z3718,(R Z5291 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5615 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z7418,Z1304,Z1304⟩,(R u113 Z2604 113),Z4550⟩,⟨⟨(R u104 Z398 104),(R (R (R Z5792 u56 56) u102 102) u120 120),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1494,Z7683,Z1494,Z1494⟩,(R u107 Z3028 107),Z4861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6813,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u16 Z1633 16),Z3451,(R (R Z5038 u56 56) u120 120)⟩,⟨⟨Z1100,(R Z6996 u92 92),Z1100,Z1100⟩,(R (R u104 (R Z2098 u102 102) 104) u120 120),Z3830,(R (R Z5378 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),(R (R Z5649 u56 56) u120 120),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1320,(R Z7451 u92 92),Z1320,Z1320⟩,(R Z2679 u120 120),(R (R (R Z4680 u56 56) u106 106) u120 120)⟩,⟨⟨Z512,(R (R (R (R Z5833 u56 56) u102 102) u120 120) u126 126),Z512,Z512⟩,⟨(R u14 Z1536 14),(R Z7752 u92 92),(R u14 Z1536 14),(R u14 Z1536 14)⟩,Z3073,(R (R (R Z4899 u56 56) u120 120) u126 126)⟩,⟨⟨Z984,(R Z6880 u128 128),Z984,Z984⟩,Z1742,Z3575,(R (R Z5214 u86 86) u102 102)⟩,⟨⟨Z1119,(R Z7033 u128 128),Z1119,Z1119⟩,(R u107 Z2238 107),Z3881,(R (R (R Z5450 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z310,(R (R (R Z5703 u56 56) u120 120) u126 126),Z310,Z310⟩,⟨Z1353,(R Z7522 u92 92),Z1353,Z1353⟩,Z2804,(R Z4776 u102 102)⟩,⟨⟨Z589,Z6133,Z589,Z589⟩,⟨Z1584,Z7792,Z1584,Z1584⟩,Z3169,(R Z4965 u86 86)⟩,⟨⟨Z1003,(R Z6916 u128 128),Z1003,Z1003⟩,(R Z1858 u40 40),Z3671,Z5257⟩,⟨⟨Z1183,(R Z7217 u92 92),Z1183,Z1183⟩,(R u45 (R u43 Z2394 43) 45),Z4084,(R (R Z5517 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17605 ok17605)
