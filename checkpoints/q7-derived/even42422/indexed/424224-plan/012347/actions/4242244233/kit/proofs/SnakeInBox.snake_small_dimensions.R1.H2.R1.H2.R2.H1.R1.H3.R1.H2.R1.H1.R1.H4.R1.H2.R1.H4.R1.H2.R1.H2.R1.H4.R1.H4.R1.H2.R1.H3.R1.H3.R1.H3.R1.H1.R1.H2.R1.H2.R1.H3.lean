import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28395 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220441) (lf 3589) (lf 3589)) (node (lf 6587435529) (lf 8948394743058448) (lf 6587435529) (lf 6587435529)) (node (lf 8036632798268098) (lf 14043226085430) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61196965) (lf 11700577260552) (lf 61196965) (lf 61196965))) (node (node (lf 22722978441) (lf 218455) (lf 22722978441) (lf 22722978441)) (node (lf 14911036971) (lf 7259958260816920) (lf 14911036971) (lf 14911036971)) (node (lf 31867642573) (lf 33855434848) (lf 31867642573) (lf 31867642573)) (node (lf 15195216429) (lf 32779558924) (lf 15195216429) (lf 15195216429))) (node (node (lf 10884489737) (lf 21915287568) (lf 10884489737) (lf 10884489737)) (node (lf 124595) (lf 11840981587998) (lf 124595) (lf 124595)) (node (lf 108179) (lf 16795911120916) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 7331290688813092) (lf 15194169905) (lf 15194169905))) (node (node (lf 15277104901262) (lf 14594751899712) (lf 15277104901262) (lf 15277104901262)) (node (lf 99005) (lf 8951009304419368) (lf 99005) (lf 99005)) (node (lf 108235) (lf 32002333744) (lf 108235) (lf 108235)) (node (lf 16807942717) (lf 8176268602279996) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 83603) (lf 199979) (lf 83603) (lf 83603)) (node (lf 15965644998792) (lf 8950044010512400) (lf 15965644998792) (lf 15965644998792)) (node (lf 9816541705) (lf 7262025213843520) (lf 9816541705) (lf 9816541705)) (node (lf 61197991) (lf 17617723096072) (lf 61197991) (lf 61197991))) (node (node (lf 13904191757451) (lf 207209) (lf 13904191757451) (lf 13904191757451)) (node (lf 5444222897720151054) (lf 7050088977301528) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 32132931275) (lf 15349980363784) (lf 32132931275) (lf 32132931275)) (node (lf 32408705709) (lf 15970863194124) (lf 32408705709) (lf 32408705709))) (node (node (lf 22295061) (lf 14590446446616) (lf 22295061) (lf 22295061)) (node (lf 64322213) (lf 8457464676646942) (lf 64322213) (lf 64322213)) (node (lf 45591) (lf 15972892200996) (lf 45591) (lf 45591)) (node (lf 16593399697616) (lf 8386959566732326) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 49729) (lf 26894712904) (lf 49729) (lf 49729)) (node (lf 17062194719) (lf 7261197895761964) (lf 17062194719) (lf 17062194719)) (node (lf 47693) (lf 16383604743228) (lf 47693) (lf 47693)) (node (lf 9024618898766012) (lf 17623375990852) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 51718789) (lf 208179) (lf 51718789) (lf 51718789)) (node (lf 8200149547) (lf 7188490004479000) (lf 8200149547) (lf 8200149547)) (node (lf 31327621769) (lf 16518473629760) (lf 31327621769) (lf 31327621769)) (node (lf 6489413298765205544) (lf 19876816908) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 23526186631) (lf 207221) (lf 23526186631) (lf 23526186631)) (node (lf 6589012521) (lf 14039199553560) (lf 6589012521) (lf 6589012521)) (node (lf 10892382737) (lf 28371355660) (lf 10892382737) (lf 10892382737)) (node (lf 17074802223) (lf 6696458010512404) (lf 17074802223) (lf 17074802223))) (node (node (lf 40185491) (lf 21231584798) (lf 40185491) (lf 40185491)) (node (lf 64843431) (lf 16513912332318) (lf 64843431) (lf 64843431)) (node (lf 102039) (lf 14527770435622) (lf 102039) (lf 102039)) (node (lf 66448101) (lf 8597928898754602) (lf 66448101) (lf 66448101))) (node (node (lf 5263725831013024772) (lf 34134096992) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66944671) (lf 8953346303516716) (lf 66944671) (lf 66944671)) (node (lf 54885) (lf 34420663912) (lf 54885) (lf 54885)) (lf 9024756338244798))) (node (node (node (lf 6977933276680327) (lf 206149) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14645746213) (lf 11565298372632) (lf 14645746213) (lf 14645746213)) (node (lf 8247326714725514) (lf 17344721109068) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 16240104983564) (lf 29152811) (lf 29152811))) (node (node (lf 4464141) (lf 210303) (lf 4464141) (lf 4464141)) (node (lf 8737018385) (lf 8953343619162136) (lf 8737018385) (lf 8737018385)) (node (lf 32401366729) (lf 15972886433806) (lf 32401366729) (lf 32401366729)) (node (lf 34288291503) (lf 6696460157996068) (lf 34288291503) (lf 34288291503))) (node (node (lf 41760403) (lf 13770113454126) (lf 41760403) (lf 41760403)) (node (lf 50161323) (lf 7190828614189096) (lf 50161323) (lf 50161323)) (node (lf 56988313) (lf 14526160865322) (lf 56988313) (lf 56988313)) (node (lf 13237654830239832) (lf 16244131530800) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 31050257063) (lf 8454714018508816) (lf 31050257063) (lf 31050257063)) (node (lf 101059) (lf 14591908161582) (lf 101059) (lf 101059)) (node (lf 124611) (lf 16236078438408) (lf 124611) (lf 124611)) (lf 209815)))) (node (node (node (node (lf 4650039322884967428) (lf 199973) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10421727417093156) (lf 6767375974161424) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 8036632797480068) (lf 24459132982) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342725) (lf 13487288901640) (lf 64342725) (lf 64342725))) (node (node (lf 5921439234722948) (lf 213345) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8468585999) (lf 11977621527576) (lf 8468585999) (lf 8468585999)) (node (lf 16245767640260) (lf 28364553770) (lf 16245767640260) (lf 16245767640260)) (node (lf 6561611630827837484) (lf 15968178829324) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 27955371144) (lf 13421544225816) (lf 27955371144) (lf 27955371144)) (node (lf 91797) (lf 7471065300229150) (lf 91797) (lf 91797)) (node (lf 6128983214411523092) (lf 14522669618212) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955628752379952) (lf 17617461999652) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7824008685366414) (lf 26222837824) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 129725) (lf 22580084776) (lf 129725) (lf 129725)) (node (lf 104091) (lf 67223088) (lf 104091) (lf 104091)) (node (lf 13378667731269692) (lf 8317830725410876) (lf 13378667731269692) (lf 13378667731269692)))) (node (node (node (lf 5509637) (lf 208171) (lf 5509637) (lf 5509637)) (node (lf 5372023466279846922) (lf 16512031178768) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112033289) (lf 8880506341988416) (lf 14112033289) (lf 14112033289)) (node (lf 60657319) (lf 8317823746088968) (lf 60657319) (lf 60657319))) (node (node (lf 10346570253) (lf 203117) (lf 10346570253) (lf 10346570253)) (node (lf 25681548943) (lf 13214565826584) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252632262) (lf 28358748172) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019318445) (lf 34420609036) (lf 34019318445) (lf 34019318445))) (node (node (lf 28628560531) (lf 16518886776856) (lf 28628560531) (lf 28628560531)) (node (lf 93751) (lf 13765126950942) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 16385209064484) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 124531) (lf 17620146888742) (lf 124531) (lf 124531))) (node (node (lf 18979) (lf 27431583820) (lf 18979) (lf 18979)) (node (lf 50691743) (lf 13217256472620) (lf 50691743) (lf 50691743)) (node (lf 66435789) (lf 34409070140) (lf 66435789) (lf 66435789)) (node (lf 17076903487) (lf 17624997619822) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 3936775) (lf 220471) (lf 3936775) (lf 3936775)) (node (lf 6051088909) (lf 8455127409114136) (lf 6051088909) (lf 6051088909)) (node (lf 8177095005538440) (lf 16518475735104) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333388969) (lf 34398545932) (lf 31333388969) (lf 31333388969))) (node (node (lf 27829019279) (lf 214393) (lf 27829019279) (lf 27829019279)) (node (lf 8737021481) (lf 14176638508056) (lf 8737021481) (lf 8737021481)) (node (lf 10891858449) (lf 31999187980) (lf 10891858449) (lf 10891858449)) (node (lf 34288819947) (lf 6626364143719444) (lf 34288819947) (lf 34288819947))) (node (node (lf 41758343) (lf 16518888349726) (lf 41758343) (lf 41758343)) (node (lf 98999) (lf 6767379195386920) (lf 98999) (lf 98999)) (node (lf 25473621) (lf 16383598976038) (lf 25473621) (lf 25473621)) (node (lf 33354359) (lf 13081949796400) (lf 33354359) (lf 33354359))) (node (node (lf 23264053893) (lf 17488621141116) (lf 23264053893) (lf 23264053893)) (node (lf 34275679903) (lf 7050091930091566) (lf 34275679903) (lf 34275679903)) (node (lf 6381115388755739682) (lf 34421718636) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560932545))) (node (node (node (lf 4757210232804084740) (lf 212301) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31855040165) (lf 8948395816800280) (lf 31855040165) (lf 31855040165)) (node (lf 14651005453) (lf 8951426721556558) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 13491852301324) (lf 62248619) (lf 62248619))) (node (node (lf 6581132809) (lf 217471) (lf 6581132809) (lf 6581132809)) (node (lf 5480322201191733288) (lf 6133646834028574) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 28105347729) (lf 15346762271764) (lf 28105347729) (lf 28105347729)) (node (lf 8460704723606702) (lf 6626366291203108) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 79499) (lf 17340694562350) (lf 79499) (lf 79499)) (node (lf 65889963) (lf 13216719601704) (lf 65889963) (lf 65889963)) (node (lf 42571) (lf 16383600024618) (lf 42571) (lf 42571)) (node (lf 33355379) (lf 34414305328) (lf 33355379) (lf 33355379))) (node (node (lf 6415535501558918) (lf 5921851526102032) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11428729413) (lf 23385391150) (lf 11428729413) (lf 11428729413)) (node (lf 30724709) (lf 7328125834763272) (lf 30724709) (lf 30724709)) (lf 201993)))) (node (node (node (node (lf 83589) (lf 208165) (lf 83589) (lf 83589)) (node (lf 31317118629) (lf 7050087903559696) (lf 31317118629) (lf 31317118629)) (node (lf 19172871) (lf 7191381591232576) (lf 19172871) (lf 19172871)) (node (lf 29151847) (lf 34395414536) (lf 29151847) (lf 29151847))) (node (node (lf 7048439728771718) (lf 220075) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14910510631) (lf 7190139271932952) (lf 14910510631) (lf 14910510631)) (node (lf 106063) (lf 14521856968712) (lf 106063) (lf 106063)) (node (lf 34019333837) (lf 34409052172) (lf 34019333837) (lf 34019333837))) (node (node (lf 54600328) (lf 13423691717656) (lf 54600328) (lf 54600328)) (node (lf 64317093) (lf 12528176360478) (lf 64317093) (lf 64317093)) (node (lf 7755433910044820) (lf 14523743364132) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255401) (lf 13078997000230) (lf 34557255401) (lf 34557255401))) (node (node (lf 49695) (lf 26222850112) (lf 49695) (lf 49695)) (node (lf 66419373) (lf 8953345766645800) (lf 66419373) (lf 66419373)) (node (lf 25475669) (lf 15349993995324) (lf 25475669) (lf 25475669)) (node (lf 34560404189) (lf 17623373893692) (lf 34560404189) (lf 34560404189)))) (node (node (node (lf 9705989) (lf 201009) (lf 9705989) (lf 9705989)) (node (lf 31587130027) (lf 8882973800718352) (lf 31587130027) (lf 31587130027)) (node (lf 5912387943877872648) (lf 14182013508672) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16267922985) (lf 17624970881032) (lf 16267922985) (lf 16267922985))) (node (node (lf 10615529999) (lf 201071) (lf 10615529999) (lf 10615529999)) (node (lf 32128196263) (lf 8950045084254232) (lf 32128196263) (lf 32128196263)) (node (lf 8389164117101710) (lf 28364526604) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8882986311850156) (lf 34423760908) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 55915157) (lf 13423693290526) (lf 55915157) (lf 55915157)) (node (lf 10911423350197270) (lf 14040004859934) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126681) (lf 14522670142502) (lf 126681) (lf 126681)) (node (lf 125557) (lf 15965762904106) (lf 125557) (lf 125557))) (node (node (lf 84643) (lf 27700019278) (lf 84643) (lf 84643)) (node (lf 25954180767) (lf 8458291189422124) (lf 25954180767) (lf 25954180767)) (node (lf 48719) (lf 16795922131006) (lf 48719) (lf 48719)) (lf 13449173378055230))) (node (node (node (lf 37556871) (lf 211265) (lf 37556871) (lf 37556871)) (node (lf 14641550861) (lf 6063277284020248) (lf 14641550861) (lf 14641550861)) (node (lf 104011) (lf 17480549986368) (lf 104011) (lf 104011)) (node (lf 16524007557320) (lf 14315683858444) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 27824823943) (lf 221561) (lf 27824823943) (lf 27824823943)) (node (lf 15183667759) (lf 14588955371544) (lf 15183667759) (lf 15183667759)) (node (lf 15192072777) (lf 14521858541582) (lf 15192072777) (lf 15192072777)) (node (lf 32409243343) (lf 16237689069588) (lf 32409243343) (lf 32409243343))) (node (node (lf 78361) (lf 17480961031198) (lf 78361) (lf 78361)) (node (lf 50687641) (lf 11979762719784) (lf 50687641) (lf 50687641)) (node (lf 25473609) (lf 34415135782) (lf 25473609) (lf 25473609)) (node (lf 64874167) (lf 16243057784880) (lf 64874167) (lf 64874167))) (node (node (lf 60119717) (lf 6132545443344400) (lf 60119717) (lf 60119717)) (node (lf 17071677) (lf 13217518616622) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 34423815796) (lf 117443) (lf 117443)) (lf 17695063007424))) (node (node (node (lf 20573393543) (lf 206161) (lf 20573393543) (lf 20573393543)) (node (lf 31720821924) (lf 7470927055968280) (lf 31720821924) (lf 31720821924)) (node (lf 5984585725245949964) (lf 16521157984340) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65918635) (lf 16790399767564) (lf 65918635) (lf 65918635))) (node (node (lf 4463113) (lf 13421542128656) (lf 4463113) (lf 4463113)) (node (lf 5480322201191206928) (lf 7189178004557854) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 16520780028048) (lf 14523739169812) (lf 16520780028048) (lf 16520780028048)) (node (lf 123505) (lf 13078728564772) (lf 123505) (lf 123505))) (node (node (lf 31245) (lf 17480967322678) (lf 31245) (lf 31245)) (node (lf 17205419922586) (lf 8458015774642216) (lf 17205419922586) (lf 17205419922586)) (node (lf 114397) (lf 28366627888) (lf 114397) (lf 114397)) (node (lf 66451179) (lf 16799258171440) (lf 66451179) (lf 66451179))) (node (node (lf 8104935922943110) (lf 10877029858320) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28642218693) (lf 7261199237939254) (lf 28642218693) (lf 28642218693)) (node (lf 28625477) (lf 5851894024521736) (lf 28625477) (lf 28625477)) (lf 206093)))) (node (node (node (node (lf 83591) (lf 207143) (lf 83591) (lf 83591)) (node (lf 44386953) (lf 13213492084752) (lf 44386953) (lf 44386953)) (node (lf 60661447) (lf 8458018995867712) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 8175711867140104) (lf 29150759) (lf 29150759))) (node (node (lf 11279883) (lf 204131) (lf 11279883) (lf 11279883)) (node (lf 14910508559) (lf 8456776676568088) (lf 14910508559) (lf 14910508559)) (node (lf 6020121941324106766) (lf 14522662278152) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408718029) (lf 34409577484) (lf 32408718029) (lf 32408718029))) (node (node (lf 7400970914441363) (lf 13426107645976) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 125629) (lf 7190827272011806) (lf 125629) (lf 125629)) (node (lf 45651) (lf 15349987703844) (lf 45651) (lf 45651)) (node (lf 32408720081) (lf 6697972254930982) (lf 32408720081) (lf 32408720081))) (node (node (lf 33305) (lf 17480969944128) (lf 33305) (lf 33305)) (node (lf 17062723119) (lf 6767929488075820) (lf 17062723119) (lf 17062723119)) (node (lf 24422989) (lf 15971287879740) (lf 24422989) (lf 24422989)) (node (lf 34021431997) (lf 17624179203132) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 39129733) (lf 199987) (lf 39129733) (lf 39129733)) (node (lf 61693611) (lf 6132958833949720) (lf 61693611) (lf 61693611)) (node (lf 31327621829) (lf 8458843629594688) (lf 31327621829) (lf 31327621829)) (node (lf 15194165801) (lf 34396969996) (lf 15194165801) (lf 15194165801))) (node (node (lf 21378702987) (lf 215409) (lf 21378702987) (lf 21378702987)) (node (lf 16380782793894) (lf 8880226095370264) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187877453) (lf 28366627852) (lf 15187877453) (lf 15187877453)) (node (lf 17075330639) (lf 17617456232462) (lf 17075330639) (lf 17075330639))) (node (node (lf 8139287) (lf 13426109218846) (lf 8139287) (lf 8139287)) (node (lf 10915272581729302) (lf 16513910226974) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 108183) (lf 14525086070822) (lf 108183) (lf 108183)) (node (lf 13097123365570644) (lf 6909079025907754) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 84517) (lf 32263430240) (lf 84517) (lf 84517)) (node (lf 50163359) (lf 16515789275180) (lf 50163359) (lf 50163359)) (node (lf 130783) (lf 16795923703876) (lf 130783) (lf 130783)) (lf 34560925375))) (node (node (node (lf 39657095) (lf 198981) (lf 39657095) (lf 39657095)) (node (lf 8200149517) (lf 7048439709847576) (lf 8200149517) (lf 8200149517)) (node (lf 54368971) (lf 17481623715912) (lf 54368971) (lf 54368971)) (node (lf 16524007542952) (lf 34402748428) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 7259957204161670) (lf 212349) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15179471401) (lf 16513104920600) (lf 15179471401) (lf 15179471401)) (node (lf 6056785156821258256) (lf 29967802382) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 32409231023) (lf 8386957150813204) (lf 32409231023) (lf 32409231023))) (node (node (lf 40184457) (lf 13217267744812) (lf 40184457) (lf 40184457)) (node (lf 50680473) (lf 7260510164118568) (lf 50680473) (lf 50680473)) (node (lf 23368217) (lf 14523744937002) (lf 23368217) (lf 23368217)) (node (lf 17487962426550) (lf 16380765699120) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 5298136284355380230) (lf 7188076613873680) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 67470015) (lf 8950048037044270) (lf 67470015) (lf 67470015)) (node (lf 118435) (lf 18266200072) (lf 118435) (lf 118435)) (lf 203659))) (node (node (node (lf 20573393541) (lf 221525) (lf 20573393541) (lf 20573393541)) (node (lf 89647) (lf 8878301950007320) (lf 89647) (lf 89647)) (node (lf 31864494795) (lf 8953351672225876) (lf 31864494795) (lf 31864494795)) (node (lf 15195231821) (lf 26324525068) (lf 15195231821) (lf 15195231821))) (node (node (lf 21242381) (lf 13216054804496) (lf 21242381) (lf 21242381)) (node (lf 21043474088978) (lf 8455815409192990) (lf 21043474088978) (lf 21043474088978)) (node (lf 43603) (lf 14527765717012) (lf 43603) (lf 43603)) (node (lf 15195742769) (lf 16377276031012) (lf 15195742769) (lf 15195742769))) (node (node (lf 16530959) (lf 14044996081728) (lf 16530959) (lf 16530959)) (node (lf 17070637) (lf 8458290652551208) (lf 17070637) (lf 17070637)) (node (lf 113307) (lf 28371355696) (lf 113307) (lf 113307)) (node (lf 130811) (lf 8316454993688626) (lf 130811) (lf 130811))) (node (node (lf 14103629349) (lf 6766963657297936) (lf 14103629349) (lf 14103629349)) (node (lf 30791801541) (lf 13218598649910) (lf 30791801541) (lf 30791801541)) (node (lf 26511909) (lf 8174062599686152) (lf 26511909) (lf 26511909)) (lf 206101))))) (node (node (node (node (node (lf 5637) (lf 210207) (lf 5637) (lf 5637)) (node (lf 14105727525) (lf 6767238535206928) (lf 14105727525) (lf 14105727525)) (node (lf 7473132551373956) (lf 14180665039926) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64346853) (lf 6626362533106696) (lf 64346853) (lf 64346853))) (node (node (lf 27017945737) (lf 212315) (lf 27017945737) (lf 27017945737)) (node (lf 8468586023) (lf 7471064494922776) (lf 8468586023) (lf 8468586023)) (node (lf 31867640517) (lf 34124394592) (lf 31867640517) (lf 31867640517)) (node (lf 16805829165) (lf 67133452) (lf 16805829165) (lf 16805829165))) (node (node (lf 21258769) (lf 19352552976) (lf 21258769) (lf 21258769)) (node (lf 63794867) (lf 8878302755313694) (lf 63794867) (lf 63794867)) (node (lf 15725791765) (lf 34415126548) (lf 15725791765) (lf 15725791765)) (node (lf 12955629021876304) (lf 8175715625236516) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 15281266963606) (lf 25795002403) (lf 15281266963606) (lf 15281266963606)) (node (lf 50690733) (lf 14591102855208) (lf 50690733) (lf 50690733)) (node (lf 128723) (lf 32804497456) (lf 128723) (lf 128723)) (node (lf 13378667733375068) (lf 8317006091683900) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 99987) (lf 203051) (lf 99987) (lf 99987)) (node (lf 87595) (lf 14038132103184) (lf 87595) (lf 87595)) (node (lf 14112034313) (lf 7473131447949376) (lf 14112034313) (lf 14112034313)) (node (lf 62770887) (lf 7331836686534664) (lf 62770887) (lf 62770887))) (node (node (lf 11803147) (lf 209257) (lf 11803147) (lf 11803147)) (node (lf 25681548967) (lf 7190826466705432) (lf 25681548967) (lf 25681548967)) (node (lf 28105873039) (lf 15972884860936) (lf 28105873039) (lf 28105873039)) (node (lf 34019330765) (lf 16245742149644) (lf 34019330765) (lf 34019330765))) (node (node (lf 22292997) (lf 14594741413912) (lf 22292997) (lf 22292997)) (node (lf 64322197) (lf 13215377424414) (lf 64322197) (lf 64322197)) (node (lf 60999) (lf 16246159497252) (lf 60999) (lf 60999)) (node (lf 17624595028176) (lf 8598065800838182) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 25440785) (lf 17344202864712) (lf 25440785) (lf 25440785)) (node (lf 17062190623) (lf 7472304129867820) (lf 17062190623) (lf 17062190623)) (node (lf 64093) (lf 16795921606716) (lf 64093) (lf 64093)) (node (lf 8918858818762940) (lf 17623379136592) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 51726981) (lf 210231) (lf 51726981) (lf 51726981)) (node (lf 6588487181) (lf 7258858749180952) (lf 6588487181) (lf 6588487181)) (node (lf 31329718921) (lf 25801310272) (lf 31329718921) (lf 31329718921)) (node (lf 6489413298764681256) (lf 12939141589004) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 27821153927) (lf 203659) (lf 27821153927) (lf 27821153927)) (node (lf 8737021485) (lf 8458288505067544) (lf 8737021485) (lf 8737021485)) (node (lf 15192072783) (lf 28374507532) (lf 15192072783) (lf 15192072783)) (node (lf 17074789935) (lf 8314939138657300) (lf 17074789935) (lf 17074789935))) (node (node (lf 41759383) (lf 21918957598) (lf 41759383) (lf 41759383)) (node (lf 25683644055) (lf 6767241756432424) (lf 25683644055) (lf 25683644055)) (node (lf 126615) (lf 15971282112550) (lf 126615) (lf 126615)) (node (lf 66448085) (lf 17617463572522) (lf 66448085) (lf 66448085))) (node (node (lf 10280713976038404) (lf 34142485600) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25683648159) (lf 6767929756511278) (lf 25683648159) (lf 25683648159)) (node (lf 58981) (lf 16386966215788) (lf 58981) (lf 58981)) (lf 9024755801373886))) (node (node (node (lf 70153) (lf 213321) (lf 70153) (lf 70153)) (node (lf 14641547789) (lf 8455814603886616) (lf 14641547789) (lf 14641547789)) (node (lf 105037) (lf 17482160586828) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 34403273740) (lf 62773995) (lf 62773995))) (node (node (lf 6581132813) (lf 211867) (lf 6581132813) (lf 6581132813)) (node (lf 15183667753) (lf 17475181277208) (lf 15183667753) (lf 15183667753)) (node (lf 28105872017) (lf 16385203297294) (lf 28105872017) (lf 28105872017)) (node (lf 34288279215) (lf 7329778860313636) (lf 34288279215) (lf 34288279215))) (node (node (lf 41760395) (lf 23396663342) (lf 41760395) (lf 41760395)) (node (lf 50157211) (lf 7261197358891048) (lf 50157211) (lf 50157211)) (node (lf 48733) (lf 14527771484202) (lf 48733) (lf 48733)) (node (lf 25854794584152) (lf 34411153456) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 31052354215) (lf 10464719286288) (lf 31052354215) (lf 31052354215)) (node (lf 102083) (lf 8458841213675566) (lf 102083) (lf 102083)) (node (lf 100003) (lf 34395396104) (lf 100003) (lf 100003)) (lf 222127)))) (node (node (node (node (lf 69253) (lf 202021) (lf 69253) (lf 69253)) (node (lf 10421727417093128) (lf 11976541494288) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 101959) (lf 17341768319030) (lf 101959) (lf 101959)) (node (lf 64342693) (lf 14311925768200) (lf 64342693) (lf 64342693))) (node (node (lf 7047339141565572) (lf 215393) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14914708015) (lf 8878439388961816) (lf 14914708015) (lf 14914708015)) (node (lf 16247379040970) (lf 28369272380) (lf 16247379040970) (lf 16247379040970)) (node (lf 34020383467) (lf 16243057784844) (lf 34020383467) (lf 34020383467))) (node (node (lf 27955371144) (lf 11566789447704) (lf 27955371144) (lf 27955371144)) (node (lf 125619) (lf 11978420542494) (lf 125619) (lf 125619)) (node (lf 6128982939130169364) (lf 15347303339044) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32409246441) (lf 8177090014781476) (lf 32409246441) (lf 32409246441))) (node (node (lf 15897) (lf 16518487007296) (lf 15897) (lf 15897)) (node (lf 66419373) (lf 17339889270824) (lf 66419373) (lf 66419373)) (node (lf 128667) (lf 14525089216562) (lf 128667) (lf 128667)) (node (lf 13378666925963324) (lf 17620152655932) (lf 13378666925963324) (lf 13378666925963324)))) (node (node (node (lf 9703941) (lf 212269) (lf 9703941) (lf 9703941)) (node (lf 10492233063875594) (lf 19358859280) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14114132489) (lf 7473268886903872) (lf 14114132489) (lf 14114132489)) (node (lf 8671741968485542) (lf 8388192490790920) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 20208141) (lf 207213) (lf 20208141) (lf 20208141)) (node (lf 32128196267) (lf 8457463871340568) (lf 32128196267) (lf 32128196267)) (node (lf 7825252091006094) (lf 28362950668) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8882986311862476) (lf 16799258171404) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 55913107) (lf 26212364312) (lf 55913107) (lf 55913107)) (node (lf 8470160935) (lf 8458014432464926) (lf 8470160935) (lf 8470160935)) (node (lf 111315) (lf 16795915315236) (lf 111315) (lf 111315)) (node (lf 30729779) (lf 17624978745382) (lf 30729779) (lf 30729779))) (node (node (lf 20003) (lf 17344739735628) (lf 20003) (lf 20003)) (node (lf 66945727) (lf 8879679023906860) (lf 66945727) (lf 66945727)) (node (lf 33880910028) (lf 34418292796) (lf 33880910028) (lf 33880910028)) (lf 13449173917031518))) (node (node (node (lf 10228231) (lf 203069) (lf 10228231) (lf 10228231)) (node (lf 14641550885) (lf 10878109891608) (lf 14641550885) (lf 14641550885)) (node (lf 8177644761352328) (lf 8882980243169344) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669449) (lf 11704333781004) (lf 32407669449) (lf 32407669449))) (node (node (lf 23529856651) (lf 215971) (lf 23529856651) (lf 23529856651)) (node (lf 6589010449) (lf 8458425944022040) (lf 6589010449) (lf 6589010449)) (node (lf 15192072781) (lf 32804497420) (lf 15192072781) (lf 15192072781)) (node (lf 32409245391) (lf 12939141603348) (lf 32409245391) (lf 32409245391))) (node (node (lf 48053911) (lf 26213937182) (lf 48053911) (lf 48053911)) (node (lf 93865) (lf 7189591663598632) (lf 93865) (lf 93865)) (node (lf 23374409) (lf 16385209588774) (lf 23374409) (lf 23374409)) (node (lf 31780407) (lf 13494268229680) (lf 31780407) (lf 31780407))) (node (node (lf 44386949) (lf 5569595485728784) (lf 44386949) (lf 44386949)) (node (lf 8950050333482142) (lf 7190829419495470) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 118501) (lf 16799551514734) (lf 118501) (lf 118501)) (lf 34560926401))) (node (node (node (lf 4758337232222555140) (lf 210255) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31859235499) (lf 6133920906631192) (lf 31859235499) (lf 31859235499)) (node (lf 14649952781) (lf 27680358478) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 15965762901004) (lf 65920747) (lf 65920747))) (node (node (lf 10876100105) (lf 219519) (lf 10876100105) (lf 10876100105)) (node (lf 5480321169996402704) (lf 6415121812836382) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 32401365649) (lf 14522665423892) (lf 32401365649) (lf 32401365649)) (node (lf 8953355324464302) (lf 8315216164049956) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 31259) (lf 17480965225518) (lf 31259) (lf 31259)) (node (lf 13081980261530) (lf 8950047231737896) (lf 13081980261530) (lf 13081980261530)) (node (lf 63059) (lf 16385210637354) (lf 63059) (lf 63059)) (node (lf 33355371) (lf 16248963387440) (lf 33355371) (lf 33355371))) (node (node (lf 8104935923207842) (lf 6132957760207888) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5840188786643076100) (lf 17340694577198) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576901) (lf 17611280620552) (lf 27576901) (lf 27576901)) (lf 206089)))) (node (node (node (node (lf 99973) (lf 197927) (lf 99973) (lf 99973)) (node (lf 44387977) (lf 7190825392963600) (lf 44387977) (lf 44387977)) (node (lf 54366919) (lf 7261750335934528) (lf 54366919) (lf 54366919)) (node (lf 31248999) (lf 7330599735944200) (lf 31248999) (lf 31248999))) (node (node (lf 7048439728771716) (lf 197987) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14910510607) (lf 7260508016634904) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 15346490689544) (lf 14919441935) (lf 14919441935)) (node (lf 34019333805) (lf 15968447265804) (lf 34019333805) (lf 34019333805))) (node (node (lf 75283) (lf 12528862129176) (lf 75283) (lf 75283)) (node (lf 64317077) (lf 8456777481874462) (lf 64317077) (lf 64317077)) (node (lf 8600134121530516) (lf 14525085546532) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244369) (lf 14315952300070) (lf 32409244369) (lf 32409244369))) (node (node (lf 25443865) (lf 17343120734272) (lf 25443865) (lf 25443865)) (node (lf 97855) (lf 6767379732257836) (lf 97855) (lf 97855)) (node (lf 25475661) (lf 14526165583932) (lf 25475661) (lf 25475661)) (node (lf 34560400093) (lf 8390123615475772) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 18094597) (lf 203057) (lf 18094597) (lf 18094597)) (node (lf 45438603) (lf 8953342545420304) (lf 45438603) (lf 45438603)) (node (lf 5912387943877871624) (lf 8880643780942912) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021221) (lf 19071507468) (lf 16270021221) (lf 16270021221))) (node (node (lf 10615537167) (lf 205711) (lf 10615537167) (lf 10615537167)) (node (lf 32123997839) (lf 7261744967225368) (lf 32123997839) (lf 32123997839)) (node (lf 107089) (lf 29975139340) (lf 107089) (lf 107089)) (node (lf 8882779749193900) (lf 14312731074574) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 55913093) (lf 13215362729502) (lf 55913093) (lf 55913093)) (node (lf 10915272581735462) (lf 8950870523287582) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 111255) (lf 15347303863334) (lf 111255) (lf 111255)) (node (lf 16271074901) (lf 16240641859626) (lf 16271074901) (lf 16271074901))) (node (node (lf 85667) (lf 28505325652) (lf 85667) (lf 85667)) (node (lf 34276212399) (lf 14179322862636) (lf 34276212399) (lf 34276212399)) (node (lf 65119) (lf 34415148094) (lf 65119) (lf 65119)) (lf 6885977045520137278))) (node (node (node (lf 39654023) (lf 215361) (lf 39654023) (lf 39654023)) (node (lf 8200149541) (lf 6133646028722200) (lf 8200149541) (lf 8200149541)) (node (lf 20748875) (lf 8954173621598272) (lf 20748875) (lf 20748875)) (node (lf 16524007557288) (lf 15964957591564) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 27829026447) (lf 199555) (lf 27829026447) (lf 27829026447)) (node (lf 15179472401) (lf 8458838260885528) (lf 15179472401) (lf 15179472401)) (node (lf 13040390673) (lf 15346492262414) (lf 13040390673) (lf 13040390673)) (node (lf 32409243311) (lf 34398560276) (lf 32409243311) (lf 32409243311))) (node (node (lf 6564361) (lf 13423695911976) (lf 6564361) (lf 6564361)) (node (lf 98985) (lf 8456229068233768) (lf 98985) (lf 98985)) (node (lf 31769177) (lf 34418281510) (lf 31769177) (lf 31769177)) (node (lf 66973415) (lf 16380497262640) (lf 66973415) (lf 66973415))) (node (node (lf 8033879178167428) (lf 6414020422152208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17071665) (lf 8457466824130606) (lf 17071665) (lf 17071665)) (node (lf 120551) (lf 9776422983688) (lf 120551) (lf 120551)) (lf 34560669888))) (node (node (node (lf 22720877191) (lf 211285) (lf 22720877191) (lf 22720877191)) (node (lf 31724755626) (lf 11840176281624) (lf 31724755626) (lf 31724755626)) (node (lf 5984586550283113484) (lf 28485664852) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 34404324364) (lf 61707947) (lf 61707947))) (node (node (lf 6581131785) (lf 13422884311056) (lf 6581131785) (lf 6581131785)) (node (lf 91699) (lf 7259546749259806) (lf 91699) (lf 91699)) (node (lf 16520780026000) (lf 14525081352212) (lf 16520780026000) (lf 16520780026000)) (node (lf 15195757161) (lf 14315683864612) (lf 15195757161) (lf 15195757161))) (node (node (lf 47677) (lf 13769707917376) (lf 47677) (lf 47677)) (node (lf 17205148865690) (lf 7262021992618024) (lf 17205148865690) (lf 17205148865690)) (node (lf 113363) (lf 28369254448) (lf 113363) (lf 113363)) (node (lf 129787) (lf 34421659696) (lf 129787) (lf 129787))) (node (node (lf 86569) (lf 8455126335372304) (lf 86569) (lf 86569)) (node (lf 27567426181) (lf 7472305472045110) (lf 27567426181) (lf 27567426181)) (node (lf 28625445) (lf 11288260397064) (lf 28625445) (lf 28625445)) (lf 197903)))) (node (node (node (node (lf 99975) (lf 208167) (lf 99975) (lf 99975)) (node (lf 61166245) (lf 8457462797598736) (lf 61166245) (lf 61166245)) (node (lf 54365831) (lf 13769696645184) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 8316449356544008) (lf 62771943) (lf 62771943))) (node (node (lf 44899979) (lf 207203) (lf 44899979) (lf 44899979)) (node (lf 14914706959) (lf 12527377345560) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853485732878) (lf 29966229512) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408717997) (lf 14319978842124) (lf 32408717997) (lf 32408717997))) (node (node (lf 76309) (lf 14044985595928) (lf 76309) (lf 76309)) (node (lf 84629) (lf 7261196016713758) (lf 84629) (lf 84629)) (node (lf 48729) (lf 14526159292452) (lf 48729) (lf 48729)) (node (lf 34557254353) (lf 8316453383075878) (lf 34557254353) (lf 34557254353))) (node (node (lf 49689) (lf 14045667956808) (lf 49689) (lf 49689)) (node (lf 17062723103) (lf 12530055408684) (lf 17062723103) (lf 17062723103)) (node (lf 32815701) (lf 15972898492476) (lf 32815701) (lf 32815701)) (node (lf 9024618900871388) (lf 17624984512572) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 43324037) (lf 202035) (lf 43324037) (lf 43324037)) (node (lf 8245123388097674) (lf 6414433812757528) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28104297097) (lf 14594330372160) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 11289867855884) (lf 16267907625) (lf 16267907625))) (node (node (lf 23526186635) (lf 216433) (lf 23526186635) (lf 23526186635)) (node (lf 16378768215182) (lf 8950594840072216) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384785) (lf 28369254412) (lf 10892384785) (lf 10892384785)) (node (lf 17075330607) (lf 17620140597262) (lf 17075330607) (lf 17075330607))) (node (node (lf 6565383) (lf 13770109259806) (lf 6565383) (lf 6565383)) (node (lf 48064167) (lf 21237907486) (lf 48064167) (lf 48064167)) (node (lf 126687) (lf 15349719791654) (lf 126687) (lf 126687)) (node (lf 34021435093) (lf 8175716430542890) (lf 34021435093) (lf 34021435093))) (node (node (lf 13566757381) (lf 42791008) (lf 13566757381) (lf 13566757381)) (node (lf 66944695) (lf 23116955692) (lf 66944695) (lf 66944695)) (node (lf 114335) (lf 34415151172) (lf 114335) (lf 114335)) (lf 34291441343))) (node (node (node (lf 43851399) (lf 200005) (lf 43851399) (lf 43851399)) (node (lf 14645748269) (lf 7189177199251480) (lf 14645748269) (lf 14645748269)) (node (lf 61709003) (lf 14595934693452) (lf 61709003) (lf 61709003)) (node (lf 16524007018664) (lf 22292745228) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 7259959083209862) (lf 213919) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8737020433) (lf 20432601112) (lf 8737020433) (lf 8737020433)) (node (lf 28105874121) (lf 14525079779342) (lf 28105874121) (lf 28105874121)) (node (lf 34288293583) (lf 17623363407892) (lf 34288293583) (lf 34288293583))) (node (node (lf 56963721) (lf 13426112888876) (lf 56963721) (lf 56963721)) (node (lf 25817600152) (lf 12529518537768) (lf 25817600152) (lf 25817600152)) (node (lf 31765017) (lf 14525087119402) (lf 31765017) (lf 31765017)) (node (lf 13237654830239832) (lf 16793084132400) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 5299825684777029154) (lf 7258445358575632) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 67470013) (lf 13767274434606) (lf 67470013) (lf 67470013)) (node (lf 124651) (lf 12937530972168) (lf 124651) (lf 124651)) (lf 205711))) (node (node (node (lf 22720877189) (lf 210263) (lf 22720877189) (lf 22720877189)) (node (lf 6589011495) (lf 8948670694709272) (lf 6589011495) (lf 6589011495)) (node (lf 31863445189) (lf 32243769440) (lf 31863445189) (lf 31863445189)) (node (lf 15195228749) (lf 27938283532) (lf 15195228749) (lf 15195228749))) (node (node (lf 10884489741) (lf 13213484482576) (lf 10884489741) (lf 10884489741)) (node (lf 93875) (lf 11566109970462) (lf 93875) (lf 93875)) (node (lf 109267) (lf 15971277393940) (lf 109267) (lf 109267)) (node (lf 15195230801) (lf 16789594464292) (lf 15195230801) (lf 15195230801))) (node (node (lf 5155429569463331854) (lf 14182024780864) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 32801341) (lf 7473265665678376) (lf 32801341) (lf 32801341)) (node (lf 114379) (lf 31197024304) (lf 114379) (lf 114379)) (node (lf 128755) (lf 8316593774820412) (lf 128755) (lf 128755))) (node (node (lf 6587436553) (lf 11564224630800) (lf 6587436553) (lf 6587436553)) (node (lf 28642216581) (lf 8950049110786102) (lf 28642216581) (lf 28642216581)) (node (lf 62247653) (lf 11425699351560) (lf 62247653) (lf 62247653)) (lf 211225))))) (node (node (node (node (node (lf 9733) (lf 218399) (lf 9733) (lf 9733)) (node (lf 14103628297) (lf 11839102539792) (lf 14103628297) (lf 14103628297)) (node (lf 8036082504795268) (lf 14592981903414) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245573) (lf 7330049980126216) (lf 62245573) (lf 62245573))) (node (node (lf 27022140041) (lf 207763) (lf 27022140041) (lf 27022140041)) (node (lf 6589009423) (lf 11977615236120) (lf 6589009423) (lf 6589009423)) (node (lf 8318658068976836) (lf 17488603052128) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6561611630829422636) (lf 13494268229644) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 28089589385) (lf 26210254864) (lf 28089589385) (lf 28089589385)) (node (lf 96947) (lf 6415534129699870) (lf 96947) (lf 96947)) (node (lf 6128983214411523140) (lf 14522132745252) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 12955629021863984) (lf 8316453114640420) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 15281266963598) (lf 25812582464) (lf 15281266963598) (lf 15281266963598)) (node (lf 66421437) (lf 8458840408369192) (lf 66421437) (lf 66421437)) (node (lf 108187) (lf 32807643184) (lf 108187) (lf 108187)) (node (lf 13378667733375036) (lf 17618542037052) (lf 13378667733375036) (lf 13378667733375036)))) (node (node (node (lf 6836920372497540) (lf 204075) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10488109895271434) (lf 14175564766224) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 14114132549) (lf 14044568262720) (lf 14114132549) (lf 14114132549)) (node (lf 62770855) (lf 17618528405512) (lf 62770855) (lf 62770855))) (node (node (lf 11805197) (lf 199021) (lf 11805197) (lf 11805197)) (node (lf 23533014671) (lf 7261195211407384) (lf 23533014671) (lf 23533014671)) (node (lf 32132931215) (lf 34415120392) (lf 32132931215) (lf 32132931215)) (node (lf 34019330733) (lf 34414305292) (lf 34019330733) (lf 34019330733))) (node (node (lf 9716662359303172) (lf 21917384728) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 64309909) (lf 8879677144858654) (lf 64309909) (lf 64309909)) (node (lf 36375) (lf 16247770109988) (lf 36375) (lf 36375)) (node (lf 17624595026128) (lf 17617730960422) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 25461273) (lf 14183643782220) (lf 25461273) (lf 25461273)) (node (lf 50691767) (lf 13217250181164) (lf 50691767) (lf 50691767)) (node (lf 58043085) (lf 34409063996) (lf 58043085) (lf 58043085)) (node (lf 9024618093459644) (lf 17624184446032) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 13491068014725) (lf 214327) (lf 13491068014725) (lf 13491068014725)) (node (lf 14642600491) (lf 7469964983286808) (lf 14642600491) (lf 14642600491)) (node (lf 8177645701663940) (lf 17343110496320) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407670473) (lf 16237689055244) (lf 32407670473) (lf 32407670473))) (node (node (lf 23529857679) (lf 211321) (lf 23529857679) (lf 23529857679)) (node (lf 6589012497) (lf 8950869717981208) (lf 6589012497) (lf 6589012497)) (node (lf 13040392777) (lf 31193878540) (lf 13040392777) (lf 13040392777)) (node (lf 6597218146260130862) (lf 17614505004052) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 40185479) (lf 21231601182) (lf 40185479) (lf 40185479)) (node (lf 33201942183) (lf 11842323765288) (lf 33201942183) (lf 33201942183)) (node (lf 8670640303869078) (lf 15972892725286) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64342741) (lf 13080607614000) (lf 64342741) (lf 64342741))) (node (node (lf 10280714512909316) (lf 17349571573872) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34275684015) (lf 7471617203530798) (lf 34275684015) (lf 34275684015)) (node (lf 54887) (lf 16799283079276) (lf 54887) (lf 54887)) (lf 8989227831901374))) (node (node (node (lf 9808650761) (lf 214345) (lf 9808650761) (lf 9808650761)) (node (lf 14645746189) (lf 11565304664088) (lf 14645746189) (lf 14645746189)) (node (lf 14651005509) (lf 14596203128910) (lf 14651005509) (lf 14651005509)) (node (lf 65919723) (lf 22829618188) (lf 65919723) (lf 65919723))) (node (node (lf 10876100109) (lf 213375) (lf 10876100109) (lf 10876100109)) (node (lf 15179469329) (lf 8954168252889112) (lf 15179469329) (lf 15179469329)) (node (lf 32401366673) (lf 14521860114452) (lf 32401366673) (lf 32401366673)) (node (lf 8953355324476622) (lf 8174203796737060) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 81563) (lf 26218119214) (lf 81563) (lf 81563)) (node (lf 65896107) (lf 13216713310248) (lf 65896107) (lf 65896107)) (node (lf 47691) (lf 15971283161130) (lf 47691) (lf 47691)) (node (lf 25854794059864) (lf 15970863194160) (lf 25854794059864) (lf 25854794059864))) (node (node (lf 24607805063) (lf 8876926486720528) (lf 24607805063) (lf 24607805063)) (node (lf 104131) (lf 8951422426589230) (lf 104131) (lf 104131)) (node (lf 8530729332999330) (lf 9776431897608) (lf 8530729332999330) (lf 8530729332999330)) (lf 198921)))) (node (node (node (node (lf 71301) (lf 204069) (lf 71301) (lf 71301)) (node (lf 44388005) (lf 6767925729979408) (lf 44388005) (lf 44388005)) (node (lf 20746823) (lf 17479207796790) (lf 20746823) (lf 20746823)) (node (lf 60132005) (lf 15961199501320) (lf 60132005) (lf 60132005))) (node (node (lf 7048438653193348) (lf 217441) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14911036943) (lf 8948808133663768) (lf 14911036943) (lf 14911036943)) (node (lf 16247378252996) (lf 15343537888264) (lf 16247378252996) (lf 16247378252996)) (node (lf 32408721101) (lf 16380497262604) (lf 32408721101) (lf 32408721101))) (node (node (lf 54600334) (lf 13422886408216) (lf 54600334) (lf 54600334)) (node (lf 49637029) (lf 8878440194268190) (lf 49637029) (lf 49637029)) (node (lf 32939281045) (lf 28362956836) (lf 32939281045) (lf 32939281045)) (node (lf 34557255405) (lf 6696735304340518) (lf 34557255405) (lf 34557255405))) (node (node (lf 15889) (lf 16518897262656) (lf 15889) (lf 15889)) (node (lf 66421437) (lf 17477328748584) (lf 66421437) (lf 66421437)) (node (lf 8811378329097370) (lf 14525357653042) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560407277) (lf 8319479992864828) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 18092549) (lf 216367) (lf 18092549) (lf 18092549)) (node (lf 45963947) (lf 17336668045328) (lf 45963947) (lf 45963947)) (node (lf 5912387943877872708) (lf 14182007217216) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 119401) (lf 8599298724896776) (lf 119401) (lf 119401))) (node (node (lf 4830535838627795972) (lf 209261) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32123999887) (lf 13214572118040) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252632206) (lf 29973563404) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8882986311862444) (lf 34421659660) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 40184453) (lf 17480959458328) (lf 40184453) (lf 40184453)) (node (lf 8470154775) (lf 13765133242398) (lf 8470154775) (lf 8470154775)) (node (lf 114393) (lf 34415134756) (lf 114393) (lf 114393)) (node (lf 65923827) (lf 12942094393386) (lf 65923827) (lf 65923827))) (node (node (lf 22051) (lf 17482178690124) (lf 22051) (lf 22051)) (node (lf 25954184879) (lf 8950047768608812) (lf 25954184879) (lf 25954184879)) (node (lf 114271) (lf 15972899016766) (lf 114271) (lf 114271)) (lf 13449173917023294))) (node (node (node (lf 10231303) (lf 205117) (lf 10231303) (lf 10231303)) (node (lf 8199099917) (lf 8877339877325848) (lf 8199099917) (lf 8199099917)) (node (lf 8177645701663880) (lf 8953348987871296) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407669417) (lf 22024308748) (lf 32407669417) (lf 32407669417))) (node (node (lf 27824823947) (lf 217465) (lf 27824823947) (lf 27824823947)) (node (lf 15179472425) (lf 8880638412233752) (lf 15179472425) (lf 15179472425)) (node (lf 13040392721) (lf 67216908) (lf 13040392721) (lf 13040392721)) (node (lf 32409245359) (lf 13076581081108) (lf 32409245359) (lf 32409245359))) (node (node (lf 48049799) (lf 17339227109406) (lf 48049799) (lf 48049799)) (node (lf 93849) (lf 7259960408300584) (lf 93849) (lf 93849)) (node (lf 31765077) (lf 16795915839526) (lf 31765077) (lf 31765077)) (node (lf 33353271) (lf 14318905096240) (lf 33353271) (lf 33353271))) (node (node (lf 60117669) (lf 5921439209238544) (lf 60117669) (lf 60117669)) (node (lf 98881) (lf 7261198164197422) (lf 98881) (lf 98881)) (node (lf 120549) (lf 34422236782) (lf 120549) (lf 120549)) (lf 34560402113))) (node (node (node (lf 4758337233298133510) (lf 215375) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 25278370980) (lf 6415395885439000) (lf 25278370980) (lf 25278370980)) (node (lf 5984586550283113540) (lf 17344989544526) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 16240641856524) (lf 62772939) (lf 62772939))) (node (node (lf 12853775) (lf 221567) (lf 12853775) (lf 12853775)) (node (lf 5480322201191733264) (lf 6766965536346142) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 32401363601) (lf 28358762516) (lf 32401363601) (lf 32401363601)) (node (lf 8953355323415726) (lf 17615046071332) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 10765) (lf 13426115510326) (lf 10765) (lf 10765)) (node (lf 17205419926698) (lf 7191378370007080) (lf 17205419926698) (lf 17205419926698)) (node (lf 63051) (lf 16795916888106) (lf 63051) (lf 63051)) (node (lf 66976507) (lf 16798721298480) (lf 66976507) (lf 66976507))) (node (node (lf 8104385361822854) (lf 6766276462525456) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5840189336398889988) (lf 17478134054958) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576869) (lf 7328538151626760) (lf 27576869) (lf 27576869)) (lf 208137)))) (node (node (node (node (lf 71303) (lf 200999) (lf 71303) (lf 71303)) (node (lf 61166247) (lf 7261194137665552) (lf 61166247) (lf 61166247)) (node (lf 60658375) (lf 7472856570040384) (lf 60658375) (lf 60658375)) (node (lf 27577927) (lf 6909074462504968) (lf 27577927) (lf 27577927))) (node (node (lf 3938827) (lf 200035) (lf 3938827) (lf 3938827)) (node (lf 8468057615) (lf 7471614250740760) (lf 8468057615) (lf 8468057615)) (node (lf 14918913551) (lf 14522125405192) (lf 14918913551) (lf 14918913551)) (node (lf 31871310509) (lf 16243326221324) (lf 31871310509) (lf 31871310509))) (node (node (lf 13380115) (lf 13424765463576) (lf 13380115) (lf 13380115)) (node (lf 96933) (lf 8878989950086174) (lf 96933) (lf 96933)) (node (lf 8599858840176788) (lf 15349719267364) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557255377) (lf 15965226033190) (lf 34557255377) (lf 34557255377))) (node (node (lf 25461279) (lf 17343530989632) (lf 25461279) (lf 25461279)) (node (lf 8740695599) (lf 11980299590700) (lf 8740695599) (lf 8740695599)) (node (lf 32817757) (lf 15350799304764) (lf 32817757) (lf 32817757)) (node (lf 34560400061) (lf 8601229849581628) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 9710085) (lf 207153) (lf 9710085) (lf 9710085)) (node (lf 61692587) (lf 5921852599843864) (lf 61692587) (lf 61692587)) (node (lf 27030030985) (lf 8951012525644864) (lf 27030030985) (lf 27030030985)) (node (lf 16270021193) (lf 12938336279564) (lf 16270021193) (lf 16270021193))) (node (node (lf 4865508142411944966) (lf 211313) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32128196239) (lf 13764321644568) (lf 32128196239) (lf 32128196239)) (node (lf 10892384841) (lf 55336972) (lf 10892384841) (lf 10892384841)) (node (lf 8882986310277292) (lf 34396987406) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 14588969297028) (lf 13216058474526) (lf 14588969297028) (lf 14588969297028)) (node (lf 10915272581735446) (lf 14177443814430) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 108231) (lf 28363481126) (lf 108231) (lf 108231)) (node (lf 16808995413) (lf 16790399770666) (lf 16808995413) (lf 16808995413))) (node (node (lf 87715) (lf 16521179750484) (lf 87715) (lf 87715)) (node (lf 34276212383) (lf 14591639726124) (lf 34276212383) (lf 34276212383)) (node (lf 48671) (lf 34418293822) (lf 48671) (lf 48671)) (lf 34560931567))) (node (node (node (lf 43848327) (lf 220481) (lf 43848327) (lf 43848327)) (node (lf 6588484109) (lf 6415121007530008) (lf 6588484109) (lf 6588484109)) (node (lf 28088907) (lf 14045642004552) (lf 28088907) (lf 28088907)) (node (lf 8460291869348008) (lf 16239836547084) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 6132957785691270) (lf 201607) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8737020457) (lf 14588961663000) (lf 8737020457) (lf 8737020457)) (node (lf 15192072721) (lf 15346760698894) (lf 15192072721) (lf 15192072721)) (node (lf 34288819919) (lf 8316450967156756) (lf 34288819919) (lf 34288819919))) (node (node (lf 9857674860046344) (lf 22591356968) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 98969) (lf 11979769011240) (lf 98969) (lf 98969)) (node (lf 25473561) (lf 28364529706) (lf 25473561) (lf 25473561)) (node (lf 66973367) (lf 16792815695920) (lf 66973367) (lf 66973367))) (node (node (lf 85543) (lf 6765864145661968) (lf 85543) (lf 85543)) (node (lf 17070641) (lf 13217524908078) (lf 17070641) (lf 17070641)) (node (lf 124647) (lf 11425696716808) (lf 124647) (lf 124647)) (lf 34560663744))) (node (node (node (lf 27015844487) (lf 212309) (lf 27015844487) (lf 27015844487)) (node (lf 16243074880676) (lf 8456089481795608) (lf 16243074880676) (lf 16243074880676)) (node (lf 5984586550283110412) (lf 17345794850900) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8812479994762410) (lf 23903887372) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10876099081) (lf 13423689620496) (lf 10876099081) (lf 10876099081)) (node (lf 21043474884130) (lf 7470652983365662) (lf 21043474884130) (lf 21043474884130)) (node (lf 16520779501712) (lf 14525349788692) (lf 16520779501712) (lf 16520779501712)) (node (lf 15195757105) (lf 15964957597732) (lf 15195757105) (lf 15195757105))) (node (node (lf 16001549) (lf 13770118172736) (lf 16001549) (lf 16001549)) (node (lf 17205417301146) (lf 7473128226723880) (lf 17205417301146) (lf 17205417301146)) (node (lf 113355) (lf 29979867184) (lf 113355) (lf 113355)) (node (lf 66975475) (lf 34422185008) (lf 66975475) (lf 66975475))) (node (node (lf 6587436581) (lf 6133644954980368) (lf 6587436581) (lf 6587436581)) (node (lf 30791799493) (lf 13218592358454) (lf 30791799493) (lf 30791799493)) (node (lf 30722629) (lf 6625950216243208) (lf 30722629) (lf 30722629)) (lf 206095)))) (node (node (node (node (lf 75403) (lf 216361) (lf 75403) (lf 75403)) (node (lf 31317117577) (lf 13213498376208) (lf 31317117577) (lf 31317117577)) (node (lf 102985) (lf 8880231464079424) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 17617454659592) (lf 64869095) (lf 64869095))) (node (node (lf 53288587) (lf 209251) (lf 53288587) (lf 53288587)) (node (lf 5444222897855681550) (lf 8878989144779800) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6020685853485730830) (lf 14525078206472) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383437) (lf 16244131530764) (lf 34020383437) (lf 34020383437))) (node (node (lf 6564371) (lf 14178129583128) (lf 6564371) (lf 6564371)) (node (lf 125605) (lf 7472302250819614) (lf 125605) (lf 125605)) (node (lf 45639) (lf 14527769911332) (lf 45639) (lf 45639)) (node (lf 34557252305) (lf 17617462523942) (lf 34557252305) (lf 34557252305))) (node (node (lf 33297) (lf 14183106911304) (lf 33297) (lf 33297)) (node (lf 8470158879) (lf 7050091661656108) (lf 8470158879) (lf 8470158879)) (node (lf 47701) (lf 16246165788732) (lf 47701) (lf 47701)) (node (lf 9024618900871356) (lf 17618542561342) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 51712645) (lf 205107) (lf 51712645) (lf 51712645)) (node (lf 88621) (lf 6766277536267288) (lf 88621) (lf 88621)) (node (lf 31325522569) (lf 8881056097806400) (lf 31325522569) (lf 31325522569)) (node (lf 6489413298765219880) (lf 11427307333644) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27821153931) (lf 218023) (lf 27821153931) (lf 27821153931)) (node (lf 16380782793870) (lf 7262019845134360) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393801) (lf 29979867148) (lf 13040393801) (lf 13040393801)) (node (lf 15195741743) (lf 6625951826855956) (lf 15195741743) (lf 15195741743))) (node (node (lf 14430743) (lf 14044987168798) (lf 14430743) (lf 14430743)) (node (lf 50163367) (lf 17338547093534) (lf 50163367) (lf 50163367)) (node (lf 114327) (lf 15349988228134) (lf 114327) (lf 114327)) (node (lf 66448115) (lf 8316453919946794) (lf 66448115) (lf 66448115))) (node (node (lf 10276865685341188) (lf 51179616) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50159263) (lf 17340426141740) (lf 50159263) (lf 50159263)) (node (lf 12391577405141072) (lf 34415157328) (lf 12391577405141072) (lf 12391577405141072)) (lf 9024756340350174))) (node (node (node (lf 43855495) (lf 202053) (lf 43855495) (lf 43855495)) (node (lf 14642600461) (lf 7259545943953432) (lf 14642600461) (lf 14642600461)) (node (lf 53843595) (lf 16520084242508) (lf 53843595) (lf 53843595)) (node (lf 29153899) (lf 12941557517324) (lf 29153899) (lf 29153899))) (node (node (lf 74257) (lf 215421) (lf 74257) (lf 74257)) (node (lf 15183667757) (lf 17337741787160) (lf 15183667757) (lf 15183667757)) (node (lf 32401366733) (lf 15349713500174) (lf 32401366733) (lf 32401366733)) (node (lf 34288293551) (lf 11429457447972) (lf 34288293551) (lf 34288293551))) (node (node (lf 14863981684872) (lf 13217536180270) (lf 14863981684872) (lf 14863981684872)) (node (lf 50166443) (lf 8949360036965416) (lf 50166443) (lf 50166443)) (node (lf 56994505) (lf 15349720840234) (lf 56994505) (lf 56994505)) (node (lf 25854794590312) (lf 14319978842160) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 5299825134215644166) (lf 7469551592681488) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34410429628) (lf 14042152343598) (lf 34410429628) (lf 34410429628)) (node (lf 120515) (lf 14311925749768) (lf 120515) (lf 120515)) (lf 206083))) (node (node (node (lf 27015844485) (lf 213335) (lf 27015844485) (lf 27015844485)) (node (lf 8468586027) (lf 6415533324393496) (lf 8468586027) (lf 8468586027)) (node (lf 29717011141) (lf 17349552955488) (lf 29717011141) (lf 29717011141)) (node (lf 16806894157) (lf 31165800460) (lf 16806894157) (lf 16806894157))) (node (node (lf 12853769) (lf 13426105548816) (lf 12853769) (lf 12853769)) (node (lf 48064147) (lf 8948396622106654) (lf 48064147) (lf 48064147)) (node (lf 108227) (lf 16246155302932) (lf 108227) (lf 108227)) (node (lf 15195230769) (lf 34402754596) (lf 15195230769) (lf 15195230769))) (node (node (lf 21381328527) (lf 14182435036224) (lf 21381328527) (lf 21381328527)) (node (lf 32799277) (lf 14178785991720) (lf 32799277) (lf 32799277)) (node (lf 128735) (lf 31730751536) (lf 128735) (lf 128735)) (node (lf 128747) (lf 17617736727612) (lf 128747) (lf 128747))) (node (node (lf 14105727527) (lf 8455813530144784) (lf 14105727527) (lf 14105727527)) (node (lf 30789700229) (lf 7191380249055286) (lf 30789700229) (lf 30789700229)) (node (lf 64344805) (lf 7329775102217224) (lf 64344805) (lf 64344805)) (lf 214297))))) (node (node (node (node (node (lf 5639) (lf 198949) (lf 5639) (lf 5639)) (node (lf 14105727497) (lf 8456088408053776) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 16517131452470) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245541) (lf 12937530990600) (lf 62245541) (lf 62245541))) (node (node (lf 27022144137) (lf 211297) (lf 27022144137) (lf 27022144137)) (node (lf 14911036967) (lf 8456226920750104) (lf 14911036967) (lf 14911036967)) (node (lf 15146256012484) (lf 29974111782) (lf 15146256012484) (lf 15146256012484)) (node (lf 6561189211801688108) (lf 14318905096204) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 38083720) (lf 11222520970264) (lf 38083720) (lf 38083720)) (node (lf 91813) (lf 6767377853209630) (lf 91813) (lf 91813)) (node (lf 6128138514200037396) (lf 15346766466084) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 12955629020815408) (lf 8597928093448228) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 15281266961550) (lf 25795003968) (lf 15281266961550) (lf 15281266961550)) (node (lf 96941) (lf 16515252404264) (lf 96941) (lf 96941)) (node (lf 128715) (lf 67216944) (lf 128715) (lf 128715)) (node (lf 13378667733366844) (lf 8177093236006972) (lf 13378667733366844) (lf 13378667733366844)))) (node (node (node (lf 3412485) (lf 207147) (lf 3412485) (lf 3412485)) (node (lf 10492233332577826) (lf 14587881629712) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 10890807817) (lf 8458293873776704) (lf 10890807817) (lf 10890807817)) (node (lf 64868007) (lf 8177086256685064) (lf 64868007) (lf 64868007))) (node (node (lf 20193805) (lf 200045) (lf 20193805) (lf 20193805)) (node (lf 32123999911) (lf 7472301445513240) (lf 32123999911) (lf 32123999911)) (node (lf 32132404879) (lf 34418266120) (lf 32132404879) (lf 32132404879)) (node (lf 31869737645) (lf 16248963387404) (lf 31869737645) (lf 31869737645))) (node (node (lf 40184467) (lf 26212352024) (lf 40184467) (lf 40184467)) (node (lf 16792832002196) (lf 8950045889560606) (lf 16792832002196) (lf 16792832002196)) (node (lf 60951) (lf 16383598451748) (lf 60951) (lf 60951)) (node (lf 17624594501840) (lf 8177090283216934) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 25461265) (lf 14595960645708) (lf 25461265) (lf 25461265)) (node (lf 50691759) (lf 8457466555695148) (lf 50691759) (lf 50691759)) (node (lf 66435797) (lf 34415147068) (lf 66435797) (lf 66435797)) (node (lf 130687) (lf 17623922301032) (lf 130687) (lf 130687)))) (node (node (node (lf 69127) (lf 217399) (lf 69127) (lf 69127)) (node (lf 8199099941) (lf 10878103600152) (lf 8199099941) (lf 8199099941)) (node (lf 7614145052117128) (lf 17480549974080) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32407670441) (lf 16375128533004) (lf 32407670441) (lf 32407670441))) (node (node (lf 27824824975) (lf 213369) (lf 27824824975) (lf 27824824975)) (node (lf 15179472429) (lf 7473263518194712) (lf 15179472429) (lf 15179472429)) (node (lf 15187876425) (lf 31730751500) (lf 15187876425) (lf 15187876425)) (node (lf 6597710727469374510) (lf 11702187873300) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 41758355) (lf 26213924894) (lf 41758355) (lf 41758355)) (node (lf 8668436843023510) (lf 6415535471877160) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111193) (lf 16246160021542) (lf 111193) (lf 111193)) (node (lf 17350255036628) (lf 15966836646960) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 45437605) (lf 17487010528368) (lf 45437605) (lf 45437605)) (node (lf 34275683999) (lf 12530323844142) (lf 34275683999) (lf 34275683999)) (node (lf 58987) (lf 34421712492) (lf 58987) (lf 58987)) (lf 34560932593))) (node (node (node (lf 9808654857) (lf 216393) (lf 9808654857) (lf 9808654857)) (node (lf 5408123594653062156) (lf 8878027072098328) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 10891856397) (lf 8458845508642894) (lf 10891856397) (lf 10891856397)) (node (lf 62248651) (lf 12942094390284) (lf 62248651) (lf 62248651))) (node (node (lf 4464137) (lf 215423) (lf 4464137) (lf 4464137)) (node (lf 5478632320136138768) (lf 6063278089326622) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32401365705) (lf 14522128550932) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476590) (lf 11704335356964) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 79507) (lf 16518892544046) (lf 79507) (lf 79507)) (node (lf 47011483) (lf 8457466018824232) (lf 47011483) (lf 47011483)) (node (lf 63069) (lf 16246161070122) (lf 63069) (lf 63069)) (node (lf 33356411) (lf 16245742149680) (lf 33356411) (lf 33356411))) (node (node (lf 31052357287) (lf 8947295231422480) (lf 31052357287) (lf 31052357287)) (node (lf 100933) (lf 16516057710638) (lf 100933) (lf 100933)) (node (lf 28627557) (lf 6624438387743752) (lf 28627557) (lf 28627557)) (lf 200969)))) (node (node (node (node (lf 75397) (lf 207141) (lf 75397) (lf 75397)) (node (lf 22726658697) (lf 12526297312272) (lf 22726658697) (lf 22726658697)) (node (lf 27038279) (lf 8954172279420982) (lf 27038279) (lf 27038279)) (node (lf 118375) (lf 16236078456840) (lf 118375) (lf 118375))) (node (node (lf 7048439726935172) (lf 218465) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6319525391) (lf 6767926803721240) (lf 6319525391) (lf 6319525391)) (node (lf 16247379040964) (lf 14519709476872) (lf 16247379040964) (lf 16247379040964)) (node (lf 32408721069) (lf 16792815695884) (lf 32408721069) (lf 32408721069))) (node (node (lf 27955371144) (lf 13423423281176) (lf 27955371144) (lf 27955371144)) (node (lf 47008405) (lf 6767927609027614) (lf 47008405) (lf 47008405)) (node (lf 8600134121530564) (lf 29973569572) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246417) (lf 12941557522470) (lf 32409246417) (lf 32409246417))) (node (node (lf 33311) (lf 25812594752) (lf 33311) (lf 33311)) (node (lf 34007775917) (lf 16515254509608) (lf 34007775917) (lf 34007775917)) (node (lf 113245) (lf 14525360274492) (lf 113245) (lf 113245)) (node (lf 34560404205) (lf 8389848737566780) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 5511685) (lf 198961) (lf 5511685) (lf 5511685)) (node (lf 23533541003) (lf 17474107523088) (lf 23533541003) (lf 23533541003)) (node (lf 5912387942937561096) (lf 8458431312731200) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16270021223) (lf 17620139024392) (lf 16270021223) (lf 16270021223))) (node (node (lf 73231) (lf 197999) (lf 73231) (lf 73231)) (node (lf 25681546895) (lf 8879676339552280) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252630158) (lf 28363475980) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8460567284127916) (lf 34422184972) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 28628560517) (lf 13422887981086) (lf 28628560517) (lf 28628560517)) (node (lf 15988452903) (lf 7473126884546590) (lf 15988452903) (lf 15988452903)) (node (lf 111303) (lf 34418280484) (lf 111303) (lf 111303)) (node (lf 8813030826419378) (lf 13491852304426) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 26147) (lf 27691630670) (lf 26147) (lf 26147)) (node (lf 34276212407) (lf 14041883908140) (lf 34276212407) (lf 34276212407)) (node (lf 49759) (lf 16385215880254) (lf 49759) (lf 49759)) (lf 13449173914926142))) (node (node (node (lf 18632199) (lf 209815) (lf 18632199) (lf 18632199)) (node (lf 14645746219) (lf 8947708622027800) (lf 14645746219) (lf 14645746219)) (node (lf 8177645701662856) (lf 17343110508608) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407655081) (lf 12941289080844) (lf 32407655081) (lf 32407655081))) (node (node (lf 23529856647) (lf 219513) (lf 23529856647) (lf 23529856647)) (node (lf 8737021457) (lf 8951007156935704) (lf 8737021457) (lf 8737021457)) (node (lf 15187876369) (lf 14519711049742) (lf 15187876369) (lf 15187876369)) (node (lf 34288819943) (lf 15962810114068) (lf 34288819943) (lf 34288819943))) (node (node (lf 6414433838244998) (lf 17343522076702) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50687657) (lf 7471066642406440) (lf 50687657) (lf 50687657)) (node (lf 23374361) (lf 16797526452262) (lf 23374361) (lf 23374361)) (node (lf 66973427) (lf 15968178829360) (lf 66973427) (lf 66973427))) (node (node (lf 45435525) (lf 6062176698642448) (lf 45435525) (lf 45435525)) (node (lf 8740698673) (lf 7472304398303278) (lf 8740698673) (lf 8740698673)) (node (lf 124645) (lf 34423809652) (lf 124645) (lf 124645)) (lf 34560669936))) (node (node (node (lf 4758337233298133508) (lf 216399) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16243074880676) (lf 6767239608948760) (lf 16243074880676) (lf 16243074880676)) (node (lf 5984022775292528652) (lf 17482429022286) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772907) (lf 16378081334284) (lf 62772907) (lf 62772907))) (node (node (lf 10884489743) (lf 13420736819216) (lf 10884489743) (lf 10884489743)) (node (lf 5480322201191731216) (lf 7048440515153950) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 16520780028104) (lf 29969375252) (lf 16520780028104) (lf 16520780028104)) (node (lf 8953285932850350) (lf 12941289087012) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 31253) (lf 26220216374) (lf 31253) (lf 31253)) (node (lf 17205419926682) (lf 13766469128232) (lf 17205419926682) (lf 17205419926682)) (node (lf 6237280849675981850) (lf 34415137834) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66451187) (lf 34420609072) (lf 66451187) (lf 66451187))) (node (node (lf 8104935117636742) (lf 7469963909544976) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336935760900) (lf 7050093003833398) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30726757) (lf 17612085929992) (lf 30726757) (lf 30726757)) (lf 199949)))) (node (node (node (node (lf 75399) (lf 202023) (lf 75399) (lf 75399)) (node (lf 31317118601) (lf 7472300371771408) (lf 31317118601) (lf 31317118601)) (node (lf 52792967) (lf 13769690353728) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 7331286930716680) (lf 27577895) (lf 27577895))) (node (node (lf 11278859) (lf 202083) (lf 11278859) (lf 11278859)) (node (lf 14914706983) (lf 12527371054104) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732934) (lf 15346759126024) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34020383461) (lf 16380765699084) (lf 34020383461) (lf 34020383461))) (node (node (lf 13381139) (lf 13216056901656) (lf 13381139) (lf 13381139)) (node (lf 96917) (lf 7050089782607902) (lf 96917) (lf 96917)) (node (lf 8600133718083732) (lf 14525353983012) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557254377) (lf 34403278886) (lf 34557254377) (lf 34557254377))) (node (node (lf 12817) (lf 17480559688768) (lf 12817) (lf 12817)) (node (lf 17062723127) (lf 8456229605104684) (lf 17062723127) (lf 17062723127)) (node (lf 49757) (lf 14527776202812) (lf 49757) (lf 49757)) (node (lf 34021432029) (lf 17623910766652) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 18098693) (lf 197939) (lf 18098693) (lf 18098693)) (node (lf 45962891) (lf 6062590089247768) (lf 45962891) (lf 45962891)) (node (lf 31327621831) (lf 14594324080704) (lf 31327621831) (lf 31327621831)) (node (lf 16270021161) (lf 14312731057164) (lf 16270021161) (lf 16270021161))) (node (node (lf 4866635141830415366) (lf 213361) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 13080233331854) (lf 8458013627158552) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040393805) (lf 58482700) (lf 13040393805) (lf 13040393805)) (node (lf 122479) (lf 8316450161850382) (lf 122479) (lf 122479))) (node (node (lf 77335) (lf 13215363530782) (lf 77335) (lf 77335)) (node (lf 10915271640894486) (lf 14589760677918) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 126675) (lf 29974093862) (lf 126675) (lf 126675)) (node (lf 16271067733) (lf 34404327466) (lf 16271067733) (lf 16271067733))) (node (node (lf 91811) (lf 17483252431956) (lf 91811) (lf 91811)) (node (lf 50163375) (lf 8458840945240108) (lf 50163375) (lf 50163375)) (node (lf 114383) (lf 16246167885892) (lf 114383) (lf 114383)) (lf 34560929471))) (node (node (node (lf 52236935) (lf 222127) (lf 52236935) (lf 52236935)) (node (lf 14642600485) (lf 6766964731039768) (lf 14642600485) (lf 14642600485)) (node (lf 20223499) (lf 14183080959048) (lf 20223499) (lf 20223499)) (node (lf 16042568028328) (lf 16789594458124) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 7258857692533894) (lf 211325) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6588486161) (lf 8951419473799192) (lf 6588486161) (lf 6588486161)) (node (lf 6056785156821782544) (lf 14522663851022) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 34288819887) (lf 17617457805332) (lf 34288819887) (lf 34288819887))) (node (node (lf 40185481) (lf 26216546344) (lf 40185481) (lf 40185481)) (node (lf 86681) (lf 8948810281147432) (lf 86681) (lf 86681)) (node (lf 31765065) (lf 29975142442) (lf 31765065) (lf 31765065)) (node (lf 64868023) (lf 34409052208) (lf 64868023) (lf 64868023))) (node (node (lf 7394316839) (lf 7047339124469776) (lf 7394316839) (lf 7394316839)) (node (lf 21998972991536) (lf 8879679292342318) (lf 21998972991536) (lf 21998972991536)) (node (lf 118467) (lf 11700575672328) (lf 118467) (lf 118467)) (lf 34560139456))) (node (node (node (lf 27017941639) (lf 218453) (lf 27017941639) (lf 27017941639)) (node (lf 31724755620) (lf 11840182573080) (lf 31724755620) (lf 31724755620)) (node (lf 28105348805) (lf 17483234328660) (lf 28105348805) (lf 28105348805)) (node (lf 121453) (lf 25248686092) (lf 121453) (lf 121453))) (node (node (lf 12853773) (lf 13213483681296) (lf 12853773) (lf 12853773)) (node (lf 10774259140674578) (lf 11566103679006) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108115) (lf 14526155098132) (lf 108115) (lf 108115)) (node (lf 15195755057) (lf 16239836553252) (lf 15195755057) (lf 15195755057))) (node (node (lf 81439) (lf 14044585826368) (lf 81439) (lf 81439)) (node (lf 96829) (lf 14041347037224) (lf 96829) (lf 96829)) (node (lf 128733) (lf 29980392496) (lf 128733) (lf 128733)) (node (lf 66975467) (lf 34423760944) (lf 66975467) (lf 66975467))) (node (node (lf 5513169417) (lf 6415119933788176) (lf 5513169417) (lf 5513169417)) (node (lf 28641168005) (lf 8457467897872438) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 7329637663262728) (lf 30722597) (lf 30722597)) (lf 205077)))) (node (node (node (node (lf 99979) (lf 197931) (lf 99979) (lf 99979)) (node (lf 61166217) (lf 8879675265810448) (lf 61166217) (lf 61166217)) (node (lf 14112034373) (lf 8950600208781376) (lf 14112034373) (lf 14112034373)) (node (lf 61198023) (lf 7331424369671176) (lf 61198023) (lf 61198023))) (node (node (lf 53302923) (lf 202089) (lf 53302923) (lf 53302923)) (node (lf 5444222897855679502) (lf 8949357889481752) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020685853350202382) (lf 15349711927304) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34020383405) (lf 34411153420) (lf 34020383405) (lf 34020383405))) (node (node (lf 22293011) (lf 14182424550424) (lf 22293011) (lf 22293011)) (node (lf 125589) (lf 13215371132958) (lf 125589) (lf 125589)) (node (lf 61017) (lf 15971281588260) (lf 61017) (lf 61017)) (node (lf 17624595028200) (lf 8316590822030374) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 49681) (lf 14595423774792) (lf 49681) (lf 49681)) (node (lf 17062194735) (lf 7190829151060012) (lf 17062194735) (lf 17062194735)) (node (lf 32815693) (lf 16247776401468) (lf 32815693) (lf 32815693)) (node (lf 9024618900863164) (lf 17620153180222) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 43330181) (lf 207155) (lf 43330181) (lf 43330181)) (node (lf 6588487205) (lf 7047752515075096) (lf 6588487205) (lf 6588487205)) (node (lf 31329723081) (lf 8951424842508352) (lf 31329723081) (lf 31329723081)) (node (lf 6489131342348980264) (lf 11702186289164) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 21378702983) (lf 205173) (lf 21378702983) (lf 21378702983)) (node (lf 16380782791822) (lf 7473126079240216) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187877449) (lf 29980392460) (lf 15187877449) (lf 15187877449)) (node (lf 17074804271) (lf 6626089265810452) (lf 17074804271) (lf 17074804271))) (node (node (lf 14433815) (lf 14182426123294) (lf 14433815) (lf 14433815)) (node (lf 48058007) (lf 17475986571294) (lf 48058007) (lf 48058007)) (node (lf 126663) (lf 14526159816742) (lf 126663) (lf 126663)) (node (lf 34021427925) (lf 8386822664648746) (lf 34021427925) (lf 34021427925))) (node (node (lf 10280714513697314) (lf 33874049120) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 66944687) (lf 17477865619500) (lf 66944687) (lf 66944687)) (node (lf 52837) (lf 16386429344872) (lf 52837) (lf 52837)) (lf 9024756340341950))) (node (node (node (lf 52252295) (lf 204101) (lf 52252295) (lf 52252295)) (node (lf 8199096845) (lf 7470652178059288) (lf 8199096845) (lf 8199096845)) (node (lf 54367883) (lf 27411923020) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 15965226028044) (lf 28628523) (lf 28628523))) (node (node (lf 2285640201) (lf 219517) (lf 2285640201) (lf 2285640201)) (node (lf 15179471377) (lf 17475181264920) (lf 15179471377) (lf 15179471377)) (node (lf 28105874065) (lf 15349981936654) (lf 28105874065) (lf 28105874065)) (node (lf 34288291535) (lf 6626091413294116) (lf 34288291535) (lf 34288291535))) (node (node (lf 15899) (lf 13426113413166) (lf 15899) (lf 15899)) (node (lf 49637035) (lf 7050091124785192) (lf 49637035) (lf 49637035)) (node (lf 56994457) (lf 14525355555882) (lf 56994457) (lf 56994457)) (node (lf 25854794590296) (lf 15969252575280) (lf 25854794590296) (lf 25854794590296))) (node (node (lf 5299825683971458054) (lf 10464712994832) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 35395) (lf 7473266470984750) (lf 35395) (lf 35395)) (node (lf 120483) (lf 15961199482888) (lf 120483) (lf 120483)) (lf 207763))) (node (node (node (lf 27017941637) (lf 214359) (lf 27017941637) (lf 27017941637)) (node (lf 6589011471) (lf 6767377047903256) (lf 6589011471) (lf 6589011471)) (node (lf 31864494789) (lf 17486992433248) (lf 31864494789) (lf 31864494789)) (node (lf 16806894125) (lf 31703719948) (lf 16806894125) (lf 16806894125))) (node (node (lf 21242377) (lf 19352536592) (lf 21242377) (lf 21242377)) (node (lf 91795) (lf 6767240414255134) (lf 91795) (lf 91795)) (node (lf 124627) (lf 16383594257428) (lf 124627) (lf 124627)) (node (lf 15195218481) (lf 6697971986495524) (lf 15195218481) (lf 15195218481))) (node (node (lf 25677346447) (lf 14594341644352) (lf 25677346447) (lf 25677346447)) (node (lf 21732014455340) (lf 8458428091505704) (lf 21732014455340) (lf 21732014455340)) (node (lf 114331) (lf 31733897264) (lf 114331) (lf 114331)) (node (lf 129661) (lf 7331843665856572) (lf 129661) (lf 129661))) (node (node (lf 14103629321) (lf 11564230922256) (lf 14103629321) (lf 14103629321)) (node (lf 30791797381) (lf 7262023871666230) (lf 30791797381) (lf 30791797381)) (node (lf 61196997) (lf 8174200038640648) (lf 61196997) (lf 61196997)) (lf 218393))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c1220058125812cc362fda05180acdba3708bc9809c5f61b5601b17d86dd367cd923678bc97fac2c605c8301424d0ae4245bd36f490e97d6ccd211d5c5f4439c5b47191c1715cb5234e8f41714c6f64095c472d98e9a1cb8f5970fcb663a687423d65c2746d91b1702d0ea46d90c56fec7720a59f5d6f6cb663b390263d691b26f4d1b6472504f30d8f79402d12240250434479122467502f47190a1409cece3c350170a19f5d3ffcb4a1f88a213f8c0d6314d0264698fc9313cc523138a89195ccde37343b33bc8eaa3df43830d98c52813400b3d29bee705800a12a9bb9003d1223ff400b705a04a705800e70f87a60024377400900d002dc160039c3e13c9fea7098f4a6fb83520029bd20dd9bfa159854a7159c0a330844e41091aa41885ce17683e61018de23f8437719583ea173906646183760e0400b705800e70f84f27fa9c263d29bee0d4800a6fe86560fa809a1739ff20ec400b71790164618009405dc1613c8f4a6fb9046419a05e17385da70283e61018de21538fe37139f5a147cc42815400b7059fea7098f4a6fb8352405907681884067138c42002a0620f98bfa3298e2e1479c51002dc5a2fb8009286cbfa32945272fd8d5d0ddcb860d4907617a400f3d29bee0039c0a82a8375003c00e3d29bee1519c160fa9bf90ddc00e3d29bee0d48376461904670583ea6fe8562157a099147cf4a6fb835214943770dd9016147452718f9fba6f6400b395838a00285f1147cf4a6fb835281983890ddd0767fa9c263d29bee0d48b860dda02a6f643773d29bee2fb9c5a2fc9c4600383762e084f20d4808228688c66ee812e114904e4428fe20569c160038f4a6fb83ea071a01a6fe400f3d29bee0d4800e6fe8546158855e7059c0a7159bd211f85264119186405a0610e0c352405902e0e080020ec400f8099c0a3d29bee82aa0267028f4a6fba062147900e6f491a615a800e71560ab11f9c15809dfea7098f4a6fb85567059c5630ca02640991a6403a06212986ba70b60633d29bee0d4a0620de60a7173915b4569011827cc4282760a33cc8c06359491f3128cde24783e1827c0b60f8400f330800d826dc566f48527330852604c8451147c09a147835282683ba2df8b8a0dfa082822609b0d4902640a91a646a900e410837e2e0a089426d16642660970cf94c1824c3364fd608f30d8dcd822c1321478451003c52230c800d821c7be23587dd820dfd640350c344290c181fcbf63578ba6329607b20a889981dc3f26fe5fef3799fed81cc82e01247db1ef8a061f6606f10aa01581ac4fe817c13281760673d29bee818c0626ee5feb184860a7fa605f0d4847e112605b2ae8a89815cbf632960533858ca9813c0be0f7513f461913d40fc2d20b38049003c35a409903e0ee800e114604b07b9bb93f7d1aa3f760472d48f3d1d7c75e373604315280b611d8ba60f8603f07185cd80ec2ce1b7603740991a680cd05e173602f3038d597fadfea6ee602b08a85f17fadfea6f660270d584f20ed83ba195809a70f85526f44ce33388b19808dff217751831ef8bea28187dd41bcaba289490724188f62c65003469906d3f1cfc64004fbf3ef9181807d07646190457fbccba3088d0a452cb9245291a64494f4b18d9bda18a9fed3cecf3a2bb8f49806c55e6f460173108ca5204c7c2204517f1ef87de39c90be459917d804d15a4534d6b32f835a04b88d635a600f02d83d9802cfde456d1aa4184d6b35a84513f0cfc245660074699025800cc363295fff05385cd3eccfb240b513b2e48fc244e5ffb3328cce2c65ff71749ff340991a64175fef70b82ea6ee5feb0ba9c2d7f9d05e1755fe346a904141ec01600683da2e984753edcfb641e5fdf1f0808630688097f6cf723ea4ff31f08086306880d3efcfbe3fc5fd7469903d41cd1aa41c491f00a8475244c91e2ba89117f4c8ba2455fcf2b08899455d1567f2d10a3f850bb46190b97f1c3620218c1a0e95fc34549fbf46190157eecbe601a838944bcfb244b8b917edc136337847535acd0e40f91a64524d633588b9a35a5fb30d6809a14783b9401d1c640156832ff8ca13cdcc0a3cd565b0258c2e0ee565704f8b1957ccc4a3318ddd577d19246590a532dccb6577965a31b9655433d17a4334cb732d95f631a95f132dcc7231d968132cccb62e58cb16fcc3fa0fa9bf17dfcb6e7df5faf1539fab3378dd17e9cce211d5fa32dc879668c5f9f3be8ef62f25f9b7dc83127e5c2c6012489f20a882e0f848932278a5e2244a1b1f08a1a3048811336ccda3358b197e4d112321d1b643a4c833218b7e3205f8f0b181417e2c8a62375f872db882622c89b62555f833b9845a1c586e17dfc8262575f7b3bc8f817ddcee63d14ddb22c8909375cb723aa8ef23e2855a1b846db3768ba637546d71b68b161b55f730a382c20c45f6f15983e17dacbfa3285f673488d462f25f633498d4a2f25f5f0b283052b1cab63af4a3727c8a362b18a117d6dc567148dea7055f570d48381) (ReplayFast.packedGroup 6 0x29450fb43e8a51871cc2e0efc3560ef60e32d7a0e1817caba2d2a05d86ac2860c14f632d98f612b1ce962b1574f2d3974d413cb7241361972b0a1a9460c06e460609f0d9a09d803c366803489f0d9889d7ebcc4a7eb5fa70da9fa57decb727de48031f08801203c7c22034e5f27f8e5d08cca0208c43a70d883a50f7c3660f743e30d983e10f6c3660f643d70d983d50f4c3660f44a2f27d8a2d288c9f62884a2b27d8a29230c7ca23048071f08805202c7c220249572db895511dc36a11d495b2db8959254cb6e254495f2db895d258cb6e2584f8b2dc8f893decb723de4f832dc8f816fbcf4a6fb430f2dd830d0c0cb760c043072dd83053dfcb723df4f872dc8f8584ac77284a60af3a7a0ad7dccb767dc618b0a082b90c4cb760c4615b20989c62265feb5d08049794c18a702c2ca1de830b2dd83096fee1063af575b03182a95d5cbaa32951c32ca8ece3a491c15d4c27a19c574f27d8e7e856504f3a9904d5d2cd1642b574730e8cad5d0cb767fa573f2819b055cec7ce5ccccee24457273008ca95a1dc0a21655ff2ad8e6a4ac94078438ec1375cdd642252b705c817e01252b32ad8b466fe4dd73759749405c9da04182ba2a08899375d01637551c32a991c1471ce963af50170c8976657f4dd742297525d68e9215097563b394a23758a8e2af8ac25d1973a39a8c764058eb5375cdd65d251c38468f0d46cd18e3ad50eb3a48ece2a68e6a3af901746391b643a91b25a14dd75d4975a470974e5288e920c895fe2dd82ca0a1901643b87261de97325c983ae1668dd5470c5423e9975a5d48aa63a485425d58ece2d992b24ad94a20cf832250195fe2dd82ca0a1a19643b90160c0a18a5c997321c9818e05c817e5cf83ae3d697420f489d64709e52471897a43991ae5ce968686aa12e5d1486325e8861870d5de1eb61bf0eb9e1d86ed02e1eb61b73b88ede2f261b32bc8b163d150cb46590c986bcd2e3458bc985bc9da85b61ab0a1a1a704182b9855c31e85561433b6879285061a33b1918a867d1c62d991c23d650774619075866d0423b161970a18b7606283020b082c6842820d422d08a5d2609b2dd8826271a099864ce963b160ef2afa0ed863c8b22454a0f27c8a0d862cb2e2d98b760cf83060c094061c9818e3d69742470896e471910e2de4a1f287a05e1fa8d5d861cc6e7b761831f49f41218c81a2186173384919246591713eec7d22164543150831e85c4013004910a3ee61773b9a17583bce8683b617f2fd8bc9289c9f62d38a2585ec9da08761771dfa1410eccb720ec61735d2832215060b7209a0b585bc106088616b2a082b9435d1c643561673b98712806540f17185c25035f5b0da9f59858c73e85161432dca141150c7121504a432908a3e19c605f27da05d3ffc9f63ff614b0d0a149850cf8e36b8f8145dd17a45d4dd72d78b760cf8302501815e063a1425d045431508dd6580834257f615f31b8ec5375cee61e082ca1b7836e37597661ad615b1fa8a1d853c7fa022506f27d8b4e3a1906d375ceaa375a0a95d9c7822dc9015150c5428539765855c34258061532dd90157d7cb767d7614f0d09775852c33253960ef27d8b4e83b57675d48543150975a0d0977d150d4a23a4976615061470eb86715d9cb660ce83420cc960250294e62dd82ca43b828640583025cd87261de815e063972a5d985920eba1433618f62537c53e474905b45e9059150d74a57f8542422c33653745433b982860b28b763a48b660cf90ee7d7830250197321c9877a057818e5c997420eb8d863d891ce474919645e908a4168666150a13f17984461b9613b27da0ed846cebe7ede11a46c4dd73bc87760b2a12a1b88dd67ed61372ad8b4627c824239a8a1284ce10e3af5bfb27c82426fe612f0998256012612b2dd82960b28311849cb4e3d1612322c8b19847cdae3eb467719d864d3c1cb363c1611b46d918d3c1cece3a489f22a68e6a3c160d38348eb5845caee2bc86dd844c9f26fece6a28450ef2dd9bf90ecc7760ec4f0728490ea43b91b6448918e47291be3ad8f563798f05843cc86463610b03c80e20125bdb3a49bd970fcece70f5087471908536ecdba42b6107716918943dd1c643d8a5142bce9e3a98bc9289cabe28950ab42b90a95a2d1d2437d17a43755cf3a18b4e3cf54a3528968a57361031d5a0ff1c287b95a2c3225a260fb2a696872d189f239a8f0e0b78a1108bc66619c822e17c54a35a1968a0cd94a283dc28683256875a183425a260f32dd87827d760ef0988a2583acaae839cc6a3b160e32a889a22de60df0639f85836c9fe2c660d7272895d834ca4621860bb1c2a0b9832cb7683260cf29d8a86832c7527d760c70649f85830cb163cf60bf46590893fed1963fe60bb3b98f3d40bd02e47060b736a895182cceee3ba8bc982bc9fe3ba8e5d82acb723bc87823e2609b0638955819c9f62d28a25818c9f6289605f1f88a1d814cbf6356604f27d8a1d447d122447482f3318e16149412720b8a89)) (q (ReplayFast.packedGroup 6 0x8ecc95e2568a828ebcb120c44fff2ae8ffd8eaccce23063a72e98ca1879cf961da87b93d9cd8620688a68798f654ade37e4ad63a32fd84414add2b67e5e37e0c3830a0a49f958e7d0ae3e1639b05d818201240e703d80e6012639782c8dbb3df8dba3e05f8b31f909e40850c71c298d1216c81a5a1885a43190d20b69f898e4c7520b286dd8e3c2ca0c2638b20d818625563873e4a0fd607c10a60763833e69c558dfc2c20a3830576ccdde1cf8d8676c637b1d587b9840c2c28405fb73af9fb63c5637711684e58dcc31656d636f2d48d523d0636b0cf93c58d9cc7e035a3633f591418d7cef28338f7d8d6c2c22c6635722989358d4c32e0cd941d8d3c32e8d2c336513634734f8f418d0c45a1b5633f3b986dd876c292876633b0628309634c7521ee57cb6348d7a5f263371d8818a0c351034408ec58ccc7ba1d98dd157fce9657f632f0b79f218cac1a60c24bb72ed8d5d79acd063c4581f32789da22451a33a58e9260750e734f84ed3fdcff646890e679684be73251a311f84aa1299ccd439c48e1249ced3fdcff67779c9a1269dcd3fdcff672584b27744ff712184827274ec37aa9d021269e6928dcaa68ca483f27c883e43990f232190f63f1918e0aa88463b04a17064821d210ce9a54d483f27c8a3628588420aa8ff63f190f6468883d210c842214a29d717cf627178b5d8caca9a2ad95a121bc87e21b8a8930fcc3e30e8a892aad5aa2aa98e58b7cbfa8b7619f12384a679b5ba38678b5d6e4db923c09ba18c9c7d22835bfb3b39bfa3d663233afa31f4108b5d8c6ce923a5953d8c5ce923a598198c4c6de7e986d58c3c13213f84498c2c45a1b8509342491d98c1ca9a39a8b36891630329983057f8dfe241862ff20989c2226574b3df8f823a7974a367a2fb3a08f398bdcdaa861619f867910d8bccb5234e89098bbce6a3af62eb27582158b9cd763d862e304d8049453c13645362df2fd8f398b6c1a625862d704d9fa58b4ccde153847580bccd280b62cf26e89598b2c7ca2c662c71d58dae7de483f20f8ec18b0cdaa25462bf2a183110f2c3ca01262bb0b2a1658adccc62f262b317da2af3bc86dd8aac5663745da711c86e136fdec62819da536dcdbe36d8bc98a9cc0a20262a30b1819a0c0624f35c8ece716a24e3d7815e1c9830d501d406282629f3ad9103440919d8a6c14e33e9d598a5cef23e2629329f88998a3c826254628b2b688e58a1c55a7ea574b34b97498a0ca622a182b989fc9d6393627b2c4891589dc81a81061df2c88a9226287d287762730618049067c312065c196067804917cc0b617c626f31da19189acee6899c7123d14ddb26e8dd9898c2ea3c3625f3a6a1d1834d0ca442a0d1896c9da87b62573068811422d0de4464dd742286ae375625322387ce283624f71690d63b38d723d58a4624e624b3318d5d891e13228462432d9827a3a691024758f5588fc92e5a28f5588eca860c16237270a1fd88ccb0e246622f3aa878e3e2622b0318895888cece3a4a221889c782049cef23df40b302c8125888cd723d5621f01e8911886cada3d5621711b86e1884c7ee223620f3b3a20b3a48f55881c6d22c650fb27c889a22488161f390fa3218a09880ce923d64cdb3618f61253ccda25388c187fc82625561fb01e8805834ce6a31aa0d187dca660c461f33018d5987bc10a0885f937e48a0987ac30a2a18b163e261e75a2892d878c93a5a28f5d877ca0e32191122d756872cc87d25a18a0d876c28e01261d73a4a1d33b38f59873c2ca0c061cb3048809843e10e282618722c8951456df5645685e1858cb2239a8b5e7e48a11840c28e08c60d731283e182dc012441608b0dd85ed821ceda3de6043229892d7eee04e81882662025fa32b68f117e6c8b22555f6f35d873e3d85bf323c8b19596c826222540f01c807a288429b0a680ae2a24a1f27d8a1d45fcbea45f51b72dd9f99405cac240551ab171a185469ce9a8584d6b1288d69465cb767e85193270a0b5461c5aa503517b2dba0d5459cf92840515f2d19c51453c36a81051470d5a08944dcbe2821491f0da891d448c3f66fc507b0ff96592dec36a41e43530d49fb917cc3667db45ef0d785ed17ac35e17a44530d785f10eec3560ee43b70d583b50d6c35a114444b0d68449115c35a115444f0d6844d1f5c7be1f547df1ef87dd285c9f2285437f0d4837d0e2c3520e249332d88931284c9f22844a0b27c8a092d7cb5e2de4f5b2d98f590bdcb6a0bd4f5f2d98f5d3d5cb663d54f672d98f6524fcb6224f493b2d8893924bcb6224b49372d889350e1c3520e1437b0d48379440d1224404fd34618fd143fd1aa43f50b746a90b5404d1aa404513346a914d40ed17a40e4a534658a51442d1964644adf46d8add434d1b6434505746d9055427d09e45150e344290e13fad10a3fa4fd74428fd53fbd1663fb5127469912544ad1a64574fe74698fe52e4d1322e451274498b91441d1362e450ff44a8b912b7d1062b74a5343f8a51440d102) (ReplayFast.packedGroup 6 0x646869294064db0f99b5b02d86920f459bf66f99c6937a4d9650d9421039b59582c79e1419609937e4de66f8efe1e88b721998136947992e3e99af5937cefe2dc8fa66c459c73bf87a22dca4d611986669478fa66bd992e69b99360fb9a1d64bd92e0fa83f6649592f64b840268359bf14a99be9358b762dc879614a99b23bf87a219e8fa666a9af60fa99a566fd9b266f879e936960a14199c693799a9582cb722dd97b28069609936cafe2be86e1697ccba343560b697960e1cb9609697c7361d0978514ada5e2bf8afa1b89a5e057a4da671a4de14a9a7a1449a6d14ac52a1429aed936e4da3bf8b7295186923e965479369a5e3bf87a20f98afe2be8b723e986aa1b7860e9079aee68c84060fa84026519a79907cb7690764db69787a26bda546806cafe2bea0196a9d60e5e8832653f5a5f3bf87a22dc8b769368796935867a3e99af66a99b120fa9a5d957da2a6ba83ea69d64db1eca4d9956c0aa0f664db93687a21a4a545651c3d60f48c4202a9945653c3e665365470f99b12653da5e0fa84026a9994e940c0aa0f464db2bf8afa92e9af71349af5931cc420f65b936e49b556bddb5618e9b9157cd5f2137a4da9379a8957ccb6e2dca50257c9a8b6bda4c668384066a264c70fe83ea6905af76879af60fc9a6d694da0e1439a511e8c7a21a9a4c5950c1be02480d15aee54257e873a5ae65431d1873e575653f57496a20c994a5931e4c61e8652f23189dd94acdee17464b311684d91e8e5461c3a53e13686c292ca5421e887a66ba5b5f2dda551671d9c66d7851694b5b5f94a9aed671d9c66d785126c065572a8982992ce4b295583220c586ae55465572dd963e0cd86ae51e65530c7a54f0d0833a4f865471c3a54a939a54594ecb7694e654b2bf8afa1b7654394f870e9509b69951cafe2be8b722dd879611686e5950cb723e990e63ea653f0e3a4b22dd838e94ec31e0d095ed94dc3226214667152866594cc09693f652f13c853614b99b21999a6d94ac4f2146850e66f866669e652731283d9948c33e58f651f2db8b7602881b5946ccc20d66517330844d7e2cbda37b8c227e2837d944cdee3088c7d943cb723e7650b19e879514cc09a14ca4fd935cb722dda4d61e565071a583e1940cc362db8b723318e1637264ff30c83b993ed64e93dc32262364f31c386e193bccc214081329244d2b34a8bc9931c6aa93164eb34f8fa9939c6961a6a4c5938cc2e0ee64df2db8b723378c4a37764db2db8b723378c3637764d72bf8afa17d86e5934c0d63f49065933d09e40d64c7931a4cb0c5a4bd931cb76930d5ee0cd946992fc32253064bb18386e592dc13213fa49392485cd92ccb765b29ad70c895d9293cc4a80346672db8b7619944fb13c8b6e2dd84fa1449ad6671866704d80b606d46631998a4e19864af04d854a11d64ab11fa4a70159f5502fc0be02d89557f0cbe69279fc234364a3308a4a1925c12e92564a32f69f8a92762ab3318c4a387894a8aa649f0189f55926c8767f764973308502175a4937f88359922c09a922648f1568475802c5d68028159922cc2e7fcc50a1759ff20ee64872df8b8a343648304b84f60d6633b1d8a3393d7cd863d74933206897a24c54f30cd94f191fccc63554da33688832254647b2d288b226e8d321fc890991dc87a2ff807a20364732a8897a2d7646f2a8a46b2ca8b5d7fbcbce7fb64672728e41918d5428179545917c0b68f7645b47491d6437911e24b8a3a2d764572af80f209782b9914dcee77784c67a8480b01e8bfe21e8809913ccd230384d2357644b31b8c6a5b764470cd9475910c336527643f0cd94918dce43e8dc967590fc32290ec336525643731ba43316683ae78a51e747992ae0d1921976ed1764465bf72d38b522045be73028c123ce5be36f984060fe840e6f85be76f9840a0fc9bf56f9ddba6f9642f12f83f272d642b77e84be741642777d84be7405ca77299e0674484aa7a75ca79099cfa1299ca5909c4be12c9de9536d7360cd94d9908c072047641f0bc96160cd94713cde41e3cd9cce1259c9d3cdc4a23cd641f7459e0a1249e79123c48e12684be775448f736848e72a641b3038f39905c01a00e826900bc01600b8269904caa6265a321903ce16815640b01d8c0e0e964074fd832e530640315383d58ffe2de3295dd37809d0e12a9e993cdc4c67744e7f2d38e7e3cda04d8d4e35254b631f8c78ec576ec3fe76e54d75ca833653545f331285f130ecc3a3ac48433d3a31a21055878ff899a26a95858ffd3c226593b18fecc9e8bf63f72c98b5d8fcc76a4ad63ef2c989962d7419b068819a01263eb0d9836211063e701f8a2d8c0caf28c08a298f8c07e0218a218f7c3e23a98c4a3e263db03d82218f5c7e260763d32b4892d8f3cdc67de63cb0c38b122a089618b5e2d61b763c72bb8af21b863c311684dd8efc9da32788997dcc9da7f74ebf3b38ebe8418f5546dcc4e0f848377dca3ba0c491b62c4883625563bb2a08292255a3b722f8049))) (q (q (ReplayFast.packedGroup 6 0x84c8a0924bc97a206892d253cb1a04ec13a25350273a4a11a4095b3f0b28b763b98b522c65b131f087c62eb8ba22ae9b116c8c9d62435b13222888e0428ca56bdc9d26bd5b0b1f08abe0988a214e3cdce25852d72c58f414b3d2d64e38d864b352d735e8d724b55a9f2c9a4116a2c6aa6a251236f89a9e4489dca1009bfd6c0c3220c692096a2c3226a25aff0dc8f36130848d1b1c6c62c6534b26e9afd4ced34a25b898a4ce534b4d2897a4cd5aff1f087ca8bc5af71f087c60418ac22235aef27287ca1f1a2c16a9cd3e1c88f396a7dbe27069dea0fb9e296a5c33648c5a8b0c5924d69ec74e1ee48bf05e88be2555a7791f8d563328f7969bca922d7565b27096590e8c70e11683a21364f171df81253c2cf0a2b38f15692caa68585a1704d8cde923595b2ad8e9609ea19257cd18a421866d51bc4fa1aa9a0e09c8b76369cda651b83365804da70c8831653944fb09c995a37584fa6834d9b50c984a264982d29ecda63668bc9199c8fe7f744fb68582726568dd62dc863a29e83a6303866613e8fa66e44a7b18d995a01d8a7a29682ba57c5a330c8964168ac01600681b5687c33e4e55a171ab995a57c507b0db836a1b94afb0269ff12b8c35641e46672be8ae23d1863a685866612d84a66925a176cf9aea12b9a29199cafa2b89afe3d184c2199597f0cc8342523595b65f995a6859a1e0b89ae9687d97e6569a166779b5e1e68b722dd87aa1e985aa1219b22939a53a6ae879610c85520835a1765b87aa65e597f09c8b76855595b1e68b7218a995a65f9a1e1319afe6c48f2a3e9597f18a87a612a848668c86ba685595b18a996e65687a611f997e1ae9965699c67a694cc420f55a433958451683d9de65b997a1299959677d9de68784b268a59df12a84be6ba59d30e2900e4008451670d2ae4aaa10966fcc0210e99bb01d83a52d6c42e2d659b32e98d5d66ac63a3cf59a7121a495653cc4264b59470cd9499650cc4a0f7593759e831656e592f38ba055649c32249c55f357c990f0c5832255442732bf8afa1c38272116a4d958ac60e136561b31083dd0f2c45e0f2560b3cfa4ea3d155f32dd919758f833651e509758e87d258b4d6b2f88d692d6cc4229dc0aa0f7435b32f835909cc70e09c47a35e8852b0c8960d13ecb760d4d88a0cac32259242731e883e62bf8afa2dc8b762b8852a0d482720ca8a76165859a183863a2d6991a0f583d213e8c4202d80aa65087961ec8f3e1b984d20838e3e5184b5b09c863618e860e29d832a14a87a22be8b722dd8ae295287961ec8f3e2d683ae69d82de6744b5b2dd98160c8962913ec51664684f929dc32a09c852a2dc8b76183863a95287962be8ae21aa87b23cf8a750cac6920ca4a772dd97d65868326545432b0ca82722bf8afa183867a1b7432b09c852a2be8a7629e8ae2183863a1a6832a1a3a4d61348f4662285370cd955d0cac7a20d4859209c852a2be8a7629e8b762b8860e18e868e93584d23d197d60ca961909cc3521e895f214da55e42586921a682720fa9a521ea8b766a942731e88352425869a1a485366a28c5a64ba55e57c8b6e2d68b722dd990e6a5960a806a4d6119a51e66a87aa5e897b258394fe5e697aa2a98e9209c892a44050971e8835214da55e14a847a2dc8b7646583ea649879669e879e42559270d487a214d91960faa55e14a847a1e69926425560b146850266aa54669950972bf8afa1b786fe18586124259a9e6749fbe2fb806a0e251971e8835214d992e95795f22bf8afa6949a0e46586aa6499a321b88466947a41e66951972dc8b761e5960a46559271ec994d14dc3e614d83d60f48c4202a9936690840e64959370f98406100994514dc67a806435314d852a1e8847a2be8b722b89b123ea8fa63788d3e3d19afe18e863e57c9a1e6779b022f9835232e90223f08d0914dc5361e88afe2be9b0257c860e6c29b11646cc4a0f545371e886aa2bf8afa14d99b26469a6e6c487b21b786e21838136687a51e0fb9935199c63a68745376c487b26bb8536907452b19999c214a8efe9439b1114ac52a1e899ba64699be9379af664ba51e04d84d9951c13694764df66f87a214a99ba64699aa0fa9af666959bf1e8852a66e991a2bf8afa66f99aa0fa99a6671c60e1b759bf66e87a214a991a2bf8afa1b786e204da51e183992d66ed9be199c52a66e9aea93799c619964df6ba852a66e87a20f986921999af69579b5b02d83d1199c7a22bf8afa1b786e2119860e199a51e64b59c314a87a22bf8afa66f991a6709b5a66a83ea669860e1b79af71838afe2be87b26bd5b5b2bf8afa6d6a51e04da4db92e84d96d6c7a214a99be64699c264b8afe2be860e6d69af76bd86e56d6c7a214a99be64699c264b860e2bf8afa6c2c7b21b759c31e8852a66f991a69b99c26d699360fb9a1e18e9b126c28e2e3c09afd6d6c52a66ca51e04d84e638b9b11670da8a18d99de0ba996d646c3e66469b5a66c591b0f9a4da64699c231086920f5591b0f9840e) (ReplayFast.packedGroup 6 0x418ac27ed83225fa827e3a58ebb43e8c5a3ad8eba46382369585fb71a6990d5ccceb6501918e1f38c86709973284482de3c245730c7990e15c832261b457322f8b4a15c9fb63eb8abe0c786ae0988cb28188322620a44a76d86328cb62f78bd985915cc31e15c5fb70988ffd6d7cd4213b5a770c7832260b529f2db88b291e8da27e78b1a8e2903d3aee11e4a7888d22fc3160c788be0c89552612986e3ae988233e869a5fa8e962a68e6a2d19fb60b7a3053aec8be0c7832261b8a9a39a89f22d183165548b6a3ae97ea09f8e9669d89da0418ac243e8c5a3ad940646287ce43d88162235a773a5986e2a6984a6d7982d3aec31e0c5869a5544adf15e8a3302d83dd22fc31e98e8fae64383221ab869a61298825b297ea33e8c6e3a588be462919a4219c5a45da14670f97a2623877e7de8d6e3718e0625c985922fd90e098831e0c8984a98e98821a686ae5b297ea3c58c6e33e930a4c48abe2d182be3eb8b6a89ba1923ae982e28c8e62041a35e8188a2a8a0a11e2bb87ea1fb804a69d988e3b39c3e4728ade229985a27188bd69dda769649f4d866cb5e31b8e96866663b0c7990e15cc3221ab869a09896ca5fa8e963c58572462a26e98de16e60b45735fa96ca4c293124219c5a70f988e15ca14709f873a85166333028c0681345735e88eca36b877e3a9a282038a10a0f7846e15c662f2ad8e96440662b3ff863e8175f9b26f9f99989c1922556623276889996acba6356658b040822195cc98a60a64eb3a5a3216f4e1d66f4a5718c9ccfe7ca62031fd890d5a1d1be447a0e12ccc98e5a140db2cc8a9a27c827e3a58b6a31da4ea89b9102462918e20790867168c8619aa2028c98ed60364d8f31ba4ea962881a96a8e66363658b2aba58989bcaae89b661f27582213c5c2ce3c5661b2758911458c4721b5515705691563434e8b1df870e45847f33a287f228b648f27582195ced73a3c2628b22c89be2455187461a48e8a293f94a7c7ce4a766171dfa6092e1c4522e183898bbca9a8bb661302d81a9983c6960f6660b1c3a3418f8c7ee503a3e2022627725aa27595ccb3695c660729a8b19980c43e08865ff2caa3232a9a321922c9da3935163116a3c5036c22a0364d8f33ca48a4588d8d97be5ee2c663fb7419c2206f9d698edc10e8fe40ef03ba3b51ddceaa1dda29597ecc0a20065f73a59fb597cc82627197453a0ce8239e8bc9501ca9a50165ef3bc965697ac6e2979cce623065e37e78b19977cc6a80665db0e386b581cc7c681c56872cc8c6a8c996863218a46463a0e939de1b639d65d72b8822d974cc0a2fd88891e2ceaa1e28f89973cd0223965cb3278e41971c47e78465c32fd8ca196fcae20258fe196ece6a3c365b75a8858652865b33a98f8996bc9c67df65ab31a898e38363473b68f8e8d14e773d08f3e39d9f61969c222252820d313cc4e0f764832e88bae3294eb32eb8bc23aca481968cc3e328538f2eb87c62ee87ca4e3659f2258e3222362472a6a245966e1064716257021a255860cc6a8605be76f98801965c3ae65665934138ca5963cd023844eaf2208cb13a8ceae3a89f61962c98e85c40bb0f483d602e8c4d961cc3a21b658334085be0549cfd95fcf9e1ee4bb72e78bb523ac3620da84d9238c8e22b288e995ec38e1365f4731a9f4595dc38e13b65732a6a11195bc0a20444a5b2968b1995ac8a625b8d869168f61959c96e8fd6563321a1118b1cf968b14187061821d89cc17a89c655f0648219952c4661b865473018e8d94ede8679b84a6776651f36c81922565b932db88266e4650f116857193acc762cc87d24a74d1f3478bc90f2c57e0f28579939c75604964df25b985d936cece6e864d720988bd7e4c98a1f49f922d764ab256896220989e9595cb723bc96561b84a1f3d18aba287649750382b9923d18616d94a185ce1723b1628b17185ba5284acf2b3a289922ccf633c90fd82ccc8e326a0b15fdce963a497f5920c7c627e8a89862cabe094a1894a7ca9a4a74f1717f8231037cdae0378f8e3c5641f7408a0672042330a08231904c9ca2855f431f48c767d0616b7a59eaa2819d95847ca5e85a5747226888e2ff88113c5ce4a3918bf65d14ecb1df8f16847a295037ceda36b8f8e3de40db39b8e661148fb62e4400303680020374ebb3ae8a3e3b2640f3a4a40335ca10f3d8968a8d5529f8438ec94a6d29a4a780498d7c28a03b82b98bcc77a7d761ff271a1fd6d7cb3e1f49b5d8aec2961e1830d257c192371895d7e2c4067e25fc31319fc18acc3fa9224ebf3a48ebd839caa2839413b2ba81395a1ca965a1590f0c7990d858c4869205f6f3a69f6d855c28e0c06133100a4a9846c7828d74aab28d8aa9816c7768ac601b2ada19169bcb2269b5ff33b39c4577acc369035dcb312a4016ffc7728ae51932dc919144dc06644d491f153891d3c1cb663c1574f2ae974d573cee61c495cd6f8c60282b511b83889a244691763844e9f3a98e9e82c8d9e3e05b9327da0596d7ce6a)) (q (ReplayFast.packedGroup 6 0x225640f25ca40d99dcc5a3b16673316a31f2a9a31d061c9c6061666f0c8971196de5b616485aa5ca41271e082ca0499f7a2a19a160c4666b1669e21410caa631aa0e24108eb546ed1ba442a2ed999ca4a19c64972af825e925421f0a197420c0821e0b0a109998c09201381be03564132f58ae21f590b640a44c3130a411997c7820b2a5ef3bc8b7297b62bf253a2bd917c2ca3bca0aa68586e18f7e3de91782920c4613b2afa139996c18a84a65e34359c5a97866530eb853d332ccd233286e1992c406927664704a8159990c09a14283b9914c0aa107811d130c4c291484a612a9d15914c4c273f84be91444c313084c612b9ced904e6429049c9a132a451904c4b6904664377b9caa12c9e098ddc7168dd66371cca2e5989c79a03661473a5a145981ceaa3e265e324e8936291a219964ca820c0568b3d8968a24f656b0a1830d937c73e0eb9e4190bcef23de635f19ea35d8eec132112635f157841a0f44ce7339847504ecb1204e5db71c29db5855cac28d760d30b0a15520fcab220f4a972a5a0d1670c102670511b129a42d3d9c96a3d9428f0a3a3b9365ce4a23f8e3d2dac8b23b9907a34e89ba3658b6a3d18c1244664d738e8e2e244647b35089ce245644b1dfa295904c4ba72763831f287c22465d673b38f1171bdc6e0799d6576dcee68e058333719fb5050c46e050457376d857260c5db72689db5861ccfe3c44d973be8d962db88b226ea606861495f271895d8b3c9c69354c97325a2cd8d0cee689a8e363cf47471d1a1d58b3cc8a2f248e734188e58b2c15e24c62c322e81418a0c9fa8b262531269e6d860dfbe9276123848942226a9831381cc6a381612326989a250d60db50fa0ee50b5fb70649f4326f9c4f22c895942fcd523d14fef3fb90bd6bdc9ce3905a7722ca2cd422c9f62db88b226e8da242251932dba121376c7f62884b6b2db88b226e8da23768d323468b6926dc8b226da28d446cb6e3688b69422e47a9784b6b2f29f9e8364a1722c919127cc9ca8b04573268a449084dc4e78583ee79340db0848aae64380da0c785722daa0ee7ed8a1604083225fa986e5b2827e3a589f231da192440918a205881a421985a85189be22ca6265e84a177ed8572643a0ee0c783225fa986e27c908a620a64a0848c6a3a5827e2ab80da0c78b6a9939102462881a421985a85189be28597a1422c31e15c990e0c8a0ee61b89f27ed97ea8d08211413cc6a44642130369a76274990e2b08106413908a0c78b6a1a683225fa988261b827e2a68b3a08482369928a9a27c8e9631b9f41084c31e64380da0418ac21a697ea3a5930a0a089d26bd86ae8d7a11e5b2888e99387e6462804a421a14608481765e85f4399391024638816321a25176dc986609508b15ca0ee643504f643831e0c8a635401ce624714d8f2c9a5692ccc99693748674228b5d0afe0ae36740db643831e15ca0ee0af88660c893064c3984a61b988e2cca41204096ca7ed97ea1d080d92ccc2be0c78322612990e15ca0ee61b886662086ae31a8faa20e8cb286088060969d520b69db5219c2be2ab990e15ca0ee0c78322612986e1f49006413988231a898e2cc80c604088665b290ce466a26d2ccc31e643857283b832261b82be612904e62090063b6a64a2638c6a3a5827e1f489f24c393063d38aae2daa26e462919a2cc910242190ce45d8236206881e85188668a0985a36397a20fd8dc69648671413c5720c7990e0af832283b986e6128eda20e8f8e90480f204088065b29f424138cae1c4a2dd904c5720c7990e0af8322401a0ee61b89f28d0e64a3a5827e2ab831e2da8c7689b918a4409086206a146616a4125e850071a697e90afd90e15ca0ee0c782be8d09a761a697f60c8986e62397ea2a6874209fa16e620a6524019c5a0bd8f620578d6e35ca5ae6166343643831e69da6420c8984a620a64a0c7990e1a697ea3a5857283b986e2a6871231ba64e462919a421917685197a2991a342375a616995c45a58a621740fa2160126653462a64a993cc6e864664b1ab96c90a0c28209382b9991c96625c895e616664385b990d715ceda3e39c5598fc242284663b354872295d65931c98f893dfe06228b8aba7f74e9f3a78f7d963c7f628b65632688996608644b25e985d8f8cc0a204634316ca58d8cbcbe60df62f72d4a2698a7c77e8a2c7168d061132d4a111872ca22872a061868ce9286861272d48d528a2611334ea2693c5c24e3c560b72b0825e8f85dbb76e8e0d70fc69617c4247091a0b55ccc3f694c495f209895d43ec36e0da86d53aece8684948bf0648db245e45730c785720c8988915cc31e2da88be15c89f239a8a9a64390fa0c898827ed97ea09f8e963ae89be274985a60b881a31aa29d3aeca9a39a8b363ae982e31a97313aeca9a39a8b360418ac23ae50fb22f85722a68e6a27c831e27590fa69d83227ed97ea3a59c3e46291c570fc27e2da9c5a43d9c3e205881a8bd988d43ec8be275990e15c8a9a39a8b360c78b6a) (ReplayFast.packedGroup 6 0x886cd7288667370cd92119cbc34249c52970cd9221495e72e4a5937a0d083364c8a0f6495672f0c893799c9ca0676a671700f803650ba72206c66e72b087c21f1888a223810e92066ab39a936598bcaba2d387c23a1a04d906c33e4ee53931a98cad4dbd36e39a93914dad36a39a93894d1ce6a4d1535b39a9f514b8d3924b893864d6936e3a5896e71d63f78fd9a6e4d363130ce93b9839ce96839628309ea62d7e4c332494525b0cc9259792c18a4615d7b7a19eae1229f2d6c2c9d675e51b32d29b093c3cf0e70991b16c0ca927e45aff6a2928d478db024a3833e478448f6bf848d4d8c5c61eb52fb3b9927d48fd36248f83424be527f2dd82ca8a0523f4d883220cd927e83d923d791cabe9c948632a88861790c0fa0885e3f334a4ad4b5caf24b557833b99781786d86a35e97b1760c33e51057838458f4134dcb4e8134d1f34d8d1d53acbd221487d9535c33e4e8521f18ea41a0e94ccb332a0f679494d5332e73e528865213c83ae1d4a70a487a73653a9e221668cca3e583365dc4ccb0eb9e221669e221ed9e3213c82ca8e3a6aa05ca31217986161989e4682f8f024739e3e8978cca5e084763869e1a1409e4153dce9653bcc6e9cb54eb9cd87521ed94ea8e3a0ce91754eb1cfa742487d4a283d8752194a73e13ca70a0eb921e792873e84694f5487e0f61d4921e1cf94f6833a38e1eda45d487e73e1d4a0f648792b6528865213ca70a0eb87b678c9e2216694ea3e594ee53994f69c5a6e653882de0999d819d2c18e8268b120c2674701d811d9d0c3365df673f1d4a7361ed90f99cec36a0d9818a1d8856d9cdc702634672f261a31d9aae71619494f29aaa72e9ccc6a63ea672f0b29e523b994a215087521c290fa1b7a70a184860e3cd66ab53c90c69aa672b2d491919c5d4f29c58f9a431671753ca6ab150a7169aa86ae53966ab0cc8dd59a8c98635ca6a9503c73e363429b0a6940e044577b1b69ee91dde12a0b287763bc9a169a856072c4890953cd77a58194f19c9c26228a56079c996060c897799c9e72683d8dd59c9c3425de656b1e4818a95a67230a1a2f19c7c1a670265f72a68e6a97d671b3a68f613c1c2423c14f673a6873e3d9635b280a3599c5c342375475b1d6a5599c4c27a46960472dd87520b28b1a1b8813e11d4bb73b7a0462ed4ceb3648ce9770c406770670f1589919821c67a646508b2d2908969ec70a69e43d70f5991a3a9a0859c2c3d66d683d22eb80167e56707270a28d3fbcbf63858d59092ca062f8822a0928d063fb67032afa04d1f6c06e1f643bf0258c2e0ff83bd029c0a60ab8111690c22a69066ff01ea2a5511c14a055944545fca0601b917d9bec34263163e7021a3e59bde1da2a24983206898224e61e3361a1e19aae6aa69b66b32b6a6b19bcce9a9b866ef2a98e922b68aca6e866eb3a4a6e1290e0be29066e72a99bfb39a8e926fe5b7f37a8dfa6df5e6b2d186fa79a66e391c8d869a9d10e4359c5a886e21a24b580f2d48d529a956270908a0d54cd62660395319b7c18a4ad940e083580f0cd980d98fcb3a98f66db1de830d5fbcb4e2c65627589a6da83d97ed9b6c34260366870a197429a1a109589d80e0c896259b5c94a1b65fb30b28ef21e086e1451e0067f59fb22e291459b4e6d277183fe08466d30dc840a0844c7b0eea4ce31e66cf3a48f6196cc3d6646a5b19b2c7920698f8a2c38b162588a820c466c72cd8e6a6f66653165a6519b0cff61368dd59afc0b615283d19aec36e0da86e9461c2860c041cf4618dd607396ce16f93f1073c5ae16c9435070c1ce0709bb1773c4a277365ab2e5a5a915dc3660da85759addbca0789c659abc32e505654b5858316542649f012903e95262fb34ba2f9861cb52354a269586c42a586544f2f984c6927542f0a1a1cd291d0d6716a0422918f55410ce9241053bb4ee944d4f7cb461bea1854eee6ae50b93ba83d93dd8d2c7621ee53bb8d293b96d9db6602e9e494f7c3224f75f830b29f819acca4624f5f831de9f8193cc45a93c468f1a5868d9abc34251366ab978910d9a9cee61c58f419a8c5f61ba669f34c8bc9981c2960c1468f9818eaa293868d9a6c5d24198fb214c66971d38475674cb822e399d19a4cf7215a86d9953c54a310a00d948cbfe2035d9721c880175fc47a3574b874119fbe41d8b8575ecd422445cbb1d3a609727c87a99b5c7b873879571dce6a97f53db4f6831e0c6832250c53db953a5224f64f3771d8f360b682de72e83ea73b5c7771e9c760b89d7971edc7a0b89d960fa9d7d71edc820fa9c793cdc2da0b79c9d123cf3612384ca1279c959a3cdea697487f21f8cb10e1cbee01a838599bcbfe32b632b1d8a32957dd71257d833653255f75c4a66e57da0f60d096d19a2c76a8e1421f06389ca0876687082a4030b083010a2c28a05f83013efc9729004e7339c93be0ce955139cc33e0d093a9092c22a2818e560928fbe39c4fef0928fee1f76683281917f395917d99fdc3a2149f0999ec82a)))) (q (q (q (ReplayFast.packedGroup 6 0xf81a91b1c6ca1b1575701381ea035574b4b295520cb94314b2c33239c52bf9079cf14a5c2ca8ab5263716a20d47ad2ca47a83424af51eb47a92620c892c947ad1ea4b2811606387520c382864a551eb4b2833e47a56571e0a45d589c05a9044b3f2d48b3d4acc04e95041ff07f92b143dc48243d55ff2749e4133aceee33a539f3e69a794e3ca9e589418703a81854e2c4aa9924b272c99b014dbc4d280b536b158a0853fbccc63fb4beb2a7a63d1f6cbea1f6536701da4514d5c42a699534b4e3811504ecb0204e413f04fa5e5339c13e3394b6b6bb811515dc54a8038ba692b43cb15d83c9287cb4e2874b3f4d28b69239cb3e239534f1c4a341293c2d2595475b042a3bd10bcc4210b875a2d645671598a4d4b3c32e4d343470d194520cb95b10d1c3460cf93c10d1c3464b3534f0cd94594d1d2a64e647e71fb87e62d54ddb2d28dd936fcdbe7bb53434d0934677983fa78553470fc83ea7b253437939e261019dc54cfcb762c68a720c1533b334a0a14bec36a006803e04d9f954b8c33e4e752db2f9a4a54b3c33651452c32b080fe0ae52b307e81e273d523f48f92a70cba09548fe0924e6522359291e758e8e6a5915197643997e46551bb2e7975543dc50294550f31d4818e8e34fc73e397493e0cdc69b24ec73b68f8e3e04ebf036831e47e493b9aa937d045c93a0459a8a0c8931124ec31e045483f03693d9045c11624e924e3b1811624e924e46e883e49f93660908026011826a48f8bba2eb87529a2938643b92de0cb920a7949db24b2483f045893a49391ba495923e2d8937e3af93660908e6a4ac90f23f183324c48ab61f087c643ba0ca4b78a6609b8e9657f883e0aa8c5a88a93413afc11624e924e3af8ec70cc93113afd22246e4eb339a8ebd24ec93a46ea0f60a181162dd925648f87ca27e93124e18e9243ba7228548eb24b287262a38abe2b0925a36193664d091d26fe90de4dfa276916493b5d991b9045d1ba24ea0f60454adb2b6a0f92c7ce9609e90f5219c60e44843df813864a28841171d4a38e21990ee2c7803e00d81b200980360458bae2e886a60f78cae4799122183a60a0e948671d487021ee8b1e00d80261d486a60478ba22eb8cae8e3815e488886643b82ca8ce83e283387c24b38f963b19b0a0e991220cd92193b1d2562a9923e4ce92e28fd8e924439116978910a3618ec64a98c764b052cf2ee8bae3e78dd28a548670b2a33a48f87ca27e9b3e9a290c62cb8f9a4b38865488e0ca29987521f087024884b1f495923e1d48b1e39892fa8328a664b687528e3a0ca299933e3168aa61f08bae2e887021a98ca66348f9a3e5a4d64db8e923b1919e447a5664d38e6a4d5533f1f087c6222820a22552fb0cd91dd2c7d2fa2c751df0cf91dd4bec7022ae87521f0922348892db1c087c228aa04e48dc6128455223488863e2885223185a1152c7c3360b287c21f28bc227e87c62eb8ba200d8b1e6cf8e8e43ba0ca48a8a660cf91de8ce89d248883e2223888a0428912486992e0eb9e552c7cb2e48f923625b925643ba4ea48a493b46e8b7624e8b1e0d09a960a18abe43b8eb149fcb4e4be4b1f49592da2c78bc22e892fa3a3893a3e983424c0932a39a927e4af83369c892314b6c93a4d1527f48f8bba2eb927d2c7c3422c7527f13c8d863779f51496cd861cc8f612c7d23e495893a49693462f08ba23a38fa62c78a662ee8bae4c0932a39aa2f237792be3619f51496cb1e299893a0b2925648f87ca27e9b3e0d092f24cc8e926ff92da50392be1de83052c7cb1e24e8b560d08b766ff8eb20a19a952c7cb1e24e925648f87ca2f089fa2e89b3e3e98e8e49693460d093024ca92ea39a8ece25ea4726929112709a262758525b49f87ca27e9b3e2c7893a4958aa648f925a25989ce2d79112709933e4d1c3424cc533f35c931a4da9c524e2525b49f893a2dd923e1f080261f18036222888e43b8eb20a1925a35c933e79481123279f924c6525b49693314cfcd864af8332488527f49587ca27e9b3e24e8b1e1f080262ee87c62eb803649f933e3728dde273888a2238c9e794a716044533f2f08ba23a38fa62a987c21f19f524db8e924cf91ce475910a4478b5e259a676222533f88383424ca527f2f092562e887ca27e9b3e3a3893a3e98b1e48f927e7d4936e3a4933e9a9a4714cfd3464cf527f24e8bba2eb8dde1dea38e1de8aee0b2855a1ba860a8f1493b0b287c21f1803e00d87823bc927e2c7a74e83c830a2998a86057a22682a8eca3eb8d6e38a81b23888e1a222a61a219d2562a9893a4ce88659d5c7820b2a23a3b2674f1f289fa6cfa74e0d092f19d3c7828e3923e4958aa6959910e435896e057a35635b93379d3a0a924ed23e4cea35624e881a4cd6753889a74f2a1a0f19cbe72e4a351bb4a383420cd92721aa9211457ce6a3a491ba457645b6cf93513d5c15e50b4a47057a5e128fcb26229a45a2918f564438a3e2d767433878e1a75281c67b4621b3a6a2199cfcd723a68f55) (ReplayFast.packedGroup 6 0xd799ce017808e6a483e627d9a0a12a84061009a8664aa47669f8bf20e290223f0936a6a399122339a8238c8ead644da0a673805e2fc838a40790c24609a9a18c8c294dacdea32e88d63434b8f0da89fe27e8b8d149c8c623388d668e9a4638c8cd213585250d7c2da0d752d32c089f62b9a2563fc88722454c270da89fe27e8cd23038bc90d7c3e6023844a01a836a2c189fa2808ae667f936a0dc99122e58c4267d840e309991e18e862a678807602a9a02679835e39583a601284b2134813611799fa3d1999e3c0851a4b49fed644c44a01a936a0da8b0627f89fa2b99912647840e67d863a18a8c0268099e62f284b233499fa3d18f0211a94f1644c36a27e8a0201d8b2202a846e012536b0f9836a27f89fa27d806267284aa101840267d991e9538c4291d999e67b812a0718bf20e2901e7f2815a5cc8b8f334a17d023c44a01a808e0b699ca2e383e60fa8402673991e3d4cc4a153a5592e3c44a01a808e01882da67284aa644999e0de900e4048fe6418936a6738f522e359130b6844a01a9a163d4c70e3d444530fa845153ac3fa26b536b04a81c6142809a05a831e80f4b8f312854e8b4891e00aa60d26ccb8e688408f112806a337836a644860e18e862a64c936a0b89b166d199e66cc9a720fe8c2e02399b6990902a41c9a41023c05e0da8cde6449b3227e89f62808136685839e0129a4202380a241f85ea4308fd607994ea03589b26c9536b1069369658dfca41f593318a860e2c28b061b7591327f89fa30d8c022f2573367e88d667b572312a84b2689571f1c38dd50d6e0820d6561b3318c063c78d59438c2ea689444b112860a41d4063018805e67250db2f68bd269550770b68f530b899e5112c44a3d450472528e2a9a44f530b699e1320c2da6724c2b0ba9a71309c60e672455f19e855e6d6444b1128b0a1bb8b0684f4b8731285620f84b23107a5590edcc320ed445707d9b2d114c3fa68f444b121812e2c88452115862a18e99e669c9b4613d9a428078449115da0a68999ca13d86321129a5641190766904453121812e0dc8062115822a1144b232c8848604b8452017822a1158b86689904618c90762e3da426954b87112a30e13c99a22e18a526934b873129c3e80344576748b861154453121812e67999ca18c80626808bee0e2900e7f5845229499fd2c8c2da18a99e517ac62a64e44537f59002115844a8c38b8e13d85ea114865208a999e17c99cd190da726a686426824a53140a51901aca5201a862a6844a532c2806a6848b0692e49b320e8ff126bcc2e990478b01ea3e109dcbda0fc8c2e31f406b01a827667582da658427727d8a020ac807209a406b6aa9932015806a11e84026ac900e4089012801909e418878a6b1820209d9ad237c893e1759a6213c85166af93566b28bda215a51109dd9321e29ac608080561009ab24049062408909e40790e23f5806a11e991227b89ae6b28e022158276178834a00049af64c878a6b1820201584026ac901e3f589f630d89ae69e83660089a6202580d620e884e9489ac126bc06a0dc84e11e2d93201584026ac90124188b2220e8c2a6b2878a38989ae66b81d226c8a5269849b301a847a0dc850a173879a26c84de6b787223eb49b36b28c3697049af64c8b2230a9aca1e28e2630d883a01584026ac901e3f5806a0dc894a30989e669881ba02584e203483320cd89ae69e86a64c2478b64c8b2230a9aca20e80561009ab2403a0066b4893e26c9a62074842a31099ae26b878a37a9acd2c8d93201584026ac901e3f5806a0dc9a4a66b996213881e603580966988c826b28bf638ca06d1e2daca259993201584026ac900e8018b0627d9ad224f9a626b7842a31080b658683da38e970a19e878a5c397225c78b226af8f528c74c836aa806a11e837265884e28aa9ad237ba4a130ac06a0dc9ab61384c2710a8565294ce2610a8cb126cc0561009ab24049062403a00601a847a24f9a6210a8c4226b9ace37a85d613c851a80399ad26bcbf638c8ca924fc50e5cc427708084020158bda38088566928c7e32089ae035800226c8c2230a8c262ad88a609d8a52436893d6adc9f620e88526b088fe97e5ab301a847a0de5a8b30d9a79589c852589406b6aa9a8a01a86326b6406b6aa806a12a996101ac06a6aa437f07985d613ca50501acbee6a2837e182862e10183ea1009ab26759aca6989932395806a08a8b5a0e28652822437f2fb837e40390026ad860a6ac5ab718b9a426755a8b6a29aca1019ab612994a21a987aa3755a8b6ad84a66b79a8a69883ea528843e1a9993237580561e79abe6bb9ad2143973240a90120de5aef3889fd96a2dab61298b0a2c1842a528840264c8b5a19e86e169ec9fe27e8bf68ad5a673318dd1692c09207480d5296ca56296597f40c8fea05b44a31209d15127d97e1289cca1279ced128c4ca1289e5965fdcfe799849a7a8592f64b84aa12e8486775592f64b9caa11f9cd964bc48a12b9c951b2c4aa12e9a4506ac036)) (q (ReplayFast.packedGroup 6 0x29b8b063e2809e0ed824201887de0de901241884569cc86522c28a72528a6be0c4845a0f1d6ae1d095d1090cb9627f89f609094a214986ca19d424327d83c60f0978a1ab86a653e97860908801149c45a5a3409f027805e0d780620f387de0de9012418808e29a8a6e31585266a49a726a185161e7a529149c5060edc05e0f3835e01887de0de9012418837e13584560dfa7320ed44573788e3617485d61e784550edc44a01a84d6334836a27e89fe2f2837e017835e01883ce1f7837a40490625289f62347845a3538fa25a5879a7ff409f135837e017835e01883ce1f7837a406909a403a006023844a01a89ee27d8c5a2e38c4217a89521498efe3c7864e1b0845a20186fe6d0991669c851693f83b6197865a5aa969e0278a9a440452738b8bf62c18a6e26c864e1498f9d26cc9fe27d8e8d254c4d62fd837e27f89f61b2844a01a84d62e38c420df8e2e017835e01883ce1f7837a406909a403a0060238b0629b864e10f86a61b08f8a3e88efe20186fe6d0993a24f9a711bfc79e1bf48076c782ea67a4803679879e67a45eb38b8bf63348b0629b94a23568f1e19386a61498fa9135c05e0d780620f387de0de90223f0808e2c08ae613b94a21358bde200880624689525d88c9a17a495323597320ba9b25201c9f62ff85ea23188d226c9b2e0ba99f117acbe627f89f67f08d1232e8efe3a385e9200cdea1ead9fe0ba9b41135cbde01783ce0d784ee52880621f7837a40490624088fc2023844a01a9b7e13587aa1a98dd5135c1c613585d614699fd1eac7aa6df8be652889f66d09b3266d8cba4da9f8a7f09b2620e88c6200a1fa2e6a4ae11044d707185d60ba851a6d0437f0df9b4e0ba9a050dfc05e0d780620f387de023844a01a8b7a0df84d66818952201870237549531358cd20de901e43089526e787123588d5a2318c0a4609b75254cf3287c48071359b9a681837a40790c227d88066e08e4a7e2883a254a5fa4ce9b766e78a061ab8332538495327f89f62318d3223f8d3a3a39b764609b9d201cc8e2e3437f0f3808e1f7805e0d780620de90223f090124188b7a6e389526df8be627d9b826e69f8a32e936a20e9fc26dd88c6200880687e8b9600584420df99492dec3ce017870e52843b714383b526ccbfe765495327d9b9a6e38be637a8cba4da8d0e6dd88c62348bfe7659b791f7c35e32046cb3c78e8d149c6c23e243cf0d7805e023844a01a847a12a86ca5c899ca6938cd20f38bf62e387de68d852632389511f7cb8e3109a0a27da476648893e40a9072182863226c45272e38bf633487ce14987de254cc2a35647df2c08a6a2b98e32322895268e890e5bb96e625e96d90f3c44a01a835e1b28cd202384aa69399ca5c8847a017836a2c089fe27e8a6a29b8ae668f8dee1f78b7a2fc8bca3ca8c5624385760f399a2071851a5a989d64fa4bf312a835e112806a023805e11e86ca5c887de2de9a366939a3e37b99ca27d8c066958a065c28d3205596e90f3cb7a68d9a4e68f8dee334836a2c18b0227f89fa27d8a6a29b857615189626688f8a0f38bca3019a56281970a5bd892641d9a390f3ca7215d8b0a151831268b99a23348b960f38bf22499a3a1c48d5a41dce366964f2b3348d6630acf2a6964b7b3349a4e0da8b0a2c18b0227f89fa29a8a6e29c8c0a2f28c5615d8962668851a2de83ce1518f8a68b83122fc892668e88fe1c48d652fcd6b25c087425794b7b15d99a227d8b7a5a6a3e224988fe68e47df12a835e68f844a01a86ca33499ca5c8847a018808e0da8b0a27f89fa29a8a6e29c86be68886ae1a9863269590da1f78c0a2f28c5678f86ba0c491951f7da3628187de41f9a411f7d0c205587dd2f7cc2a6ce46430ba9b4517adb426e18f026e545cb0718af9114c4ba6ce437367e9b8a2819b6d0d7c62a41d405f023844a01a8a6a29b83e60d7805e0fd8bde1148c261348c5666f91060dc44532f7864201783f60fa844a01a89f601899ca114992291d9a362fc9a2618286321359a2269585ea2819a5a1728e2e5db4bf301783ea0ba99c92f7c64201783f60fa808e27d8bde67284526939922691a47668d8be2235936a45490ba4609a5618c90e12f7cbde190805e0fe808e183863a2fc82ea67d51070ba991d2fcd2d22fc8c2b0ba99f92fcc3560ba99fe67b99e26808c3232e87be2f8936a39591492f7c05e0fe8356023862a6799b3a6d09b32183863a32e8c324b49b166d19b263958bde28187be44190c244d464312c84ba19086ca18a9b39190c5ae12c847a01783f60fa83e6112806a27d837201899ca11499225c8860a18c9a22695a47617acbf63348b0227d8ae668d85269a08a063bf93ba3599b22356437390285e9017c35e017837212c862a69c4373017835e2c089f62b98bf20dca2563fc92d22459a8621d840e64a43730d78bf26a3805e0dc99ce0239a9269f8be2235936a45490ba46082ea1904bf3017835e673808e112806a29a8a6e3098c566a88e2e4db871230a405f) (ReplayFast.packedGroup 6 0x28d936a76d98ea62a98ee3b390ee6028e9a05d97c21cf8f5a473a0be9c4993162acf969d44a37231907e63988c641f870265ba0ca29c87520b298e25688a3665e999e3e78b523b99b3e1b788b662aa046185a185667c70243b980a1d482ca0c295a27ec8c824cd85e615697c21a9970631ba59565ed0ee602a11a63b86a65c1a64e46290869c4832e5f09e524ee596f231907e4da417705da34d3a7c5ae5c1467719d8e9d64cc6a65c150e70e790e564bc3420c896394c0c9d63509b0a91d8e4d05dc9d60628219050c8ba0b48176050507f41f992e0c899324c05967346a69d64cc3429c896394c0d3020d090ee58e53030d08f165f9979e58e98760b28e9664c82864c092fe2cb833e0c093ba05f8172063804a615825a9b8a19660a59335d9987d39cc58639c592f1aa907d64ac962045486331c8861648c9ce972468f17d8ef21a3591f361a20d611cd8697855ab18884dd41fd07e43b933941fd07e55f55a7110862a671507f0cd907d491ca820c3507f41f9845490c70e1169fb141fc7022cb924654a92424ce833e0b287524ee86a68ce90f24ada70a52f958e41f95a626187de86695a9645d50656395a635e95ae1b6a4dd41fe61e57f907e01d8f35644ca720c358b70cd98470d0954d049c1267ec565f45995ad55fd91261198b60c8965e83d957d644c34262d58ab794a34d32ecef20b28b761e0a22632e9f793cac1063ca557f0cd957d2b4e23e2b4a2415fbc9ca3bb578b063942d5dbc77a36ca3b15d8d91a0e091795ccc18e272895a45e8b1296457233b9a0ba5c2caf21b957033a5a31d4e4d3925c084a612a9d1d5c0e4267aa53937839df612c9cad1c7c6aa1c6d3921c6871e34f84e54e4c70a4e456f76d6a502083569b0fe89af142a02226b53cb0258c2e8d953931c693923fd93ca5a64a5f2978a6231556eb3b986e54e4c6a64e451831f291814e4cf9a8be83a601d939218e8f3a38782215b9de6273e849a7a756b37a59cf21269e5d4e4cf9a8be83a601d80164e487ba8d7820d4e4cf9a4e4a2fa0e980767f193ca1b28f9a1c681ba5b69e6e74196b21269e955aec48612c9e755acc49a7039ea67879e9e21485214e4d3925ae96b15b6d6da7a184b273956db121848274856bb66f82215acc71a4f28ff61b2939298056ab05b8fea41a4d8b2e08d895a7e53a5a7a5c67ab569f867848277e569b1a986cb1b28da54e4cf9a38c8f3a276871a122863a3e68f3a8b786a64e494a2310863e3cd471b3e6969e1c690c63ce863a5a696a95a7c70a5a756af17fa0395aac4c2369539f4e784755a7cf9a1ee969a345a69604d821a27686a69a5802a0068136047820d5a6cd3e3e6871e3ce969718e90e55a3c31659b55d33918c3639351831f1918204554e3538a42a12984b272c54e37489e1212a9ead29ecdb20458a79022dbe602254db34fa3c13b0cec25369d1e1219e81536c4b21209ce1526d49a0fe83f66ef549b6ea840e72f44a36ec9cb60ff9cf9127c49e6ba996e1269aad127c49e6ae84b2659449f121848265e448b127848a5268486128549b1229e7a12c9cd9122c4b612e848a733548b530831657b53cb1d293c94fac9f65fb53cb3e6a0fd4efd33a4dad66e0c595a14cec3360c894894a5c32291051832728955452c31656f51370cb945d441e44658841970659f95131d92e13150e32d38a2d436c47e12a9ce5124ddfa79b84927414d1f3318e1682344c734790da1319dcd436dc9a1259cc90d6c12e0d6944d430dcb277e848677650bf08081d271b509b1d58ca68008ea68a5507f01c86a60ac802e04750773008ca5370cdc23a9a44941cc2ca1b850232d490bd0f1d6ba0f1968d406c6aa1a981213f0c6023974f332748d522444f2b2b0a1593bbc18e0864eeb3bc86e939cc5ba16a96a5347d92e77b9e661249cfd344c47633982d22c64d0f0cc95b532eca6e8af4c9b16487ad322ce720cd9749320c7824a54c7b15680a2252820a06c4c533799a5d30acbe201987d506cc13606c4bfb0348c5294c4bf32f6840a7d54b8f3f497552decb9666c45230ff852227b4aab0c8962d2a7c34262a49ef013a5bd26ccb4a46449532d2a18d245cb5224348070458dd28e58dc9200dfe217547df2aa8a362a48a9e56d47ab152820d17ac5ea522479f3ba8eee80aa39d196c65a52346ff0cd831659c46cb33294d91afc3368da46773ba8eee367a39d197c316196c3220c693bd17ac32256845270cb93e1135cd42245445733e9881112c32259143cf0a1828a7fa41ab1f181162da81aa36a89610edcbfe2fea04d0dfc322526437b0cf93c90d7c09a30b850a31e419f0c7819d090e10a0ae419f0d09675027cc0e8e8408f1de819d017c44a01a805e1ae808d018c6ae465405f023805e0d780620f387de0de900e400844a01a870e1c086be37586321e999ea6c69a426d8408f0df835e112806a135808e1b089fe27d864e30186c9023c08e0b89b1d023c08e02785161ea409f112806a017835e0f3837e135808e))) (q (q (ReplayFast.packedGroup 6 0x66899fe1c583425d2919643b933683c952e79487823209fb235b826e3a5950a8e385e611185a21ca815e19a853a416908d67fd9a24928de21e699fb3eba75246559f71e686b567cc2662d2a58d492c79a0d0974a46598b6492924e56f90ee1e096134ad93369d48e2a8f686b557ac7821a347331bd819e457961257a8732164a1ba87555df99395de4d859ef870a26d67ae1c247159e3168a6361cca1b928fc96e28f576f069976d314cbce314435b1258359457d15e0674fc32a69bf929ec7c629e46eb3bc86e92fcc0562fc4c2b2358c293bdcef63f0561b38696194e3cb3a4e3538b02da35d439cbda4e24af72af90e504ecaf604e59d76da9b65674d0fa885521f18a921d673cb3697d59cb142a6992c7cab62c7592b0d9a7092edcbb63ce58d7031a6d1191cffe191a05d633c1c66f558bf37e9f2161dc5fe840456f062856e9b7577b0998dd9260cd8626057772759fd1582cabe098a13a090861684042430a197420904a7b2e88bc229e43877a49e2218c862a182862e0eb9eb67789e8a7669a420dd838536ec7c61f299291e7c79e36e54573ea97794ddcc9a5304f6727589da272958255a8f665645247063a5ad135c9d613547771168775439c25e376502f1538ddd0a6c9f60a64fbf1de81a649189553b1cd866334d9f0b2877a9ae808d34ae0ae61d47ef1fb8a29217c7ce2174d0f54c97ce0eb970d33ac95604547eb1fa8a2915bc3660da856d067c342067472f2bc8b1658247233b982ca41e978a04590e5067cec606799ca33a97d21cc872e1bd99023b986f25dd93764de86ee367879a6ff98123a6833256d942e5e290e605798d63ea98f61c88fbe62f4ceb1cb86f664086f25dd9f82067472f33a83420ce94560678d0e67298121cb8e9a9c8978a34a97d240b98d534ae7225f486ae34a59cb367834264159c72b0a3b5439cf160b282865d0828a439804966de39a0e7a4b166ccd8659a4fbb2628fb91cdc7321cd961566bc72e1cd962166ac7321cb978d29eca7a1f2a2da04545c3170859e5a8573335b97325644f5f1cc8d86496a6b23d759a30d095bd667c6f21bd94f14b2c79a4b243a31dea60a1c3836e0e8597b1eb902f40b925965bc33a50558b70cc834256c52cb79492c903dc20e7e380f6039a1da90055f70b2877a8c252d706997bd1e1c786981457b1cc872e53e43a311682ca062877a15b86e215e83a23129f9d367cd9e0674ec70ce94551fecb527d987fa2424d9f5d98d0d34acc9a57d461b18684c533ac69a34347231c8a36d2b7cd4e34a41ab1e387223b681aa8d18d3e8be8aea4b58d9e33aa42d1e3ce7a6f847772b7a50d1a3c68e62d8ec50a5c78e17d829698587753f1e22663c8ea67ea468f3bc8fc50a5c2961a3a12964ce1429d5592f11d801a0e958e3063a3ae8264f831e48f8206998e13aaceaa1e38f85639d8e682a565f5b69ead3e1cf865978f89645c70e7ec58f31e09f7963ae226639c782638ca860c346eb1e082ca1ba4d0f0d08d0d4b5d2d641e58cf058a65106ac7ca06a58b736a811561dcdc6045a02961ccb0a0c0580b2bc83015f2c79a32257c70639f415f0c18e7e6576b31c8e0d253cb56253492f35e892d5a3cef258596021dfa4f1068e2a2068804933ad0ae11a8ce956acf8e9d44fc71c48fc50c1c30605d98720d098e1260c162260430705d830661d8342639430756a834256aa31256a968e5f085a20c7966e541817650b97660638faa1b683067ba40c305f80c15a3d5aa541968e5da57bf0a1a6d95dac3429c8966d5a3c31e56a565f3b68fad56ac176597987e61b907e2a9a3ee4439c5a56a83225e7963a7db90ee5f955ab541a72256a565f541817661b976664b55af1e0a38d56ac17664b986d568c17664b558f110862a66a552b0699f8524dce0a45a916e4359c267e889352d8cb623a58c6a25fa0ea206918a8a090d68f4550705d98b605d986e0cc95a152fcac2041a5f14cecc6e8c74e9f56a9f7532ecd0253c41771aa81751c6c9ca94745eb31b97010f4dd0671c81de75243070f483066338d765ef43d35f298f10c1cd8635c97c505dc3061c6965e568817655f85ea43b83d254a45eb17a871b0cd817655f83064ce871a4ee814e3e68cba1d4916663b8e9e5f094be602873e74c54bf0c19bfe32e4e9f4ee8f9a7e0976a1a98e9e741533b0cd9339503ce9a50353bf92a89e14cec30632e817655f98e28d3916663b87520b2a33a8e390ee43c97c2639815e60298ca1cfa40d32ed33a5a3430764c93be05d8b5655f98ea65b952a0c18cba56b83d33a6997a541940e563833e43c93b90c1d52a1c087520b2817665e833e8e383064ee817e0638a721a983d2997991652f597b0b2a33a906596f0cd98e9647ce3613b4cbb3e58cb963ad96e5f095a264c980a09e98ea1c093be1d482ca05d8b56639832e8e383064ee8a721a9818e5c198ca99798ee4699092647596f4ef95a20b2a33a8d3593343b93bd4dacb0e2c486dd28dc15697341771aa88c641f95a2) (ReplayFast.packedGroup 6 0x116966e2a68b3a95499b60b496723ea85c631b91aa79b9d6a0b7a1a28ffa3ba8918ed63b48c1e4148e6e44e42d31168ee63d3879a0b4422f06781aa02280f20e1822e0ce93e283b966e2a695de59c84f24a292823a48f4e1e687120dd960216a87ae67a90a24298e6e3999086716910a711a6ce89ba1923b58c2259490fe44e810640a90829759c0d0ddcee61c4845a0b4d4da183863a1cb86e508bc19e02280f20e1879a59e9ff24f691ce476910a42aa26e4d8965285b967106ac3861a683861ab808a03c838606aa0ee0678736585962257b966e2a682ba59c85923d3879a1e5833a08b93e10aece928b9a106993422f585962257b83ae788991a6d6976266c9eb106ac08a585962257b83ae03c8f4e1e687961cd838659e8fa61cc8abe67540f30c780f21bd833a02283864f8967a83b869a1ab819e59f86f659e86f258081aa59c966e2a696221e386ee57b85c69938c6e466917608b8dc28a7845a3a285ba3a7422f57b819e2a6967e1bd967a1bc960206a9672588a64e466903a4638c86462908631b85c63a58b3a4a096161ca83ae0b7866210584122848a0e395805a2fb838a0dd822d06acf8e85d81a903cc7220c783861ab808a57b819e0e180f283b966e2a6967e0ce93e20b484f25888eda4a392861df8dc21e382ba1c4853e31ba64e463919a41591760f585ba86ca26a1b88b5211196620e8968d16ed28e4a18cee7d98e12598898e25c965225796690f5c71218591623a042d30e186ae067808a0e1a0ee59b8a9a58896161ca95ee16483ae57796723e383d61c49e1d03cc7220c780f10aecdc21df95ee16e85c636b967103cc08a0ce93e259f87161e68eca2a18a620e18f163bc877e067808a5888e9659e928e4a1860a59ba30608d82ba03c82d1182cf163bc877e098a4560ae82d384280e20b4846e674860a3ba47171c587231a683851c5c7160c7808a0e1961616487211c5c31e022967a02296225858386022833a4f887161c8c6ae57b47170e1808a0678e961ca87ae429910a8bb966e0988abe42890860eba26e19c965209ba1a516ed5ee1dd85aa580459f041a621161ca060c1453f59fa17659c408b0d0808914ec71634f9f75022c3869c8859e0e1808a43b99aa1bc847a0678f4e0a182ca3c5853e5d0978a0b9828a14e92c65e3804a09686ae4b0a5b65a899ee5ed453b1ab85863a487ae14e90a65be98064d7910a89b804a62b854309692c114fd96e1ab885a66a86f206782861eb90a2716a1d60ce941e51693f61c483ae7879b5a873453b1619979022c59e0e1869a02242e7045818e4609349022c33a0a182ca3c5808a47a972a4b194161c3974250b828a1ab804a5a89b5a096839e3cd408b1ab942e05799aa0ce819e1e6808a15094a23d7999e4288c99022c2e650b9b5a5e281160b2828a0a197423c58f4e1e6870e14e853e83b8ee61c8907a3ea804a842825a865808914fc6f63d3879a3e998165c583ae0b89cc514ec70e0b9942e6d6819e3a48f4e1e699e214e87223438faa78e453b06782e650b815e5e2811666a833a3d790a232685ba5c5915e5c142e71ab819e0ce941e502870e48191fe3c599aa3a4828614e93f60eba1ce0579b5a86f86f60b982de516a0ee4ee8a9a8918e6639b853e98d9202514453f0eb8e9247391d2442a0be416a19208b853e3188fb635f8b91480d40a5168d3e3789202481920a47f8e920a1a6ce4968d7e360944a44b81a2454825a3429d853d7d0d67168f5e87598da5e29459023c2ca023459f0e1a7221674f673509af5167c3421678f660e1424b01b82493d9cf661e697665e297da637858649298fe3ea86da35e9ee9492c6ae5d98f665e298de4e193820b2828a0a19742067971a3c5a10a012a45609698ee8658b3a62c85c2987a6f93d9c33a5d9945d216c58616d9415167c59e0e145c32a68c761f4896a21645bb2af828609882ba865a4565d092aa670960a8408b4a185860a1839e468a984ed168c60a840459f0ce83420a1976687390ee5df93824e1945e05f81723c5870e012825a1ab839e5c69b5a3cd457b2d2a139022c712603839e022453b170941616785924fd43871e691964b28385133cece4f7438743b853a0d086f20e1857a0678e925f2950a678858656c87ae4289c5a492438743b83850e8c1560e843870d083850e8cd02133438714e838656f92ca067952e3a587820b285ba1bc83a2542872a1eb90a2421a0f24cda38e09b9a1619a85e63ba438714e86f20d0879a56f95b264c8ef21e0952e0b2950a8f785861ca838514ee14a0e8c34206793760e8a62652343a34dd853a3d9819e4938de23a48f4e1e683a2542a6361688d76473910a83a956a51589c63bb53771e697493d9c79a0d0974a46598b643b8f661c58d3e95d99f5492ce929b3925a5cc4f67794950a43b952e14e857a0678f4e1e68fa656e8b461bd8ece8758f6647291da3bb9c2642a959275993761c38d8633b838e7cc95d2137846a377508f21b8ca114ed24a067879a)) (q (ReplayFast.packedGroup 2 0x87243333618976058a10d0c7c7628ca81a68f242d31cf822f2d19bd9022c33202241ab0e38441067ce862d395ce14e8fa9022c34202240f32d4a44d022c31e0e186ae0e1869a067808a57b81aa13c928e4a1928a4a080f23a48f4e0e1879a66b962208b86ee1bd86f259e960283b8f16) (ReplayFast.packedGroup 0 0x33b35c881a2b441a30688252)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,14317174956040),(3,219929),(4,7298155903778819076),(11,28494080647),(23,28358763021),(24,50418334),(26,55399466),(34,65),(35,3500961729890296964),(39,16317296233608),(41,11565176787588),(44,4439367835581750919),(46,4006810749039628455),(47,14321487269511),(48,3572702457211719815),(54,25807876639),(55,4602589855420079784),(57,3500750621911618697),(59,979405834208519798723204),(60,8918170680514213),(61,1866621937734135915150),(69,105667),(72,13766483845257),(73,17626460936351),(78,32131618447),(79,27702433451),(80,27560583819),(93,55673428),(97,27835835015),(101,3501490389229839492),(102,3735817413582200452),(103,17488760111277),(104,71531252252367396711527904982933124),(106,15966182657160),(108,7259960828305030),(112,18266202639),(115,8457466570416177),(127,54534665),(132,2143575159334322085929),(135,4348766559171064465),(139,4477021460659260),(140,12252776573075),(144,1995748864086720455825),(145,141381939357543657493976585222),(146,2111524470667882517),(156,114349),(157,12674084645129765),(160,29031212680),(162,10947106513543),(163,1922197201079376878724),(165,66940575),(166,595841901650059670799327369),(174,1173551972789899779625),(175,2356363878522562372770),(180,2292234987857014319),(185,17480965242513),(189,10066995192540174),(192,21381065870),(193,63023188),(194,25543128206),(195,25543126158),(196,13078081645710),(199,16383069216415),(202,8879677144875584),(204,2291985805800398353),(206,307644377289655020450770457),(209,32252174448),(212,17343119423552),(214,3838263435479565),(215,1108825958293239254543),(220,4403831274281687125),(222,8876926486757912),(223,8877339877360152),(224,26757124263),(233,15691170269828),(236,67239607),(237,16042431721685),(238,10351220965264902),(239,20217633197577),(241,4582072756907572776),(242,1125715986284631447641220),(243,1792258112626897789572),(244,17620140565004),(246,15828877659782),(247,15147331848357),(248,15829952974470),(267,16037592256137),(274,13215377441344),(275,20492643227691),(276,4258834878076049933),(277,4330219646306261568),(285,16103756617354),(290,31724753965),(291,16243074091053),(292,17615046074413),(295,29979923501),(296,8174200023962124),(304,31724750893),(305,31720032301),(307,26130479637037),(309,8494579525966481),(318,58556604),(327,16524545183911),(328,1025688344169342310921),(329,10877029858329),(330,6767377861869614),(332,20218434833935),(333,8879676339569216),(336,27017948293),(343,25679711887),(345,32122162831),(347,2033040465814479519377),(348,4330717392616596032),(349,11842745355919),(350,32805067417),(353,16521159281173),(359,4349647685546488465),(360,25408907411),(368,2182985033658438185),(370,1034856863838970322445),(378,2183724731851632169),(379,21043474884114),(380,32125832847),(390,16243210671149),(400,8599511862618637),(401,28642218685),(405,8953355323399339),(406,10878116216856),(407,39919647),(409,16314620021413),(413,4620674625356528802),(419,17557486927010),(431,20438904929),(433,7826077127376555),(434,3483194310388687404),(437,25550742698),(438,17487022103726),(442,34272269471),(447,32253730841),(454,16589230005905),(455,34020360849),(465,13449174320438815),(470,8494304110138001),(471,2217922979063415008942),(481,24607800986),(482,16315023723145),(487,4620673727438872226),(488,13217534869550),(490,12048903512712),(501,11406618723912196),(502,22280832846357),(503,55652441),(505,17347023047301),(506,8600752596816532),(507,8599858837792901),(508,15766344014484),(510,612861402922055015862977669),(512,5390249177448992784),(513,1211143742593697291271330),(514,31326309001),(515,15696547383940),(516,15696548432516),(523,16455825725612),(525,1922197203003926977668),(527,25811284511),(528,12527379213848),(535,5915661191067503624),(536,5912705221567730184),(537,15966987161641),(539,4439755275993715350),(543,16524004139688),(548,15970888681608),(551,13839371951271),(559,16589228957329),(560,16108059989642),(568,11688643994617868),(569,5985183859571448332),(570,49371811),(577,4511953607518947994),(580,31730014916),(581,17413998744772),(583,16448427742887),(587,6020791612624900655),(588,11758256689549838),(589,302766098835943127044349966),(590,8881056499690080),(591,20218437193225),(595,1192346509959135426065551),(596,16246439517901),(597,14321487285390),(598,16383207117966),(600,16383071587470),(608,11760318273576465),(619,1034911435143677485071),(620,8810758510844570),(621,31998188233),(635,969752721797568010761),(636,8988604112669841),(642,11970670340647492),(645,17555867409097),(646,16868545252520),(647,1197068967148828546660524),(648,15147331848340),(649,17418832654996),(650,16796599290004),(651,16797136160916),(652,15829951401615),(653,5984762472143557677),(655,4476813820862029),(656,28942861364774),(657,14540989632389199),(659,8987161403160715),(660,10492577332614666),(662,17209454072986),(663,16386434642598),(669,15829951401609),(670,16587612308639),(677,3885295692415298998792),(679,14045636759617),(682,7050089789165632),(689,25854794034713),(691,11689678545656332),(694,13393442824825419),(695,4367838968524921506),(696,20217631100425),(701,28642194053),(702,1034856863838970322959),(711,7444210364093853209),(712,15828877396617),(713,7984500742729),(716,4330716830105901632),(719,8918235369273498),(726,31320526473),(727,24202299093072),(728,2183725623458164249),(730,34288797329),(734,16524544678060),(737,16449638321798),(739,7154571095577989638),(749,4620604464796104876),(759,8318036894341133),(762,45664479769),(764,20080191621641),(766,524607676662008246438916),(777,16317441463973),(778,22279759104525),(782,17487962428086),(783,8213862748890262),(787,2051487103507484191878),(788,12814753959548972),(798,16452051345033),(800,34274895007),(801,213845),(802,50409616),(805,4367979984651125922),(812,32273436840),(813,8458015786717726),(814,8878298189060685),(818,3482842190580051500),(822,13449173369912367),(824,4241209726855632538),(825,27291900075),(826,14320815146638),(836,2310066204542032763051),(839,17486887375534),(842,4602273061310914210),(845,17418833472196),(856,17349582624940),(858,3948149370017293),(866,6597218145722997806),(867,2291987043023354927),(869,9023792653376197),(870,3681987383844184640),(871,4510437442844173444),(872,16592452820682),(873,23126945836),(877,4602202692574348450),(878,62490254),(879,9023993152580144),(880,66965167),(885,25814925356),(886,14872049166469),(897,6633563740605292617),(919,17212950832818),(924,8456229055914541),(925,620166903853462719644654242),(927,9024618896928981),(928,8918513877615778),(936,4566349675407170210),(938,8988539551313567),(939,16524002021513),(940,4477021459099733),(942,17419644021436),(943,13426099502608),(944,16792829880365),(945,2787748967574243398161),(955,27971632785),(957,64612595),(961,4477021459884569),(962,26130208839740),(963,591423245649162930270268),(965,78483),(970,15970754441873),(972,8915760660437649),(973,12941584836649),(974,17626207213756),(978,14315832778760),(980,16446950297225),(981,41759247),(982,26267917806654),(984,26267916753982),(985,8495820101227181),(990,17626477227246),(991,8600133716494996),(992,34279874207),(993,8988952148672702),(994,17557085609150),(1004,203559),(1005,204595),(1006,3027142944476187890246),(1007,14321487273631),(1008,8744182524478),(1009,4620674553679009439),(1012,203529),(1013,207625),(1015,201485),(1016,5316783586016496644),(1017,199439),(1018,207631),(1019,17349448422060),(1020,28506688165),(1021,25277581357),(1022,215833),(1023,28642218644),(1024,199475),(1025,25871438360631),(1026,219935),(1028,201509),(1029,8495403609958545),(1030,26894213257),(1032,8918858810620077),(1033,2292234987865419836),(1035,4584082397619377831),(1038,217897),(1039,13353362459780),(1040,2292093906378340425),(1041,17693038444175),(1043,2183725488440119856),(1046,217903),(1051,34013024916),(1052,17205419922591),(1053,16524007526565),(1055,28479629388),(1057,211767),(1058,4348978564537336986),(1059,1163919969537734050685590),(1060,196407),(1061,1958964517782580133918),(1062,8988538889667240),(1063,208745),(1067,8989020060222626),(1069,201541),(1070,203589),(1071,14312722932233),(1072,17615046072868),(1073,34426159775),(1074,215881),(1075,217929),(1076,213837),(1077,211791),(1078,17615015926309),(1079,217935),(1080,17418832677012),(1081,20080192932365),(1082,17078481493),(1083,93855),(1084,27833745041),(1085,20493318251051),(1086,49903779),(1088,1118157381129707490326),(1089,12528191040542),(1090,215929),(1094,5847829510902309),(1095,220001),(1096,15965241806889),(1097,7011619336587609122),(1098,199535),(1099,7155734524663464994),(1100,201581),(1101,17474107523097),(1103,203625),(1105,13689750181400079),(1106,17475181264927),(1107,12530075127439),(1109,271315101021862522103534596),(1110,529828537933653616107524),(1113,66976449),(1117,217969),(1118,8495816743920270),(1119,4370912536454677),(1121,21381067406),(1124,8811239547181722),(1125,50412696),(1128,8954172278895223),(1129,10915890115400214),(1132,28642215577),(1133,2051487103508289498246),(1134,32677941928),(1136,4477021460677180),(1137,25854794051639),(1143,13420736856600),(1144,51199120),(1145,3825818757936480286),(1146,51207214),(1159,9024608411929220),(1160,4547100726648930334),(1165,29712021653),(1167,22588497960),(1168,34271484575),(1169,16383071305361),(1173,99960),(1176,28398222373486),(1183,34013021855),(1189,17475993402465),(1190,2327141174671534258206),(1191,298876484633130354230061245060),(1193,22588444689),(1196,9291426235685385),(1197,6838846670840452),(1199,8598475693645836),(1200,13833189533829),(1203,33860679705),(1204,16249124653733),(1205,27829026457),(1206,10281332988987913),(1208,6062176712546328),(1214,25546276491),(1216,4620180048189923977),(1229,66968735),(1230,2183901753897951273),(1231,8811238468959898),(1232,8177090298945577),(1233,11565310955544),(1235,17418840029393),(1237,31322889383),(1238,4620287377261517909),(1241,13766353039497),(1242,27296102578),(1243,17349582608037),(1250,25679448719),(1251,45656344601),(1252,16792828307501),(1255,4566138362879104650),(1262,28491950096),(1263,4331843912636899470),(1266,529875304121149771747844),(1270,50412688),(1274,8918855859934362),(1281,2183901960995908164),(1283,4475091667938863),(1291,41759374),(1297,14038132087309),(1299,20080727443981),(1307,58554532),(1314,11566118387752),(1318,8174200024224268),(1320,23129511976),(1327,3826349694823768708),(1333,6132545456725016),(1335,6903389177123720206),(1336,34409105453),(1338,20217631886863),(1339,2183901753897950761),(1340,33868019756),(1341,2183724731851370025),(1345,55652436),(1354,14252499099295),(1356,32260022326),(1375,28507678796),(1377,4330643718895084056),(1379,2365749696323234647176),(1384,28495626836),(1385,4511775481122075784),(1386,34291966623),(1387,66928270),(1395,67238613),(1396,17624594501328),(1402,17557486912671),(1404,13272624570846230),(1405,17205148080799),(1407,27567399557),(1409,8318658068973723),(1412,617692051125469686670373009),(1414,17693851638444),(1417,3699591022661129),(1418,25279945386),(1429,8988945152032399),(1430,8495405637407428),(1431,17617463572525),(1440,16524007542981),(1441,26197312714825),(1442,1173497823424394329102),(1445,17418974230701),(1446,2021311396764721167),(1447,17617463625773),(1450,5497139089662284806),(1451,33604335763),(1452,6909079025901613),(1454,4185966812435077645),(1462,17617463566893),(1465,8175716430536749),(1466,17411307295898),(1469,12530342776465),(1472,4264468891607095),(1474,17209580676266),(1479,25819381804),(1480,4620604458071581866),(1481,8460291861991589),(1486,6852803887298021948),(1487,8599498025885717),(1488,21380014731),(1489,1996074744839839223940),(1490,25809723488),(1491,34017225417),(1492,10915272581729305),(1493,4758656093816885766),(1494,9861050570910740),(1497,66928281),(1498,6633282055434428457),(1499,16589365534367),(1501,8495681051632267),(1502,29046971013),(1504,9024617007642802),(1506,27824829073),(1519,23529861774),(1520,14252498304657),(1521,16383072353937),(1531,32400817809),(1533,8950049109503552),(1538,29703875726),(1539,34426165933),(1543,16588423123601),(1548,17551303466641),(1553,14539883804384782),(1564,28361698446),(1565,41756819),(1578,34288796319),(1583,4619861727208831025),(1587,4616691551693969928),(1588,34410428575),(1589,4186670233060135433),(1592,7297003180338321),(1593,34287992462),(1594,34426666638),(1596,34426707103),(1603,50409503),(1604,28369829518),(1605,34270958751),(1607,9058973121600164),(1608,8495820638098089),(1609,13426109235776),(1610,6697561039654559),(1611,4223403268374352037),(1613,17338554447968),(1616,16448426692230),(1617,8877339877360158),(1619,17692776288423),(1622,4264463243430937),(1624,157453),(1625,4367980190407951522),(1631,5316995104567464966),(1641,2021521471400058893),(1646,15691170269833),(1647,31317904009),(1649,16589229740697),(1650,1035019521535271521807),(1651,4406376085616695),(1652,2309344500498018405508),(1653,2365081049073910316070),(1655,15349719259661),(1660,32805067397),(1662,17557352448152),(1667,29979920429),(1669,32123213455),(1671,5569595503295512),(1674,14179607584389),(1676,8457464676663872),(1680,41101321749),(1682,4758337853920645636),(1684,16036111405223),(1689,8460705126259886),(1691,47270111824),(1693,16593392081550),(1698,16455825729186),(1701,13426107662912),(1703,4265433519931981),(1705,17626207216301),(1717,6766965545009192),(1727,26223131744),(1730,16588959996561),(1732,8458914519942801),(1743,17414267180191),(1750,12530342776463),(1751,16588957899428),(1764,16933634019990),(1768,1173570163732780195902),(1780,4477021452532756),(1787,14311925762056),(1788,2310120247737570400922),(1789,17416687291012),(1791,66416287),(1794,45956750),(1801,213885),(1811,16383207119502),(1813,17557486934716),(1814,211839),(1815,1173497824663765557310),(1819,7328118302055433),(1821,4406377430952528),(1822,4582425770742852750),(1831,16042559885449),(1833,15968194580525),(1838,25950772909),(1881,13378805572876348),(1886,9023442328778797),(1887,8460567284127789),(1888,8950044010529344),(1897,8812267649982106),(1902,12427863439482928),(1904,1755436854615883403814),(1906,16448427479207),(1908,7331290688813101),(1914,32140284584),(1926,2346454230827637464640),(1935,16309646347919),(1936,27970052741),(1937,32805062809),(1938,12047289496209),(1940,45956753),(1946,26130210396717),(2001,4619863102673166409),(2005,10280714513697284),(2006,16309915047562),(2007,49888918),(2008,4566173758381447842),(2010,16868545252552),(2011,26267915415087),(2012,8493823476189841),(2015,16383207117454),(2016,34003049119),(2017,27836912270),(2021,6838846670838916),(2023,17279518606498),(2025,17271987721866),(2026,8460704180427947),(2027,16524806543015),(2028,34274890911),(2029,16383072362129),(2030,4403550420481710280),(2031,203557),(2033,26486067365),(2034,207629),(2035,8177095005516424),(2037,199467),(2038,17693180526783),(2039,27432946341),(2041,6993530644792889360),(2045,5318192614606395432),(2046,8354875116201114),(2048,16524813650088),(2049,199463),(2050,271158736221818028792484868),(2052,187185),(2053,16524007002279),(2054,25854790888985),(2056,5318192614606393360),(2057,25550745258),(2060,6991841794932625424),(2061,5316502733550800912),(2063,2805059747909703048717),(2064,11759150178277958),(2066,16455825723560),(2068,8882986311865004),(2069,16524545215656),(2070,34274897562),(2071,32805067465),(2072,16797136956052),(2073,16796599294612),(2074,20484992027151),(2076,7085755747341444),(2077,1921456566119264700936),(2078,8178677569393288),(2079,8460567143602344),(2086,14252096437905),(2087,16036111404687),(2089,5280473936531836944),(2090,34290130079),(2091,34289608370),(2092,4602519490029769378),(2093,15146926027397),(2094,17626207205569),(2095,215863),(2096,9024618089248923),(2097,14252499099281),(2098,50675350),(2099,64848543),(2100,41756302),(2101,16448428265094),(2102,3464157635019833360),(2103,14252499091089),(2104,24204447889481),(2105,13237654154154551),(2106,25854794588745),(2107,66431641),(2108,66928278),(2109,50675353),(2110,13393442825106005),(2112,23932512403),(2114,3500503712831706249),(2116,34021171917),(2117,29712021682),(2119,26749511816),(2120,4330505730185798208),(2121,17413864512145),(2122,48053902),(2123,7507624615810182),(2124,10280715185572361),(2125,8606205913625),(2126,32806906521),(2129,10915477798539807),(2131,8071330751647877),(2132,49888921),(2133,27017947271),(2134,8177645567419016),(2135,13237654829445161),(2136,10492233734966797),(2137,34006986394),(2138,4402422312391178288),(2139,32399241873),(2140,1118157698753278025776),(2142,16588409740424),(2144,13975073583024653),(2146,28628559496),(2148,25854790905911),(2149,13833995626641),(2152,4476815299096638),(2154,25543128217),(2155,4566174034208326818),(2156,17418838702235),(2157,8918925657080994),(2161,10351428197436934),(2163,41757838),(2164,26267918593086),(2165,26267918594622),(2166,6836922120737924),(2167,6677217972756),(2168,1173568825486730616334),(2169,17555863730335),(2170,8988395661241998),(2171,27970065041),(2173,14937669579918),(2175,14252096430734),(2176,7755227079218309),(2177,4006951489213650586),(2178,26267917808238),(2179,26267918594670),(2180,3898618669983928453),(2182,3529349403374287360567),(2183,16245767606917),(2184,13449174320472655),(2187,17557083483807),(2188,17280321821380),(2189,16589230019214),(2190,33201667738),(2194,8460705125734572),(2195,3812122226984023793743),(2196,9018889765673485),(2197,28507736741),(2198,32399250065),(2199,26267918564407),(2201,17419646130396),(2202,34021169372),(2203,25854782762537),(2204,3735817411837107844),(2205,22967089928777),(2206,16247379040923),(2207,9023792384940689),(2208,2183407864999603737),(2209,8460704180426383),(2210,17411575733933),(2211,16383207118025),(2212,8706511870202504),(2214,9023433858128401),(2217,16313948932740),(2218,16455819415183),(2220,2021310365301481487),(2222,24607800974),(2224,14110350187659),(2225,34288796335),(2226,11761420202710089),(2227,27835835019),(2229,1755833668720741135503),(2232,3500820990655270020),(2234,16588946611336),(2236,45956758),(2237,34021169357),(2239,8495405637407368),(2240,4403303646150344340),(2241,8606205913620),(2245,17479206497888),(2246,8949357888204312),(2247,4265431905122384),(2248,4265433515735120),(2249,2254760798308289247277),(2251,20080728494117),(2252,1211282111364845629178556),(2253,13286388870289),(2254,13286388872337),(2255,17411578356890),(2258,17618139438751),(2260,12527383658550),(2261,11759150178277902),(2262,8811378326978195),(2264,185097),(2268,41496696),(2269,34019040941),(2270,34426684092),(2271,49888915),(2272,31733160643),(2273,34291942078),(2274,14321487258247),(2275,49888910),(2276,17205822579871),(2281,16524276779208),(2282,16314218419850),(2291,17626465926319),(2293,8494098489365137),(2295,2356470166586377715354),(2297,16797136145029),(2298,31182898824),(2299,24204447887437),(2300,4600510672747176580),(2302,17611280637969),(2305,11565310984232),(2309,28494080651),(2312,7048439730082438),(2315,34426711278),(2316,4185188839240523305),(2317,4185189390204296745),(2318,10878109925918),(2319,8455127409148446),(2321,6414433824042014),(2322,34290130095),(2323,16524537583269),(2325,14657823253125),(2328,2254346609730105933848),(2329,8495820645179025),(2330,24206058500176),(2331,24206058496073),(2332,24202299088457),(2333,31328406153),(2334,8494579525980845),(2335,8882986581084364),(2336,32273434280),(2337,12814822678501420),(2338,9023792384938641),(2339,32400286350),(2340,501162027321578617839626),(2341,15146913442949),(2342,14389802781321),(2343,1182384384254850135297156),(2345,10280714513697289),(2347,16103487917711),(2349,978832084474884268047),(2351,11565283687960),(2352,11566118359070),(2353,16035036089990),(2354,22588444703),(2355,185127),(2356,5496927571111316484),(2357,17693313178308),(2358,1173624206928308641854),(2359,2198591129836156902953),(2360,10351427123695110),(2361,34426711233),(2363,1024948944659158147087),(2365,17480549957663),(2366,17480558378048),(2368,12530342776457),(2370,8950050331381406),(2372,6489096157701104168),(2377,16447352950406),(2379,16520780025933),(2381,25801293855),(2383,6133646861818920),(2385,17350255041236),(2386,11978435248174),(2387,16034633436815),(2389,3826102565609973824),(2390,15828877659785),(2391,27971640977),(2392,3681987379683697216),(2393,24202298039885),(2394,17546996429457),(2395,5921439236297348),(2396,1958964513591634729536),(2398,25278370985),(2399,8954180081646780),(2400,16232983321105),(2401,1201717347862051247451286),(2402,27961668241),(2406,26335830388791),(2407,4349823607406954632),(2408,2217814681019461767318),(2409,32132375176),(2410,17349582638764),(2411,16383071298190),(2412,4602480794114019495),(2414,6849877880154925628),(2416,16524545215688),(2420,8354461990884038),(2422,13218612595352),(2423,13237654147853849),(2426,2309561166894157870218),(2427,2355930439971835050138),(2431,4406377435939408),(2436,6133578140294794),(2438,16593123117201),(2439,32400286344),(2442,55941833),(2443,34013024963),(2444,16317309628629),(2446,34010913449),(2448,10351221367918095),(2449,4830535838628321796),(2451,13237654151786025),(2453,25279946413),(2454,24607800977),(2456,9293627406424585),(2457,10915273791532582),(2458,3428584096203035174),(2459,16042560686760),(2460,8206289616549968),(2462,8178677567555720),(2463,4618595092899598908),(2465,3771846210603000457),(2466,34291942047),(2467,6561154026617987628),(2469,8246431608559242),(2472,4476193597595150),(2475,11976541494297),(2477,9776431899150),(2478,33604322970),(2479,12529940123279),(2480,13219417114688),(2481,4477021452532796),(2485,8953355317894287),(2488,2291987044768715311),(2489,16520644495001),(2490,2292092597884981807),(2491,4476743352096318),(2492,2291247827611053615),(2493,595841864647958121852769412),(2495,16313948932745),(2496,16797136160921),(2497,16593392080073),(2499,16449638322343),(2500,10915890115400217),(2502,26267914632247),(2503,54353567),(2504,45956761),(2505,2180107722959275461180),(2506,8918854247750298),(2507,26222869534),(2509,13421544260126),(2510,13286389923473),(2511,13449173915704887),(2512,8495889458930191),(2513,7048441475699334),(2514,14251959336593),(2516,67239583),(2517,17557339856543)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28395,get4 s28395 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28395 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ab9f3237a808a38f8e46953928a75c851a74881c617690664188fb244c842e70e8d0e2318c9910bc8822ac442704b811a10b842612584ee1a7891d125c4ee046812e7849f2e7ab84ae10b84267cc8dea10a8e3e3e3972e145851a7be9d721d2914d10bde127cb9eae12b812e046928e1099e127ab84062f39f21109de127cb9eae12b808a13b8dd504bdf2e046812e37884267ab8dfa41e9f21109c12e3789e867cb811a78484967ab84de37f8dfa7c59f2210a94a21008eae70e412f046812e106812e0f992aa7cb9e86022811a78484962f99eae10b84267cc442f14085d2419905e7ef9fd6294442710983e670e85ca1a785f275c42b74199fbe84c412f7cb9e8610b9eae75e84e604b42af02a82ae1a882b6313412f32f9fc65289f0a2f89d2204b8d6a2358066165915510bd2aa7cb9e860469e121259eae13794a2100840670e9f2210b87b94aac08a75e84e63755283312854e1954f5f0cf9435102cf5e7779c0e1029e9d337c5660ec82162728cdd404c05a0139d093bac74a2474cbb772874a1ee4bcf3ba87b92acc4222ac4a0f312835b0ec8655046c11a0f99f2e78e808a7ab835a74884ba4a09f222f38dfa2839d7232e90114a0df2e7ab9d220f9928275c8436404df2e7ab9d2212e808a78484ee5139a164049f324188dea14385d14a0c4ba02283e6142a03e4199fbe51392590d6deae0229e3a7cb811a0f99e8675e84f632f9d2204ba1620d6a4927f59e12079905e70e85d210e98bd32ec4320229b566d39c3a079804e17893ca419883a99f88563ec8ff27f79f162b88b4a23b8cb9172deae0229f2e7a19d7a32f85c9496c43678452071d493d5457e02224f5147451a0313dee0b23de502b0cd93a931ec12a06fa662056883a23189e92c7cc362529fa9221c33e5d248470229411175c08a5e9411b78e811a7c89d224819eae0fe85d67cb45879b590ae939411b78e811a16145cb074a4b5161df2e7ab858632c85ca70e8eae21e9f167c28dfe23289125bc45cb32c883a7cb9eae4a28586528808a17290ba7cc8dea40a45cb0259eae7cb9e1213780564b6900e407a0063f5893e0359a4a7cc820275c8c361dd9f15161c3ea0fd9e1270e863a18d9dae7cd8cb221e88867c28a2a161411b3789eae7cb811a7c88e4e38f8c2e0fe884674884ba52884e631e85ca75c4a0f1429ff653a48477ab811a7c883fa7cb8bce3938de270e8a0e21181ba92289d67f79f0a99f9259211cde20469f223939eae0fe9c3a02589667cb8bce6d29b520229d22079804e12e93fe4fd93ca1788b2e2a988464198b5e3ec8fd2443a1c62c780d130ad6267c24a0f7cb9eae175de1212b928d046deae7cb808a4a0928a5288c2a70e811a30d8e267279f167c288ca1759d724a38a0e4579b0a04196ee0cd94b5457df2e7ab928a4a3807695b86aa457528f13b94a1046df2e7ab928a5288de20228e467cc88826729d72046807613b4c2b4a28de2025902a7cc8e267c5820217890667ef92da7848a0e30a9d214a2c4ba74852837ab83ea1c5de1218d8715496c05a4f2524f0cf943d492caf2581520718d82da76b4c4733986da1959a1631152032bba23147fcaf289e43130a18311476cd0618251ab02296cd460c08a620516302297a1457c08a5b2833e4fc43b30ec9dc9311cc4625540bf22c80bd44ed13a7c0885670a513b212884e70c50ff155879d047c02a006811d254dfde2548ff142ecc0280050ab2dda6f5429e1da0c450a30ec891d40bc56a1ee4a0f30d8a0d337ccde312902d425c05e65d50834209bb60719bcd420c1d20799c6941ec436415cc028054ab33008ab1414db466c98a06679502b24f850e7fd4f8f15187b93d7cf5e6fa840e7814f5f101840270c4eeb1519355338e4ae3ba82ca3384eeb152a6113b5c36a7e74c2b20e90ba3f48c2a5d59f0a21c9f153b4c092075816d3b2c87a32c411b0288119175cdfe077850a2be85d6804a4853a7c2b29084e8b10d8cb1395c5622014cbb1418cb9343e68e24f8c522f89e3a7c89f0a310842221ca66d32ec6c67be4caf10a9e39326c8d67c288727f74c6338089ad294ca520019f552e4dc3a7c2a67e2e44bef387a2492e4c05a2f59a4a8d8a5111a0c6822a24ad304a94ea026997d046c20a0464ab33108cad284c47a2fc4a0f3008cad20fdf2e13b88d620f495f23488d67c588767c2485b310972520fdfde7c247af5fa97a20eb96c91e3e6c64ee4777252a2851cdd84a61b87d260b47338019fe51cbe67e7c846f31d987b9115c456622465b19698fa32e98c1115c456612465b1bc977233e975d149c526196472b42596311c8d54e39a95591c5ddae0b69d211bdc8b69a593691bcccfe34198b9198c072987460b0559d15171dfb658c45270c5852516ed0ee46545935378f6114fc41258f453b1ed9d15111c08a0528156509441362183d70bb883d0e8c3a235d8d725e643a36178d865e9438b38684ed0e1c7524ad437711681b10cec97e2ac8e9a0ce41a7069a38d) (ReplayFast.packedGroup 6 0x9988fd641a85de178851211e8eea7be44af75c9eae074842a7c8811a3879f1621583e6378808a13f85de4198fd269280561069e1103cc00612b855e12b9eae70e8b8e7c8840e001808a0469d7207480f27cc8dee2e4851a4fe85de30290667ef85d228488fe0854a132848119174deae7a185636699d2103cdeae0748092103808a0468cc6312835a1588cea7a181323269eae022811a2019d2203c892233744af00185d27ab9c3a2e39f2207e9eae046869e7cc8dee103808a30884ae1408ca77a18be778f8be611e894678444af5f386b212b4c237ab840e02284f215285de419841a7ef9e125a78bf11a7c69e17c45d37ab9c3a2e39f2210380060229d720748ca67cc8c2237b8b9214685de419905e44f912a1749f162158926362a511174deae074840e022851a37b85de4199fbe0468c0a23f85d2284ccd29138d5e2849e11174c41a1744ca77ab9c3a75c8b8e001811a3318ca633acc4a13c851233a8dcd329cc4a0468cc67ab81d20249f22103808a3298dd2373892232a90a2748847a35ac12a337d6aa80f4cab7ab808a7a1813205b8fe641796da1734ca77ab9f22103808a153841a326d69e784a0a62fc4b8f0468bf60018c42329876710a8005174deae0229e865a7a4ed001c0063789e3a70e808a7ab83f61749f32143893e801905e07e85dd174de3a70e80067ab85d27c883f63788096022811a3879f16080885626b9d723268b8d174c3f6022811a3858e327cc8d0e7c5400778e9c3a7ab80067cc850e30c9eae0fd80960228e4603cc11a59794e24db80f2174400778e800632a9c3a7ab83f6025808a1d99f2230b8c9a3379f160808d69337c3f6025808a3378e470ee8e3f0799d21337c4f21418cea9b543bb80d83b91d9deae0fd8096022811a2fd87668129f1620e820232f85863f5906a17384f24268d1d32adc3a7ab83f6022811a75c81d21428e3e7c88bf63379f3224f8d0e40ca0067c58fd6417892a1738caa11e8b7a96a890217494e138fdeae1429c3a07483f602294ea40ca0063f5905e1738dff11e9c3a74894e29989fc699f4cdf77a81191f5c83a14281d20fd808a046887224a9f0a3f28fce3f5805a80190b641aa6421738b7e11e87d6231882d161d756748400700183e670e9e3a025808a7ab85867c582023439f3232f8cde7c88d6b38088562e3c5e27488b8e4194d0f080850e1bc4cdf7ab8202046902e3478cbe337850633ac7567be4cdf7ab83e6025808a17390667ef8fb20ee8b7e929925932fdeae326c47a68596d9161c11a0279eae00183e678e9c3a0228c9a7c8a3ea74881e61619f32143893e37ba021161c11a331894a045858632edeae74881e602284f21568ae2597a035326deae04687667cc850e24fa006417808a7ab83e674881e617384365384767331894a30da332372457f23188fe30a400775c83e678e9c3a022811a7ab809e074850a15f9f161bc9f323318c627c88c360018d1e3748ca27e1916691f40070229e3a0f99d727ab9c3a074857e7c58c627c8850a1bc9f32046809e00146f337c915d001c1d233186f230d8dca328892220e9f86357847a17390664178fd23f99a4a0018ed115fdd7278e9eae1429c3a074811a02783e60229b566d38c9a15f87667cc893e40ca0063f5905e173847a24aa5c296a8b7a2d48496314492b20e8872692805a7c247673318d1e30d8ca23749f86271a47e505a3860c8920515fdd723268c5a78e9eae1429c3a074811a02783e6025808a1a7857e33186f230d8ca2372883a7e188723579f0a11e805a93485cd15fdd7278e9eae14281d2025808a6d29b527cc857e24f876640ca0067488fd63fa905e04a92b205b85de0cd8d7224a981a8a09905326de3a7ab850a70e81d20f9811a7c884427488c5227ba44e23fa67d314c50a0229e865b69145157c55e1ee4a0f44e8a0d2f9c4d278f46832e58be519fc67e1a04c4f0d296bd2f9cba6359475f33484d2303992d0d6cc4a1538359158cc4a9c385621d743b30ec898a25b98252f8cc4a0d98dc63954bdb107820d2f3c08a6244ab337181160da90fd294c07608846c72dc86c5201ccc60d88c0e2014a0f7c39c2e2149efd25ae1b63979f61257c43208849472f68056456491f0229309220c7c61f28ce904bcbf604b483f334836a42ba42d125ccd212546a3251813d174c63a82e45cb1b1857d137da266b984aa65d44973b98d1110bd0966b944277219d0a2819d1d0ecd82e25a985904bd0ae3de411b0468426106811a04b84260ec8cba046812e10983b210b9d721a4a6bd10bc42604b811a7cb83b27cc842e7ab8dea146849615197ce1aa84af0cd950d125c11a04b84261ee83b37ab808a1258c4a159854e28383b27728b2275c90823379412144a12a9429ef9125deae0229f2e7cc8dea10b849612b97a6145851a7be938a75c44af748847a0229f2e7ab9f3237a842e5b384f21529d7207185da41891324159f221038c5270e88c6257883d125c08a7cb9eae4a28dd510bdf2e)) (q (ReplayFast.packedGroup 6 0x262a16e108463334181562d18b5e44490d27098ace79a45d30c8857d172ca9a39a973a282456b0988abe18ca065076c2965d987023eb847a0a5869a2d1808a1bb857e15a83d6590960e33f858e413842207686463589ee5076c08a076456b15f8aa61c08fae0a58b4602286ee15a877e04586c6590926a58d8cfe1e789862d791124349c261748f0a58c85ca48846c71c083d51a7c7024f6457f1c0857d172c262172457f02283d658f42971c08ef21a7857e2da829646587820b2a6ba58442971c08296465457f1a7870211e93da56ba7524cd9a16386857d1a7c70267e468b3988e6a67c81751a1caba1fb461b48e8116521956655e95fe8fc45e3520983252145d3055897222988e5173caba1fa45cb2d287f115fc61a1ba456b1dfa3cd158d8ce6f1455f022989d14ac08a619451f0229895145c08a59244f7875a25e5fc44af02292ed10ac08a58e4423022962d0e8c08a508435b5b480da57641f335e8b61076d64607c9639070c1da070a6b5076c1fa07681ee6e942b72e6a3a508ec3a278641ff685a38d07cd9ce58741978df819507ace965d4416f062820d056c1fe70581f26ec414707781f66e9413307a9c65046c78e50f40f3558955e9b1954d034cb3696e409f2cd8e6a2a69025024dc3a7ab81fa0279eae0019c3a02280920349e3a1599f3203c9f221038dee5b340f302780d203c9e39034c0920279eae0019c3a02283f65b396ca0349f223808dee7c59f322528cba1b683229d495d9034c006022809e70e9eae0fd809204680d27c58d0e77a9f31034c11a02293f25b29eae0569f320c8850e576818a5a440930279eae0019c3a022811a75c809203481327c8840e5b38dee7cc8cc60d68c4a7a182b613f8c0e5a48be274896da372892235a4133034809e03cc51e04640d370e9d72024809e7ab808a78e83f614280d27c894ea30b90320ee8fd637f40d370e9eae78e83f6027811a77a84ad027deae70e81fa04c83e67ab9c3a022811a0279f1603c9f2238080d22f980d20279f167ab80f27c88e020f99c3a022841a784969e25140d304680f20279f167ab80060229c3a04c83e678e84423439f3232f8dd603484d27a140f310a811a0279f1604c83e67ab800670e808a78e80963439f3232f8dd60349e8615680f234785067be878208893d9034c09602284f617383ba4178b8a7f5a162748409f04c9eae001808a046809e8aa9f320349f2237b988250d83220cd9642555818a06382860e8a0f262640d304c811a027a2aa7cc9eae0019b566d38bf631080d2152a09e05185167be868a1a1908d051c08a5e890ee14a40d30278422001808a9b0409f04c83e67ab9c3a0469e3a025809e7c8844230b80d204da44e1349f5a23188fe13c8c29034c08a7a184f65b683b9027dc3a78e80960d5811a02781320f99eae001808a0569f3230c850e24f83ba40c847a3f5816e334a05235788fe2408ee674894e27c290123cf81461ef8012034864a08e9dad05bc4365a7415b3318c362528dd21dd856a201a6c104cdeae0019c3a0229d72074815a7c881327c58e02085943504cc15a7c89eae70e9d7207480920f98006022811a05b9f3237b851a2e498821778c0a23f90664179fbe3f98a127a181320c8816905bc16e0569f227ab9c3a75c81d202483e60229b4e046855e4a09fae42889222509d2211e84d20138d6a78485124399efa407867a1b19fca3f58b862408c7a9988016271a2a699f455f312811a3319eae07480920f99e860ad84fe3038caa2488dca2f88dd105bc15a7c89eae70e9d7207480920f9808a0469e3a027850a26b8c6230b8dee7c583ba7cc847a15fa249056dd720f99eae0019c3a022811a2fd816e7cc851a12b84220ad8cd20569f1637c89265e9985e1169c4e357415b78480567ab81d2024808a74894e204aa03e35a906641889223f48fde24aa52e05644af7ab9d727cc851a0468bf670e81d2024808a6d59b4e78e86f230c9f160ee847a3148cd28148d5e2d488f2172849505bc16e32b42b77849eae074808a7a1969e13fa4b61738b820ad416f30d811a3318bf67ab9c3a75c81d202483e66d59b4e142816e22084ae0da80f22f28fee20b8bb63b78b527da8d127e18ab237244af3149ead05bdeae30d811a2fd9c3a1f58ca103cc08a046847a13483ba1739d227848b7e8609065001dc3a7ab80061008715001c4ae00180f21579d7103cc4ae03c8de27ab800670e808a04681d21589f3214685d217790664179fbe3f48fe605b9f222e485867848dfe2fc45871349fc505bc0920468e327c5892605b812a74845630748092378808a0468e1e3859f167c888561618fd641a85de178851213f847a7be8eea7a144af7ab9c3a38f869e7cc800612b83e603c8de27ab9c3a022811a1d99f221588ca51a7c4ae1a7800512bc3e603c8de27ab800670e808a75c81d210a9f2212b9f3214685de4199fbe1069e124399d2112bdd727ab81d210a9f220f98de2022811a3879f1621584ae7a19d22) (ReplayFast.packedGroup 6 0x718ad10a3c8820a348372208835221c1ba221489f1568b1d167cac2167482f034a57910ac17610a47fb0348eb91d9c0d28094713034a059193c0d2193470f2f18a791c0c0d251b44fb03484f91bbcb961fe43cb36e83c90ffc3fe4f2462f1cf8ec5128d49a12845c71c2972114ac3fe27b435f0fe835d104cefa76942d310482d27948345104c33e1a482d21049e524f344132cb88421a99e524e693c631ba31e26189a256193b654a93ad0b4c3360b483461a4953243c87521a9992a10442d30cd852a17182d21a4862e25095c62a9953e2cb86ee2d79116442a64e1a994d11bbc986265959e849958918bc6ee0cf93c62a986a618b46ef2108d762cb86ee16690f21a994ca52a94ba2a9873e2619c5d1bbcd7603490f21d482ca3b986da1b79ea618482e20b79c8d0b4c6920b4953e25095c63a58b2e43c959e1a989864ce94d10b4c52a1a485c603482d22108b762cb87520b28ee61b88ce64fa87de0cf8d764e9873e717896626189a25618c464ed89b64eb462f0cf93c64e9939a174c73e0ae42d31718d762dd80d243c87520b28ee68e386da1a986e20579b5a33993ea05d82d29a8a4de52e45c754494d65468e922cb86a65298c6e8c7898643c9501168c0d295f45370cd837914ac0d23e798d1104c6da570950e5319596361a4dd0b4d53e9a89525034c71203441db272a55d069e3ee17140d303485d207681a603482d220b41a702280d206982d20ca41a706982868bc80d21c0924e03487021578e922cb97ae069862e5e2983a9b885290b4c6aa069c08a034870214d40d302281a607680d21c0988d069c1a61c080d210441a71c080d222781da3e981a60b49749069c0d21c0808a621891e12486ee06985a2854986e1c9a6c5069de521c0808a03486ee07698865548ab62d1889e3e98ece069916243b82961cfa25e86891ca3169c2679a8f126128cee89f462b350857b27591fd0c7cdb20c7449302293110a5c08a5fa40d307680d20a583221c08423022964d0a5c70e1c082960228dd50a5c32202280d21c082963c586ee4f6964647096462a9927249a8e6215e91e658c826284e863225b8aea259898a58d84228b3a38a1a180490a5c296034c08a124870203481da76087024cc932e18b978a43b85a260f986a628987e25e97f671d449302287020348765105c5820eb8415034c08a076870e1c08dd63e980d20b4e15218a86ba12440d31c085ca1c0870e37580d21bb85ba0cd9e52282951e55694fe39882d1282cece0cd9e5253f951e1cfa25e47291d6709911e79aa462551a46e25e8a0a55240d31bb80d21c085ca046e1521c9833e04640d33b38b2a1bb8702284862e43ba1525e2879e1c984f647291d6709911e2d7878e0348ab360d897a6184a131bb85ba79483361c8c72255694fe0b4951d282c18e5f08a8287349af91c898a5529546063a48d251c3364b8411b0469439124c49243690c1250c3360cf93cd24de56691c958a57f95750d4c9da79041a70d481a6174c70217441a70d481da0698702022988d069c3520698702104c92a022841124ac08a58f48e7588831654b47871e184cd227c08a5c7478749891ad069c3521c09182022870e0b28dd613391ae71681a65fa878662197a235da20d069c4ce46b9c5a0228ece7dba25e9cf97a21c981a6616451f9ab95090d4c51e1c083520c88515147c1da1c08352147882f02298a5147c7020d4851e02287020d4882e49393264ca85a250b978a057889d20bc7020d4882d227d87a9a8986520bc08a14d48070cd95c91fcc08a55547ef83194810d4c3521a6869216e47670768336558435302283511d6c32290f45c7551876655043531c08352076a4fa1129a3217183d658745c72a98ece2ca86ee1c38dd633f9d6646b91be0f593da716911e882a2227dba3ee35b9636171960d0d4c7020768b2a0cd88061fb875a3b3951e5fc8e922a987f20d448072ca8bce62695563a48aa63b38f5e1fce1525e2862e1c985726e8475b0cd81da2ca86ee1fb8ece1c38dd633f9d6646b91be716911e9cf9f6e89787261fc8aa62d7a3ee26aa1521d693a91fcd55a61892d65ea47ef2ca86ee558870e3758cfe0cf94429c8942e5e2862e5ec815e15c986a08e858e24d47eb7689ec22819ee11f5c58e16c96911e7ca9295546eb0db836a1ba478f95c907d15bcaf2299856d1d6d54626889861d695411d9c33e2d793aa261875b83795491c5c33668746f30cd837d1a7caba1a746c789b8c76032919a40e84151a7c10a1d68c9e22781a9191c9a231aa31d18bc62e86541db02281d9168cabe09885a209045d30229889172c88640a41db07687025c743530cf9419076c08a076870262283525d985350d4c1da1c0835115fd7fa25e97fd15ac9a626698210a5c70246541db1c0808a0a581da15a9766591456b022870294d81db0a5976607687020a5869a2d1808a1bb857e2a9869e174961e19189d615e91c64638c8670985ca15a842915ece6215e9221191c08a58c8632))) (q (q (ReplayFast.packedGroup 6 0x9bc97a917dc0d2030a1960419e4a062863e85e8faa17d461b2a4a6a235c89860579c5e1c9a38d157c53602280e62cba0e244390d6716a21a7db942a4b5884513dc33e046c0e69c8811a14d8fa6039808a049828a14d808a50480e62af89f62dd80d209886ae4fc869a50680ba0eb9e3a0b79d890a2c2ca0a19742915828a3c58049046c0e69c881190dee722039411b14d80e62cb808a049811a628944217f90ee091d86a5fd80c260f897a0de411b14d80e6022855e0468536039808a09184f6030943d13dc536039808a13d91ca3219c26186424714d90ee091461b3b38536039808a186455f14d80e6022855e046d78a50f853602280e65e2943a4ee8536039808a046a1520b787266f4455f14d8b2e022868e15797ae60ea6ea619468f02285360398ece13d91d61a3911e60a878e91b44f785490ee1c984f51a3c08a47291d63219c264479a6e83e8ab1186e0fa030943917fd78a51045cb262a46d091c08a5e7808a5f9907e503985508fc23e091437b1aba31e31d96d5093c10698740c3041a1962b082865d086ae096824e1a6837a012a07203045bb83889a231c9db914de0f6039438b0b89d5d0decb766d6987202e419f0b782e27244197270889105bc9f626c40e70cd80e503cc7c287687fe36d40e705b808a172816e022955a2a9923248b82ca03c80d22cb838a3b99bfe7e0951e3a5819e1e08c827ec868e8f785fe11995560659116442a64e52ba63a0399546569899699c419f05b808a556838a6ff951e03c9f8253f819e558861a0de438b05b808a48c922e03c85361e080d24ada7524cd839e0e28fad14dc16e022955e55886b205b808a5568e923b38aa603c8b2e14d85ba53f951e1cfa1d66e891d6259911e06587f226b8eee550954a25b95461f89b091acc16e541808a556853616e94fe54787221cf82de6f441a7976864d065e0e206940f303c80d207f41270b991f903cc16e14d8336022816e556956203c808a05b94fe065951e049861b05b808a0b285ca186954650397ee552461b1cf8e922a980d22d48d3a2cfa26a5528e62361a59a3d840f3022816e55894fe065951e1cf955a375955e03c86fa08b85ca3988a09065c77206540f30228dd655786fa558955a03c86b21c8412705b853604945f72bca0c1049c12603485f607fc78207f45f76ff816e3ea95ce17d412705b80d23eb812605b808a375833618646b31c98195186c08a55594fe556955e5588d761e145f70cd837b2cb808a55594fe54795625539f6e3a68d761cf8a920de45370229e52172437b4759c5e44789a206941970b280d21d9a12a17da2d505bc6a605b80d21ac81963e696966a941970cd816e1ac81960dea73a1c38762034861a8d2419705b8536065a68a1c78941065c53605b81960cd98aa57245371ac816e03485363e68d3e6a9875218597810dec1960de45371af819614d46bf3d3816e06580d22cb871e1a482e61d490fa43c83364ad959a54588420d4a6e255c46b305b86b2794819603485363e6a3491acc6b2065816e03482ca1d488822018f9a1af46b3065816e1ac94f21c789451acc16e03486b23e682ca1d486bf3b986de1b886163ce92fa7d646b31a481961d4992a0cd953a54594ce1a1c58218cc3ae1cf9e21065c6a61a180d2065831f116962a72e41970cd816e1a1a2c60b2a33a250816e1a182ca8ce87521a486be2a980d21c390fa0cf86b243aa0ca0c7819605d8a664ed826637693b225b86311a1c3361a148833e581251a1c16e62a86a6220816e0348b2e1a488ba1a1953e53489422a9875243e90f24ad959e24d9116442a26e0d495751a1c8821a488ba8c68ece1a4833e832826e43a81761a193a24d193a61cf91a64248f591a1e0ca29980d21d4869264a90fa43c92b65de82662848a221a1863a3cd46871a18a2a7f78f35288d4a652d940e52e4a1353e95265488d8628f48bb0b991dd220d5c63b386a654495c61a494ca54d88421cf8f5a1dad1ce82fa0ca09b91a51c4c39e099864d15bc7628cd856e8ce461b065818a0e7991e086416f0cf82d21da80d205b924207f416f05b82d20b287120348c823bc876a43ea3de220833603493c249486a68fc8a12531416f0cf83361a982d218686920348b2e3e0816e4f193a64e694f64ed416f3e081161daa386062a3368cea73a05ba3f20868a662a182922bc8b16031807601c807a03e89662888f8a541994269b8f3644594ca5338a9652c461b1a982d22208692034861a4f193a24e9939a2a98c8283c8e9699383ae179826e57c461b0b4876a64aa3860348b2e22e8a7a3a5861a485921a533a3f264593368e390f20e7846a8a194ba13b8b962618d561a2a321186ce960bb8c6e8c789662688996261821a063861929ec0d2489922a52aa3f23208a130e789ef1848f3522ec0d21da992a5449536532859a0eb8c8278786120b882de720488303482d21b2c76a07fd33607f9fb11acc6ca4b842d30cd82d108ecde208e42af1ac82ad1bdc8ba1bd41c7) (ReplayFast.packedGroup 6 0x1d5992a3cd42f7010971105bc08e03cc6aa8dc403b00f802a006803a0c740a75c498f659d981209f97d1023c16e9d4870605b8c8243b86a683d860e18487560b28ef257da3de03c90fa2dc8f96832a38e4cd8a722538d6e0bd808e43c81168fc95fe3cd94c25ad96de5c38b625be408f0bd816e0b2a0ca29c933603c8ef22dc87568e3894e0a48a82299a0ce3e5870632090ee1a9a0f6183861257da3de7ec8376464894a02380a6448a4050bdc04205b40a72a08a6640680a61f98889023c7067ec84661d590fa920909a02390a905bc7061d5816e116962a1b5428b1aa823b19782f505bc6a603c86aa0de816e0a282390dec11a522428b1c1909a3008bf613b423b1aa83a21d58ef21a4a5b231b823a046961690c962108ec7563bc869296c86aa046a54a09f837906ce4ca93040f31c1875643e8ef20a28c827ec95f611986021858612183823a1d5a0ca8e39336299829228a80f206c423b1c19fb211a8ef257da1e643ca0ca4cd8dd22998b9681982390a2c6920a243a31d686fe56c428b1aa82890bdc716149428b1a98756096816e3bca5b20bd91061a9828a09683a21bf833657ba43695243a3524947290d94690bdc2f60dec3160db428b1d5828a32c436f0c8952d0bdc6a6096816e0c587563bca5b292f82f609f875a56c42f70c8950909fc73a0eba669059c74209f9f6e47391d6442a0be402a0ea19a82f655a85e605781664daa1fe564416f034816d0c7d0fa927428b2ae86a6034909a2e583b648d909a28685cd096c0d20c7424731d956d08ec4da13b846a35540b302ca12d068e64665885ed04ec9d60349b5e3509b0a0e38e4e57487e299b412712e9e99046c33e0468126034813a05bcf968de413b1c78239049c126046c3221aa8119049c1260c886aa1a480d205d804205b875a1a981a23a59296459813a39aa13697f82466a7898617842473a5804284da306527947251a87563bc83ae166a5b20b79e1d049c322049424303496ad049c6aa1a481762a480422cb86a60cd9492525884251a82421918c6e51fa31e26189960494243010949252580420cd947651c873e0ae86a651a423b05d86aa01092968dc90ea1bc41a3010a43905bc042911413b0109945049c7ee03f411b01083364e540ff01083360c89485010c33e022853601080fe04681260398b2e56a93324cb944217f9bfe9c88245049d8a24c795e9046c0e60a1a0f20108536022932e13d40ff03b976603940ef0cf85363ea8042022989a039944217f942e9c8986a1b6823a2619f4a0829d5e03482e2024408f353a21e85340430cf808e039a0ee02380423d38536039808a04691f2098a195023c33e01082ca3d380e614d808a023836e2ec836a2ef91f24bfa7225e2a1964ae92f6377863e36180d25ba8fa64c7935a4c940430cf8f4e039828614d808a03b80424b5978a04991f213d808e873853602280e65e282ca47c908a2d38abe0a1a4960684043039828614d8b2e022811603f8ee604e802201092f64b98d9e25ea47250b92ba443815e611413b03f8ee604582ca3d385360398b762cb808a02393ea0a2943a228942250a8e9291ca6e24439412435a2ca5ef40ff3d38536039808a04692f64b9932625e881a854942e9c88ece1c9815e87892b903bc2ca3d385360398b7602280ee4b5978a50491f250894368488d7613d808e1578ee6506816e4faa12a27a813a3ea9f4903bcf4e039828614d8b2e022811615c80fe3b980ee00880424bd92e64c58d9e91c942e08e8a4644340ef03b80fe039853602285723d38ee62af89f604582862dd8faa0a28e7e5089436279943a9689f4503fc53602285723d380e60a18b2e04692f64b993164c9a472893910d03bcf4e14d80e6022808e4bd92fe4c58f569a8408f13d8efe14d80e60a1808a0349bfe3c5808e4b5978a049943a836941a03f942203b825a066a1cd03bc8262b08aa66ff978a50692d6504873e3c582ca03482861ab93f20ae94362708b3e4b0819a5d180ee88d40ff3a48aa6039978a14d808a4b594121cf91ee47d82ca3bf8b2e15794362cf94262c9898a1f48e6639b9a6e717a6ee4448d8235f90d244b88da23791521118d09023c0e63c584f63b99bfe0b280d23bf85360a18b2e022811609085f650ea0da506942a3a4861a50d837a21197be1de86ae02386de1b884124fc80fe180854a32588650dece922a9873e361940e3d89426473a1124429005090c1160398f166ff82ca14d8b2e022879e0de868e0908e9209683ce50a83a29b89411090c0e66ff85362cb808a1a38e9209086b21afa6e291c9796443942e22990d68b246bf61083b21ab96c631da31d1acd792609982250397dd090c08a2cb85366ff868e3a48ee60398b5209086b29b8a4725e1911644286ae89b96911acc1163c59bfe0a1942a5e697e25d0a10a1cf86ae5b182ba987985d090ce920458f160b294225e498265f7942e090873e36186ae0578a5a3d896be22891ce0eb968a82fa6651a3d7f26189836)) (q (ReplayFast.packedGroup 6 0x27c88be0b981ba00992563af927100dc03600992562ee8bae2e88d5600f8046328808a4ba932a4bc931a31a8cfa3eb9f4d011c2720a2811500fc02614984920d380263eb852600d8ba22ee8d564ca92f28a6931900dc026124827246c8341009c036009802e1198bba2e88d664df93521be8d06055853a756403700b84e9009c026011803e00d853601083224a644eb09c81161f087ca2ee8ba213a453700b827204587c21f28bba2e8853613acb4a13a4537010802e11986fa2ee8ba235980d20c891da49e427315782720228535158c33e149455f1248273034827200b8466157811a4df86fa4de893a2f08ba23a38bba7cd8f964dc8d5a8c9427300b8466157811a4df86fa4de81760278271157c08a157937a0469321157c08a1578562173855f1f289fa17485e201080d24829b3e010935200b84662ee8ba23b9855e4dc8d5e96045e343c8115174c042124451f147965d173c11a6bf45c302293221248042158c3d649c455f00b8bba00f870e11d875241c453701099250d0c3426a5452702291f9147d6da8949d0513ae38224389ba35644e71308465122c48a1398465123c4ea123846511ac8b67fe8909119c466149973614794e60228dd614d832e11a940914dc51e36945271478042369451f02286aa37544f71d08fc111ac6a63324467022869237543df2caa4d90f3d18234083c702298490edc08a5a44213635821281d9bed0e7c48271f8a06734437f12c849a7638a06797437b1329ee50dddfc60f742d716697690b4d8025ee836e5bb429f0df95b90a2c9c66c4427f2d38e7509cc11a4e1425b14d95bd091c53656c41d32ada15d059e3fa15881d20799c7102cc3ae7db873e1748a4247340af16586c5023cb3a170402f1a480ae1aa802e0238ee61a987063a186168e4837902bc08e09680b243186aa00b861672e8e861c7916602b40b300b808e18e87063c784ed00bc6aa023802e1eca0ba2d38752096871e45986a60de874a1d4874e02bc7de8dc811a952828a56c95be174952d00bc08e1c1802e995a289029c9562568832195403b03e820e08889c668a402f1a4825a1c187ba0238ee6408802e0b290f21b886de04f860e4cf8f2613b402f0238ee609086aa096870600e90fa408871e45986a600b87fa5bd80a60f1a53e02c826602b820e5228322059925e89c41670c895fa57595e250395e502bc6123528b4e0598e9e32c9fba00d80a202b8a622a3821a25a89663158d6e5228336091a31a53242472cb833671794d102ccee61fe8b4e27d82724088f7e41b8a2e19384da9bf86ce08382221a88b19029c08e3b9802e1fe8d4a33b8b4e1aa8272096870600e90fa408871e45986a602986d6134864e02c81667ee8e9e2a380a208689668dc82460cda3161bfa54a31b859a85c424709fa31a2cba31e31b8245059e62e03aa12d02cc9f608382224488cb246ea48230e887e02c40a72d3860e184906e28b8cb29bf912100bc08e3b982421aa827209687061c791661a9837a029a1161b586de89a8b0a13496f6193826a00b80720a782224488cb246ea585029c6aa0de87de18380a69409a52102a37204682d695281660a2c3161bf967e1749621059e31654b948e56c816656f40a71f7811a029827e0c5967e59c9622174961509fd52e523950a09f95b1096c6aa0238ee61c1825a185a39208e425b023825a3e69aa5096c08e09686aa45986a60a292a60b493f50c7c6363df425b1aa825a0aec75208e425b0238ee61c1828a0b286de18386127e086921a9992a1c18f35061ca9a3ac416f3a4a13504edc627128a066f7408f096813a43b818605b813a83d808e1a982ba5c599025f595ba60591a29c4873e82f91ce0cb945a43c8cda63642bb1a9813a05b81860ae875264a870643e83765ad98124b78e9284d81760c7a0f68d443771a9813a05b81860ae87061d490fa09e8e9a0dd82f65a892ae84d873e05da1d6473910a82f8ac619a8e62179832e4fd87124ad437704e818605b8e9a1a982ba1d4992a83d870643e836e47a97d284d8176147831f4ad839e0998f350aee0f656d952e530950a1cf876a875418705b813a023990a1a499061d486a68c5992a83d95be1a9971a4e187061d490fa06192b60e7a1363cd826663b418744d95bd05bc04204ec25a02386a61aa831e1aa86a606c86aa1bc869204686aa05b808e1a987060c892960cd8ece2cb949651d884251c92120dd920e2a983ae6e8a1a20ae896608e8c5a31d9492392947e04e87ba35ba70e5208a3e78e80fe0b781868b3a12e762436f9c4873e424a25d05bc08e1a986aa05b831f52286920c7967e59d948e585962259ea3161cfa712424a1d10c7d14a0c595b60db950a0c795b90ddd4761cf947105bc6aa1a981b2023811a1aa87b21a987060c882721a4929627da3721bc83362a98ece51d94720eb873e8688c7651f8aba02e816e7709e210c7c746424a14505bc63618e860e845a061023c6a6023816e0bd90ee1c18c8218386123bc95f6) (ReplayFast.packedGroup 6 0x11947133cc84651c3c47a814470711e961915dc47a15d41cf11e81cd1bfe37611946ef11e9e3d1b8db0a11946cb60384651b0df82119468b11e96551a1c47a339465b6d7846518cc47a28743cb0f2846517dc5f6119460b11e99bd171c47a68545a311e9fc5158c47a7e944f734984650e4c39211944d31348465118c462119445f11784650e3c38e11943a711e83a513bcd4211944e311e8d61136c47a359447711e8475130c4ee11944ab1388465116cd4a11944271368465102c47a35643f311684650e8d022119437f35484650d1c2d263e918200b84661be834603498ba358865a182434746082d20df83a20d195b20c5802e03486ca003c8c6001800d0fbd1820e7c6aa0e842d30b4837f1aa91810b4d5b246082d20c596721d482ca0dfa33a0d1437f460916663f95325f3802e119837e1a986865c3437f460831659c86a664a42d31a491810abcb1a7fe88c1054c08a05486aa5904153010a0f646040cf0b8870a0549eae1c2815200b846608b80ce77784de1308ff66778f9a3c984961d382d2729840a0fc9e1e78f82ae8e382e78dc8c6e0e842d31c2822e00b84661308f1e3e69dde6538cb281f9e1e81783ee05d9c0e3aba476245a16a1849369033c69208b870a054802e11984de3fd84c267780ce7ab8f261259e5205b40cf00b84661c2822e538815200b84661c2822e1378ff613091666778f26125874e7a4814a033415300b84661c2822e1378ff6130916667784aa0b98f9a3c98f1a0b484961b386c22c69dfe0dfa1660e780ce16f815207d96f223c9e01033d4024fb874203393d10e7e33a05b437f08b870a00b84663fd86c277f86ce459869200b846616c8f9a54c837e1aaa33a0e8437f00b846616c85ae51494661d080424f942e700b84661c2822e53842d300b846612a870a08b84c23e68f1e3c6a3920b4816e16c82e60ac83a10b9dbea10283f66539dbd0b4c22e19342ab0aa84b21209bad0aadbb21269c0109cc176027c09e09c84b212d9d3a7558a06722427f3b0827e85a84261219d922819e7108bc63a08b42731fa84ca4af422f0aa822e00b870a18d9fc63bf84663b986aa183a1168e4a0ba3d1816e3e68c0e91383a28dc823a0e988c657f85b231b8cb209c42ab08b870a18386d509cc2727b6422f00b870a1ec921e18e860e006822e3ce427f0df839e4af422f00b874e7d685c505bc6aa06c40ff4a980cf01093f5027e16a10984ba76a9f062819f29003d90659d990279486aa1a4981256d97d21a9836e0bd40070b480fe1a4827e02780061aa822e523816e05d800e98a9651003c0063a4827e027822e1aa948e588816e05d86a657b8b4a09e8ab64a1802e11986fa2d18ece89b8c76033919a467a1a23c390ce0038726398868a0aa85a2096823659a8a2e206885d08bc27e02780061aa86a600b84661be831654b94c21d084f6158822e05d918a398a26e8179569027c02e119827e1be800603498d23e787b2027817643e82e509fc00600b846609f9e521d486a65f597161a48582605992a18c427f1aa9935009c02609f419b0098199030c026030412f009812d1b1c02620f46bf0098ed51acc02642946a300986ed1a3c0262b740f700980f50afc0260af46770099965198c02619d421f009821d197c02686b46570098e8118fc0269a1461b009a1d9180c02667445ff0098c9517dc0263a845ef009a0b1178c02640f45d300992b5173c0267e545c30098db515cc026842456f009a12d133c02642b44170099f9d0e1c0262f2404b00980490b9c0261d4a0ca4ad8a660b940ff01080fd0a7e1d642481e903fc2d20cd86aa001829e0c8802e11986fa04691c21aa869251d920e2cb802e1198e621a2a05e51f84ce1d6825a03fa47244586a6442a26e06c425b00989d62d289f64a74007001990a1aa8805001c02609686aa56f938210580061988385001c026034802e11986fa4e086aa56f8f9e00180720e1c3160e1967d105c25a1a486a65c686aa56fa316606a13605d8ffe62c80261aa95be00b846689b8c76033919a0c5903a59f841615b97d90b9c662376425b1aa833609692950b4c2d20a2c28a63142d3170857217085ce0b980261a4816e05d856e1a982d1173c336170c6aa56080420c8948115cc3366304563716a25e23944cf2d184cd157c5460f6453b00b94e211944e713b84e514dc08a58c4457196802e0228455149c57260b985a25f988113ac08a6b544cf5a184cd124daf25cf99d90d3dd6274f8a0672442fb8e3933e0be9f5d0d0c08a60b42e70c596610a2c0420c8966509cdd9e7a3917e7af411734f8465011c2ca5ba403f0da836223a8ff61194037009836a8b8402700f832209c80262d387c2011a702398803e2cb8042170916600d92564a892923a490428c89276259a6e5011c03e0c8803e010a73500fc5c26bf827249f802500dc02649580361c783d61f181161f2803627c88be0b980261c7a72d00dc02609c927e47840270098492158808a00d87c604587ca)))) (q (q (q (ReplayFast.packedGroup 6 0xc0853a128987a1268b062b980d23d189f6022837261e44a327d84a23c0905255f453b2f7998d128c4a22359b723c09b25128d9763c09995124c4920dc8499124d9960dcc05e12441572c18ae63d189f60c0837205d815655f43734148372132849b6548a06660415727d808a055987a1be99750c0da0219099950bec3020be89ce2748b0229a8ae6295891a303849a1ae8895126c0d2303839201a8c26334936e324874e08b81ce3708faa6c3448301a83930e4997612099690e4c49a1219ae50c0cb022b9891a0df802e0be89ce18d8fae6c3805e66642fb2c08ae6243417f2c28b062c08a722b98c8a46589d25d0830205f87c905bc16e13742f7735876e744426709984827448dee74642677378dee735416f65a84a665541237a684be779411b04680f2046802e14e84e20e48cd2136870238d8bf61d486aa4bea38e1a99f5e1d69e5215282f62998a8251184a29748121046c02e0e48cd214e84da303870230187b64e4816e05d8b5639a86f21d4a1520b2830a0be818a046416f1c087b200b853a0e48cd21368c0a30186920da86a605b8802099880505bc02e14e84e20e48cd21368c0e302870238d8c061ed9e461a0836a08e816e088821a0288a7604d856e3cd47030348392334802e14e84da30394e11bcc6aa181c6f264d45771aa82e514ec02e0e48cd21819d7e2fda44e034853a3c98f1a72986a600b8702459846603386aa0b9857648f9e521d482f915dccd216c9c9a65a9cee1c7911a15d9c0914ec39218180d29138539181c39233486061c2801a34b88463e685390e4c0d210580d23038846183863a0e4883d211c02e1a983a5210c6a608b483f105802e8f9808601f827e05d48331d586d520bc7c64f6481b1ed84151f8c7e208e42e70b981b1158e37e06685cd046d2ce04695b90bec6864be85620be48078c08a2d200df5e4be86191fbc22e4db47c3303807e0e9477331d9c191dbc48273e437b7ab837a741474704d87591bdcf3e1fb8f391b7caa23ee46071d1802d0bbc05a1f041430bb8141131c6f600b41c714281c5008cb9e00844ab389889d109c4c612a44173fd8425104c76e43e84161b7841218183851a8c1361dc402300886a11fbcede19743932bb97090b1c08a60d41d71b88ff219641470b18659029c0a63d287ee0759bc904cc392130400b029800a07581466f240a702981311ffdd4612d9cf5090cc0e09047f30258fe224f47ef05190be3d2444b621879e11247eb2b8903642790323f58c2e0258bd6214962631fa58203547e3001a371051d0be05147df01097e91f1c04250c47a317182191e7c042621474b0109a3113fc4fe200a0691b2c08a1e8420355f93ba266897663241df88b8fa5075c1de0729bb1029c1d6029413371b820204c412f3858e2e04b40b702d91b50f8c98e60b40bf02f83e11acc9026fc45db02285d9149c20e4ef43ef9c89e5232243b70ed943226783450edc99a26594350e2c4ce912433b010879d0b0cde202282c10c9c08a5b242c32cc8986610425358f9636261964106fc08a14941430fb8326091411f094804903bc9d204740e700b83b5029d0be71b81be73d400f00780e600389be06388b25f0a38a2a088323ef80a637382c2335980a1f240478348571003c01e03986da06280ee022800e61680466238ece03484660d882ca1de81429c8a65a0c384121ac95520a58a66372808601d833a30da67a60b40e700382c6007846602280ee62380e6034838a7cc40e735b8d725f19859011c00e09580d20398b520b180451aec4321e140473b98f3e1888045039de52039464b6d384d766684b26c3446b0b2877a8cf40e70b186ca2d482c61a18ee66cf80e63cf9b4e1929a060ba9999039c6861ae82f9003c2c643186aa0bb80e600342c70b1846a007822e3e7446b1a982c50e5c0ee61b42c70078fa90b0c2c68b0401f275801e08642433008e41007c9d6257801e13b8c0e2758786088401f090801e2d289d698685a287b8ff1095c08a0109889090c17205f83621b880861f1401f0e587e200787e60b0802e1358b0e034824261d8782095864a9878f463e987490b0c3961f8801e1f982c2280818e06289d60d88b7616883a611a8b963008e4239387de17447e730383a613b47e3275836205f817229480491f7cf72377439705c817e0d883961f147d33e9851d1f2cb768d68362012808624347c70128636183a1011f0cbd621483fd1e7c32214d447b14d83220f1439f0c896310cad88a0108329096cb4a27288b28808259091c39e52482461fc439f1fc82ee0e74467119834603b839d119c08a0d180ee68c41ff11e81fd0ddc47a0dd402700984651e3e47a11944d7135846500bc02e11941a706984651a0c47a1a0462b18a84651a7c69e119449711e84951e1c47a66e477311e8ce11bdc47a1bd476b11e8bed06ac1aa11947673d984651d8c82e119468f1a384651d6c47a7d6474f11e992d1d2d302119474711e939d1c8c47a2de471f11e8d111c5e126) (ReplayFast.packedGroup 6 0x28b90e210786b62bb81dd015c0d218e86369c99f29014c0d201483f67a8405303480a201480d620e80567c182ef7f784e5015c0d237881ba0bb884e7c682327c4405303480560149e0a09dc63676a40d7034809637881ba0358fda42783be7c682760ff9e0a2f4863a7ca43bf03481ba7cb80d23889f261fc9ea106dc0d206d84e508cc0d238e9f2d06dc0d206d80d20288de206e84361069f1a78d82ee7c1a25a7f741b710c9c35028c0d213980a206d85a298641b700786ae10740a3034801e0d886e218a838e0ef80a27c6a4762d2841e5dda13a188826208c8571028c0d200783be7a8848a1b889d637881ba3168e420289d6e8ac8f5278d40a3028813615681b61078f2a25443bf0349ea21229d1600b89d67c49f2e06e9c368ba804e14085127c68e42215855a1599e3614a83be14186521289ef5144c0d21408de2388a54e7c99e36143873224f450303483f61039e369539f19107c502465430301d83021078b960e9450301c835905dc0d205d9f2907fc0d207f4123034812277444a71d18219048c0d204884a612c9ca113ac0723eb44c739c87d65e985825b3440b1be82550ecd86e615896e55f437b186a1cd079d8ea17c98f104ecdbe04e81e60d3434701083450d2c5120bc87a658342e70d29d050b3ca628a44273301826b334840908ec08a0ec422f0d2837903fc4e600b878630585a203f41777aa84ba7474073034807213987b201c802e03486a6168863a03fc63603f8a2e183a11503fc27200b40ef12c9bc1033c4b61329bb1020dea27c68dee7c9407300b80d20b981761a980721058636168863a09f40730b986a61aa80ce046802e03484c601c8f263e68f1a3c7822e01a9a0e2c69b3e0b3823a193857609a9ca657f8cb101cc11a03380d213182e61a987b21aa802e03b875a845808201c87ee1688e36243408304688c6033802e0348706301817e95187e2396a39101cc02e0b986aa05d80ce034939219380721818e6a8dc407300b811a1a986aa1ec80ee1d68cd2034803e15a9e5270280fe01c80821bb84ea44842e7161811a2d286aa00b80d214e8cd21408612102870e98c9ca6299a0ca1a982e5184c02e0348502033853a33485861aa8f1a3c786328e486a60b98cb2729450304680ce034853a131858627d86aa00b85024db9b3e08e453b03484161aa853a21080d204688c603388321f8453b03480ce14e45871aa80d200f811a23180ce3e58f9a38d858614e87e1161c11a2d288c6131890e1fd87e215ac752200415b16f81590bdc2f65ae96e5099c2661218dee12c9e7d14ec7521b5450314086a61fb45033038e3608886a61e140cf1838616033430b37d8e027a840cf134811a0338b4a27d802e034881a0c286ce23d9a0e881430b2d2861228b40cf05d86aa134811a00b80d2105939201a9a0e1b387b21a980ee1d686d224180ce0c29e521bb89ee03f40cf00ba37206c8e6a18186123e48f9a033846616c92bd03bc1364be823a08680ee08344eb935870d134c0d213944bf1e88e41128cf721e540470a1818a5d0804608343e326583e1016c05a1fa43bf0258fe20ef449b04a8169124c042554425f01087ad047c25e047447301095a1114c74a0d142070818159113cd2a05f43a324a899614d43270228449055c32605584e90d2c34a12e84b20d6c0d27cb434b75684b60b1c0d2748424732d82460368bcd091ccb603682c631c808a0d641430918346050834a590436b0d8836a123439397a8b190dcdd2e7498de674a43031078a75048c12273d42bf205910105fc36a11c838905bc56a366415701096c901ac16e13784b212f9a19017c15618d80d201785a210682be0dc405f05589f68958b022b9878e18d830201799da0ba9969017c63a18d849a05f83023c081560e3860e0218c1a21189f6895836227f805e654998e65c88fe161868e01a9a423ed904a43d999230d8c4a662995e12883fa46a42bf05f8efe29a8a6e12084524db8c263158e1a192417f034863a0558b0a2c1817e10d860e168844e1b9417f0558086306884627da2560af85a21ab817d0afc1560218c1a21189f689583622c183a20e4887610c860e12487e61d98e4e0af8fa5124c15627da2562c183a218d8086306884612444a30178e0266144933eb819e6d3439305589f68958b022b9878e0558086306884627da25629a8a5622689d223f8fae6e09b8e6c3994a6668dfa07994610dcc3720e48301114c15616884823248c25113c4d24b4415718d815510bc08a614439366384b665a43730dc84526b9437312c84ca6be415718e81550bece32913415703482fa20e836229a8a56055889622384921268372654998265a842e1f69a8a38ca44e42c999201a9fd61408cc20e4844d0dcc05e0dc449b665805e6c1442f27d8ae605d8b063d1998e128808a61e41570558b0a0348c0e01d8b0610c860e0e984d21b943736c199da6bc87da42c9002690860e6b84303034842d055c0d20be8b0627d8ae63d1815600b808a)) (q (ReplayFast.packedGroup 6 0x12ac5a218d863a02742bb01c86aa0ae80a1034c0d22834267034826508bc0d208b448303484810bdc0d20bd406b03480690e4c0d20e4449f034849d04cc0d204c41d703481d5104c0d210441470348145128c0d21bd427f034827d126c0d25ac448f034872d027c0d2027446b0348469122c0d21f44477034865900fc0d200f40270348025118c0d213040930348091117c0d213744530349139112c0d297b443b034a1b1107c0d24da4417034851d103c0d232044070348601100c0d21a243ff0349c550fec0d243e43f70348a4d0fac0d268343db0349ca50f2c0d284543bf0349d110eec0d26cd436b0349b310d9c0d23cf435f0349e310d6c0d26ca43570349d090d2c0d27c2430b0349e710c0c0d27a542f30349b250bbc0d23ce42a70348f4109dc0d27a942530349f1d091c0d278442430349dad08cc0d264e422b0349b4d089c0d264f41ef0349e9d077c0d278741c70349d0d06dc0d26ed41b30349ced068c0d2703416b0349e85050c0d2796413f0349c0504dc0d27c5412b0349f21049c0d270e411f0349d7103fc0d27ab40e712c84ba00040d70339c1d02ac0aa03480d60499d0d035c4ca1ff40ab0009ece12c9d45028c0d21ee409b1e78c6a020c04260b406f022804261640670348415015cf1615c405303494e1013c0d27ec40471ab8c89004c0723e840030349f2e01c808a004800220b401303480127a8402b0348489004c1ee7454003034801278d80020f9804d004c00210684d1000c0d2004805275b9ea20199f26146800200a9f1a02096a610183fa1039e0a78d9c362c880762e5809900ac0d2004805275b9ea20199f26146800200a9e360119c3601b83ea7828c0201d8056026c846175406f034804f01384e5011c0d20149d6e0049ea20199f2614680020fd9f2e01c84c6039402b03480120149d6e7a880667c9851a0008c420f6a016956907a00a8b9a70d9e0a123847610080e5004c0d213980d20149d6e7a880667c9851a00081ba0119e360d5809a01383e60fd83fa70d9f1a1829d1604a80560048eca7c140570348df23ab9f11013c0d27a880667c980020138df20209f1210d8eae015404f0349ea20149d6e0199f2614ca00641781ba146808a1774047034805275b9ea20199f26146800206e9d16122812a1519ef601180a201b80aa5b8885a7c6804e70d93661aa87a65b3404f034804e2149f067f785a2231a00902ac0522f6406f0348046028848a151841a0348052019a5ae1229d6e7c980025bf89267c489d201b813e14940a3034806600080a1011c0d2019800201180a341e8081011c0d20f99ea20da8002028885a7c6840e70d93661aa804609140a303483e612285467a8800201b9c36103907a7c6406f034836a014800201d810617380fe050406703484d20199e36000848a312854e7eb8b22969406703484e6014820e019800210e90b9019c0d212280d27c680d27a8805275b94ea40c8fea142809a00081ba745812a071816a24882f27bd85561b68f727cb40570838053034800206e9ea2015820a70d848a0d680521dd84aa41185c62529fae3079f1a7bd9e3610387a602585060ee405303480560829c36745804e1399ea200081ba7c98052020907a78d80660a98275019c3f6025850e2fe405703480560d680727c49ea2000803637c830a7c99f1a30d968203480567c480020d6807200d830a7c6887a08840570349f12014830a7c69ea237c9f2630d835a01c80026ce8faa3eb9fda3da9ef61e9844a0368056063a286122405709483a2492a729014c35a000807200dc08a114400301480020858002014803606d856601b8e41000c0d20159f060149c3606d81ba27682327cb9f1a38a88522f59ea27c9840e5b7a5124508fd601c8c4e0004057034805200d81b601980567c6806f034848a9538215019c0d202889da0bb40570348c5a00d81b60159d6e1598e41015c0520578215014c0d200d80aa06d805227684e69d180561a68301015c0d200d836601481b627680aa139a74618f9ea20829d6e7cb807201596f60d2867a7bd405703480360d9805206d89da02a84e69d1863e028806e7c1820a75b9f2e01c848a7a885461179ef61e982f21ca8abe047863a28a4053034805200d80aa0d981b602881ba7c48e42310880a9318b5a7c1865274584e612288ce0198076090860a157a54e11883860f285fa75b8e5208981a27bc4053034803602a81b6949854e122403703480a278d805270d80567c1880a7c69ea20fe836a30b807a06d8de206e84e61229fde168a25604180ea2be9d6e04d803615b987606c406f034a49a13940570349e3601580d27c6805270d81b60289ea20fe806e75b820a745848a12f9f12233802e02296c101bc0d22f58de206e809a14294ea5a6835e40c879a3fa9d160368499015c0d213980d208c9e360149c3606d80a20159d15004c0d21ef860e18d9ef276a822a01b801241a85d9015c0d2182802e7c487ce233835a388863a18d805655f9e46) (ReplayFast.packedGroup 6 0xd817a01583fe08a808d015c32a05e802e00d80da137808e015824e4458082442a26e0d0417b0d48021015caa691a80da2ca803600b8566093808291c854636a9a7605e8966020825a07580461be8056244812611443531e0803603e835217441f708a8325072c3d217781ca07d9d69177e74275d420708180a9102ce421718029001c006102403700180350ecc0060ec416f001816d026c006026423b00182390e8c0060e8425f001825d11ec00611e442f001842d111c00611145db001882d175c0061f743970018395173c0061b245370018535172c00624a43b700183b506fc00606f42c300182c1073c00607345c3001891d0f1c0060f143cf00183cd069c00606945bb00191610a5c0060a544230018421145c00614544af00184ad167c0061ca45870019fd9160c00671e40db00180d913ec00613e457b001990d15dc0065b24573001930d15ac0064c145670019269157c0064c2455b001984d155c006612454f0019425151c00658d453f001985914ec00661b4533001988914ac00655445070018fa9139c0065e844df001961d122c00658e4443001964d0e2c00651e438300187950b7c006623423f7ce884e7cf412f44884420554047001812e08f8d3a13785a201182ca018423f001812e0118b1647f84d22738c1a021880e1fe8fa608b42130018fa504bc03e04b85a2134803e04b85a20118c0a3468212019412f04b8d923468046648857a001838104bc12e34c8c1a134412f0118212105804604b82132c58afe2c28af21c78dae0e2412f00a806604b8e1a23f80462bc86361ae841a183863a82b8676297839e8188ff1011c0060848d3a011823e1228ef23e9423f13982dd011c212011823e122c00607c84fa241423f0b7804701480060848d3a30288fe08f836201185063658c8e17b86be1224507001836214187a2122439f297a079084c00613481f213e839e23e88ee2c6821208b45073dd8661084c0063bc82110e7c39e011438300893d9011c04608fc5a208f82df0fa84d201a89050a0c6fa0ca423f16884e5084cee63e941f327d805e3fc41c700181f103ec006010891d023c00624a8b2e4f691960ce808e1a6961e018815607182122768c5a0c980fa5c080060e040fb00191964f681062b0869a587828224a8b2e49a8262855a11e03e9702012896e8b39635071c0060238062055852a46593da041833a00d80920e881c658e826206741c700191964f6853224a408f00191960d08006465808e83b85060ca408f00180820c9833a24a898a4f6919610a808e58d823e87780360b682de27281c514cc326001869a5878a9269b9116442a64e8648036316821114ac00614a892a2cb85320c9423f001842a69b911643291124348b2e49b9266020872a8778b260b686ae23788e205588aa22b8cf631c86de208881e08f8e660c9453300191964f6892a0cea0ee1a6961e14c80360e885e914cc0061a6961e0848c5a5c0838325b835252f9635084c0062768ac2041869a0f99016167a2fe18d8382084963514ac0064f691960ca84ea018815685b8507001832624a91960ce80821729116442a26e1a6961d018c0060184503001a4f5124c006010988d0cec0060ce984910fc00614f43fb04180810cac0060ca42a72ba8b0e0a940fb2ae80fa88443e38a380810d1c6561284327001832509bc48e38d80d104ac43e04a41f30108735008c08a00183fa1ba85321f1825656a80061e79766124840e1798782020834631a81f235b8502371818e008851a84a830e13587de09b83e23a5a5de656918a466908645d866a1418e0d140c00602081f235b83461e79766124806e2d8852907cc0060d1879e5d984920b28ef23aa98e614087de063851a07c806d14cc782854853101bc00601b45330cb852700184910fec3fa14940af001815609780ad0fec0063bfa7563bf804e1e083fa9d493361748e2a386850e088404f001804e3eb98ea0638fc5100c40256b452b43b87dd149c2ca1e0a1aa13042d735e897a0b585ba45a8aca435892d008c0061e082ca3bca72a22c95ae29b8a0227f8f8606685c225280210d0c6ae055408302280060d080822aa43430018341055c08a0018155147e56a030412738b8e3204943bf21483bd146c00601097a1144c0063eb8091143c07613442570018255020c00602045031e4a23a3e244e70018ef23b984df3e980510d2c00622141270d281262138135130c006322421325b82110e7c4d21308029007c08a00184de0f1801e0e744df13488c6137401f134801e13584df23484c67dc80a9135c00601083c5130c22218284bd0fbc00695889962688a9d011c00601143d700183ed0aee2ba09cc0061ad422b00183d5046c63a01480661348f1e09c40f300193d9028c4d608a40730018e863eb84164db822d00bd196001c02e01c8006046822d001c0a21d584c221082ba231800603c44c723584ca12e830105ddd5674084b605d40f303c875202844c300b807201440a301c80a1))) (q (q (ReplayFast.packedGroup 6 0x2aa256000860a01f8082007809e21380d603380ed027c0da03984ca7b0407f02a810e2d38b5289580022ba807e60780360c980d2826822501fc0aa182801e300810e0378b4e2d4a256000896605583a608b802a085807e3c8813e02781360ec957e03685aa2329cfd043c0de2d38b5202a800225983fe043860a081410f0ff814a020896689584c22b08892222810e20984aa08040df2d38b5202a80022ba8f263cb80de0ff814a02083fe8958966105a44e05d8e4a9c1860a32787c204e820105dc41617181c9052c9a626483c5037c0aa3c98b4e2d4a2560008af22ba814a03784320208c0e105a44e25982160e185c61d186c6323871a062855210481ba05d823d037c14a0208b5202a8f262ba800230384169138b4e89589662bc87861d780de085871a062855206e823e85981770f185360a2874215f414b2d480aa3c9800230384169138cd23cb8b4e8958362259981e1e183860838ef617f40ab1348f26014409702083ee26383c5016c0d2171818e0f88479000c0aa1348b4e2d4805a02a80962bc822e0528f221438446082a2560d88002131847a55f837a461a41602740030b88001052c05a0b8801d04dc4b213282ea76840ab3c9813602a8052050cc0e1ae41373c98b4e2d4a25601440ab3c98052016801e12c8f260258b527b180aa0be841502ac05a00784b23c980962d484167089ede913885202089da052409701680aa3c9813612c9ed1016cb4e2d48096134a256036805a00d817673f83ce34084d605041772d3826a0258b522d3808a134a256036805a00d85b2055858e0b98f2200a803e099861e05484e60e682f1054c04207740db73c9d3a12d8355016c3262d3805a02580aa276808a2d481c6036859d025c05a2d38b523c99d4a10580520bea2569138c0e7549d3e276808221486ba6f1405b2d38b520ff805a7419d4a08b841601485ae1628f2e0bea25691381567589d5274f8e1e2f49d5e10c841a6f19cc62148096938a4ce944405b0ff8b4e2d48f263c884d202a84c205da2560a8805a27a81520739cf20a88249073c1ce12d810e00741533c99cfe16f81520c882d1016cb4e2d48f26134a2563c8817638e828273f9d3a75385ae162815610c841a6f0805a7304283134828216b84b60558432007428373c824b183863673a824a720427774d9bba7508892114426b022847214e42672d38b520998f26134a2560274267014a2560d341df02281dd096c08a0ca425773e9ed62359ebd094c50210841d709681d508fc23e710423b02284dd08cc5060088f6e21b422700d80da0e841ff022828107bc21201441e36cf80f1077c32202341bb20e823906dc0560c941b31be8515068deba2149ec9052c1e20ff40d30b083c625c8073022853d011c5260e2401f05280d200082ce011807202081b208b81a2986801e38e83be0d541a30348046000803633f81a2480811a06d81ba022853106ec0d20008cfe095832214541b72d4a265068c0d2000814a00d8d0206c807227783ce070818e050413f171a28e064868501cc14a088814a27680360348002340814a27484d200a807255f81c2171825210d813d050c32214d413f03484aa134407303480023408cfe05289da27480461348aba01c8d3610b4047034800200a814a01181b2276887200d825217181c1011c0d21349fde3fc8b4a011814a046a13a00b8127008800d034c0d201981b20508666050808203481b60bd81ee049885204f414307080d206c814a276806630389d202487221da883a06d82f606e803609981a205081de07cc1fe14141df019802e106869a28c41b706c80d2019814a38c81b607e8ba610d907506dc1b238c80d23a2806506cc222052413f06d848604f41270d584860c240d30528cd206c812607780d20858c0a1bb87460609d7e09a8ee607c84fa08941f307c845d089c03e241812e02185e1077c12606c814a00f81de0e7890223f89d2046808209d8c0e4db8f1a08c822612586b21b382f31138505089c3ba0d68852089423308c82f2214836909dc14a049839e06c851224082750e7c14a04981de06c84e29138f2609dc3421ea812d077c092049c1b205281de0e189da09d80820149fde049438708585c639241df06c814a38d80d208580461bb81dd07ecbf638c89d275f41b3070814a08887462fd85c605f8e321418091052c3fe05281fa06c83fd052c14a06d427723f8e3238d89ce123808109bceda8994253153827637e825107bc1a209b81ed06cc1e206c42cf06884ba06d41df085840a3028e1a33484da3c781de7f7812d077c2161028cd200f82ce0e78ef60e1414307b81de050827614881b10c7c63a0c7420f2988a7e96741c308381c10c0c7aa15281c307083fd09bc8520c04127049826d153cdea37981ed034c8920348081114c852020434301983ea01a849508dcc6e0d041a7069838e08d975a04b43ff02285d90f8c96626383e10edc3b6155854e26a85590f4c08a151405701580420d4c69a00b4057) (ReplayFast.packedGroup 6 0xed85a6383832e0258525013c06201f8de201680d2013918a4358062135804201ca042292a3560578b42229918e4348a36421807e00e83263a5807619c866e1c985e664483ca0b2844901dc06201f802213c808a0ea825e142810a3838c5a06a405b008818e96ba74a16198e9013c06201f802200e83263a58de2013805a034818e87fa5ae2c4807680681d2316815604298ea856858687d40770228075013c06201f8326010808a00e809231b8156026809e01382ee3988ac61ab8525013cde213c845638285a601383fd027c3260248c6e0558c5a018807e0088cee38285a616383fe04281e606a409b0c9809231b8156316806201f8de213c809a33b8e0a16983fe008810a13a800211680fa13d84ce06aa0aa161a0d631282926389a65026c07e37884ea3b680020c9809231b8156316808a018802200e804203e84f20268e0a16983fe042851e06a852a2b18e6210e87828f7409b0228062010807e3b687fa14e832631b8156000838e3198c5e31684d6008857215a803a3788cf237e809614a8ac63988e6689991262ba900e8cb84c204281aa82684267eb9df1025c2360c94093018807e0c9808a00ea01a021d766149407f00e83263a580620108de202284921419f6e35d91ce474910a45d807e0218082025809a2ab8e063ad8cee1158e620bb4087022806200e84927db91ce82f910a0c980b2055873e1ab8de21418326010808a14a81ea80683aa3168de2130810a02481aa000800501fc03a018808a1249f6e473910a4728c860c980b20558de2010807e1ab852a2b18e6281783963c1938e09684c21f380021c4407f00e806202284927db91ce44283263a5a0ea020407b0cb8529018c1f6018406b1be801d019ce6239a825a0008b520df826d018c02e17283262a9803e2cb803a01889662d7911644280f2274a0e6020406300e85ca2cb803e0c9806296280f1017c00201740633a585ca378815619194ee03c80820f4806204189b62b088267f3888e2ffa001018c59a26f89d20f482d6020405f06c801d00fc08a023403b0228296175832208e40330cb83fd002c086002401b2dc8ea62a24017005801a83ba255006c01601e801a304a0ee204401b00580321e282b22894017006801600cc002118401b005880a01e8002116878a9bf9bf621d886a130801a0428271006d06e2ae84fa27d8002045869619f815600680ea00d803215b80624d040331a5815600d84ae4d08996170401b000829a044803217d401701e800b3069bf60c7a255000c00a00584d21ae801600084d2305a269005c00a050801601781f201440170058066000834211b83ea01a8ee634e805e0b2877a5db8391005c01638d8051005c0020d0803a00f89e29c7805d002c01a134806633480160029d7e2fd800202a8341002c01a134800a00fc8f201a803a078400b00684d2351806600e83fe000834200285c605f80160568465006c03e006801600e80023b6811a8998d2203c836230384ce100401b0068016913849e12080023039d7e7fe82ca017c03a03c403f00f8016141403f005800204680d5006c03e1344017000801689a801618e84d1005c03a0ff8002005805238b8e36019834200286ee04b40170058d3a00e801a38d805e895a0ee130405f00783fe224807e16d84b205b8275006c36200080ce197801600684fa00080a20f08ee6563401b0d88002033865e13e801634b8d3a00e83fe0e985a2006809e224805e065820e20a876a8ea8c5610586a2059409f005803a0ff8082055832616b80ca1dc40170d88d2e00e83fe0008e2e38c809e0e980a6005801a033865e03686221058746154846a1078da206b40db00080d73b98365033cbaa39e84a1027cd1638b8c8e0d1407f224808201f809e0689c15027c84a2159c1101fc8920209eca706884e7af40774618525018c0968b380d100ec03a01f803f000863a89a403b01f806201d803a27489be0498c0e00b80ce0709a2a027403b01d806201f8c0e000803e276805e75fa44e3b88cce1278b1a0b28c0e00e802e027c6ae0e9403f01d806201f8c0e0209fde00f84fa0288e3600da44e00b85ce033858e007849a0aa8852027403f01f8c0e00f8b760288e3675fa44e2778cce06380f61e181c1028c00202884961054077018807e303803e000822208684a601d878604280ce1278416120802e3c6818e05c85d200882fe00382ad027cc0e9139d7e0ad82f5018de5201f8c0e027841600b8f1e83b80ce0888e3601887c2168827e0c140cf0408785027c07e050822230381c2171817e3b9800218e83664d3850501fc00201a83ea134806612583d60148066134806a00083ea125802e01fa16e0768d3a38d808211e81ba048407f01984d200b806a0fa8002125803601f80ce01483261418dc202740cf01984d2334810607e80ab0c0812d027c4d2020a5c231a83d901fc222048a55e04181bd016c08a0ed40032d48002037807e0438aea00a896612f821a016803501fc0de2d38b52)) (q (ReplayFast.packedGroup 6 0x8b3a022a0e244590ca070806e031804e01781562188545006c8c60548019003c00e00640130c68011003c006010800e07740170198015002c00a0228021000c00a0228002008c57a011401f07d85c9000c002006c0060c9822a004c3d6172400302280420008abe0c88489000c0420c8842a27d80420778b4a2bd808a0c885660cf8006000877e0fd8012862803e01240131df8ef22bd80323c58405000c0060038b4a0048002007804e0dd81ed004c00600383f200a84ee004826206782420b682c5003c01a00b4007001808a1468025002c33601e807600280020fc8761002c0760c980220cb80720028036144800e31a8129002c07601e832e01c83161728022096805637880fe04783e601a8246014800a0fc816901ac38e10c806901cc07a0c585ca008807101dc32e0c585ca01e82a201582b901cc4ea0848dae01d40230c585ca0088079005c01601c400300081fd01ec00616e407701580761e4a1e900fc03e07040771e480560c3407308883fd01bc21a0ff401700583fd003c00e0ff40670fe83fd018c9d60ff405f26f83fd016c1920ff405706283fd00fc1820ff403303883fd00bc0021bf402700185cd008c0021b0401b000837d005c9d2020400f0428081002c47e13f400700290ee001400b0d48007006808a0058006005804203c40070c9805607d802e3a580162cb8042003800a00180321088d8e9b885360938081005c1f600b800a00184f2022855e17280220b7873e00591ce474910a4168026055862e0ff832689b80c202040271ab8005008c1f617297660014017361a719003c01a00d400b00680360038082008800a07d800667181562b084f2022802e0eb80160e08032675821200080f21c5808d005c00667181560eb808a03e84920878e9a1cf83fe16580260058325009c9b60098d6e164401700199c6055808a03e821e0ff859612480420eb8b6e2b084f2135814e00f80166949cb5005d65a005a2fd00fc156165873e0eb84f2022825a0848fc214e89f602e9e2d008c00600380820088a1607d976600f402f02285d608e4023006807201b8039003c00e20e8022022802e10f404f04083fd00bc00e00b883a008801a00ec08a06d80f100bc83a008808a09440230228022124400f0028f4e0068466003800603e821e0ff832602285d600184f21ab80ad003c83a07d85ca2a8800e07780021c580f1003c23a1cf8e9a172808a1598f4e13c83820068466001825a0f7808e03c896622c81d6368805e06c80be040835e0eb8155002c07201b83220f44007001802e006808a124817a130400700b801a0228b663d3846600285d614980fa01b827a3a6873e0d283fe0638006096800204583262ad800e4738f623d68d6e2b5a46645e8c5a0af400f0068f4e119800204589ca06384f282fa712055813220d828e160400700b808a0d283fe3d385d61cf8e9a149827a3b3a25e0db91ca4738156709910a3fea0be00183260a78ab62b1a01a19a83aa3988c5a17981a5001cb463bf800679a8f121358cee00384d1002c02e022852600b80420a58d860068f4e119802e3a6873e3d891ce474910a82f90de9c4815600e825a00081160c9832e2b1a01a07a83fe3988c5a0ea82ee05184d689d8082607810a002812d00ec02e0068f4e1198efe1cf8d863a68f6247490de00e808289d898213583fe00381ee11d403b00b801a3d3846600e8ece1cf8d863a68f62473a0be9c481564729c2613c804e135833279a869e0ff404f8f584c100ecd860c9818654140331cf873a108401b00e84f201880fa010832601f8022006803201680c2013405b0228e62019a05e14e404f010808a14a83260088ac64638c862fa853a3ffa05e189840d00cc4c20ff85a6006806201f80220c980420228b7637884f20a18ac20b287823bca3de1ab85760978c6e78b9e2a69a84ea30fa056286a2f5009c15e0589f8601b401b018807e022801a00c8085006c01a018807e008803a13c802601387829d2404f35b9172442916e434916a435808a1358b420c9804201c80d2229a04228d8a3a993815602180220429172442a01a31682ca1e08ef28f781a9009c01a45a90d601884d601f8022010924601c80d235ea35605798e5006c06201f80220138d6e35e806e49180620138d7a01b8d6e01f80fa01684c20088de200684ea63c401b0a19b9227d8aba209801a000974e2d3802682d8f6e158405b02280620ff85a637883b60138326010807601e805a115407b08d8e1101dc3fe010808a01e405b0ff8062010808a01e8de633b808a018804214e84d60ff814e1698d6e01f802235e806e2d0803a0c98e962dd82862b08076016801609540770a1802220980fa2dd8de201d89627df8b022c482a608c831101dc0222b082862098b7601d8a8a280854206640773788ea601d86ae286407710e82ee3dba1a9016cde633b8eda2098d6e13c88961f3940639882ee8998ae62ba8a8a2588f6e02d837214b9cbd013c08a0188de201383fe) (ReplayFast.packedGroup 2 0x680120168056057800e09680022ce808a08a85ca151a47244391124358c867098ada24c4013001833e004401b00183d6007808a003825a0008b3a010832200884423b3801a00da0e24448c86709a0fa0c9401b0cf808a006833a018806d008c33e0c88042022801a0ce803a0028042))))) (ReplayFast.packedGroup 1 0xc9800608a83d6000800a02285ca023833e00540030c98006))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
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
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  intro h14 h16 h64 h70 h78 h88 h90 h92 h93 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28395 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1001,(zp true [7,19,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1778,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z184,(zb 42 4 (by decide)),Z184,Z184⟩,⟨Z1152,(zp true [11,22,38] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1983,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1983,Z1983⟩,⟨Z2750,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z372,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),Z372,Z372⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(zp false [17,29,39] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R Z772 u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 (R u90 Z1546 90) 93),(zp true [19,38,62] [] 0 0 (by decide)),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3176,(zp false [29,33,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 20 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1038 u88 88),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1841,(zp true [31,37,38] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 51 4 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1174,(zp true [11,31,35] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z2025,(zp false [3,30] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2776,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z472 14),(zp true [11,41] [16] 1 0 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u90 Z1351 90),(zp true [14,31,55] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2889 u88 88),(zp false [18,30,54] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1591,(zp true [21,31,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 (R u14 Z2338 14) 45),(zp false [29,54] [40] 1 0 (by decide)),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3208,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1097,(zp true [11,14,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1882,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z1882,Z1882⟩,⟨Z2653,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z332,(zb 57 4 (by decide)),Z332,Z332⟩,⟨Z1202,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1202,Z1202⟩,⟨Z2056,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨Z2805,(zp false [9,18,30] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1395 92),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2990 90),(zp false [20,29,57] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z906,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z906,Z906⟩,⟨(R u93 Z1614 93),(zp true [21,55,62] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.1.2.1,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 33 4 (by decide)),Z139,Z139⟩,⟨Z1113,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨Z1939,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 62 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1218,(zp true [11,55,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2081,(zp false [6,51] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2831,(zp false [17,18,30] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1503 93),(zp true [19,31,37] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3076 u28 28),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z969,(zp true [7,11,55] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1011 u28 28),(zp true [7,22,31] [] 0 0 (by decide)),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1782,Z1782⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z188,(zb 47 1 (by decide)),Z188,Z188⟩,⟨Z1156,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨(R Z1992 u70 70),(zp false [20] [40,46] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2760,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2760,Z2760⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [11,14] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [14,22,41] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2178,(zp false [17,20] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z776,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z776,Z776⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3182 u64 64),(zp false [29,39,53] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1065,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1065,Z1065⟩,⟨Z1853,(zp true [31,37,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z263,(zb 53 2 (by decide)),Z263,Z263⟩,⟨Z1188,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨Z2043,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z2780,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z2780,Z2780⟩⟩,⟨⟨Z489,(zp true [11,55] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1360,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(zp false [17,54] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u93 Z1601 93),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3229,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3229,Z3229⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1101,(zp true [11,14,55] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1886,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨Z2664,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z336,(zb 59 2 (by decide)),Z336,Z336⟩,⟨Z1206,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1206,Z1206⟩,⟨Z2062,(R (zp false [5,54] [40] 1 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨Z2815,(zp false [9,20,29] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,55] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [19,22,31] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z921,(zp true [61,62] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1618,(zp true [22,31,35] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u49 Z2505 49),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 37 1 (by decide)),Z162,Z162⟩,⟨Z1128,(zp true [11,19,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1959,(zp true [38,41,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z359,(zb 62 3 (by decide)),Z359,Z359⟩,⟨Z1223,(zp true [14,19,22] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2088,(zp false [9,18] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2836,(zp false [17,20,29] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [22,61] [32] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1510 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z983,(zp true [7,14,19] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1742,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1742,Z1742⟩,⟨bk49.1.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1019,(zp true [7,31,35] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨bk43.1.1.2.2.1.1,(zp true [31,35,37] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(m.conC 10 (by decide)),Z192,Z192⟩,⟨Z1161,(zp true [11,26,37] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1996,(zp false [3,17] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2768,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [11,22] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1342 90),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2203,(zp false [17,24] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2871,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u90 Z1563 90),(zp true [19,55,62] [] 0 0 (by decide)),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,30] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3196,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 23 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1072,(zp true [7,55,61] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1862,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨Z2637,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2637,Z2637⟩⟩,⟨⟨Z310,(zb 54 1 (by decide)),Z310,Z310⟩,⟨Z1192,(zp true [11,31,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2048,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨Z2784,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,22] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1381 u28 28),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.2.1.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2946,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1606,(zp true [21,37,55] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [30,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1105,(zp true [11,19,21] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1890,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1890,Z1890⟩,⟨(R Z2675 u124 124),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z344,(zb 59 5 (by decide)),Z344,Z344⟩,⟨Z1210,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1210,Z1210⟩,⟨Z2066,(zp false [6,17] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2819,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z565,(zp true [14,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u92 Z1445 92),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 Z927 90),(zp true [7,11,22] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1628 16),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩⟩,⟨⟨⟨Z172,(zb 39 4 (by decide)),Z172,Z172⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1966,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,14] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1227,(zp true [14,19,37] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨(R Z2099 u112 112),(zp false [9,24] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2840,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(zp true [26,62] [32] 0 1 (by decide)),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1516 93),(zp true [19,35,55] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z988,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z988,Z988⟩,⟨Z1768,(zp true [26,31,38] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u92 Z1029 92),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1167,(zp true [11,26,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2018,(zp false [3,20] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2772,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨Z455,(zp true [11,31] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u92 (R u90 Z1346 90) 92),(zp true [14,31,37] [] 0 0 (by decide)),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2878,(zp false [18,29,30] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1581,(zp true [21,26,31] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.2.1.2.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3202,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u93 Z1083 93),(zp true [11,14,22] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1875,(zp true [31,41,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2647,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z328,(zb 55 2 (by decide)),Z328,Z328⟩,⟨(R Z1196 u88 88),(zp true [11,35,61] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨Z2795,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2795,Z2795⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.1.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2971 u26 26),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z883,Z883⟩,⟨(R u93 Z1610 93),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [33,57] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1109,(zp true [11,19,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2679 u124 124),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z349,(zb 61 1 (by decide)),Z349,Z349⟩,⟨Z1214,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1214,Z1214⟩,⟨Z2075,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2075,Z2075⟩,⟨Z2823,(zp false [9,30,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u92 Z605 92),(zp true [21,31] [16] 1 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1456 92),(zp true [19,26,38] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3047 u124 124),(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z957,(zp true [7,11,37] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u92 Z1658 92),(zp true [22,31,62] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 41 5 (by decide)),Z178,Z178⟩,⟨Z1148,(zp true [11,21,61] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1972,(zp true [41,55,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2737,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,31] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1279 u26 26) u29 29),(zp true [14,19,55] [] 0 0 (by decide)),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2850,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,37] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u14 Z1533 14),(zp true [19,37,55] [] 0 0 (by decide)),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [24,29,53] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z993,(zp true [7,19,31] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1774,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 14 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1002,(zp true [7,21,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1779,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z185,(zb 44 1 (by decide)),Z185,Z185⟩,⟨Z1153,(zp true [11,22,41] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1986,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1986,Z1986⟩,⟨Z2754,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1293 93),(zp true [14,21,61] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z2175,Z2175⟩,⟨(R Z2861 u64 64),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1547 93),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3179 u64 64),(zp false [29,33,53] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1042,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1847,(zp true [31,37,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u14 Z255 14),(zb 51 5 (by decide)),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1185,(zp true [11,31,37] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2026,(zp false [3,51] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2777,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z477 14),(zp true [11,41] [32] 0 1 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u90 Z1352 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2890 u88 88),(zp false [18,30,57] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [35,61] [32] 0 1 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1592,(zp true [21,31,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [29,57] [40] 1 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3209,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1098,(zp true [11,14,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1883,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1883,Z1883⟩,⟨Z2654,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2654,Z2654⟩⟩,⟨⟨Z333,(m.conC 2 (by decide)),Z333,Z333⟩,⟨Z1203,(zp true [11,37,55] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2057,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2057,Z2057⟩,⟨Z2807,(zp false [9,18,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1403,(zp true [19,21,31] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,51] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u90 Z2991 90),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1615,(zp true [22,26,31] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.1.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 35 1 (by decide)),Z141,Z141⟩,⟨Z1114,(zp true [11,19,55] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1943,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z356,(m.conC 6 (by decide)),Z356,Z356⟩,⟨Z1219,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1219,Z1219⟩,⟨Z2082,(zp false [6,54] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2833,(zp false [17,18,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1506 93),(zp true [19,31,38] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z971,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z971,Z971⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1014 u28 28),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z189,(zb 47 2 (by decide)),Z189,Z189⟩,⟨Z1157,(zp true [11,22,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R Z1993 u70 70),(zp false [29] [40,46] 1 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2762,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2762,Z2762⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [11,19] [16] 1 0 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2179,(zp false [17,20] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨Z2867,(zp false [17,39,51] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [31,55] [16] 1 0 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1554 93),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk109.2.1.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3184 u64 64),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 21 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1067 u29 29),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1856,(zp true [31,38,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2626,(zp false [3,39,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z267 14),(zb 53 4 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1189,(zp true [11,31,55] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2044,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z2781,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1371,(zp true [14,35,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [37,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u93 Z1602 93),(zp true [21,31,61] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 29 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1102,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z1887,(zp true [31,55,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2666,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2666,Z2666⟩⟩,⟨⟨Z340,(m.conC 8 (by decide)),Z340,Z340⟩,⟨Z1207,(zp true [11,38,55] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2063,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨Z2816,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp true [19,22,37] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z923 90),(zp true [7,11,14] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1623,(zp true [22,31,37] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.1.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 38 0 (by decide)),Z164,Z164⟩,⟨Z1130,(zp true [11,21,22] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1962,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z360,(zb 62 4 (by decide)),Z360,Z360⟩,⟨Z1224,(zp true [14,19,26] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2091,(zp false [9,20] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2837,(zp false [17,20,53] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u93 Z1513 93),(zp true [19,31,62] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z984,(zp true [7,14,22] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1754,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1023 92),(zp true [7,31,37] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z193,(zb 48 0 (by decide)),Z193,Z193⟩,⟨Z1164,(zp true [11,26,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2006,(zp false [3,17] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2769,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),Z2769,Z2769⟩⟩,⟨⟨Z406,(zp true [11,26] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R u90 Z1343 90),(zp true [14,26,55] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2204,(zp false [17,29] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2872,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),(zp true [31,61] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1572,(zp true [21,22,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3198,(zp false [29,53,54] [] 0 0 (by decide)),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 23 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u93 Z1076 93),(zp true [7,55,62] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(zp true [31,38,61] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2639,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z320,(m.conC 3 (by decide)),Z320,Z320⟩,⟨Z1193,(zp true [11,35,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2049,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z2785,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u90 Z505 90),(zp true [14,31] [16] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1382 u28 28),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2949,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1607,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1106,(zp true [11,19,22] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk45.1.1.2.2.1,(zp true [31,61,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2676 u124 124),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z346,(m.conC 0 (by decide)),Z346,Z346⟩,⟨Z1211,(zp true [11,41,55] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2067,(zp false [6,17] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2820,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z576 16),(zp true [19,22] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp true [19,22,55] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z932,(zp true [7,11,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u16 Z1633 16),(zp true [22,31,55] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨Z173,(zb 41 0 (by decide)),Z173,Z173⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1967,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z365,(zp true [7,19] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1254,(zp true [14,19,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2100 u112 112),(zp false [9,29] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2841,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u14 Z687 14) 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨(R u93 Z1517 93),(zp true [19,37,38] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z989,(zp true [7,14,55] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1770,(zp true [26,31,41] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [7,31,55] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1168,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z2020,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2020,Z2020⟩,⟨Z2773,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2773,Z2773⟩⟩,⟨⟨Z459,(zp true [11,37] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [14,31,38] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,33] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2880,(zp false [18,29,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1582,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk45.2.1.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3205,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1091,(zp true [11,14,26] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1876,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨Z2648,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z329,(zb 55 3 (by decide)),Z329,Z329⟩,⟨(R Z1197 u88 88),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨Z2796,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2796,Z2796⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1388 92),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2978,(zp false [20,29,51] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z899,(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),Z899,Z899⟩,⟨(R u93 Z1611 93),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1110,(zp true [11,19,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2680 u124 124),(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z352,(m.conC 7 (by decide)),Z352,Z352⟩,⟨Z1215,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1215,Z1215⟩,⟨Z2076,(zp false [6,29] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2827,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u92 Z611 92),(zp true [21,31] [32] 0 1 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk43.2.2.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3073 u64 64),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z958,(zp true [7,11,38] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u92 Z1664 92),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z179,(zb 42 0 (by decide)),Z179,Z179⟩,⟨Z1149,(zp true [11,21,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1975,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z1975,Z1975⟩,⟨Z2746,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z369,(zp true [7,31] [32] 0 0 (by decide)),Z369,Z369⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2852,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z750,(zp true [31,38] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R u14 Z1535 14),(zp true [19,38,41] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk109.2.1.1.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [29,30,53] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z995,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z995,Z995⟩,⟨Z1775,(zp true [26,31,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 14 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1005,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1780,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk113.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z186,(m.conC 4 (by decide)),Z186,Z186⟩,⟨Z1154,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1154,Z1154⟩,⟨Z1990,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨Z2756,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2756,Z2756⟩⟩,⟨⟨Z386,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z386,Z386⟩,⟨(R u92 (R u90 Z1334 90) 92),(zp true [14,22,26] [] 0 0 (by decide)),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨Z2176,(zp false [17,18] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1549 93),(zp true [19,41,55] [] 0 0 (by decide)),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3180 u64 64),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u29 29),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1849,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u14 Z261 14),(zb 53 0 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1186,(zp true [11,31,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2032,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z2032,Z2032⟩,⟨Z2778,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1353 90),(zp true [14,31,61] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z2891 u88 88),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1599 93),(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3210,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 26 2 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1099,(zp true [11,14,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1884,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z1884,Z1884⟩,⟨Z2660,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2660,Z2660⟩⟩,⟨⟨Z334,(zb 59 0 (by decide)),Z334,Z334⟩,⟨Z1204,(zp true [11,37,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2060,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨Z2810,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1404,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨(R u107 Z2241 107),(zp false [18,51] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [55,61] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1616,(zp true [22,26,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.1.2.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 35 2 (by decide)),Z160,Z160⟩,⟨Z1115,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1955,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z357,(zb 62 1 (by decide)),Z357,Z357⟩,⟨Z1220,(zp true [11,61,62] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2085,(zp false [9,17] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨Z2834,(zp false [17,18,51] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R (R Z3078 u28 28) u64 64),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z979,(zp true [7,11,61] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u113 Z2521 113),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u92 Z1017 92),(zp true [7,26,31] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 47 3 (by decide)),Z190,Z190⟩,⟨Z1158,(zp true [11,22,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R Z1994 u70 70),(zp false [3,6] [46] 0 1 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2763,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [11,19] [32] 0 1 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u90 Z1338 90),(zp true [14,22,61] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2201,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2201,Z2201⟩,⟨Z2868,(zp false [18,20,30] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u90 Z1558 90),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2328 109),(zp false [24,30] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3186,(zp false [29,51,53] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 22 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u93 Z1070 93),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨Z2628,(zp false [3,39,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z270,(zb 53 5 (by decide)),Z270,Z270⟩,⟨Z1190,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨Z2046,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2046,Z2046⟩,⟨Z2782,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u90 Z499 90),(zp true [11,62] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1377,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1377,Z1377⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1603,(zp true [21,31,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨Z2382,(zp false [30,51] [46] 0 1 (by decide)),Z2382,Z2382⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 29 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1103,(zp true [11,14,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1888,(zp true [31,55,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2667,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z341,(zb 59 3 (by decide)),Z341,Z341⟩,⟨Z1208,(zp true [11,38,61] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2064,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z2064,Z2064⟩,⟨Z2817,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,61] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [19,22,38] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z924 90),(zp true [7,11,19] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1625,(zp true [22,31,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z166,(zb 38 2 (by decide)),Z166,Z166⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [11,21,26] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1964,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 62 5 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1225,(zp true [14,19,31] [] 0 0 (by decide)),Z1225,Z1225⟩,⟨Z2094,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2094,Z2094⟩,⟨Z2838,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2838,Z2838⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [26,31] [32] 0 1 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1514 93),(zp true [19,35,37] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z985,(zp true [7,14,31] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1755,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk49.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u92 Z1024 92),(zp true [7,31,38] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1165,(zp true [11,26,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2015,(zp false [3,18] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨Z2770,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u92 (R u90 Z1344 90) 92),(zp true [14,26,61] [] 0 0 (by decide)),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨Z2205,(zp false [17,29] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2874,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z787 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1577,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨bk45.2.2.1.1.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3199,(zp false [29,53,57] [] 0 0 (by decide)),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 23 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u93 Z1077 93),(zp true [11,14,19] [] 0 0 (by decide)),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(zp true [31,38,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2645,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2645,Z2645⟩⟩,⟨⟨Z321,(zb 55 0 (by decide)),Z321,Z321⟩,⟨Z1194,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1194,Z1194⟩,⟨Z2050,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z2050,Z2050⟩,⟨Z2786,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,31] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1383 u28 28),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2958,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [41,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1608,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1107,(zp true [11,19,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2677,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z347,(m.conC 1 (by decide)),Z347,Z347⟩,⟨Z1212,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2069,(zp false [6,18] [46] 0 1 (by decide)),Z2069,Z2069⟩,⟨Z2821,(zp false [9,29,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z936,(zp true [7,11,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u16 Z1639 16),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨Z174,(zb 41 1 (by decide)),Z174,Z174⟩,⟨(R Z1146 u70 70),(zp true [11,21,55] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1969,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨Z2731,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z366,(zp true [7,22] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R (R Z1276 u26 26) u29 29),(zp true [14,19,41] [] 0 0 (by decide)),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2101 u112 112),(zp false [9,30] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u14 Z688 14),(zp true [31,35] [32] 0 1 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1518 93),(zp true [19,37,41] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z990,(zp true [7,19,22] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1771,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 19 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1031,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1031,Z1031⟩,⟨Z1837,(zp true [31,35,61] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1172,(zp true [11,26,61] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2021,(zp false [3,29] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2774,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z460 14),(zp true [11,38] [16] 1 0 (by decide)),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [14,31,41] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2883,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1589,(zp true [21,31,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3206,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1095,(zp true [11,14,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1879,(zp true [31,41,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2650,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),Z2650,Z2650⟩⟩,⟨⟨Z330,(m.conC 9 (by decide)),Z330,Z330⟩,⟨(R Z1198 u88 88),(zp true [11,37,38] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z2054,Z2054⟩,⟨Z2797,(zp false [9,17,29] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1391 92),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2979 90),(zp false [20,29,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u93 Z1612 93),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R Z2456 u64 64),(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1111,(zp true [11,19,38] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.1.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z353,(zb 61 2 (by decide)),Z353,Z353⟩,⟨Z1216,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z1216,Z1216⟩,⟨Z2078,(zp false [6,29] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2828,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z613 u80 80),(zp true [22,31] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),(zp true [19,26,62] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z3074 u28 28) u64 64),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z959,(zp true [7,11,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨Z180,(zb 42 1 (by decide)),Z180,Z180⟩,⟨Z1150,(zp true [11,22,26] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1980,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1980,Z1980⟩,⟨Z2748,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,31] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u90 Z1283 90),(zp true [14,19,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2853,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z761,(zp true [31,38] [32] 0 1 (by decide)),Z761,Z761⟩,⟨(R u14 Z1539 14),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z996,(zp true [7,19,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1776,(zp true [26,35,37] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1008,(zp true [7,21,55] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1781,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z187,(zb 47 0 (by decide)),Z187,Z187⟩,⟨Z1155,(zp true [11,22,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1991 u70 70),(zp false [18] [40,46] 0 1 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [11,14] [16] 1 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2177,(zp false [17,18] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2865 u64 64),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3181 u64 64),(zp false [29,39,51] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1064 u29 29),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1850,(zp true [31,37,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u14 Z262 14),(zb 53 1 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1187,(zp true [11,31,41] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2038,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2038,Z2038⟩,⟨Z2779,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1358 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,54] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2892 u88 88),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1600 93),(zp true [21,31,55] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3211,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,(zb 26 3 (by decide)),Z88,Z88⟩,⟨Z1100,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1100,Z1100⟩,⟨Z1885,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨Z2661,(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z335,(zb 59 1 (by decide)),Z335,Z335⟩,⟨Z1205,(zp true [11,38,41] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2061,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2061,Z2061⟩,⟨Z2813,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2813,Z2813⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1412,(zp true [19,22,26] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2242,(zp false [18,53] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [55,62] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1617,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1617,Z1617⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 35 3 (by decide)),Z161,Z161⟩,⟨Z1119,(zp true [11,19,61] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1956,(zp true [38,41,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 62 2 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1222,(zp true [14,19,21] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2087,(zp false [9,18] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2835,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [22,55] [32] 0 1 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),(zp true [19,31,55] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk45.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z980,(zp true [7,11,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1731,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1018,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨bk43.1.1.2.2.1.2,(zp true [26,61,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2575,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z191,(zb 47 4 (by decide)),Z191,Z191⟩,⟨Z1160,(zp true [11,26,31] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1995 u70 70),(zp false [3,9] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2764,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2764,Z2764⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,21] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u90 Z1341 90),(zp true [14,26,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2202,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2202,Z2202⟩,⟨Z2869,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1560,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1560,Z1560⟩,⟨Z2329,(zp false [29,30] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3195,(zp false [29,51,54] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1071,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1071,Z1071⟩,⟨Z1861,(zp true [31,38,55] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨Z2633,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2633,Z2633⟩⟩,⟨⟨Z300,(zb 54 0 (by decide)),Z300,Z300⟩,⟨Z1191,(zp true [11,31,61] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2047,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨Z2783,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z500,(zp true [14,19] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1378,(zp true [14,37,41] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2942,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1605,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [30,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1104,(zp true [11,14,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1889,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨Z2673,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z343,(zb 59 4 (by decide)),Z343,Z343⟩,⟨Z1209,(zp true [11,38,62] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2065,(zp false [6,9] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2818,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z559,(zp true [14,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u92 Z1444 92),(zp true [19,22,41] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.2.1.2.1.1,(zp false [18,57] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z926 90),(zp true [7,11,21] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1627,(zp true [22,31,41] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨Z167,(zb 38 3 (by decide)),Z167,Z167⟩,⟨(R Z1143 u88 88),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z363,(zp true [7,11] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1226,(zp true [14,19,35] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨(R Z2096 u112 112),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u93 Z1515 93),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2312 45),(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.1.2.1,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z986,(zp true [7,14,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1756,(zp true [26,31,35] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1025,(zp true [7,31,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1166,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z2017,(zp false [3,18] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2771,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2771,Z2771⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R u92 (R u90 Z1345 90) 92),(zp true [14,31,35] [] 0 0 (by decide)),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨Z2206,(zp false [17,30] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2877,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [31,62] [16] 1 0 (by decide)),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1579,(zp true [21,22,55] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp false [29,39] [40] 1 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3201,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u93 Z1082 93),(zp true [11,14,21] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨Z2646,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z323,(zb 55 1 (by decide)),Z323,Z323⟩,⟨(R Z1195 u88 88),(zp true [11,35,55] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),Z2051,Z2051⟩,⟨Z2787,(zp false [6,29,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z512,(zp true [14,31] [32] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1384 u28 28),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2960,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [41,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u93 Z1609 93),(zp true [21,41,55] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 11 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1108,(zp true [11,19,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2678 u124 124),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z348,(zb 61 0 (by decide)),Z348,Z348⟩,⟨Z1213,(zp true [11,41,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2074,(zp false [6,20] [40] 1 0 (by decide)),Z2074,Z2074⟩,⟨Z2822,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp true [19,22,62] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z941,(zp true [7,11,35] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R (R Z1647 u28 28) u64 64),(zp true [22,31,61] [] 0 0 (by decide)),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨Z176,(zb 41 4 (by decide)),Z176,Z176⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1970,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨Z2734,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,31] [16] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1278 u26 26),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2102,(zp false [9,33] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2847,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z724,(zp true [31,37] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1519,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk109.2.1.1.1.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z992,(zp true [7,19,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1772,(zp true [26,31,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u92 Z1035 92),(zp true [7,31,61] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1840,(zp true [31,35,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1173,(zp true [11,26,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2022,(zp false [3,29] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2775,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z466 14),(zp true [11,38] [32] 0 1 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk43.2.1.1.1.1,(zp false [17,51] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2888 u88 88),(zp false [18,30,53] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1590,(zp true [21,31,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.2.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3207,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1096,(zp true [11,14,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1880,(zp true [31,41,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2651,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z331,(zb 57 3 (by decide)),Z331,Z331⟩,⟨(R Z1199 u88 88),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z2055,Z2055⟩,⟨Z2802,(zp false [9,18,29] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2989,(zp false [20,29,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u93 Z1613 93),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1112,(zp true [11,19,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z354,(zb 61 4 (by decide)),Z354,Z354⟩,⟨Z1217,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1217,Z1217⟩,⟨Z2079,(zp false [6,30] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2830,(zp false [17,18,29] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [22,31] [32] 0 1 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1497 93),(zp true [19,31,35] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk107.2.1.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z3075 u28 28) u64 64),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z960,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z960,Z960⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,38,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 42 2 (by decide)),Z182,Z182⟩,⟨Z1151,(zp true [11,22,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1981,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨Z2749,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 (R u90 Z1286 90) 93),(zp true [14,21,31] [] 0 0 (by decide)),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2856,(zp false [17,29,30] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z764,(zp true [31,41] [16] 1 0 (by decide)),Z764,Z764⟩,⟨(R (R Z1541 u26 26) u29 29),(zp true [19,38,55] [] 0 0 (by decide)),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3158,(zp false [29,33,39] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z999,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨Z1777,(zp true [26,37,38] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 11 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
