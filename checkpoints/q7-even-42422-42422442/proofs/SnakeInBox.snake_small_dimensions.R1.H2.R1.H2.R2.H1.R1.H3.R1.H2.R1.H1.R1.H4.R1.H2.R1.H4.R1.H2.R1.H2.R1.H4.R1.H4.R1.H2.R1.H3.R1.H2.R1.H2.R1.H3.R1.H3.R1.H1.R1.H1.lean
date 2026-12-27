import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130307900154029) (lf 8707655913298387664908) (lf 57349)) (node (lf 3959676955) (lf 3383707) (lf 7010609522600271380530) (lf 3959676955)) (node (lf 133603213598867) (lf 94568603549726) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854109071898132620) (lf 950362884863918092) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 79791760605869319544422404) (lf 2056315) (lf 6936741465019331723284) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 8264898028930557345808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064487979) (lf 8265006128515753967656) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762089264516544363790356) (lf 122608297689124) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 96216999387275) (lf 3473693) (lf 855781796473192498) (lf 96216999387275)) (node (lf 24741897609229) (lf 6641584554839210524696) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691405487) (lf 123156980039726) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810587) (lf 1062972120760156228) (lf 1810587) (lf 1810587))) (node (node (lf 12013723795) (lf 3260741) (lf 1098981670956531748) (lf 12013723795)) (node (lf 96218744414351) (lf 927833887449874460) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259986953) (lf 918839885153534016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 8560136001704948105224) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1204359) (lf 909421) (lf 747685508603494414) (lf 1204359)) (node (lf 10551960982613777399830) (lf 13087752250) (lf 8560226103384309628990) (lf 10551960982613777399830)) (node (lf 64324987297813) (lf 102265185058846) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 950362884998135822) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 1138699) (lf 137454792966332) (lf 7674728321559367811092) (lf 1138699)) (node (lf 1384489) (lf 8264961079325340647440) (lf 1384489) (lf 1384489)) (node (lf 105015911211163) (lf 116559507521576) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 1099000915765919782) (lf 974919) (lf 974919))) (node (node (lf 7600842271574514024582) (lf 3211559) (lf 1071961175657136190) (lf 7600842271574514024582)) (node (lf 90673421238059478307602444) (lf 783709906099617816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 35738356260913) (lf 8265042163909842763828) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241755165) (lf 6936615357632695353352) (lf 6241755165) (lf 6241755165))) (node (node (lf 117110136283283) (lf 3457359) (lf 8560081975002093977638) (lf 117110136283283)) (node (lf 26941189365801) (lf 927837185984806940) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595131529) (lf 13422755912) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 6936615359831718608908) (lf 1892455) (lf 1892455)))) (node (node (node (lf 2483200005) (lf 860209) (lf 7674638246268285353998) (lf 2483200005)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 11437512784544503480342) (lf 1008893186003435550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5436448841) (lf 1004407180440879124) (lf 5436448841) (lf 5436448841))) (node (node (lf 42333143932939) (lf 3326211) (lf 130852622024740) (lf 42333143932939)) (node (lf 15637749927) (lf 918813496874467344) (lf 15637749927) (lf 15637749927)) (node (lf 33539064438813) (lf 105564659515436) (lf 33539064438813) (lf 33539064438813)) (node (lf 2023575) (lf 1071979318270083114) (lf 2023575) (lf 2023575))) (node (node (lf 10035389090457605734408) (lf 3162419) (lf 792724797103849508) (lf 10035389090457605734408)) (node (lf 1433647) (lf 7822257240352062128152) (lf 1433647) (lf 1433647)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 936836692550746120) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10268893319) (lf 3375457) (lf 8560081977201117233194) (lf 10268893319)) (node (lf 91880723694654925561987088) (lf 918836583665713180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13758980235) (lf 14228062292) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 1044923083876270092) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 10134560903) (lf 13724918087124272316468) (lf 1044923084413141012) (lf 10134560903)) (node (lf 1368227) (lf 927820693310242832) (lf 1368227) (lf 1368227)) (node (lf 12953510057) (lf 7379508369780556333096) (lf 12953510057) (lf 12953510057)) (node (lf 123709085556881) (lf 127558315409512) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 112711552868493) (lf 3440913) (lf 855777398426681386) (lf 112711552868493)) (node (lf 129204361732267) (lf 837753097467166744) (lf 129204361732267) (lf 129204361732267)) (node (lf 12953559213) (lf 810743598491795502) (lf 12953559213) (lf 12953559213)) (node (lf 15101272217) (lf 1062972119552196658) (lf 15101272217) (lf 15101272217))) (node (node (lf 114910844559501) (lf 3391803) (lf 846773490995822628) (lf 114910844559501)) (node (lf 61026049810447) (lf 1008889887468552216) (lf 61026049810447) (lf 61026049810447)) (node (lf 8412670172895966150788) (lf 7379562422871689527354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885))) (node (node (lf 10268893333) (lf 3482023) (lf 7010564485504485965872) (lf 10268893333)) (node (lf 864788446778294416) (lf 1008922871206674460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306155323595) (lf 1004417075240370184) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 6936723446222775697420) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 90119) (lf 1067481769849749676) (lf 7010609501709550452748) (lf 90119)) (node (lf 12550627475) (lf 1597468) (lf 7674701321951836094524) (lf 12550627475)) (node (lf 8929061900174174208146) (lf 7379508364282998194206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806735) (lf 1004410478438940684) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 84122371432581) (lf 16846315707) (lf 6936768486617095995412) (lf 84122371432581)) (node (lf 100617059377319) (lf 774698308798349328) (lf 100617059377319) (lf 100617059377319)) (node (lf 67624193450035) (lf 7822320299542938452008) (lf 67624193450035) (lf 67624193450035)) (node (lf 134704738771093) (lf 130856849883172) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 113810124972175) (lf 3408159) (lf 1071954578587369522) (lf 113810124972175)) (node (lf 59926403964941) (lf 7822176175558769311768) (lf 59926403964941) (lf 59926403964941)) (node (lf 106115691307167) (lf 7600878312461798129716) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728715) (lf 1071986468652433516) (lf 1728715) (lf 1728715))) (node (node (lf 46731190509587) (lf 3408201) (lf 1062963868517138468) (lf 46731190509587)) (node (lf 131403384971407) (lf 810742494416699420) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8560145008904202862600) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 1597579) (lf 7449944145) (lf 846764700405825550) (lf 1597579)) (node (lf 88521357615247) (lf 12885450816) (lf 8781713156148537688168) (lf 88521357615247)) (node (lf 12685058227) (lf 105563719991326) (lf 12685058227) (lf 12685058227)) (node (lf 8781650092566125265038) (lf 1044957718626762766) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 9597722763) (lf 991297) (lf 8781695095570539806740) (lf 9597722763)) (node (lf 26940786663433) (lf 837748703581650960) (lf 26940786663433) (lf 26940786663433)) (node (lf 7010609527555859234970) (lf 6641611587432091074604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777875) (lf 950362886877184042) (lf 1777875) (lf 1777875))) (node (node (lf 44531361898509) (lf 3457321) (lf 1071964474192019524) (lf 44531361898509)) (node (lf 103915460059277) (lf 7379508360984463310872) (lf 103915460059277) (lf 103915460059277)) (node (lf 1441187619047702576) (lf 112162266251316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 720657313366704136) (lf 14832804045) (lf 14832804045))) (node (node (lf 810731505810817156) (lf 3424597) (lf 7674692302657953431590) (lf 810731505810817156)) (node (lf 35737416622097) (lf 819754091852234780) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668906121) (lf 954875279242330188) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 6493920523659648335884) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 10000343173) (lf 1990771) (lf 8560136005003482988558) (lf 10000343173)) (node (lf 123708011454617) (lf 7379382255796850196496) (lf 123708011454617) (lf 123708011454617)) (node (lf 16577388723) (lf 94569274638376) (lf 16577388723) (lf 16577388723)) (node (lf 5436448785) (lf 116009618112550) (lf 5436448785) (lf 5436448785))) (node (node (lf 42333143965709) (lf 3547567) (lf 801732003874881574) (lf 42333143965709)) (node (lf 128104984289417) (lf 113259361976336) (lf 128104984289417) (lf 128104984289417)) (node (lf 33538661785629) (lf 7600977387255553949740) (lf 33538661785629) (lf 33538661785629)) (node (lf 5973385289) (lf 1004406082808283184) (lf 5973385289) (lf 5973385289))) (node (node (lf 114908697059469) (lf 3309875) (lf 1044926379994693668) (lf 114908697059469)) (node (lf 61026184060971) (lf 864774699392434200) (lf 61026184060971) (lf 61026184060971)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 1098966279136378888) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10671546503) (lf 3162467) (lf 7010564482205951082538) (lf 10671546503)) (node (lf 106114751783081) (lf 102262634922012) (lf 106114751783081) (lf 106114751783081)) (node (lf 8634004080183119200394) (lf 950340894362599432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 765688905285795852) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 11208351879) (lf 16443547861) (lf 765693303332306964) (lf 11208351879)) (node (lf 24741763391493) (lf 6346391609265000529936) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953493657) (lf 6863008542915004121128) (lf 12953493657) (lf 12953493657)) (node (lf 1008921229322190992) (lf 130856850292846) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 7527046280383705464964) (lf 3227925) (lf 1062942981286101034) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 1008889885857382424) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356244535) (lf 102266258800686) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1004410481660166204) (lf 761931) (lf 761931))) (node (node (lf 114910844690577) (lf 3211583) (lf 1044931877552914468) (lf 114910844690577)) (node (lf 61027123585039) (lf 783713199668314140) (lf 61027123585039) (lf 61027123585039)) (node (lf 4899528711) (lf 8265060181606887161914) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 7010528434717234380808) (lf 1990887) (lf 1990887))) (node (node (lf 88520954912905) (lf 3342709) (lf 7674692308155511570480) (lf 88520954912905)) (node (lf 32439284424723) (lf 15033171996) (lf 32439284424723) (lf 32439284424723)) (node (lf 130305886871693) (lf 1071979315988381704) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 7010528436916257636364) (lf 16846282987) (lf 16846282987))))) (node (node (node (node (lf 548883) (lf 131407143362735) (lf 8781496932788888633356) (lf 548883)) (node (lf 10478020865789331144716) (lf 13087604776) (lf 8560172059089269456956) (lf 10478020865789331144716)) (node (lf 33538661834773) (lf 98966650126366) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 1071979316256817164) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 110512261177481) (lf 16846266557) (lf 8781442893991406600212) (lf 110512261177481)) (node (lf 100617059360903) (lf 8264925050528321617936) (lf 100617059360903) (lf 100617059360903)) (node (lf 105016045559979) (lf 8265060171711282511912) (lf 105016045559979) (lf 105016045559979)) (node (lf 8117540287063797563540) (lf 1004396186532397094) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 96217938911367) (lf 3522847) (lf 936852087324147772) (lf 96217938911367)) (node (lf 33538393350157) (lf 7379472332187444281368) (lf 33538393350157) (lf 33538393350157)) (node (lf 105015642808479) (lf 7084387492795500675124) (lf 105015642808479) (lf 105015642808479)) (node (lf 1663131) (lf 6936606350433440595976) (lf 1663131) (lf 1663131))) (node (node (lf 46731190509573) (lf 3375437) (lf 6494019617145101828134) (lf 46731190509573)) (node (lf 131404458745999) (lf 927836086473162780) (lf 131404458745999) (lf 131404458745999)) (node (lf 99135754527527676485861384) (lf 8265060189303468556360) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 1089541) (lf 7449747505) (lf 1098966279539032078) (lf 1089541)) (node (lf 8191210140627843104918) (lf 13691805772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058197) (lf 8265060166213724373022) (lf 12685058197) (lf 12685058197)) (node (lf 53331750412365) (lf 122606285127700) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 10403045515) (lf 3187075) (lf 96767761055780) (lf 10403045515)) (node (lf 57727649128485) (lf 7527172381168909221904) (lf 57727649128485) (lf 57727649128485)) (node (lf 9224218816401005428890) (lf 98967589650476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777815) (lf 950367284923760682) (lf 1777815) (lf 1777815))) (node (node (lf 26939175837705) (lf 3260715) (lf 1071971071261786192) (lf 26939175837705)) (node (lf 130304812916909) (lf 810731503863889944) (lf 130304812916909) (lf 130304812916909)) (node (lf 12953575585) (lf 116560312827956) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 8559955857719852957704) (lf 778319) (lf 778319))) (node (node (lf 954862087049461892) (lf 3359063) (lf 9002866883166711824422) (lf 954862087049461892)) (node (lf 26941055115281) (lf 1008905279020367900) (lf 26941055115281) (lf 26941055115281)) (node (lf 8560262138234951729288) (lf 13691191372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 9002677717688710758412) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 13221666949) (lf 16846348531) (lf 87970862628884) (lf 13221666949)) (node (lf 1008911880453079192) (lf 83572547584016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12282290327) (lf 7379481348182792060968) (lf 12282290327) (lf 12282290327)) (node (lf 114912858317001) (lf 116010289201200) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 81000834017446539126980612) (lf 3244301) (lf 936839992696242214) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 123154966773776) (lf 32438747504683) (lf 32438747504683)) (node (lf 11658630518499183001628) (lf 113261241024556) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510288921) (lf 1004410480854859824) (lf 6510288921) (lf 6510288921))) (node (node (lf 97317584773263) (lf 3522869) (lf 846770192460890148) (lf 97317584773263)) (node (lf 34637904994319) (lf 900803496411463704) (lf 34637904994319) (lf 34637904994319)) (node (lf 125908377215173) (lf 927841586850152502) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 846751500763168776) (lf 942181) (lf 942181))) (node (node (lf 1253401) (lf 3342691) (lf 8560136020396645777450) (lf 1253401)) (node (lf 97318390276241) (lf 109959216431132) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928820162573) (lf 950352988990685192) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 855760899175383052) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 7305658333200028598407) (lf 8121147447) (lf 855765297221894164) (lf 7305658333200028598407)) (node (lf 88253503491431971867082756) (lf 6346436645261274316816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565331554472) (lf 7527109343968265453608) (lf 105565331554472) (lf 105565331554472)) (node (lf 1745107) (lf 116009885581348) (lf 1745107) (lf 1745107))) (node (node (lf 1171471) (lf 3408153) (lf 846773497706807344) (lf 1171471)) (node (lf 8633913990596238000266) (lf 6420178589958019465240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738356211743) (lf 109962840309806) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 1062972120223285308) (lf 679963) (lf 679963))) (node (node (lf 7674638256168252850316) (lf 3408193) (lf 846774590507466788) (lf 7674638256168252850316)) (node (lf 131403519221931) (lf 918821190502694940) (lf 131403519221931) (lf 131403519221931)) (node (lf 15503843527) (lf 113262180548666) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 6936768480020026228744) (lf 1925315) (lf 1925315))) (node (node (lf 10805780617) (lf 3424633) (lf 9002857881465015205936) (lf 10805780617)) (node (lf 92487031319405306755432466) (lf 6715371534432717832222) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323533) (lf 122606285062156) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 8781415867995595816972) (lf 15772246187) (lf 15772246187))))) (node (node (node (node (lf 1204357) (lf 131407344681134) (lf 720657313769357326) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 837769597188259894) (lf 8781587031169715273788) (lf 85837127663780156267462668)) (node (lf 64324987412501) (lf 8264961087021922041886) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967751) (lf 1004393985898496014) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 7379454313395251101828) (lf 15906611389) (lf 7010609506107596963860) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 8264952072126085890064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 103916399583387) (lf 927833890268758056) (lf 103916399583387) (lf 103916399583387)) (node (lf 729159) (lf 1004417077253636134) (lf 729159) (lf 729159))) (node (node (lf 7600770206283894702214) (lf 3260709) (lf 1098981673909780540) (lf 7600770206283894702214)) (node (lf 59927477723173) (lf 6641611576436974796824) (lf 59927477723173) (lf 59927477723173)) (node (lf 864796144299262110) (lf 7822284277342989189172) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321741) (lf 639585916293333000) (lf 6510321741) (lf 6510321741))) (node (node (lf 83418980840614172431630340) (lf 3539277) (lf 6567833615037838524454) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 11543085084) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 954873080219074632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 4630585349) (lf 893009) (lf 6494001589552452780046) (lf 4630585349)) (node (lf 88521357598865) (lf 123158389522528) (lf 88521357598865) (lf 88521357598865)) (node (lf 1499191) (lf 113260301500446) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 950352989795991572) (lf 5436465225) (lf 5436465225))) (node (node (lf 13624500363) (lf 3252619) (lf 107762877497380) (lf 13624500363)) (node (lf 11879653543) (lf 900799098364952592) (lf 11879653543) (lf 11879653543)) (node (lf 35738222026797) (lf 100067101294636) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023647) (lf 1044957720505810986) (lf 2023647) (lf 2023647))) (node (node (lf 10035389073414974177288) (lf 3506477) (lf 1071986464424575084) (lf 10035389073414974177288)) (node (lf 1062952877965025450) (lf 819738703118647320) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12953460897) (lf 7379535399074901999670) (lf 12953460897) (lf 12953460897)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975))) (node (node (lf 3691192343) (lf 3359067) (lf 6567833617236861780010) (lf 3691192343)) (node (lf 35737416572945) (lf 1008906378532012060) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302231115) (lf 123159127523406) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 792721504743063564) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2617319431) (lf 2007157) (lf 801728704534691860) (lf 2617319431)) (node (lf 303139) (lf 810727101253779472) (lf 303139) (lf 303139)) (node (lf 9076653868811560468630) (lf 783718702192640040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858284177) (lf 122608164274236) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 112709673787531) (lf 3211535) (lf 1098969579281874982) (lf 112709673787531)) (node (lf 90068884532266470469812234) (lf 774702701744455704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12685107381) (lf 123156845821996) (lf 12685107381) (lf 12685107381)) (node (lf 15101272277) (lf 1071979318672736304) (lf 15101272277) (lf 15101272277))) (node (node (lf 97316510998665) (lf 3473719) (lf 1062942977795899428) (lf 97316510998665)) (node (lf 25841409253391) (lf 927825094175735832) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1071931485487136776) (lf 942187) (lf 942187))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 8707800044979138199594) (lf 10330573011789929414664)) (node (lf 864788446912544936) (lf 1008918473160097820) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100344827885064449117683724) (lf 1004407179635572744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1062926485121433612) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 40134926016521) (lf 8121147509) (lf 6494001592850987663380) (lf 40134926016521)) (node (lf 88255274414894044026257412) (lf 7084306408210998558736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565197238424) (lf 102265856147496) (lf 105565197238424) (lf 105565197238424)) (node (lf 1744981) (lf 116010422517796) (lf 1744981) (lf 1744981))) (node (node (lf 43433863667727) (lf 3522841) (lf 1062946279820984368) (lf 43433863667727)) (node (lf 33538393350187) (lf 7600770210677578252312) (lf 33538393350187) (lf 33538393350187)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827037) (lf 1004417078864248894) (lf 1827037) (lf 1827037))) (node (node (lf 3422724115) (lf 3547567) (lf 936852081955274788) (lf 3422724115)) (node (lf 105015240155279) (lf 783718697226534940) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646665) (lf 123157785346106) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 6936777487219280986120) (lf 1597603) (lf 1597603))) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 8560226095687728234544) (lf 7969714099905612644488)) (node (lf 102816485367955) (lf 7600815249972386922526) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306960629901) (lf 950352989259120652) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 7010555458514021908492) (lf 7315497005) (lf 7315497005)))))) (node (node (node (node (node (lf 90117) (lf 15906676941) (lf 8781442889593360089100) (lf 90117)) (node (lf 10671579283) (lf 13087408144) (lf 8707709977384637136946) (lf 10671579283)) (node (lf 6863008549520194945170) (lf 783713204634501150) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854107422429315212) (lf 1004406080392364044) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 84122371432583) (lf 2056435) (lf 8707628896098669903892) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 756683910288834576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064422427) (lf 105564391079976) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762974726248130400632852) (lf 122609505796132) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 87420906365063) (lf 3490077) (lf 882803394237464626) (lf 87420906365063)) (node (lf 59926403964965) (lf 6862945483724127797272) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691405471) (lf 11677925422) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 1071979320820219984) (lf 1827019) (lf 1827019))) (node (node (lf 12013756563) (lf 3293509) (lf 1044939574134423588) (lf 12013756563)) (node (lf 131403384971431) (lf 1008898681950502940) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707709954294892953608) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1597575) (lf 7449976913) (lf 765699907113009166) (lf 1597575)) (node (lf 10551960982613777399822) (lf 918841539252813888) (lf 8707908142365311565886) (lf 10551960982613777399822)) (node (lf 11363464594523139899412) (lf 7600923336363444011038) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8781650092566125297862) (lf 1004406080526581774) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 1006739467) (lf 1126034063100707004) (lf 8560172037099036901396) (lf 1006739467)) (node (lf 26940786663461) (lf 819734305072136208) (lf 26940786663461) (lf 26940786663461)) (node (lf 138001528610987) (lf 1008898683561574440) (lf 138001528610987) (lf 138001528610987)) (node (lf 581655) (lf 950356289807319082) (lf 581655) (lf 581655))) (node (node (lf 1187857) (lf 3227943) (lf 1098982773421408318) (lf 1187857)) (node (lf 103915728511147) (lf 95667712540696) (lf 103915728511147) (lf 103915728511147)) (node (lf 4362592317) (lf 900818889574252596) (lf 4362592317) (lf 4362592317)) (node (lf 15101305045) (lf 7010402333927667777544) (lf 15101305045) (lf 15101305045))) (node (node (lf 117108257235077) (lf 3539279) (lf 6936777503711955402790) (lf 117108257235077)) (node (lf 3288719405) (lf 954858784151683100) (lf 3288719405) (lf 3288719405)) (node (lf 128107668971721) (lf 8265069198701746569292) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 4630683653) (lf 7047094321) (lf 8560081961807954444302) (lf 4630683653)) (node (lf 123708011454623) (lf 6198790635077291409424) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819292339) (lf 123155906297886) (lf 12819292339) (lf 12819292339)) (node (lf 44535388905489) (lf 1062972117538930708) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 42334217674763) (lf 3350935) (lf 134151156957220) (lf 42334217674763)) (node (lf 128104447402121) (lf 112159850332176) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738221977645) (lf 7822320301741961707564) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076798002143725928598) (lf 1098994318964588586) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79724190736521) (lf 3195187) (lf 846767993437601828) (lf 79724190736521)) (node (lf 26941189349415) (lf 8264979098121896673304) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1044923083607834632) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12282175639) (lf 3408225) (lf 8707655929791062081578) (lf 12282175639)) (node (lf 97318524526761) (lf 927843783054671900) (lf 97318524526761) (lf 97318524526761)) (node (lf 15772278987) (lf 15033368672) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 1062937482385784844) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 11208302727) (lf 13724904574675183108148) (lf 1062937482922655764) (lf 11208302727)) (node (lf 1400995) (lf 79172890492944) (lf 1400995) (lf 1400995)) (node (lf 12953510041) (lf 8264952085320225423400) (lf 12953510041) (lf 12953510041)) (node (lf 123709085524113) (lf 129756533358700) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 112711552835717) (lf 3457297) (lf 882798996190953514) (lf 112711552835717)) (node (lf 102815948431499) (lf 900803493189877784) (lf 102815948431499) (lf 102815948431499)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 1071979318806954034) (lf 14564270233) (lf 14564270233))) (node (node (lf 97317584773257) (lf 3178813) (lf 855780690384781348) (lf 97317584773257)) (node (lf 34637770711055) (lf 123155503644696) (lf 34637770711055) (lf 34637770711055)) (node (lf 1630279) (lf 105565599039546) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163))) (node (node (lf 88520954929289) (lf 3178869) (lf 7674647272159237783600) (lf 88520954929289)) (node (lf 1466419) (lf 116556286296092) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 1044909887320645640) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 6494019602851450667020) (lf 16846266603) (lf 16846266603))))) (node (node (node (node (lf 155655) (lf 1957999) (lf 7674692288364302270476) (lf 155655)) (node (lf 12550627467) (lf 13087522846) (lf 8560145037491505184828) (lf 12550627467)) (node (lf 8929061901273685835922) (lf 7527082316872943042590) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 43435743043599) (lf 1004417075508805644) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 110510650499205) (lf 16846250171) (lf 7674638249566820237332) (lf 110510650499205)) (node (lf 96218610196615) (lf 94567664025616) (lf 96218610196615) (lf 96218610196615)) (node (lf 94905178124558541550665754) (lf 8265042157312772997160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 134154579509284) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 113811198713999) (lf 3440927) (lf 1098976176351641650) (lf 113811198713999)) (node (lf 33538393350181) (lf 756688308335345688) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309487) (lf 8264961099116549947444) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056403) (lf 1099008066416705644) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 3424585) (lf 1062977062656868388) (lf 29139004497941)) (node (lf 105015105872015) (lf 819749693805658140) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135754527527676485877828) (lf 123158187999296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 8781505937789120135176) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 1335443) (lf 7449944113) (lf 855771899660582926) (lf 1335443)) (node (lf 88521357582479) (lf 13087801408) (lf 88521357582479) (lf 88521357582479)) (node (lf 12148170901) (lf 900806794946347038) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092016033906830) (lf 1062972117136277518) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 10403029131) (lf 8120967233) (lf 8781713109969049321492) (lf 10403029131)) (node (lf 57727649128487) (lf 102264245534736) (lf 57727649128487) (lf 57727649128487)) (node (lf 9224227824150620029098) (lf 7527055302971760164908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827033) (lf 1004406082405629994) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854089) (lf 3162411) (lf 1098986071956291652) (lf 26939175854089)) (node (lf 130304812884139) (lf 7527082313574408159256) (lf 130304812884139) (lf 130304812884139)) (node (lf 12953575613) (lf 927840487338524724) (lf 12953575613) (lf 12953575613)) (node (lf 1810645) (lf 6493920521460625080328) (lf 1810645) (lf 1810645))) (node (node (lf 954846693886673028) (lf 3473749) (lf 8560136018197622521894) (lf 954846693886673028)) (node (lf 4362477615) (lf 900818886352863260) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769540) (lf 116561923440716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 6936642381429482881036) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 13221568645) (lf 7852679219) (lf 8707709957593427836942) (lf 13221568645)) (node (lf 123708011454609) (lf 7600743184681767469072) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292327) (lf 6641611585233067819048) (lf 12819292327) (lf 12819292327)) (node (lf 6510223433) (lf 122606687879206) (lf 6510223433) (lf 6510223433))) (node (node (lf 42334217707533) (lf 3293449) (lf 846768000148668454) (lf 42334217707533)) (node (lf 15637749897) (lf 954842293893496848) (lf 15637749897) (lf 15637749897)) (node (lf 95507501207548606221221916) (lf 918828890037256236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8120901717) (lf 950363986791481392) (lf 8120901717) (lf 8120901717))) (node (node (lf 88520417992841) (lf 3326259) (lf 1071947978161569828) (lf 88520417992841)) (node (lf 34637904994343) (lf 105563317338136) (lf 34637904994343) (lf 34637904994343)) (node (lf 97926681115941660810297348) (lf 8265060179407863906358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976446263456) (lf 747672307484622856) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12282224791) (lf 3195235) (lf 8707664936990316838954) (lf 12282224791)) (node (lf 97318524493969) (lf 12482723868) (lf 97318524493969) (lf 97318524493969)) (node (lf 1679437) (lf 122606285029384) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 792710503452672012) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 13355835527) (lf 16443547829) (lf 792714901499183124) (lf 13355835527)) (node (lf 55528357437477) (lf 6715326490739862650896) (lf 55528357437477) (lf 55528357437477)) (node (lf 12148088985) (lf 8264961092519480180776) (lf 12148088985) (lf 12148088985)) (node (lf 1008921229322158224) (lf 134154579869812) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 918828891648401546) (lf 3277077) (lf 1071950180540858410) (lf 918828891648401546)) (node (lf 6862972516324592599178) (lf 83570937004056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356244527) (lf 8265006131814288850990) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007709) (lf 1004417078730031164) (lf 1007709) (lf 1007709))) (node (node (lf 6493974569610265067656) (lf 3244351) (lf 1062946276330831908) (lf 6493974569610265067656)) (node (lf 97318524510375) (lf 819741997224149020) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893181639) (lf 918836586618650682) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547))) (node (node (lf 10805780629) (lf 3252619) (lf 8560136023695180660784) (lf 10805780629)) (node (lf 92484965266054652776169490) (lf 983068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 1004380791624548364) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 7674611223571009454092) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131407344877774) (lf 9002857861673805905932) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 11678277678) (lf 8707746011679214305340) (lf 10478164980977407000588)) (node (lf 64325524299827) (lf 6863008537417445982238) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929432590) (lf 1099000914021089292) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110512261243017) (lf 16443613405) (lf 9002803822876323872788) (lf 110512261243017)) (node (lf 127005875364007) (lf 783705508053106704) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399648939) (lf 918826691014000680) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002018649834406036) (lf 1004399485067329574) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 113811198697607) (lf 3178789) (lf 1044938478381236284) (lf 113811198697607)) (node (lf 59927477755949) (lf 8264916047727113371672) (lf 59927477755949) (lf 59927477755949)) (node (lf 7084410014100092207262) (lf 837768494790950964) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056347) (lf 7674476113383164837896) (lf 2056347) (lf 2056347))) (node (node (lf 46732801187861) (lf 3391821) (lf 6567806593440074252326) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 954857684640038940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147973) (lf 918844283200045128) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 872488965) (lf 893033) (lf 792711602964299790) (lf 872488965)) (node (lf 8191210140627843104910) (lf 13826023502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16443220149) (lf 918821193455861790) (lf 16443220149) (lf 16443220149)) (node (lf 5436465229) (lf 116008409137172) (lf 5436465229) (lf 5436465229))) (node (node (lf 11476787339) (lf 3195139) (lf 97867272699940) (lf 11476787339)) (node (lf 57727112224777) (lf 7600959357463881646096) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224227823600260169882) (lf 7379517379178834346028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 950373881993625642) (lf 1728711) (lf 1728711))) (node (node (lf 44531361882121) (lf 3309867) (lf 1098992669026058320) (lf 44531361882121)) (node (lf 130304007577741) (lf 98966247473176) (lf 130304007577741) (lf 130304007577741)) (node (lf 106115691323553) (lf 1008905280631341108) (lf 106115691323553) (lf 106115691323553)) (node (lf 778271) (lf 87970057322504) (lf 778271) (lf 778271))) (node (node (lf 954862087250813060) (lf 3408215) (lf 8560226090190170095654) (lf 954862087250813060)) (node (lf 3288703017) (lf 98964099989532) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443769480) (lf 954876378753957966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 87970325757964) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 882786900221427845) (lf 16577880243) (lf 747685509006147604) (lf 882786900221427845)) (node (lf 1008911880453079184) (lf 711647907975233552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16577388711) (lf 7600842277067709333544) (lf 16577388711) (lf 16577388711)) (node (lf 123709085573325) (lf 122607358967856) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 81000834017453136196747268) (lf 3293453) (lf 1044926383753330726) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 9664659472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115557187757) (lf 954857687056285740) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120901705) (lf 1004417077924724784) (lf 8120901705) (lf 8120901705))) (node (node (lf 114909770817679) (lf 3359031) (lf 855777391849848868) (lf 114909770817679)) (node (lf 61027123601455) (lf 109961363914776) (lf 61027123601455) (lf 61027123601455)) (node (lf 117111478853765) (lf 113261912113206) (lf 117111478853765) (lf 117111478853765)) (node (lf 827459) (lf 936823494652755976) (lf 827459) (lf 827459))) (node (node (lf 1261021641035644936) (lf 3211625) (lf 8707709972986590625834) (lf 1261021641035644936)) (node (lf 106114751766673) (lf 13422362652) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551661581) (lf 1004396184519131144) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541313192) (lf 882782497342259212) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1122313) (lf 16577880247) (lf 882786895388770324) (lf 1122313)) (node (lf 88255274414894044227608610) (lf 6420223621556246741008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105565331554456) (lf 7600896320263237877800) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728707) (lf 122606955348004) (lf 1728707) (lf 1728707))) (node (node (lf 25840603766799) (lf 3424537) (lf 882802294725836848) (lf 25840603766799)) (node (lf 8633913991695749628042) (lf 6715326495137909162008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 35738356146207) (lf 8265060175009817395246) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 1071972722408276028) (lf 1007691) (lf 1007691))) (node (node (lf 7674638256168252850312) (lf 3440961) (lf 1062947375842476068) (lf 7674638256168252850312)) (node (lf 105015240155303) (lf 927828389891653660) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893165191) (lf 8265096210403906191418) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 7674638242969750470664) (lf 1925283) (lf 1925283))) (node (node (lf 119307817394313) (lf 3449251) (lf 8707718983484380266544) (lf 119307817394313)) (node (lf 92487031319406406267060242) (lf 6862945487022662680606) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629957) (lf 116007872266252) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 9002776796880513089548) (lf 9224444023324234301610) (lf 9224444023324234301610))))) (node (node (node (node (lf 1335429) (lf 131407076245678) (lf 666610812592488462) (lf 1335429)) (node (lf 10478164998020038557708) (lf 12215148598) (lf 8707908141265799938108) (lf 10478164998020038557708)) (node (lf 33538661720085) (lf 819742001653530654) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967695) (lf 950352989393338382) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 7379454317793297612932) (lf 137455329968348) (lf 8560136008302017871892) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 810727105817378832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 138001394393259) (lf 113260972589096) (lf 138001394393259) (lf 138001394393259)) (node (lf 974937) (lf 1044957720237375526) (lf 974937) (lf 974937))) (node (node (lf 7600842263877932630150) (lf 3309861) (lf 882809991307231294) (lf 7600842263877932630150)) (node (lf 59926403915789) (lf 7379481339386699038744) (lf 59926403915789) (lf 59926403915789)) (node (lf 864796144030826654) (lf 8265006135112823734324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321693) (lf 6124958618387998687240) (lf 6510321693) (lf 6510321693))) (node (node (lf 83418980840616371454885892) (lf 3359055) (lf 6936768496512700645414) (lf 83418980840616371454885892)) (node (lf 8781505959783715618958) (lf 810743593928343580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 116561655005256) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 1409392645) (lf 892977) (lf 6936723447322287325198) (lf 1409392645)) (node (lf 106113677910169) (lf 15033983072) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638307680295) (lf 8265096195010743402526) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523123217) (lf 792714903848091668) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 7453250302387237781643) (lf 3260675) (lf 114359947362340) (lf 7453250302387237781643)) (node (lf 97318121824393) (lf 109960827043856) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738222026781) (lf 8264979109117012951084) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826967) (lf 1062965521945559082) (lf 1826967) (lf 1826967))) (node (node (lf 82209907429028706310520840) (lf 3178801) (lf 1099008062188847212) (lf 82209907429028706310520840)) (node (lf 1062946280693907596) (lf 100065759117336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 869299194305052832) (lf 7527109351664846848054) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843297) (lf 801728703729385480) (lf 1843297) (lf 1843297))) (node (node (lf 3691241495) (lf 3391835) (lf 6936768498711723900970) (lf 3691241495)) (node (lf 4362477609) (lf 100063611633692) (lf 4362477609) (lf 4362477609)) (node (lf 5167996939) (lf 13825409102) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 846764700271607820) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 2617368583) (lf 66528306159701) (lf 846764700808478740) (lf 2617368583)) (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 12953510069) (lf 95668786282536) (lf 12953510069) (lf 12953510069)) (node (lf 123709085573265) (lf 122608298491966) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 112711552835723) (lf 3293455) (lf 792727003643379754) (lf 112711552835723)) (node (lf 90068884532267569981440010) (lf 783709901133414424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12685107373) (lf 11543707692) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1099000916437008432) (lf 14564368585) (lf 14564368585))) (node (node (lf 114908697043081) (lf 3506487) (lf 1071950177184858148) (lf 114908697043081)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 7822338331541218279556) (lf 1008906380142968886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1261056275853262856) (lf 3285391) (lf 8707908131370195288106) (lf 1261056275853262856)) (node (lf 797232803100295312) (lf 112158239719452) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100344827939109294114947084) (lf 936823494854443016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 1071933684510392332) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 40134926082057) (lf 8121147497) (lf 6567788569145960087572) (lf 40134926082057)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 1531963) (lf 7379562412976084877352) (lf 1531963) (lf 1531963)) (node (lf 64327672045589) (lf 122607492284452) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 81605370723237347941498886) (lf 3375389) (lf 1071953479075741744) (lf 81605370723237347941498886)) (node (lf 26941055131661) (lf 711652312061558808) (lf 26941055131661) (lf 26941055131661)) (node (lf 34638307647519) (lf 8265096203806836424750) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810643) (lf 1044957721847988286) (lf 1810643) (lf 1810643))) (node (node (lf 10134659219) (lf 3178821) (lf 1044938474622779428) (lf 10134659219)) (node (lf 131404458762415) (lf 810740295393411100) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259987013) (lf 12483231802) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 7674647250169005228040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1269787) (lf 3187075) (lf 8707908134668730171440) (lf 1269787)) (node (lf 133603213615283) (lf 756691606870229022) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132676) (lf 1004396184787566604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 7231916387398939181068) (lf 13429720636300764741676) (lf 13429720636300764741676)))))) (node (node (node (node (node (lf 155653) (lf 15906676909) (lf 9002803818478277361676) (lf 155653)) (node (lf 10671579275) (lf 13087473688) (lf 9002857882564526833714) (lf 10671579275)) (node (lf 8929061901273753084066) (lf 95668115193886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854109071898083468) (lf 950363984375562252) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 110510650499207) (lf 2056427) (lf 9002776801278559600660) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 67624059232299) (lf 7527172394363048755240) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762974708232082422267924) (lf 127558314950692) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 96216999387271) (lf 3522845) (lf 936846589766008882) (lf 96216999387271)) (node (lf 33538124898317) (lf 7379454317788934766616) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691372719) (lf 7379517383576880857140) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056415) (lf 1062977070374420584) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 1062953972912341028) (lf 7748434236364146507923)) (node (lf 105015105904783) (lf 92367030124572) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535120437257) (lf 927847084408291392) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8781496930589865377800) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1204363) (lf 7449976881) (lf 792721504877281294) (lf 1204363)) (node (lf 10551960982613777367054) (lf 12885426211) (lf 8781713136357328388164) (lf 10551960982613777367054)) (node (lf 11363716799950764785684) (lf 7822284265248361283614) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191291231262545068174) (lf 1004407180038225934) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 2885787659) (lf 134156258083004) (lf 8560226080294565445652) (lf 2885787659)) (node (lf 22542605918217) (lf 100065222246416) (lf 22542605918217) (lf 22542605918217)) (node (lf 102816351084699) (lf 123156577386536) (lf 102816351084699) (lf 102816351084699)) (node (lf 974871) (lf 1004399485335765034) (lf 974871) (lf 974871))) (node (node (lf 9346855575561) (lf 3260711) (lf 1044942876427747396) (lf 9346855575561)) (node (lf 97318390292621) (lf 6715425574329711493144) (lf 97318390292621) (lf 97318390292621)) (node (lf 4362592305) (lf 109963242962996) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 7674485120582419595272) (lf 15101305037) (lf 15101305037))) (node (node (lf 117110136316053) (lf 3375445) (lf 7010564480006927826982) (lf 117110136316053)) (node (lf 26941189333009) (lf 95665565057052) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311039013001) (lf 113263388508236) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 720657313635139596) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 4630814725) (lf 663601) (lf 7010609502809062080526) (lf 4630814725)) (node (lf 106113677861009) (lf 6420151563962208682000) (lf 106113677861009) (lf 106113677861009)) (node (lf 12282388647) (lf 10604183582) (lf 12282388647) (lf 12282388647)) (node (lf 6510223437) (lf 14161281060) (lf 6510223437) (lf 6510223437))) (node (node (lf 15944059559941) (lf 3482023) (lf 765703206855852070) (lf 15944059559941)) (node (lf 11879653513) (lf 8265069165716397735952) (lf 11879653513) (lf 11879653513)) (node (lf 35738221977629) (lf 900814491527741484) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777753) (lf 1004400585250062384) (lf 1777753) (lf 1777753))) (node (node (lf 88520417992845) (lf 3227955) (lf 855775192826560548) (lf 88520417992845)) (node (lf 34637904994347) (lf 837753101628162072) (lf 34637904994347) (lf 34637904994347)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 1062937482117349384) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10671546515) (lf 3440993) (lf 9002803834970951778346) (lf 10671546515)) (node (lf 106114751783085) (lf 954865381221548060) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893197963) (lf 1004379691844468744) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1071944681640542220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 13355786375) (lf 16443662549) (lf 1071944682177413140) (lf 13355786375)) (node (lf 1466531) (lf 9663905808) (lf 1466531) (lf 1466531)) (node (lf 12282306713) (lf 810740299956912168) (lf 12282306713) (lf 12282306713)) (node (lf 1008921229322191048) (lf 129757338665068) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 774698310208405636) (lf 3522833) (lf 936842191719497770) (lf 774698310208405636)) (node (lf 129205167038635) (lf 918817891967795224) (lf 129205167038635) (lf 129205167038635)) (node (lf 864795044787683500) (lf 819750797746552878) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1008925627771322520) (lf 1099000916571226162) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 114909770817673) (lf 3244349) (lf 882802288551657508) (lf 114909770817673)) (node (lf 61027123585063) (lf 10201530392) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302198343) (lf 900822188109135930) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 8781397851398063046664) (lf 1876131) (lf 1876131))) (node (node (lf 10805780631) (lf 3277173) (lf 8707664940288851722288) (lf 10805780631)) (node (lf 32439284441139) (lf 14227767324) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871749) (lf 1044957718224109576) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 6567806579146423091212) (lf 15906726091) (lf 15906726091))))) (node (node (node (node (lf 155659) (lf 7449731119) (lf 8560136003903971360780) (lf 155659)) (node (lf 837756402512576650) (lf 1008898686447255592) (lf 8707718990081450033212) (lf 837756402512576650)) (node (lf 1482805) (lf 7600869293167915466782) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1044957718492545036) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 92919001391241) (lf 16846332141) (lf 8560081965106489327636) (lf 92919001391241)) (node (lf 127005338443943) (lf 7379481334988652527632) (lf 127005338443943) (lf 127005338443943)) (node (lf 94905178115550791936065562) (lf 900812292504485928) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134704470204565) (lf 134155384815652) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 96217938911371) (lf 3473695) (lf 855787294031331388) (lf 96217938911371)) (node (lf 26941055082509) (lf 92369177608216) (lf 26941055082509) (lf 26941055082509)) (node (lf 105015911309471) (lf 819754096281436212) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 5460866824533992112136) (lf 1728667) (lf 1728667))) (node (node (lf 46731190542357) (lf 3457353) (lf 1071984262045827108) (lf 46731190542357)) (node (lf 131404458746023) (lf 900814488306286620) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135164195684672269221896) (lf 12885884992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 1597587) (lf 909393) (lf 1062937482520002574) (lf 1597587)) (node (lf 105014166282383) (lf 13423370312) (lf 105014166282383) (lf 105014166282383)) (node (lf 16443154611) (lf 109961766567966) (lf 16443154611) (lf 16443154611)) (node (lf 1712209) (lf 1071979316391034894) (lf 1712209) (lf 1712209))) (node (node (lf 11476770955) (lf 794689) (lf 91270202834980) (lf 11476770955)) (node (lf 57727112241161) (lf 864770301345923088) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224227824150620029082) (lf 95669054717996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777863) (lf 950363986388828202) (lf 1777863) (lf 1777863))) (node (node (lf 44531361898505) (lf 3195179) (lf 1044949473497514064) (lf 44531361898505)) (node (lf 130303739125901) (lf 7600869289869380583448) (lf 130303739125901) (lf 130303739125901)) (node (lf 106115691421873) (lf 113261777895476) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810637) (lf 6936642379230459625480) (lf 1810637) (lf 1810637))) (node (node (lf 954862087250813074) (lf 3490133) (lf 8707709970787567370278) (lf 954862087250813074)) (node (lf 3288719377) (lf 918833285130780700) (lf 3288719377) (lf 3288719377)) (node (lf 7969930299079227113608) (lf 1008918474770874444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7231790286609372577804) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 10000375941) (lf 16846332147) (lf 8781496933888400261134) (lf 10000375941)) (node (lf 864779649745617040) (lf 7822104113566684741648) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819292311) (lf 6715398561528040243240) (lf 12819292311) (lf 12819292311)) (node (lf 5436416017) (lf 116009886548010) (lf 5436416017) (lf 5436416017))) (node (node (lf 42334217805837) (lf 3326217) (lf 855775199403425830) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 116557896908816) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11658630518499585720364) (lf 112161729380396) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 5973385241) (lf 1004407182319927344) (lf 5973385241) (lf 5973385241))) (node (node (lf 97316511015049) (lf 3424565) (lf 792726996127137828) (lf 97316511015049)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 97926681115943859833552900) (lf 918834387595395126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 765686706262540296) (lf 843877) (lf 843877))) (node (node (lf 12282159239) (lf 3228003) (lf 7010609518202224869418) (lf 12282159239)) (node (lf 106114751783057) (lf 105561169854492) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162629) (lf 122604673597448) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542568) (lf 801717702841630732) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 11208417415) (lf 16443416757) (lf 801722100888141844) (lf 11208417415)) (node (lf 55528894308389) (lf 711647914015047696) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953395353) (lf 100066832859176) (lf 12953395353) (lf 12953395353)) (node (lf 1008921229187940496) (lf 134155385176180) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 918828891447050372) (lf 3293461) (lf 1098971778305130538) (lf 918828891447050372)) (node (lf 8633913991695816810658) (lf 10200776728) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 35738356244511) (lf 864786794020339758) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 1044951124644003900) (lf 761883) (lf 761883))) (node (node (lf 7674566190327676371080) (lf 3350935) (lf 1071953475719790628) (lf 7674566190327676371080)) (node (lf 105015240155307) (lf 864777994168942620) (lf 105015240155307) (lf 105015240155307)) (node (lf 15503794375) (lf 112162668904506) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 8707628889501600137224) (lf 1892515) (lf 1892515))) (node (node (lf 10268876937) (lf 3375481) (lf 8707709976285125509168) (lf 10268876937)) (node (lf 92487031319406406334308386) (lf 6420223629252828135454) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 950340894631034892) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 8560054939110678544396) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1106053) (lf 131407344877742) (lf 8707908114877520871436) (lf 1106053)) (node (lf 10478164998020038606868) (lf 98966986227764) (lf 8560226102284798001212) (lf 10478164998020038606868)) (node (lf 29140480991253) (lf 7379517371482252951582) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967755) (lf 122606285078542) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 6198790635083801870468) (lf 16443613373) (lf 6936777493816350752788) (lf 6198790635083801870468)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 103916399648923) (lf 112161460944936) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002017000365523092) (lf 1004406082137194534) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 113811198828687) (lf 3195173) (lf 1062952876890751036) (lf 113811198828687)) (node (lf 59926672416781) (lf 774702706844860440) (lf 59926672416781) (lf 59926672416781)) (node (lf 864796144299327662) (lf 102266661453876) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956932425629850) (lf 8559919828922833928200) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 83417800140907063963435012) (lf 3440973) (lf 6936741474914936373286) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 1008900880973791260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 1409359877) (lf 7315726417) (lf 846754799298052110) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16443154581) (lf 112160789856286) (lf 16443154581) (lf 16443154581)) (node (lf 44535523155985) (lf 122605478903828) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 13624270987) (lf 3219847) (lf 103364830920740) (lf 13624270987)) (node (lf 57727649128457) (lf 7822320286348798918672) (lf 57727649128457) (lf 57727649128457)) (node (lf 1548349) (lf 7527091331768779194412) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 1004417077522071594) (lf 1728663) (lf 1728663))) (node (node (lf 44533509398541) (lf 3326251) (lf 1062977066146562152) (lf 44533509398541)) (node (lf 130304812884109) (lf 6863008534118911098904) (lf 130304812884109) (lf 130304812884109)) (node (lf 12953559217) (lf 123157382692916) (lf 12953559217) (lf 12953559217)) (node (lf 1843423) (lf 747685508200841224) (lf 1843423) (lf 1843423))) (node (node (lf 1237015) (lf 3424599) (lf 8707908129171172032550) (lf 1237015)) (node (lf 35737416605713) (lf 12080021532) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443753096) (lf 116562057658446) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 747685508469276684) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1105927) (lf 16846315699) (lf 765699907515662356) (lf 1105927)) (node (lf 8265006124671624741008) (lf 756683904920027152) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015642841255) (lf 7822203205952626606120) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858316945) (lf 116010423418930) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 81000834017453136398098436) (lf 3326221) (lf 1062940782262845478) (lf 81000834017453136398098436)) (node (lf 90068884532267570048622626) (lf 711652306021744664) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12953559227) (lf 116559775957036) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 1044957720908464176) (lf 5973286937) (lf 5973286937))) (node (node (lf 114910844559503) (lf 3408183) (lf 936842186350477348) (lf 114910844559503)) (node (lf 61026184060943) (lf 918817894920978456) (lf 61026184060943) (lf 61026184060943)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1044909887320260616) (lf 876647) (lf 876647))) (node (node (lf 10330573011789929414664) (lf 3178861) (lf 8781496949281563050026) (lf 10330573011789929414664)) (node (lf 106114751733905) (lf 927853678659469340) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827939109294114947140) (lf 1004399483054063624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108407095464) (lf 936825693676011532) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 22541666230281) (lf 16577781943) (lf 1062930883167944724) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 6641584550441164013584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100067639099544) (lf 8264979106917989695528) (lf 100067639099544) (lf 100067639099544)) (node (lf 1990867) (lf 116010288283684) (lf 1990867) (lf 1990867))) (node (node (lf 43432789811215) (lf 3473689) (lf 936845490254381104) (lf 43432789811215)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 34638576148527) (lf 112161863598126) (lf 34638576148527) (lf 34638576148527)) (node (lf 614427) (lf 1071979319478042684) (lf 614427) (lf 614427))) (node (node (lf 7674638256168252833928) (lf 3473729) (lf 1098976173398310948) (lf 7674638256168252833928)) (node (lf 97318524477583) (lf 86869471903772) (lf 97318524477583) (lf 97318524477583)) (node (lf 15503777927) (lf 116560715481146) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851))) (node (node (lf 14563942553) (lf 3473785) (lf 9002866888664269963312) (lf 14563942553)) (node (lf 102816619602099) (lf 7379454321087469649950) (lf 102816619602099) (lf 102816619602099)) (node (lf 121509793800333) (lf 122604942032908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 6567833600744187363340) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1597573) (lf 1076488969238724782) (lf 6493920524759159963662) (lf 1597573)) (node (lf 1302559) (lf 1008908582051905594) (lf 8781695117560772362300) (lf 1302559)) (node (lf 64325524299813) (lf 100066161770526) (lf 64325524299813) (lf 64325524299813)) (node (lf 113813078204559) (lf 1004396184921784334) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 7379454317793767399558) (lf 137455329968316) (lf 9002857866071852417044) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 98965710602256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911276715) (lf 8265096200508301541416) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 1062972118746890278) (lf 729111) (lf 729111))) (node (node (lf 7600842271574581174410) (lf 3326245) (lf 1044939577892864062) (lf 7600842271574581174410)) (node (lf 59927477723149) (lf 7527055291976643887128) (lf 59927477723149) (lf 59927477723149)) (node (lf 860289795624386718) (lf 864790092555223092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820749) (lf 6272532570977943535624) (lf 6241820749) (lf 6241820749))) (node (node (lf 83418980840616371656237060) (lf 3408207) (lf 7010555472807673069606) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 900815587817930780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 1008916275747618888) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 8781713103371979554824) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 2483134469) (lf 7315529777) (lf 6936741461720796839950) (lf 2483134469)) (node (lf 123705863954585) (lf 1335416) (lf 123705863954585) (lf 123705863954585)) (node (lf 11437512784544503578646) (lf 954849990474891294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223439) (lf 1004399483859370004) (lf 6510223439) (lf 6510223439))) (node (node (lf 1155085) (lf 3293443) (lf 127554087092260) (lf 1155085)) (node (lf 128104984289447) (lf 7600977371862391160848) (lf 128104984289447) (lf 128104984289447)) (node (lf 33539064504365) (lf 837764096744439852) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 1062972119015325738) (lf 2023623) (lf 2023623))) (node (node (lf 10035389090457605750796) (lf 3211569) (lf 1099009161700474990) (lf 10035389090457605750796)) (node (lf 1062952877763674252) (lf 7379535382582227583000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 565315) (lf 7600896327959819272246) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 846764700003172360) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268893331) (lf 3473755) (lf 7010555475006696325162) (lf 10268893331)) (node (lf 3288670225) (lf 12214255644) (lf 3288670225) (lf 3288670225)) (node (lf 13893214411) (lf 1008922872817385556) (lf 13893214411) (lf 13893214411)) (node (lf 8121032777) (lf 882793497290637324) (lf 8121032777) (lf 8121032777)))) (node (node (node (lf 2617434119) (lf 66528306045013) (lf 855771900063236116) (lf 2617434119)) (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 12282405033) (lf 6862999535715749363752) (lf 12282405033) (lf 12282405033)) (node (lf 123709085556937) (lf 122609506451536) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 95117487743109) (lf 3375377) (lf 801734202898137130) (lf 95117487743109)) (node (lf 102816082665643) (lf 810731499300290584) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115557138605) (lf 7379508373079091216430) (lf 106115557138605) (lf 106115557138605)) (node (lf 14564368537) (lf 1004406082942500914) (lf 14564368537) (lf 14564368537))) (node (node (lf 97317584773261) (lf 3522871) (lf 1098971775351734308) (lf 97317584773261)) (node (lf 34637770743823) (lf 954846691940007960) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581))) (node (node (lf 1261056275853246472) (lf 3441009) (lf 8781713122063677227050) (lf 1261056275853246472)) (node (lf 864788446912544912) (lf 13690830876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114897932) (lf 950373879711924232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 1098955282677268492) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 79790579942186610048679940) (lf 8121131113) (lf 8560036929110215540756) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 7600815242275805528080) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638710399027) (lf 7527136365566029725736) (lf 34638710399027) (lf 34638710399027)) (node (lf 64327135043605) (lf 116011093688356) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 81605370723245044522893318) (lf 3391773) (lf 1098975076840013872) (lf 81605370723245044522893318)) (node (lf 59926672416811) (lf 86871619387416) (lf 59926672416811) (lf 59926672416811)) (node (lf 11732417495893935570990) (lf 116559910174766) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1810635) (lf 1062972120357503038) (lf 1810635) (lf 1810635))) (node (node (lf 10403094675) (lf 3195205) (lf 1062952873400696868) (lf 10403094675)) (node (lf 131403519221903) (lf 900812289282998300) (lf 131403519221903) (lf 131403519221903)) (node (lf 40136939708425) (lf 900825486644019264) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 7010609499510527197192) (lf 1876069) (lf 1876069))) (node (node (lf 2080612379) (lf 3219847) (lf 8781695110963702595632) (lf 2080612379)) (node (lf 102816619585683) (lf 92369580261406) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117504253868195217548) (lf 950356287794053132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7674638245168773726220) (lf 15906726093) (lf 15906726093)))))) (node (node (node (node (node (lf 548869) (lf 15906480301) (lf 6936777489418304241676) (lf 548869)) (node (lf 12550660251) (lf 1335324) (lf 8707718984583891894322) (lf 12550660251)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1695823) (lf 1004407179904008204) (lf 1695823) (lf 1695823))) (node (node (lf 110511187370119) (lf 2056379) (lf 6567833605142233874452) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 7084324422609508073488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576115755) (lf 7600959370658021179432) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 129757338239012) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 96217938927759) (lf 3359007) (lf 1062947379332612146) (lf 96217938927759)) (node (lf 59927477723179) (lf 7527028270378879615000) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115691372703) (lf 7527091336166825705524) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 1071984269629177960) (lf 1826971) (lf 1826971))) (node (node (lf 1220629) (lf 3375433) (lf 1044949469739221028) (lf 1220629)) (node (lf 131404458746027) (lf 11274616860) (lf 131404458746027) (lf 131404458746027)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 7674701293364533772296) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 1335435) (lf 909417) (lf 801728704132038670) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 12886237248) (lf 8781695128555888640080) (lf 86441664369572064459407374)) (node (lf 11363716799950764670996) (lf 864777997927317534) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8781650092566125297806) (lf 1004417075643023374) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 2885804043) (lf 991329) (lf 8781587009179482718228) (lf 2885804043)) (node (lf 57727112241189) (lf 8264979093723850162192) (lf 57727112241189) (lf 57727112241189)) (node (lf 138001260109995) (lf 11275272232) (lf 138001260109995) (lf 138001260109995)) (node (lf 103367511432038938879508502) (lf 950357389318963242) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 26939175854093) (lf 3326247) (lf 1062957274937262148) (lf 26939175854093)) (node (lf 130304007577771) (lf 6862999526919656341528) (lf 130304007577771) (lf 130304007577771)) (node (lf 4362575921) (lf 918833288083767348) (lf 4362575921) (lf 4362575921)) (node (lf 1843421) (lf 8781289765007005958152) (lf 1843421) (lf 1843421))) (node (node (lf 117110136283269) (lf 3391829) (lf 7010609516003201613862) (lf 117110136283269)) (node (lf 3288719401) (lf 11677319196) (lf 3288719401) (lf 3288719401)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 666609713080860684) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 9463472261) (lf 13577299093589848621104) (lf 7674692289463813898254) (lf 9463472261)) (node (lf 123705863905425) (lf 6641512492847125954576) (lf 123705863905425) (lf 123705863905425)) (node (lf 12282388631) (lf 774711502937882664) (lf 12282388631) (lf 12282388631)) (node (lf 53331750395921) (lf 14966587428) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 24740957921293) (lf 3514795) (lf 792724804620124198) (lf 24740957921293)) (node (lf 15637815465) (lf 927820696129224720) (lf 15637815465) (lf 15637815465)) (node (lf 35738221912093) (lf 109962706092076) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510288981) (lf 950362887279837232) (lf 6510288981) (lf 6510288981))) (node (node (lf 97316511015053) (lf 3277107) (lf 936839987327189028) (lf 97316511015053)) (node (lf 26941189349391) (lf 102264782405656) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734412161093) (lf 900819989085880374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 1071944681372106760) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 12282159251) (lf 3514795) (lf 6936777505910978658346) (lf 12282159251)) (node (lf 97318524526737) (lf 1008908577555300380) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772246155) (lf 1004380791356112904) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 1098966279404814348) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 10134610055) (lf 16443662517) (lf 1098966279941685268) (lf 10134610055)) (node (lf 29140078370853) (lf 6198817656675055681552) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953493673) (lf 98967321215016) (lf 12953493673) (lf 12953493673)) (node (lf 941365585509941392) (lf 130852622024787) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 918813498284261508) (lf 3178773) (lf 1044928582776586282) (lf 918813498284261508)) (node (lf 102816082649227) (lf 927825091356753944) (lf 102816082649227) (lf 102816082649227)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 1004407183125233724) (lf 778333) (lf 778333))) (node (node (lf 114910844559497) (lf 3277117) (lf 936845484885409828) (lf 114910844559497)) (node (lf 61026049777679) (lf 756691601501437980) (lf 61026049777679) (lf 61026049777679)) (node (lf 6912811079) (lf 109963645616186) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 6936741458422261956616) (lf 1925351) (lf 1925351))) (node (node (lf 10268893321) (lf 3309941) (lf 7010609521500759752752) (lf 10268893321)) (node (lf 32439150206995) (lf 123153356161052) (lf 32439150206995) (lf 32439150206995)) (node (lf 112713566560397) (lf 1062972116733624328) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 6936741460621285212172) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 548875) (lf 131407411798191) (lf 8707709956493916209164) (lf 548875)) (node (lf 33537050976269) (lf 92369916461096) (lf 8781505966376422457404) (lf 33537050976269)) (node (lf 33538661834789) (lf 810734802398773278) (lf 33538661834789) (lf 33538661834789)) (node (lf 100948774286038799349235726) (lf 1062972117002059788) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 110511187435657) (lf 16846332093) (lf 8707655917696434176020) (lf 110511187435657)) (node (lf 100616656707719) (lf 7600842263873569800208) (lf 100616656707719) (lf 100616656707719)) (node (lf 105016045559987) (lf 109962437656616) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 113810124955787) (lf 3490079) (lf 882808891795603516) (lf 113810124955787)) (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 105015911243935) (lf 100067638165556) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056395) (lf 720652915320127496) (lf 2056395) (lf 2056395))) (node (node (lf 46732801155093) (lf 3539273) (lf 1071986461069115428) (lf 46732801155093)) (node (lf 131403384938639) (lf 918828887084204060) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485877768) (lf 7600977402648716738632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 7158066364012550996100) (lf 909361) (lf 1071944681774759950) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 112163273244748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 134702322573461) (lf 7600977379558972555294) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 116009215361044) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 13624254603) (lf 3162371) (lf 93469226123300) (lf 13624254603)) (node (lf 26940786647049) (lf 105562780467216) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224227824150619963546) (lf 7084360466799689891884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023641) (lf 1004407181917274154) (lf 2023641) (lf 2023641))) (node (node (lf 44533509398543) (lf 3244331) (lf 1062963872007028816) (lf 44533509398543)) (node (lf 103915728511117) (lf 8264952076524132401176) (lf 103915728511117) (lf 103915728511117)) (node (lf 12953575601) (lf 954862085102796852) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 7674512142180183867400) (lf 794719) (lf 794719))) (node (node (lf 7822230218758660702340) (lf 3539285) (lf 8781496947082539794470) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 927840484519739420) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560226109437932765320) (lf 123158993305676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8707529812508821061644) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 13221601413) (lf 16443662515) (lf 8560226076996030562318) (lf 13221601413)) (node (lf 1008894837821472912) (lf 684626316250775568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16577454263) (lf 6862972514117985091624) (lf 16577454263) (lf 16577454263)) (node (lf 6510223377) (lf 122606956314666) (lf 6510223377) (lf 6510223377))) (node (node (lf 80999653353768227677749252) (lf 3178765) (lf 882796797167697958) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1008885489422041104) (lf 1400875) (lf 1400875)) (node (lf 11658617006051033448476) (lf 927836089292013612) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8120967257) (lf 950367285326413872) (lf 8120967257) (lf 8120967257))) (node (node (lf 114908697059465) (lf 3506485) (lf 801734195516096548) (lf 114908697059465)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 117111747322053) (lf 112162400469046) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 792708304429416456) (lf 876645) (lf 876645))) (node (node (lf 6715326495144419672198) (lf 3309923) (lf 7674692304856976687146) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 12885426204) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388872717) (lf 1004393985495842824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 846753699786424332) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13356032135) (lf 1103514964915290292) (lf 846758097832935444) (lf 13356032135)) (node (lf 55528088969221) (lf 86871082516496) (lf 55528088969221) (lf 55528088969221)) (node (lf 864791196094234776) (lf 7379535391378320605224) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 696403) (lf 122606686879780) (lf 696403) (lf 696403))) (node (node (lf 918828891648401540) (lf 3375385) (lf 801737501433020464) (lf 918828891648401540)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 35738356211759) (lf 105564793733166) (lf 35738356211759) (lf 35738356211759)) (node (lf 680011) (lf 1044957721713770556) (lf 680011) (lf 680011))) (node (node (lf 7674638247921714299016) (lf 3375425) (lf 1098975073886666788) (lf 7674638247921714299016)) (node (lf 97318524510351) (lf 900806791724777500) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512007) (lf 927843785873408058) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 8781415865796572561416) (lf 1990891) (lf 1990891))) (node (node (lf 14563877013) (lf 3408249) (lf 8781496952580097933360) (lf 14563877013)) (node (lf 92487031301390908245950482) (lf 6641584558137745408030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960662733) (lf 1004384090159480844) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 8707628891700623392780) (lf 16846250155) (lf 16846250155))))) (node (node (node (node (lf 1138821) (lf 1076488969238724782) (lf 8781713105571002810380) (lf 1138821)) (node (lf 10478164998020038606860) (lf 12080930868) (lf 8707800054874742849596) (lf 10478164998020038606860)) (node (lf 64324987412517) (lf 7527091324072197799966) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 122605076250638) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 7379382255801213173892) (lf 16443482301) (lf 9002812830075578630164) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 6715425569931664982032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001394393267) (lf 8265069178910537269288) (lf 138001394393267) (lf 138001394393267)) (node (lf 778329) (lf 1004407181648838694) (lf 778329) (lf 778329))) (node (node (lf 6420178585566483398790) (lf 3227941) (lf 1071960076145508412) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 94568200896536) (lf 33538124849165) (lf 33538124849165)) (node (lf 864796144299327646) (lf 7379562419573154644020) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 720654014831771656) (lf 6510321749) (lf 6510321749))) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 8560054953404329705510) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 94566053412892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 8265069196502723313736) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 2483101701) (lf 7315726385) (lf 855761998687010830) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 123156242038880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1098981675319574676) (lf 927828392710619166) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53331750412361) (lf 1004393986301149204) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 11476885643) (lf 3227907) (lf 104464342564900) (lf 11476885643)) (node (lf 10920940892388331929608) (lf 8265042144118633463824) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 35738222026805) (lf 819749698234925100) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 1044951123436044330) (lf 1827015) (lf 1827015))) (node (node (lf 44533509398537) (lf 3457325) (lf 1071984265401319528) (lf 44533509398537)) (node (lf 846773498580123788) (lf 8264961083723387158552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12953559201) (lf 12080578612) (lf 12953559201) (lf 12953559201)) (node (lf 1827023) (lf 765699906710355976) (lf 1827023) (lf 1827023))) (node (node (lf 2080579607) (lf 3473751) (lf 8781695105466144456742) (lf 2080579607)) (node (lf 3288702993) (lf 837769590141796380) (lf 3288702993) (lf 3288702993)) (node (lf 1663051) (lf 1008919574282502222) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 765699906978791436) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1006706695) (lf 9224480056519836713138) (lf 792721505279934484) (lf 1006706695)) (node (lf 1008911880453030032) (lf 783705503086903312) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015642841239) (lf 8264925063722461151272) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 122607493185586) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 95117487743115) (lf 3162383) (lf 1071947981517602854) (lf 95117487743115)) (node (lf 90068884478223274941366282) (lf 756688302966538264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103916399665325) (lf 1008900882584829996) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120901657) (lf 1062972119417978928) (lf 8120901657) (lf 8120901657))) (node (node (lf 88520417976457) (lf 3424567) (lf 1044928579017981988) (lf 88520417976457)) (node (lf 34637770743847) (lf 112160387203096) (lf 34637770743847) (lf 34637770743847)) (node (lf 125908377182341) (lf 954863184614424630) (lf 125908377182341) (lf 125908377182341)) (node (lf 942183) (lf 1062924286098178056) (lf 942183) (lf 942183))) (node (node (lf 1261056275853262868) (lf 3244397) (lf 8707718980185845383210) (lf 1261056275853262868)) (node (lf 7084346957107568115856) (lf 954875276826345500) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100344237589254090412032012) (lf 1004406080123928584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1044912086343516172) (lf 1925227) (lf 1925227)))) (node (node (node (lf 40133852274697) (lf 135805928259766) (lf 1098959680723779604) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 6862945479326081286160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565331456152) (lf 837761897721184296) (lf 105565331456152) (lf 105565331456152)) (node (lf 1728659) (lf 122607358050340) (lf 1728659) (lf 1728659))) (node (node (lf 43433863553039) (lf 3490073) (lf 1044931881311469616) (lf 43433863553039)) (node (lf 26941055131685) (lf 7379409281792660979736) (lf 26941055131685) (lf 26941055131685)) (node (lf 34638576148511) (lf 927837188803641390) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 1099000917242314812) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1204243) (lf 3506497) (lf 855787287454646308) (lf 1204243)) (node (lf 131403519221927) (lf 10603446300) (lf 131403519221927) (lf 131403519221927)) (node (lf 8486430125394151096454) (lf 1008908579166224442) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819))) (node (node (lf 14563877001) (lf 3506553) (lf 8560172052492199690288) (lf 14563877001)) (node (lf 133602945179827) (lf 7527028273677414498334) (lf 133602945179827) (lf 133602945179827)) (node (lf 130305886822541) (lf 1004393985764278284) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742797) (lf 6936768482219049484300) (lf 7315742797) (lf 7315742797))))) (node (node (node (node (lf 1138823) (lf 7449976937) (lf 87970459975694) (lf 1138823)) (node (lf 10551960965571011592206) (lf 12483584058) (lf 8781713131959281877052) (lf 10551960965571011592206)) (node (lf 64325524299797) (lf 837756400163045406) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405532717199) (lf 1004399483456716814) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 7379454317793767399556) (lf 137455329837244) (lf 9002866873271107174420) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 6863008529720864587792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911276699) (lf 954855488033030184) (lf 105015911276699) (lf 105015911276699)) (node (lf 680007) (lf 1071979318001647654) (lf 680007) (lf 680007))) (node (node (lf 7600842271574581174406) (lf 3162407) (lf 1062953976402378814) (lf 7600842271574581174406)) (node (lf 90673421238059478307651596) (lf 7600842268271616311320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701))) (node (node (lf 117108257235091) (lf 3440975) (lf 7674638259462424887334) (lf 117108257235091)) (node (lf 1450033) (lf 918829986595848220) (lf 1450033) (lf 1450033)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 1099008067021611204) (lf 720654015100207116) (lf 1099008067021611204) (lf 1099008067021611204)))) (node (node (node (lf 4630618117) (lf 860241) (lf 6936768483318561112078) (lf 4630618117)) (node (lf 106113677910161) (lf 1597560) (lf 106113677910161) (lf 106113677910161)) (node (lf 11437512780695877238806) (lf 116558836432926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5436465169) (lf 1004406080929234964) (lf 5436465169) (lf 5436465169))) (node (node (lf 24740957888523) (lf 3318163) (lf 129753110380580) (lf 24740957888523)) (node (lf 11342766217) (lf 8265060158517142978576) (lf 11342766217) (lf 11342766217)) (node (lf 33539064504349) (lf 102266124582956) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 1071972721200316458) (lf 1630359) (lf 1630359))) (node (node (lf 10035389090457605750792) (lf 3244337) (lf 765703198936973348) (lf 10035389090457605750792)) (node (lf 1062952877965025420) (lf 7527109335172172431384) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1614019) (lf 837769594302578742) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 855771899257929736) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10671562903) (lf 3318163) (lf 7674638261661448142890) (lf 10671562903)) (node (lf 4362477585) (lf 900822184887795740) (lf 4362477585) (lf 4362477585)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 8121032745) (lf 936836692819181580) (lf 8121032745) (lf 8121032745)))) (node (node (node (lf 9597689991) (lf 66528305913909) (lf 936836693356052500) (lf 9597689991)) (node (lf 417827) (lf 918813493921284112) (lf 417827) (lf 417827)) (node (lf 12282405017) (lf 7084360464600666636328) (lf 12282405017) (lf 12282405017)) (node (lf 114912724066449) (lf 127554087092307) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 112709673787525) (lf 3408145) (lf 846770199171924010) (lf 112709673787525)) (node (lf 96218878664843) (lf 819738698689249304) (lf 96218878664843) (lf 96218878664843)) (node (lf 12953559221) (lf 7822230230848925761582) (lf 12953559221) (lf 12953559221)) (node (lf 15101272265) (lf 1004407182454145074) (lf 15101272265) (lf 15101272265))) (node (node (lf 114909770817677) (lf 3359035) (lf 801737494051029028) (lf 114909770817677)) (node (lf 61027123585067) (lf 116558433779736) (lf 61027123585067) (lf 61027123585067)) (node (lf 8412670170696942895236) (lf 12214796342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349))) (node (node (lf 84122774184073) (lf 3457393) (lf 6936777509209513541680) (lf 84122774184073)) (node (lf 864788446912512144) (lf 13825064988) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912724082885) (lf 936823495659749384) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181262891) (lf 6494001588452941152268) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 79791760605864921497911300) (lf 13872496543863466164312) (lf 6494019607249497178132) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 7822176171160722800656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638710399019) (lf 7600923341861002149928) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632900) (lf 122608163455012) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 87420906365067) (lf 3440925) (lf 846774597218435122) (lf 87420906365067)) (node (lf 33538124898341) (lf 6420223625954293252120) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691405495) (lf 1008901982096457774) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 1071979319612260414) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 3227973) (lf 1071960072789655588) (lf 12013707411)) (node (lf 105015105904807) (lf 918826688060915740) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 7674692286165279014920) (lf 7315726437) (lf 7315726437))) (node (node (lf 3959660571) (lf 3416479) (lf 8781713125362212110384) (lf 3959660571)) (node (lf 133603213631667) (lf 6641602572536254922782) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707800064226900869260) (lf 1004399483322499084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 8560081960708442816524) (lf 15906726061) (lf 15906726061)))))))
set_option maxRecDepth 524288 in
private def p37856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa841518f931f2e3e447c68f7306621f543e68f7f0b2616743b4876d0f5611fc36189d51ef610ec1f649d5885a111c0c08406916b4c3c7af892d116a24844ea8913059e3d4c01e80bd1f0e37746f0840d262a3e4c19d833d0fb61e2c91682a1054e3e4429a931b1f2e105c21092bd1ef63cbc7c693218f2e11c423c8447089207bc98ed2710d861eb43e8531b9ebe3d4c489803d0f1648b41538f91054210346ee8de10f2a11c423c81c326363dec22c841510ea21cc797932110de1a347c6531b83861e54427844910de1b7436187ad0f994c562068f5304b24c547cb931b245a1d34140843908763dec132884f245e101426d8c46a6371e642068f531bba378415082a3054e3dcc7c883311efe311c3e687d5081e1da43b687ad0f563dec917886f088e4c6636d86c2a62b3d4c3c7841d245a3dfc15183311ee54c3e48982cf1ea600f405e8261261e3e443d793151ef64c6498e922d05424c6c7c693211f260a84992c7930f994c8629e8f53122600f491682a113aa25ec3ed85d3257a15247cb85790f2a1f3a98dc40d26360cec990833ca6471a340d85321888a14d4238531b8f2e10343d782611ea637746f0931b1f2e10847978445053a48bc0368853263f49c43e7531d9ea61e2c3c787911f263e5c7c6931b909e14fc91e53198f5e3d4c12c9318a62b4c3c7c887af12263d4c01e8259262a4c6613c82710efa4c5e15087cca62b4c3c7c887af1ea6105c7cb82c126271e543e6530f84c2244c46780a51ea600f412c8785245a09e415082b11ee627a419885351f26207c7ca87b506ee0f7c14c8123088a03447bd85cb0ba64c3c7c6531180de0a72987cf53082a105c7978f97261b014457c49e9881a09847a98f7f188e103c20e8f7b1f2e1114427922e9187230c4f4530b85ae003c3ad530984160824017530784ba247c495828300120b5a982c83b1f254c0e3fd8f92a6034a247c852ff8e56158297ec88709614bee3ee8f94a5f31dbc40a48af915e004a97bc20909594bd64278f96a5e73dfc978c52109994bbe1168f40a5db147c23949e384b60d0414082830876016c7c383851e4922c64a088b113c6218a975c899112202ba974c6790cfa3e34973c53f25cb17dc2b052e38a7a1e3433e854ca5c314dc7a045f38db61a4a2f2c5f30bca1c5247cc9fb1281232646488f893cf22fc4f352df928a27ac49752d790c6172c96b52dd871a3e1a452d2b108f1227644e86ff11494b6e0f5846ea5b30e2c79252d78cf219f42b08f8ca5ab01ac36152d38a7e1582968c06f0d854b3e3d487cea59b1ea43e652cb8a7a153443189812593276c4f252c7925627ec4bd52c580d20a6a961c8c313b14b064fd891ea57f4a7416c52bd8f0e174c3fd52bb9f2620ec7b952b98506016c79252b7912a3e4a95ac8b912454ace44a8f96a56307ac7a0528ba5163daa957c7db05a94ab64208f908fc71f8c955c7e50e294aa648f89fb12754a9e41b8f9091db124c47652a592424a8e4fe892ca54305e41f5528786ae3dac1a0836506c64a1a94fd29d12c523b63f382f0917f22fc476529d93f624aa94dc7e710114a6649089fd128518160ae8f408bff181437e85fe835f00842b781af0dc616ca94bc9bf11a525fe46889eb12fd4a564278408a52727ac48b529182a23d02947c78b008209e2946c7f101720bc2945c4931efd4a264158f94a50f3c947ca80b3250b1fb417752838e461b643a24f8b84ba016c1ac82829edf23747b4ca01120d3c8e3d48cba9e3b1e6c44d411f8d4e242c4f989b4823b047400f811e988f3d4c7bf841b1e5d2ace559864d0c82311a559cf1d188e18cc5594f1d8c9218fc6c74c47957a18e45584bfb80b21e9414149f7988e1f0466249f581661f9c179498d931a27d4793835d1edd27d61b4835f1e3926367b48f2306c23e2a47bc7b50fc22072463cbfb17ea1efc61548c593ea27dc46288c7131a23dc2c786a303b14a064f0898ca4ff3d7c7b983431ed549f639a86df0cc61d125fdc7c10f7a2fea3eac7d50eba1f4a93dc7350ce21b643614f5585560a8c7aa52798e6a194c2de8624a4a71cdc929527784b6096412e913ea4eb02b419280e4a4e70e0c76852718b3a164c3614ed18fda205a767ced11d9e1b0a702ce051c0e1b0a937c51b1d012146361871510a221da445c88b11121dea2dac205005d16be2da86ad0b5d2be629f868d0f3a15823c0c78110fa1f12578c34101e62bc23f4c7eb0fd21c52578caf101ee2be2936c9ff134d49ae38f868124d3084c933c9a924cb27cc47f52638e36084c39e926191fa27fc4e1525f8b72175a92ec5c50c55496e36f87350cae494437e8742a4b31ea440a52578e6e15ac2de86510c49495644382dd09b612ba929c56b0c5149462b587350cae1892927c7350cba1c943a1524d910e228a925c5011809206e3f682f29033206c3b38818a493076c923c907140223ba255c7f10e29126624c80b705e112a62558713095149160e28203046d490e1c7829e99771e543e54bc78ffa200c3bd4b9599762f1c25c8b94997712ec2638cbaa4830efc32480c9027948fe39981fd246d48f63ff88050ef548ee1038230a4730f9421e523789e248d234bc66f0d2e1b9c341523583760882919cf951f2620947b940af815602bc38a523184ba0d7c23f82d4a45f05fc203522d84b209d2915c04d01cd) (ReplayFast.packedGroup 6 0x3d4c3c78259068e0bdc05382d3125e27ac48b827308423cbc0f781a881fb01742228f7304ca3d4c12c88ed13aa26ec6ed933305e63dac95687691092213c14f82991f2e008402a806905821e3c2018f251f2210342148467014e09cc7bf891313f624ac46b89c9261e49fc23f8f951f0e144c40b821d0c0e03f2956c265088a102c01092a7852e0a7c16087b52601376e13287670ede0a7c010840a93773dcc02e844511da099495692a7004201a4145840308163c9421487611efe19ec48989fb125626ec7b587cd1bb54ab67b9805d0f6a1ebc98049bb814e26ea953cf7300ba1114132829d25130b04956527f8fba1e8c98552319ea60bdc22282650cf6244c4fd892b1376029c792924307163e547c38ddf8fba48c26edcf911ee601745ffc3832511275622288ed04ca3d4c00f80250142100c205842b08521da47978f7f053e0104185867b1226245c4fd89eb125623444dd8f6b070202b47928f13041e4bc24ddcf530616096416b930f0fba11fc96e8f9491db09941a088ed003e009414f8769081523b61a0826511da0a7c010806908163c943b78347265123b61a087670f6a0bcc7ca83491ed501767b982651ebe01741a0834d24fe0d3c1a58f251f2a3e1c05987ed093a0bca02ecf5f1ee609947a982591bba378402e89fb122619ec7bf842911da22e413a80310002000c0228041007a3e347978f130a7e05fc0d481b103de07840f5868b13761d8442a8853015e1b0c017856f00d615742f38715092a08342018443046926ee0bf82651ea609649178409087211ec249827f1ed6248495182d291733d4c3c788b91f2d23b61328f5305ea0c3417b830f1e263dac7c980ad11d922e67a9878b256d1f7e0bf81b08cf73d4c12c84b50616120c7cb842d0cf63e4c3c5827304ea311c018804502fe4c8c7c6467b84ca213c4ea842d1ea609646ee8de10f3212141388275188e1e443c2922f1f1a3e44224853f00a21a34938855e890b1e647a98031008a010401e8f8d1e5e3c4c29f868d25c9120e12c878f083a09ca02ecf5f1ee60f8c1328f5304b2247c49588b917fe10342158429085a3cbc7bf8f9706164a9c9798f6b25ae121423f848325763d4c12c804104e224644ed89e50f1e377c6ed931505ae1d543ac87df05020a0c430886300ba21c433d843d0dee25544ff89baa62b3d4c3c78259001202941418f130eae1e944318f910cfa1e4c7c6804f25d14bce97987ed0fce48ca979cf5304b23dcc7bf830b008209c448b89eb12ca23449798f13041e4bc479280b305e20bcc98a833ea5e73d4c12c8f7306160104138891913b6279448b89eb13ae24544fe893d0f1e02b417882f3065a3e4c919838707123e1c792852100b60f0414181230eaa1d5c3fd88630b9619f4073804f1f194bc60518127019d4a9e7a982591ee60c2c797804104e2245c4f589651ebe11ec96b92a71ed522e6495891f1ea6096421c88b904fe1e843aa87a70012016c7ca8f2525e20b5c7b587ed07122052978c2651ea60bd4186830b05ee3c4c7bf8f6b015a124c1c482ea97ff3d7c7b982651ea62ffc2018407109e3e5c9988f530f1e11ec12c92d71ed612742498f871efe148420e932d04e54b5e495891f05aa0b4c3aa800905054a9e23d849d25e23e1a62fc47b1ea609649578f6b093a124c9798f8697ff24ac7af8f7304ca3d4c12c8025003200b40bb8183030205fc797804118be4cbc20287610ede212442a8853109e3e5c3c7842104ee245c48c89eb13b6275c47589e526662ffc17892d71efe0cac7c988631bba378433c867d1f1a157c93892a6a5af3d4c210878f266a3e4c96b87faa66b3d4c21080411bba37841968f13041e066c33c867d26573e34982c5e50ac12ffe7a9804104b210843c782771232276c4f2892b123e3dcc7b5930705aa0b5c3d38009014a029c7ca827f1e263c945ff930506724ba44315305866a4c125ffcde119520e447c3847f09d213dc7bf8caf26562ffa999cf5305ea0bdc1788f6aa65f3d4c997933186160bdc945532f88f63d4c797804104b20b547b5849d09263e1c7bf8c470a4209c448a891713fa27ac49e89650782132c091820f1e260394196930498bf3d4c0bf8f2f008224ac48f8f5f1ee609643a7875505020a0c004805b1e4a317c23d930f1ed612742498f871efe311c185852104ee4cb648b89eb264f2594266530f84b20bdc1694c5f8e9e1f5c7a9817f1e5e01040c08183004a3dcc13282591bc210143b0876910a6213c7cb842104ee245c4f58965261e3e4c99382cd1896317498a8f6b0fba3e541c88f8708fe13a427b8f7f18be2fbc995c53704614c3e3eb87db261e4ca61798f6aa64f3d4c21087d71bba378499382f31ed61f747ca88170c421b0c3e592710db63e3433e8cdea64f3d4c02082590e9e09dc48b89eb12ca1f5c6f093151ed61f7417b8f9505a60e447c3847f09d213dc7bf8d1f0a6e08c46085315870a0bc41968f8705ea0cac7898f7f041e1484268530f8fb61f647b583891f2922e67a98259087211147af82a3050122d60528f53007a3e1c12c8913116a0b5c169874f0fb611ec23f8487245a09e47c98f7f1ef60a84206833104ca3dcc15882a31f223d7c3d78445053a008420148b592263d4c01e8f8704b237746f0892f117225149878f5f116a09e413887510efa1e2c3c787850f22)) (q (ReplayFast.packedGroup 6 0x3e1c7af89d30a6a1394197832306623c4c7b58f9306ae1f6c05288b5253a0b5a4e9c4451ebe110c7c38449088e10e433d800f00ba09947a98ddd1bc23dfc95c8f97109e4a54012817f1e5e311c02089d325123e44956927ea5133d4c12c87850f4a0a9c13c928913f6244a93fc2c708f221bc395927ea573110c7c3867b001e017495c8f7f1ea6107442c85231a2232bc23f8f6b064e227295dc1eb08f14ae602e92ad8a723d02953c04d03514a267a98259123e24ac14087c506820d947b5881b1f2949fe36e931d0d2148c62f3871493a73d4c12c875f0efa1e5413c8f9112261e9415389fb123e274c14083571ed53b4633d800f04ca3d4c12c84050806213c0bb817f1f2e3cbc3c78041084209e448c89db11d606540e884728cf73d4c132805d001e181c7b582ff1efe0bd433d460785ea181c7bf867b8a6a1392303cf53062e0c643038f12801f01741328f5308523dfc007831705fe0c647898f6b0c0f3e4c05687e724fd003e7a9842d1f2e1e3c2158f2f008210a47bf840d00ba099412c8279122627ec48f892b0cf6003c303840b0872110c2228f871ebe1f147b58325015a49fc17592870fda317e1b78f951e4a1e9c4e4c05b050d1f161ab847f05aa0b4c3aa8009050d181e7a982590f1e10340208279122e27ac4eb802500323d040ae927501ca039c7b583330c0d1e060168019004a37746f086790cfa3e343e287811ed51f16192927f251a1d7c3f785610bea1c523c0c67d1f1a3d4c12c878f008209e448b89eb13ae1e043cb879b1f2220cc7c947818cfa3e3433c802d00323d4c3c7856125d2181e2e58f930b8b1f6c3fd400f8cf63d4c12c842d1f2e1e3c206842b1e5e010413c891b137e260c48c89db11d6245c4f588d113ae244c4fd892b08523dfc1328ddd1bc23c4c107800f0f8a3d7c2e282a71f22181c2058019005a05dc0c0819b0cf219f47c687810f2e157c93887ab0ef51e063af87810fa7172c2b046079ea610b47cb878f08563cbc0208ddd1bc2111c22487d50af249c430347c580ba0994222840b00420a5c1bb837306d63e547c38ddf1ed51716789800f08563cbc2148f7f041e19ec7a98259085a3e5c3c7840d008209e448b89eb11a2244c4fd891f00ba09946f087c51392274c3d087a50f4e3e447ca83711da20bcc2e280b30c4a15ac3e949d384ca3d4c12c89d305e60094059840b1e4a10e402d828493a73d4c12c834106de4ae24e4cf131256247c7bf8f5304b23dac05280cf0246272416b92d70eaa11fc7c58f871e4a14bc1bc83de93933dac1a083571f0e1f5e29783de8f8b3c4c007842b1e5e10a47bf820f0cf63d4c12c842d1f2e1e3c206804104f224644ed88eb122e27ac4b288d113ae244c4fd892b123e01743eb87810b961f14067812313923dac16b834106b60d5c7ca8f870fc214bc19e83d69393134428f83e105c20f7a3e2c7710ebe3d4c020826504b2002400680a503363dac33c867d0fda3e347ca85610f4e0064142843908151e063eb8f530f1e034c0528f6b0fce4c0a007c42b1e5e10a47bf820f0cf63d4c12c842d1f2e1e3c206804104f224644ed88eb122e27ac468891513fa274c48989fb1392017413282a1058e0ae422e8f911ebe102c3d28019005a05dc0cd86790cfa3e343c0875f0fae15842af85cb0af2034c3e2800f10b61d6a3c0c67d1f1a19e43d2820f1ea609643c7804104f2245c4f588d1122a27f44e9891313f6247c94480d30b96156c2bc87808cf710b47cb840d08563cbc02e867b24620b1c62f52899ea609640508009014a0a0c7b5834105e549fe19282f0a46310342158f2f085a3e5c33d80fd18bf21f47c848d78ade00ba33dc8491ea609643c7804104f224644ed89e510c103f63b487610f9901761328f5304b237746f08f7300ba0a8415182b11ebe3e4422287af053a007c010806d01fa100c205840d085610b43b0876f10a63cbc7cb933300821e3c13c891b0fa226fc2bc92711306181e7c685138a7a19f42a540fd9ee63d4c02e82a31ebe0a84222826505623e443d7829d00d23c94036806f0046008414c834104b237746f0847b01fa101c206842b085210b47978f7f1f2e01043c7851306163dac13c82e91226245c3bd89fb13d61e4c495896518be3e4a289c25905ee029c169892f13d6245c13c40fd8ec2214c1fd86c308ea1b8c3e8405d9ee609947a9825900ba111407e847b0c0e0d049448f6b05ee144c33d9231053a3dfc16084291172125c7c888d70eea2124200884f1f2e4a9c48989fb12562724987927f014e3e541c78f24a54f3d4c12c8ddd1bc209cc13a84210062011401e8f2f005e3e3478980af0d1606c246bcf5305ee0d041328259245e235c7978f9500820e3c13a8f251226029c4fd892b05a519ee7a987690f6a1ebc7ca8f910f0a235a289c47b1bba378400a802100de01b4034867b1e4a214c42783fb0d86144c7cb52899ee6017407e86071bb70e0c4eac82f1f29181e22282650c0e19ec95348d784ca3d4c12c82f706921f7416a892f13d6245c1398275081a01049178f2e8cf711ec22282651ea6005400f802100d2101c792840d08523dfc33d8913122a245c4fd89fd13d624ac49e896511ae3dac4ddc34711db029c98748d79ea60c2c24e8f8706a2148462f83c11f26048c0938f13065a0392303c44504ca1da494482988a27) (q (ReplayFast.packedGroup 6 0x3d047978679085648bc4248862893f171c7c98f530b8a4afc7cb878f001e11ec02e826504b2127c19783251efe3dac97287db25fe09e4489891713f627ac49589d7255e0b643fd83410646028405385cb1f0e3c940a380e7002a4bbc08b52ff8b8e3e4c02e849f064a3dac3ed85c5257e3e5c1978f7f25ca3d4c3c7800f08f60964001804105b23cbc497892b085627ac4fd891712c609cc26682a10a3e11c224fc5c70b8a4afc00782651ea637746f0849f006201140208f8d1e5e14fc215922f0ec2215498288a30e5a4bfa982c42b092a06c439592dd8e2a02bc982449f8b8a4afc7cb82651ea637746f0849f25ba103421084071e5e215402681b1035207bc3958715015e1a3c982c5e701d94b767a985c5257e3e5c3c7800f08f6096413c891713d6259496e8f6b092612747bf8f870a46133296ec91313f624ac2e38f931ea6003c23d805d04ca09643ed92af05b20d0419180a71f0e3c94297814707b9127e2e38f931ea6171495f8f970f1e003c23d805d04ca096424a84a5093e3dfc7b58f8725ca1f6c191827905aa233e94e89128b8f3d4c2e292bf1f2e1e3c007847b00ba099412c88cf0b8e082c24a84a5040e127c7bf8f6b1f0e4b9417f832325ba09e448989fb1256377c1698f95014a029c7898f250666051c1be80e5002a045a96ecf530062011401e8f8d1e2617dc19980eca57f0994216884f080d0c8e1ae835706463c940348f5e919f221c00745c78b8a003c23d805d04ca3d4c12c8ddd1bc2171c2e585e511d23e347898791008a4ae497a92dd260a3dfc21484930a6a0cc42038f6b0ed21dbc44c871525e616f4091881301a23e5446787dd257d4c1600792f51ea601143c8853d0b8a09649728f4104f219e448d854d260726fc4c152f59ea60c0418b928aa5bb11ec1328f5304b2034c46888cf13d627ec48b892b04ea09e4150840d25ca101c7bf87690926123c7b58f8705a60d041ab82991ebd4ae605080a501463dac79283270fce4a461b782ee9e83083c7978f41085607ac0d645c78b8a003c23d805d1ea609642e382f506620c9c1998f7f095e3dac789852f007a029495c930505a60b643ee8f9525ba3e4433d891713d623444b2929105720f447af83591e4a4b94267820f1e5e3d0411681eb04994b961328f53081a107497a8406a5233d4c01e805d25220f7c09180cea5bb017416392db8f264b3295ccf53007a096449789eb122e19ec7c892b9081a10b497252b980ba0b1c2e2826501fa101a948c20f1e5e3d0421592da8b8f003c1328f531bba37842e38493093a1f9c7bf8f8725220bbc05680b91e261c5418b803d1efe003c23d8f532606224c48b8f9713d610742919326a5231f9c2e2805d04ca3d4c12c834106d60dc41b78f5f1f2a3c943d3805b10121d843be879b0f26101c7c68f91081a0114153827705063b4696089128b8f17141328f531ed6171c17f92b91efd171e2e380311ed6003c23d805d1ea6096496e84af0a5e3b447af9303122627ec495930507b20f7415092d706b24a4479253059ea609641a0837b25f60b52981c05d0cf63e4416393018f262024978c7670f994b967cb878f04f13b4629782b906e60f622e3c5c504ca4ae42e3467b9ea61e1412c92e48b8f3d4c7688f7f1ed60bfc02e800f095e14bc9788f13007a028401485c508f609946ee8f4125e6054405d86fd0b8e20243b087990f36101c7cb842b1e5e1a5433d820f17254bce7a9825907c20f7415082c706823e441698785125e4a4c13a52f180ba4ba630280ee9da33dac02e8ed11e2618140744ed19ea600f496e8f7f05fe171402e82651bba378497488090ede1dc43f284070e2a10ac216872b1e5e3e5c33d8ed117254ba62e2800f08f601741328f5304b21d843be8407081a10ac13c8f2f122e3b444f58965099d4b9613c827513d21f4a96ec5c504ca4ae6214840725131d843b788088b8b003c7a98ddd1bc2009400c81830b8a0bd49448f7f0926125c7b5830106063c4c4e98f92a5130bd40078f531bba378418b82ff06323c4c7b58f93094e274e07688e98bd217e438a45c59ea605fc7978041001e0fe40c18177005a0064012847b00ba09646ee8de113a63dfc62385c51f263b449448f970f32221c267896513d6245c474827903361e4433c932aa5133d4c02082590f1e09e448b891913d6276c4b288eb032a132c0e892ec9da3083c7a08f1302ba0ccc07245c582fe274c6238f7f1e5e0064012800f08f601747a982590f164a3c48b89eb13ae2594267820f1e823c4c0ae927501ce3dac2e585c493a73d4c0bf8f2f0082003c1fc802108f6017413282591172124c24785351ed63e1c191878108423e5c44a8f93255e24bc4f5891704ea0a8423847d3854e3d7a3c0cf5304b209e448989fb12564abc16a82d31f261f7405383311f2a3c941be8ca88cf737746f086790cfa3e343cd930486470d041ab8f5f05720a5a007c05d04ca3d4c12c800f0cf6274c20284030ec21dd4424884f003205fc7cb8f2f0f1e01042108279122e24644f589db13ae27943c08f7f0a6a139419183311ed63e4c43187db0cf219f43fd87d31f191e0602e92ad00ba3d4c007826513a610144278f97080605fc79784210cf609643c7804104f224644ed88eb030605dc7688473041e074478987810331274e33d800f00ba3d4c12c8443088a) (ReplayFast.packedGroup 6 0x3e2c48f892113f627f448989cb1e8222547cb878f109609dc003c0070eb53d060078f7b1ea632ae20b92b293c7003c7bd8f5304c60db41c38f731f2a1e9c4f1891f13f6244c655830d06160c3c7898f7f1f2612446274cab801e3dec7a98ca998be105c2078f971efe22549194c5f9ea60964138827300620114020803d0f161e3c7c68f2f1e263e4c7cb85f715f1313e3f380ad065a0bc24f2c7b51029276605b871493af0db43f382ec93070dec97d8f5304b20d041bc82d7014e3c92077c799113d03ae075801701dd13f628f84fc92cf0d041b581af1ed524d63c987af057a1f3245cc26508aa1ebc15e837305311586132856086471f7419148b59f2a3c943e2c7dd06c2029c16b468786ea1ebc15e92c4892f016c1ac82590d0e0a0c3a6875504e6233c24b468784b2247c49089fb13fa244c49682730e9e125a33dcc4d18960fd462745ff822e019c36145c593b6259a2b0c17f085e4a5224bc0a706b20b5a191c35b0f4e4c1a06ac7230d25034e037829a80bb02cc948400f80ba4ab424b8f7f064611147af84431f0e003c1ff8449088e0fd421c805d04ca3d4c12c8ddd1bc2034c7978c47008217147b584a5094e03542b082f525ea0c649438f131f2602b447487e705de0dc41b78f951e4a1e9c404805b0f260a1c7c8891f054e27ec48982768ac317147b58c471e5e3dfc23d8f5304b21584489891713f627ac48f89650bfe4a1c654837118bd17fe1928f13041e133a06acf531bba37843c7878501a915867a98f2f0082311c12c8ddd1bc215822e2cf531e5e01046238f7f04b237746f082ff0bfe27ec489856184f219ec3c780d59f2249fc7cb40d3892e3dfc19184451ebe110c7c3843900ba3d4c12c80d301aa0bd419383331ed63c4c1ab85ff13f622d206ac0d3092e3dfc0078f531bba378406a8f8d0ac23dac17f8de11bba0174007849701a603547c685611ed60c8c2228f5f08863e1c7bf83f508723d4c12c85ff13f6244c2e2867b1f220b1c99045c59ea600f478985f70b891586028879b0a7e129425385e50ac22be42e3c72b113d035606984971efe0c8c2228f5f08863e1c00783ff07ea10e47a982590a8a1e4402280d51ed60bfc2e3891313f617fe48f892b0f89171e7bf8f5304b209e413a867b083a0a847c88f970f2622e20d7cf5305fe09646ef82d31f2a029c1be8f2481ab099419184451ebe110c0698497001e0fd421c805d1bba378425284a701aa4bd478988e90b8903563f38f87250e3dfc7a98ddd1bc203541778ca90172107438a88931f2d03567a980450f2209641b8836f1f2a3c943d3805b050e247c4fd891304ea0a841f08605257605b2069c4971efe0c8c2228f5f08863e1c00783fd07ea10e402e82651ea609647c9878b063224d4489891713f627ac48f892b13ae171c3e28f131ed6129c069928701aa3e342ff85d319560dc47ca87d90ff503564ec928a81a73d4c132800f06460fd4223844307fa11147af84971f2624d448989fb123e171c789803d04b210e47bf831912563e1c3e28f6b123626fc4c1878b089237746f082e313ca0d8c79280d30cf21e047c6853f00a21a1c96a802e81a73d4c12c83230872125c7bf8319126a244c4fd892b088a3d7c2218f87123e1f147b5800f05ba0b8c132805d07ea0ff42e38f13122e27ac4688f4101a6172c2e98f8d0a7e01442b0855b005e1e5c0d740d39ea600f412c80d301aa002409192b9050a0a841ef52b98f4a3e44958c2c707bd27967a98259064610e424b8f7f1f260c6449a891313f624ac2228f5f08863e1c48f87c51ed6003c25383f507fa171c789803d123626fc4c1891713d623444eb878b13ca3d049458f8d0ba6034c00487fb25571d54143528b80a206c24f2cf53007a3e4c3c586790f023e344ecc68d0d16228a49acf530646003c1fe83f5126a00f42e38f12926b125c7bf8f5306321e2c191800f07fe0fd412c8ddd1bc209e413a867b083a0a847c88f970f2a4c8445cc86f0f9a1f5434487ad0b591e0629e85d30a99171e02692b10351171602692e8892f0c8c2228f5f08863e1c00783fd07fe112422383f508f601741328f5304b237746f088b90926125c24a85351ed60d5c2e285c71f261f6c957892f126a27ac4b6891713b21e04789832f13ca4a2c02680ed03621cac057528b9ea609646ee8de11e5e0104947842104ea3e5c1538f9124ff1e5493f49e58b961fea3c0cf5304b23e1c7af8357255e24d44b689d9126626fc469892f13d6245c49589fb0fb614d46ee8de1007a029445a878104ea4c6c1538f971f22108495e8f2f1f1a4bcc29f805124e21e5c091855d0b9603422e3c5351ea609646ee8de10662171c4f28f13007a4ae4169892f126627ac4df891711a609d41538f910f264bcc09180d10b96202444c92aa93cb23a424f45c79ea63cbc44a80411f2e10843c045c5801e124c7b5805d092a125c7a98ddd1bc20bd497a83031e263e4c47492eb0c0a03aa24fc04d08df4bac0764323801e3d4c2e38f9306460c64181928a8647171c7c98f530b8a4afc7cb878f001e11ec02e826504b2127c789803d13ca3dfc2148493091e14d47b58f870fb6029419182d90f0224bc21089eb1e5e245c13a82a1256211ba4f2cf53093e3c4c01e85c5257e3e5c3c7800f08f6099412c92e504f2245c48c89eb13b625944f284cf041e)))) (q (q (ReplayFast.packedGroup 6 0x244c1348f13189e3e4c3c5830f006109a67a982a3001e3dec12c830d007a317c13a84170f164adc7cb4011800e3dcc7a98f5f0546003c7bd80031f0e10ec23e8f7f090e3dac23d834104b203c402d839b04fe1fb448f892113f627f448988b30022317c1f381af1e2600f405182750ea6004a0d7c263015a0ca4178401184c63d4c1869333015a3c4a003c0031f0e0d040078f7b1ea609640d78f97082e1e3c425800708f6121c23e8f6b1efe098c1b7836b06e23c947af8f9500b610ec3d38287123e24844fd89fd1226250c1f7800502f209e479784310c0d001e0078f7b035e3e5c4258f530f1e105c1a0825904d23dac0038f5f06ee0dd41f48f951e4a029c16d892f13d6245c4a289cd07e2001400882790eb60c0c3d18f93126a3e42003c2691ed6003c7bd81af1f2e212c7a9841700063e1c1a0825908760fb44a389db124a24c41918f2506fa3e543ee87a7000d0c8e053805b25560b6a134c00f1ef606bc7cb884b1ea6105c0018f87068209641b7836b06e23c947af8f950876016c3d383ed25320a1a0d7c0031f0e0d040078f7b1ea6096419182690efa1d343c8878b1f1a3e4c0d7836f06d60c9c3f38f251ebe202421d805b0bee22541438f131efe247c18b847d081e148c4fd8963099906be191826900063e1c1a0800f1ef63d4c7b5848707e63c941ba8f5f035e10ec49789eb04d906be0018f87001e3dec2438f53064609a43c58f93068206ba136c7510e9a09644918945050209b41f643f380060fcc7a9832304d21e147c8878b1f2603c449a839c87e70c8c134874d00063e1c1a0800f1ef63d4c12c837106ee0df47b58f5f1e4a121c21d805b014e0a1c95282da8647000c7c38341001e3dec7a982590eaa0fa47af843b07e63e541b8837d090a3dac7928f93090e016c143892113fa24b40d7c1af06450fce0078f7b00063e1c3ec8f9307e611f419143f386823d4c12c83e91ebe1d540078f7b00063e1c21d87dd1ed60dbc792805b050e24844fe89430fb23e4c3ac83ed081e0c8a1f4c36b06ee4bec7b5426980063e1c0078f7b04d21e841f4843b1ebe0ddc15c8f950f464c4c7c843e98f42000c7c38341001e3dec7a9825907d23e541b8837706fa3dac7af8f25090e1e9402d80a71f220b6c3ca892f13d6248c98b827e87d31d5c0018f870682003c7bd8f5304b21e9c3d18f5f1f220dac1ba82bd1ed63c9424380a705b624bc49689eb13fa25144b483f307da13f40bc840d114a3cba134c2691f2612141f48f94890b000c7c38341001e3dec7a9825906e20ddc1be8f6b1ebe3c94237843b00b624bc95a828688df09642438303255d0fa613488211f250c8e44a8f7e84df051c0724269890a000c7c38341001e3dec7a98259112a3dfc23e840f04d20bfc18b8f6b1e260dbc1b58f251ebe016c21d8287123e248c4fd89eb122625ac17a82770c0a13f415083e084d3003c7bd8f53081e000c7c3847d0682096413c891313f6247c49582d512ce3dac7af836f087627247924007850e002416d400386823d4c12c8003054209bc7b5800705ea0bdc18182ff060209ac7b98f931efe3c4c1b9837906f614b47af8f251f2a016c05387dd0f4e09a416d892f13d6248c4e6828708720c8c0078f7b1ea609647cb846f10961d6a134cf5304de3dac00383031f260bdc7b9800306e63d7c1bd8f950f4e1f741bc8f25014e016c1808f1305fe3dfc135826905ea0d040078f7b04b222547cb884b08de1d6c4e8896d124e230414383e9002511be6ee8de10a7a3e342fb804f08dd09be0018f5306da0dfc7b982a31ebd001e0018f5304b2001c4f5892f13063dcc1518f5f071a0e2c45a400780060a841a0800f1ef63d4c12c891712462734137849f06e60de41bd8f5f1e4a3e5402d87dd0f4e0a1c2978439000e3e5c2c984711f2610342428278800f096420b884b000e09e22c9cf5304b2164a24fc26f128a245c00182a11ea63dcc1518f5f071a127c919459388e2103421a928f1e5d127e0078f7b1ea609646ee8de10b263e5c20b884b04f200140228041007a0fc47c68f2f1e2612042fb8f7f066a127a2c9c44b1ea609642428279081a27a4295847084df251445b80030542003c7bd8f5304b21d443c7826d1f2e09bc797817907de0fc421c84811efe14ac191c43308e109be7a9878f1f2e1e2c7c987911f1a000c13787530e9e0d0412c80510d1a2be42e585f71e26029416b8933137e234c06883231ee60dcc1bc8f5f1e4a016c009843502ee06c2191c0031ea60a8c09392d91ebd000e0078f7b1ea609640018f5f06e60dfc1c6838b1ee63dac7ca8f2505ee1f1449789eb122e32a2018c00f1ef63d4c62f84171f2e096413a84852465000e1a0800f1ef63d4c12c89e31ed6272c7c9878b0fb60c0c191840d082a105c7978f9700620f9400089eb125e0b5c001800904ea3b4413f400184b2245c4918275000209fa018cf5306061e2c12c8ddd1bc24abc96b892f13f627ac489892304ea00c40008045007a0a0c13f8f8d1e261e843d284390a7e1e743468af90bea3e442af81b30bce06c42ce859303c205f442849cb9956272c7bf4cab93c63dac0078f7b1ea6103c17f83229397003c7bd8f53139632ac191c9e31ed63d4c62f849712263c944fd839106463e524e5c9e31ed6003c7bd8f5304b20bdc7b9837906f63c947ca87dd0f4e) (ReplayFast.packedGroup 6 0x64c10a52bd9216255c22048bd802626fc45e4caf90da32ba95dc7930ef54ae60db81d68d2719c43958692a56f01d40ed52b39516032466652358e6613ec91a52af8d7e07e2956c59d11bd4aae94088f4935b271c4d648e592f22392954ca6911c13d960c581d29eb33e6c7ac82a71ec9266e500899aa533221c26c892c91db011c07241dd84c623b20e9c1dd0d3a074a948c7271e5f1cd411e8f2ea51719bc365819310be1c7c34149a98ce226a2943c0c90c6a04f2136c67104d946c63e186d300f2159431d858e93bf27844ef5145a34a46c420b91448d1f1cb444d45518aa21a3a2f9c6710e5621b42f952858ed600ba6eec6cd1bb932be338872b195d4a0e1d2919ca4ff1cb44505265831a085291dc94503ad23ce39080c911e6499410952398e72072c1038236a4671ef42c74f9783fe12fc0c582149f2b03241094f93833e00ba7c6c1930e3e217c3a64f878e3e3dee0c681b70ea53dae37f8701095922d639c88b49ebf1cd479749258e021be44924961a4da27ba4aac089010600ba245c43d091625544ff89609e8319bc2a3867e92a728044a94f2f8dc21d1a792c565136328044d886a68d271b7434949a193c22682789c07703b5378626f85c790da171a6eec18d03ad164e39a85929bb721c491c4caf834a1a4a655c6750e2927a626a89e899531ce4281923a98bf042c92b40d58ce20352488c97912212ffe39286610e892be6389889e950f242c21e895793e6255a538c9c514d327cc47949eb8e4e27a6443889e925706e427b89e8920f24ac48349e98da21cbc10089430441278e295905a93ab01340d489d1804a03b24e6c36123dd272e0848624939319c434949a98a9e1a3a4c1c6710d1d25de21484e492d706dc36681d692d305fc201496783fe12ec10a495d83ae251e10a89458b3a23c227ec1fd036e13f41104943a48e075a04fc56f0d85027604e8015013d2506393889e92771e4c3e74931831a1d36337874c925b0fd4256492b94022702493c7390a0e24960e582309247271c4818214923f081407f822e8ea71b343378752922f25e44ae48fd938e25da476c7e705dd234e0928212916f081c39c923b095a07140e58406916b14340e5923a91670a4c22c48a58e6613b4100822090a316443d1c9a70eb327fc4c4475793e626a23a9c68303ae1d464d389ff11e11d3e4d389ff12111d3634189a913e623fc10a460781ea04fa302c9c7121d16764ff88fc8b271c9c3a3452d83fa48fc27ec215093f241c50088fa890b06fc91d43f38e6a4a0a1f5c6d10e790a1e102823084eb011413a426d8e52153c34840d3815a0e0c94240318f721edc36140118fda2052007d2bf109e00b43bd400784c21ee4988400584c211c422986c30f72034a000c00f1ef63d4c12c8ddd1bc2001c7b9801100020bd417b830f061a0c2c7b58f931e263dfc13187e7189e02b424c849b11d2000c7978041082a05e4002803104ee244c4fd894107e2212c9594031800e3dcc7a98001061e3e4c1858f7f0f1e4aca002cde11bba001c7b98f5300020c3c7c982f71ed60c2c7bf82f504c61f9c24c830d1e26313c24d88e905620a1a001c04d01d9000600880071ee60d040078f7b1ea6096413680311ebe00047c882b118be244c4fd892b128200141f8800d261e000a002c26d000e3dcc7a980011f220ac462f891313f624ac0188f5f00220d0412c875905aa000e5ff8f6a8003001c7b9800104da000c1de8c5e800709b40018f87000e3dcc0028f7f0a420044996400584da00440078f7b1ea609641f58f970f1e212c1f984311e5e01040bc800487e709b400880071ee6000c7c3852525c2344426d8cae87d709b40188f5f05820f9e3d79312864702b4072426d801e3dec7a9840f1efe105c7cb80071ee620ec95b4001800e3dcc0018f870a4a0002018c0071ee63d4c151800f1ef6000c7c3843b00220d0412c8c5f122627ec48f894104fe002c1f5400584f20fc447c8912800300440038f7300063e1c1a0800f1ef63d4c0028f2500023d7c1c789d4800310ec15183c1127e27ac1368000800b001c7b980031f0e0d040078f7b1ea609640028f5f08760a8c02d83c1255209fa002c011000e3dcc1a0800f1ef63d4c00284171f2e00c449d89fb125623b46ed8f6a800b00440038f730682003c7bd8f5304b220bc7ca83831ed6029c987892f125a27ac4fe8917128a24f40188f970f1e212c13c800507e100c60038f7306823d4c1e082a105460ac44178f5f1f223e543da93128023000c7c3800f1ef6121c7b5801107060e04003803102de3dcc7a98f13061a3c94093832305420ac47c887af07ce48ca1f4c797263d0f9e7c3800f1ef6121c7b5826308fa3dfc23d8de10fce0cac24c82f1003e0a74228823714d213b49708a868647001c7b980031f0e003c7bd84871ed600441c08f2500623c4c0938f53007a0c340b7847d1efe096419182750f161e147c98f9106560b045384323800e3dcc0018f87001e3dec2438f6b00220e0479280311e26049c0518f53007a0c341c18f9508fa3dfc48b89eb11a20344919882b0b961f9c19582879f2209a63c988088063000c7c3800f1ef6121c7b580110706098c23d8007189e48ca008c0031f0e003c7bd84871ed6098c23e8f7f08f6001c7b983411ea609647af843b0546004479283891f2a1e9c140891f13f6)) (q (ReplayFast.packedGroup 6 0x7f410a53d98b7226122adc04f0ab54f5e027879d0abd4f562b2928ea7a7157c3cd8600a7a308dc9e7c10d022200ba1f8c06907e14f360848172a7974e9445153c9910e136445153c791021fd444d53c587fe215a9e0d3c10d054f0e98a93c1a4da270c39e53bf8d46183a98ed31d0bb54ef627b820126ad4eee37a821ea7734ebc47853b78e4e4e9a9dac59d04254ece03b81d2a763221c45053af81924e42428c5470e3a214498a53ad809e15720eac1b701ea07549d5ca6913e54ea69798682a74f1b7c3a353a58e1e180a9d1c04b012d4e860db86d70b7203d410f890b121a26d453489a103ae184430781870d42272442c882710fd4e7e2ed939d932e24029cdc05f012d4e6604b9397804206a29cac9a11219027e033809ea72717ec027855ea7231c842ce899304261bd42eb538f809a03921fbc87307ee215a9c6c6a72502163a9c5c02503514e2602385fc93e7242c4cf89f28fd31fa430f85c8a70f15ac31253859316227a9c1c5c10bf94e060dc81daa6ff1594307537d8096156a0e3c1cd038d4dee0db81fd043d4de64488714a6ef3da410f5375893e087a9b9c547262a17549b8c99713551e8e38e85470f464c529b7c6d90b251d662c587590ba94db62b29232a6d7071401740bb817600ba9b4c79d0ab94d9e2de8622a6cb1c9c3a45363901a184a9b0c6f50c1d4d7e0e28184a4971fd444e48bd8e420634925475b917a1d6a9aec6df0e854d6e3cb855ca68b207c30652f38ea20752965c7230db21d0a473c8af11cd4a863f682f0a51f16e4306526f8e364d52935c9831392069c2ae526380a21572925c547262a26bc4648ddca487178438a4f558e4a1d0a5fdc1b91bb9280638f9355138a27fe5348ddc93fb0124025869093f7073403286c2838f071c01749f38e624d124f8c7e11011278631d92f289fb1ccc27e49318e3e24c24edc78d2595231636a88c493af19bc935472f8e5e498a007c265001d273e39c926e84eb1e4413a49c784c6275a3c0c7890f0126fe1548f54937b097c95049b9855a2fea4dbc259251d25e6281924a84471ccc111427f84b609fa1f8c26124850fbe12f83ee87db097c1f642d784be0fc2141c25b05050a0612d828084bb097416b42d384ba0b4a16cc25d05b10b5612e82d485b7097416d45498a7a15222a5c53d0a95153629e854c8d0b19bc342427384b209ca13cc25904f1183e398860e8d0719bc341467f8cde19fa113c733044d087e399821e844b1ccc11246138e62184a306c7310c191846398861084ef096413b427184b209c24a8c97912a1240e4e3890292fb27f44be491593fa24524cbc9e1132d24de4f0893691c72784471492993c224a24d9c9f3136526d64f989f0929b27cc4a6499393fe264a4c2ca011369257e500895e92db25b44c248db937e236a465c9bf119523ae4ed88ea915f27ec457475b939e1d6a37bc9bd0ded26d64dc86f68d4f26dc35349b3936a1a9a460c9b30d4d004e4608012917722ec00953598f4a0a1612d8284a6af06ec110c73304414d56368873d8e5e1cf29a9c02508114d46216884f0302111c20349a98db61ca44d452378e6648da2a8c72b0aa12ffe39a8bfea6471b8c99142878e720a1a4b4c26512d14b8e02192e28f8b09743e2405d84c60172962c2612589034e13180d293eb098c4fa529584ca4a52939c7b524e5497639b925c9037098c40d45598a7e15622afc53f0abd215e33a88568933098c24c41858cee061214ec26105390a7e130829e85d7098c17547498e6a1d223a3c7350e8d1d1639a87448e871cd43a1429b84c20a6a14cc26105310a5e13082968d2b19c434a46918ce21a422e4c5430b91156e29f855a8abb14fc2ae46258e6e18923a5c7350e9515de2a0857685e7098c17942ed84c60bb2178c26305e10bbe13182ee8c4f1cdc31346238e6e188a314c7370c5118ae39b862a88130994204440b84ca102a203c265080d100e1328402880b0994202522f84ca48ba11ac739046908be39c822e84631ce411842338e7208ca99cc6df267148e62869238989f098c627468784c21a1a946c2632519493e36f924ea48b1ce4922534f837a07e29a6c09d0faa3dd29a5c1cb0a2208de39c8236a6931c5c3a953478ada1b0a9a2c21f0dea183a9a1c56b0cb216ca1f5c1b90da21cbc0ed8a7107d54d062de8600a67f011c04a45518ce221a42a8533d831e4c2a48fc739123d4cee0dc8752a6731cd4392865d0e891d663ac89928f471e8c2c549a7934e1a944ff88f103b125864b0887e81ff03fc081802ea66f251c0e953358b7a4cce39286530bf5121639a823d09094cc639981b704414cbe38f818d12cd4cae4548cda93172214441877a921f27cc4c546818cde06344b392670d0123f648788fd0a5125c64b88528920b25e448253298e3e06340e9894512cd4c9e25a889ea64706fc11c808f03f14c864558cd8a63f23fc53481d2a5e701e497949cb8e7215ac32c89caa63b1fd4450531b874a09f48634caf8dba32ba98bc0df005d4c563378680a623032410b495d83161c8436a895ca61f06dc0c5871f2617217c3a953078e3e4c160c68752a5ff01e40a049718b3a25c297dccdb1152330297ad08d1ffe083c8f552f3a36204fc977c98b13e62382974c4b504294b962b2858ea5c3266c46e4f958e423e523a6c71f0e994b662a3858aa5af) (q (ReplayFast.packedGroup 6 0x21041629056975b1b9c5d68dc0a8db134c29d5445820e08ca5d6c46108ce11b4a2e86e7175a2d9282ec72528e12eb66af88591a6e1c9c2c986b113d206346bd84bf07ca2eb44f1c9e320b92eb66bd84e709ee3114118820328d921ee0c686cd03fa250a373c46d08c22eb4373887b16be1c9c0c9871f10be50dc4b093a7288951e632d8748a88b1ef45a954298e4e27a271dcca90d62164a43dc46d15da1b9e43d8be508c22eb443d885f031e1b9a5b5c1b9036e2daa373c6d7177a21c40dc8727274e2f4c3de857b0dce258269cc871177930562848107046921ee43d84610e4e4e9c6cd8d59037221c43de8c1510f62eb40c586d728ba11843a487470c5a1ac465494451aea07fc25f8d3928f62b341ea86610cb636ac6da87210aca16e471d898711f6163c10c8073017a03340b58cd5020e138419f89f5066d38ee398899b136218344178e3a9a7321fca148424982b21ec61f8c150dae2eb40c592b911de3da443d945d08ce11843938d590af24ef46ba87bd09aa51e44f44c1590f61c9c9d38d9a90f72eb40c586d708c24a2c4d788c910f64ae45fd8c1c90f72eb42308d390e3e217c0c587270e921d1c358887b0f7a258243dc62d0af24a2c4d789051192217c36b86a110e221ec60a8aa527e219846a74d39975a062c23087271a7151fe36b94249a734a2c4d7895110be4e9c3a386b1195235246b383e5097e109260ac71f0316234c0e98f9700ee34e46548c14a8f701dc794887d05964182792c1b90e623c92a3bc90f10fa162aa39d06105963ca2687c6df175f198c3a54bada8e61b2c337846d08ce11843938749274e18b46878ba915ba2eac43881b90f7a51dc52c8077271a2ebc3298bad0a8e16444c788c927014e363988565271951de316866f0cc2196c5d68baf0a8e1cc42b2858b25021a9a687c72728e65174236846708c251dc6878b330e3e1c9c9d3874908ce06e40c6947b17f61d4c4788d1510fa16740ff906104260b1c165905702623ca2a3dc18d0e3e51eca3ec7bd1a4951ee31686cb28f64c544d592811a4a2a742c5865b0aca34b2a3dcd25153a151c3308d2892c31b2c4b08682a8f35184830547793d221646878b33260b1c7c0dc9304a8eb07f4998547388ce34c2a38c6610e9151be36b8077270151b620190589bb706ec6ed546b8b921c52302c60512b5505ea0b8226a7d31c742a393e8a8d3416c2079050a8bb11b423381ac9bb713dc6ed49438376250c9ab54558aca5152a19c1210cb6045a4d6c9ad08494716802830123894c2e1f2930a91a34a4c468530b89ea0b448e44d0b8d621d1a34bcd0b0d2e357a685d30b0d9e342c38b945d182250cc57e545d89ee06ec5a38d1510be5172985cd59167630746878d5d0e2e06dc98546cf8d9e35e2a31d46328d651a48dd83171fc551ae17b830d06163f9aa34c2ff06023fdaa31d46322c23f2c182914ca8c7518c7e4831122a1519e17b830f0616474aa32c2ff060647b2a31c2fb05f23f3a7f9c2f7061a3fca0bdc17b039d5186a0f87cb0ed221baa2fc4fb09ea3082685cd591aea30fc4958b5e96b7355442f8d0a8d9f13dc62145818d9e2d6a2bdc66f0af626944d7926d136223244f781d90b0221faa2ed3491af1516e0db89432661516644188a0a8af01449695451821605ca34bcdc328a235ea342c71d0b721e8c41993728af719bc34b868528ae076447788c9136227e42bd54578afa161c4d889ed10fd515603b81d4a8a706ec0dc8afaa8a331144958b6496b71b2c36b8b5a8b2b168c2ca86c2a89f1eb43d586c2a89b1904428544b96ba1b446de5449836e250a9b8c71d0bb64dc43415447a88634daa0fc795283d2a861f28aa0a88b35641f28d74922f245c4d75443914e34d2a20c7390a3950fe4388aa4a87b06e40eb543b8a8e4c52a1cc8711ab150de4388b3aa86b21c46ae543390be4cea772c887114250c42584edd836e306a73dce7b1dee39fc20b8edc9cf750cc772841d1cf550ce209840f1d1950c619681dca85f1404a16c2dd095d50ae1e7833ea85325444fc49ad935a253a951d2a31279509e5988bfb1a193c5e7cf8f1702624092a12c18b03ad508e2ce8216a753241ca0541b380ea074a0d6c1b3003206b2305c60b19a94ace92393bc90f3005c04b460b998250845cc87270e3e19bc121824b162e2a2c600818d0d9a234c39981fd036e216466d885f1962137c44f888110f2377447788f11ed226144d8859d043e158c305821301e2334493c92b291a706dc0fe86cd031a1c7c9d48683134a26bc7b4890511a6087a925c85924951d3e110874f0d055086a038cd8a83f1e4c44e541d875a04faa0dc61b0cd550663f6838305dd505e9ca8612a82b02b4177541380c64cfaa08c5430e29503e07c821e8af715ec43f540d80f204faa05c7170e7950263568622a80f229c66d5405840e4a623e4c7c70f921deaa01c7e10ef5205e1c78816a77703d49dd8610a80303d410f53ff80ea0faa9fec27927f725b448e53f99392260c44d81a327ef1e6c2ae53f590e221fa9f9c5470326275a9f8c1930f454fbe32485b901ea087c484890d132626842ed88210c214fb64cd860ea7d707f411045778aee1b0a9f4c67f26e217729f3c8fb1ed2266c9dfd3bf043d4f9694388250bb54f8e7b48222a7c302a407253df8f5a32ea9eec56b0c451bce37985daa7b7) (ReplayFast.packedGroup 6 0x27229a2d23d11414ba62568dbd840e093a6abc9c9130605fc6a6c051035134be37f8701095d3396018829e99af1c4411b426d8db609b265ec6710e56221c38a4c418c9203247fe4b2f869a435a54dc7670f9516d6026804f0d2103fe4f180fe8afb1e4c16640ff81fe04164f18235046607242da410182020414017457b8afa15ec236846715362cc44538b2e987b08fc281853a96bb1c3c2fd4b5b8a06081c2564acf840e08ca565c6b10d7e16c254dc467153615ec2be8d34953715f4a2e846708c21b444538d0d1a5e06e438b8bb3031a37744788a6924da271498a940b0a8a18b442286450c9e18f43258d27153634ac691872d07aa495c2de9057028a17f246cc97d11b12a8e187915295131dbc43746978d2e51a420a841121691a5e82c90ff083642ca2bec697114e15f45f549e3840607141184753a7f61522373c20326bd1a5e2bd8be90afb15ec236846708c215f434b85810dce1d4c0dd8b630316075c478926d251636fa48bd28b122e376a3a9cb371aaa2d6c0db818b16b91b9e45386978afa07f423684610dce1d4c38d86971672355c0db86d12676075c9a48d3f11e229a442c89e90b3a49b44e2872d04264c5493785cf1a991a5e236857d043a514c3a9871b0dce07f4a2e869726d61b444a181d709ce23c4544859d25d11a5e236869716c92706363871b12123da42ce926d1382084c98a85cf0e791a5e2bd857d043a11b429b853928a61d4c38d86e703fa119c230851f0da2250c0eb84fb11e2167410a8213099202f430583370d2e0b7468147538af6370a2bec57b08c215f49b989e30ea6356c26a93b28ea7278c29585350a6e4dcc236857d0dce517423086d1096a415c3a984e109aa2b2c551934515512b2e56781b503722b2c60a8287196e34fc67282eb05a24152567d0570da21c6c99d81d7183e32f44788a690b3a271410d926f017a0bec18a862d02e24154831810713e9278e9b9846d0afa1b9c2bd846113c6310461e8acb0da24cec6ee8b5d183e29a442c89c513d249bc39686451865278e9b9846d0afa1b9c2bd945d279a06e44f18539047e2b3c368942514d227149378cd7108a422266bd3730af615f423686e7279a278c11f8acf03721b44a128a69138a49bc29c851f0992182ca2e86450c9e211441c8ac1100e423a567c1b91b7a2b3c38f8ddd16ba23c442c859d132622747cb87f51aee27a43968dad0192084c37a86490bb5278e9e6846128ba15ec2be846d0dce4dcc4f18a890a760f3c66b84c920b52a260dc86d1284a416c53484c9138a14ec93783cf07aa193c54453cd88c251742bd857d08da1b9c9b989e31ab6355c36393cd097e132469f8cb7110e0f3c29d823f1546492c6a694278e5a4fc640388a0a79b416c29c823f21121d4c55149e389ce14c428193b31a7e12fc4f153b3837237046e18d7b0d9a4cea9b9c57d26d711b45b2524b8d8e1c7c32380c90e7a1cbc4e186f5132649b42ed924b0d054d160dc933a935b217c9458193097e0f944d6533b83161c6c91dd23b1f2d2f8e30d8668978b011c0734bad8b7218423a9c71b0ea6074c09b81310e7a498410d47538e3623c4534859d138a086c09a926e8afb15ec230857d0e9b229c6ae457d88da15ec2c0857d03725094478926d2516229c6df457d914e2d8a2bdd45d08da119c230857d0a7214dc2988243175a2f8c2bd874d183a2bf436b81b9284a23c4936928b187d1d365d6874d16761b5c0db818b03ae23c4936928b1ab11d365d687530c0a07f4125851f16be29445a386cb10be1c7c94581930e9a1c9c44389af09922284482860b0426201c0648b568ea718140dd81fd0496147c36b94250316250c47884fb0b3a49b49458d75159a33f439389e9110e22843cc886f109e12a416e860b0992031c108457b97c61184233846d28ba15f429c8537175a090c5bb8bbd0c0a1d4c2bd8aec8ea7216442f9429178915ee36b81bb10e21ccc5f2818f0ea615ec38e8bd3249e2f72302cddb0c0a4ef25f1c46717c62ed2850c2dd09513cae44384ac97c7119c2368b3308c2119c2be82431b322f8c6984edd8412101a6ccc1b9036e301a5f1c18d0e3e1184233846d28ba15f429c8537175a1b5c12181d70ea623bc4788f690b3a3044230846708da51742be85390a6e2eb412581fd043e084c54e8125024e3cac43e82cb21192eb61258243175a2cc46978bb3284e303c54d8acb0e3e063447788f103fa3da42ce821f042603d409480c9024e34ac693865321152eb612186e70e4e2fac5b28acb175a221c6e0871f1bba23c42ce8f971af52eb6565889f10b237045aec71f0ea52b2e0dc8edc8dcf1b9c5f1818f15d51b9e0c5819316b915fe0e4936a8afb1b9c5f5846108da1b9c5b28bad159615f49db86cd031a1c7c34189af11924cec6a393b3154515f6230846708da51743738b6515962eb41ea8d5f1a1e4174366818d0e3e1a0c4d788c9257226944cd81b903b201cc2bf8c0f186630ac2be85470c824fc46cc8f238c8216e49a293728aff1c7c69b8da11b6219042bf8dbb0b7215949b9860d103e4fc22bfc65b279915f661580730af215942bf857d1b3330dc32d81750ab64282565cbad08ce11b4a2e86e716ca34bc0c58d9915960f5479154718cb64d92791d06720ae1c9c9d38841105e418479190649b3334bc0c58727274e366403b94731e52))))) (q (q (q (ReplayFast.packedGroup 6 0x46249fc2f51ce618c449f882f1ced24fe1b98f8b0f4e39ba318ce730e72314c9518e7719163a243188e7f127e148474094dd139d18c639c84d70a323a041a487dd0a4a18c295ac4e306714a8e62994f107a253a2629ce730e6e1ce428f84dd127e0f4c1e7811d1032385c744836118a629ca49fce7305ea1cdc39a87391cee0ce46458e890fba0d2449f811d1c2e029c951812f292a3a0a49fc3490fba0bd439b87390246035c95183c10012029c49f8e17256a04840348e6f190f1e9c141463185ea1cdc39a8c87024603849518d0119f233d405386311c2e05247414c8b8e6e2062643c7370e72047470b8347254931f663e8c871be931f639a873918fa11a4a734c7d9bea53cc74283c71cee20dc6458c7ca9e711aca7454f19ce61cdc39c811d1c2e4a941a3835d1cee3a044e7832f29bb537428c52a58e6e1ce46028cf901ea2a52643c7350e724a942338c86991709147234c879d0a1cdc35b87350e721aac723824f01c2057c0ab8e830b6637342c48c8b190e18c46424c7d9bea3a1c1998e77066a39fca78852718f953c639a873908d64a92a73c2531c8d31f639b87350e72320463f8e4704a603840af94e718f94a961288e469f170dcc1bd83791cde3a2470b8f8b254a1f12a77c45f04a1207639b881ca9db0514723481d8fda1ed440e54eb8e6e1fb43d4881ca9d31cdc39a873917fa329464d8c5b01f2385c08e80e102923254a73c6311d050ca66fa832d06525362a72c4671851538e059881aa9c307f438d8212a9bf1cdc39a8a7d0c7a2a02a6ec7070e0a5372a05c6c7281553761fa84b098a71cdc39c8bed01ea314aa6dc7370e722fcc07a8c72a9b31c1437c88a0a9af017c08c54d58e6e1adc35c86bb0d5637fc7088e0506f62062a69cf091d3a0e3422a9440a5474a8c1e054d18f6a4b12a67c03d04e1533639b8739016601a409041df83be05eaa65c0b307020bbaa64c06f00d21892a63c7e7064e017240bc7e10f6a186c40b54c5807a48b2951d2a304b9530e1c482ee919b01fc4b688cca88b1424a224bff8dc2091c5ff5445847e5112a60c115247152fe42784069657011c0a18b2a88af060422b84069b1f19146c754bd8c6618e46c84d8f8c7a192c6c754bb8b421e5c025855ea9731a0c9338f94a7d31afc2cb81f8920f1b249f446998d321a8c39e8907044152de0e58507047e08d2a5acff722c20c6c8f654b385da0bcc056833ea963055c0b285fca95f0dc417751c98cda18928dcc0f513c1464e395872d25a50d16131826104ca0d148e49193069646e2a56c01b004e1cb407654ab8f361e7444e54a98f7e2df299dc7bd16f93d6e3de8c609e973d6c15882ab056a3d2a7add33b05660a9c7ad533ba6763d3aa53c317054e3f7aa52d16f062e40128e0d1c123a245ec17b91eaa383470417c830b22ad47068b482ff2381528e3f69414a29f453c8bd900d061a47aa8a7d14f1ffe0c2c7eb514f862e0c448b44bb9914e2ee2869cb85114e2e0a803cf4321a60a9485e49f798921efc4fb4fe5a29e401c8e383171fc9401e17f8301200d453e8a79171060a3f32a50d4a122f20c0480554a1860a0bfc7ea4feba39e3fac18b9154a8f75284a3d8fe706063f3aa3dc30928f55286807917d0602474aa4fd49f060a0c5c8ac549f9fde0bfc7ec549d86ae0b52a4dc017004a06aaa4ccd69114e35aaa4bc2a705564582058c2290162045aa4ac5f10cd1524e0f48094a9230104022803d1f594f0636393c0a91f08ec11853a98d8e4ea2a46c0c90281522e3298742a91309242c9548785ea20229e6c85f27995216a0f87cca9073edc17f8fb2a90345e4805830d23d151ee18d9150a8e715ec23a5469952e11d2a11d423121151763f681ae9e3b1cac4348f1d13054f369458193135e254421353b586e21fb4176518384ce458c1559182a7670c0c831533b855a45028f2c4f504fa43328f0c3b304ce42c28cccd331aee0f946ad494f8372248e368933a884b1094491894ea2e746648f091e505ee45ca8f0c2fd0606457a8d2c025036146668e591b9061e453a1a2d1a5068a0d5c8cc51a5a3c20d0c8d253a1a7423f3417b8ff49f1b1b2c7c653a186020bec8af4d999fca46e4186914e9a531efc4b04d0d90be2582684c5f70005341e02681b087e31c84066821884371ed41f8421184221bb410d4d058f5621da603c5ab059616b250ac8a714292a5e2338a97288d0726434879b130507164538d0c821f1afc0e281c90c4a043c0174ba9809e2cae05480e6952f119c69b935f0486119c6088467276a15ec595935f08da119c2308b33259618b439186d9030e1a442a2824b04862a5c54e81bb17524b2c31686d90e46349492786571a524e846964b25921a2684485873327652a5e5928a971b324b2c31686d90e462ea4682924f0cae341c9d08d0897531b5c3de807703b64aac2c84b2b8af64d7c965824b048611b4233846116562c945d48c07152e36649b581fd11de23c47b4859d043e3e5407a8d070ca63422595c24318222cac9dac1fd17692cae965824b153a06ec4388b2b043e03d45da8b3326d623c42ce8f951a52194c6964b2b921629a49b5890d134224242ce890b0e6618b456e8f951656493c3298b29165a1b4c9d9c0f50aca26cc377860ea6e72424064872127694dae36b81d6a6bf4dbc2bd53498db21c8c6a6c9831a9a) (ReplayFast.packedGroup 6 0x37a47848837107a3c1c78185a702b619aa6fdc3411915379e39b873918fb017c090428b85ea103463e84830516244c960891d1bd2377e0ab8e6898fb0bd420687370e6a120c1458913258224746f48f09106e20f47838f030b4e19aa48ec7370fda2064939881307121e843d487fb106e38aca4e8e9c8ff73a6ca4e8e2889071cdc7788ef5106e1fb440987a91ddd0a2e12c827504e209cc24180410f0a1e2c14547d988ba146a3d3c14329ad0b4e39b873906820d241a783551d22387403480a902410a2e63e8f04850320bc004c329081a1adc35c86bb0d560a04145891d12264b040048327064a383c702836d05a637dc40e88211c210b4e1b683250e6e0b4c6f583ed103238421f6c05b06ce321a169c36d064a1cdc39c80b3023a04841e980550a36206421c8e110f4e0a12004c40d06520a2c48e8913253a0a0417a83ed00121f6416984970ff638941be8efe8ff70dec1bc8e2c85a70d0416987fa8fb33abc1bd8ec085a70bd4053825d05a61f6c23d94e729aa12041998ee129a63bf2004c341123a244c94e92c105ea1f643ee87c504ba002464387fb8ff60de41b98e188ff738941ba8e9687db1034194828b123a244c94e828105ea1cdc39c83ed1c0e3abc6458eff0f8a4a8c71243ed881a0ca448e8913253a1cdc39c829f07a614cc08e83ed0c63206473443ed85ea0fb43e28deb0666208471543ed9bf60ccc4108ebc853f1ce4a6e851a85170a0419482f5081a1cdc39c8dff1d923b3414583391d4a1fec48992c1253a0a7c6458ed90f8a387c054812100d20154749835b190d0a7e14f8ed9071a0e4474984971c3d0a7e1a087dd0f8a097470f80090716321c749428b85023b346ff832905ea10341968ed70f1609cc48992c105160d041c2837f070e387c7498ed900b6321a145c40d1dae1e2c139891311f23b3439c828b0a3e146c28c8439053d0a2e2068ed70f1609cc48c85c5015a3b241458ed71036208476c429f88f6127476289bd07da38f442584351db50a2e23d84cc85031c1c38284e7050212bc25682dd07ea0a2c6ff829f19ce18c42788c5b08ce33ba318c73918090a7e39c863109f613bc14f46318e72307439b87391aa603e470f8e53028a0472145c327064a0a2c3188ddf09e631b4a158d449bbf18c439c8c1c8c631ce427d84ef1c122ff2145c73919ce30142788dde85030ca4206863105020c9c192891d12264b041458de706820dac1b78df71bd6016c13f4de79bce384c6748c7909e650ac6b14e139bce1ce46104de79bce1ce46028bfd09d63826a158c289bcf13b427c8ddf98b650ac677428b8e72517c1458c05051f13dc674428b878630e463c42818c620ca417a840d0e0a1be46ff8ec9065a3b5c3c5827312264b04147828b1d260a0421d8ec5085a228a61cc73909ee13a414fd4e517f90a061a0828104fe1e9c02d8ed90712387a148c7370e7230e2145cec905ea10341968ed70f1609cc48992c1051e1cdc39c838307023b6470f828b05220a2414f8ddf187330e439b84f71aa5377e3048ed31bbe13dc07a8e5302be2a926efc739183a13a4a72429f8e723084729829f1bbe03d45554ddf8e6e35c214fc15f10463b4a148c73705220a7ca6d8c7314ee1824729815f1da50a7e764847d088a3b12148c29d0f5e207c76a428b9d921c1437c802105220a2c63c847d1d8a102c42788a2851f02b4179881b0ece1dbc76c8ddf1d26533470f836918b60a7c010828f08163b1423e8ce8853f117414f4ddf8e6e1ce43d383650506015402d81211c3d18c619482f5081a1cdc3188dff1d920ce4752847f0ff6244c960929d1bbe3b6440c834105aa0b4c3aa8009014e0a0c70f838f1d251fee12c86b70d721aec355827504e2120c76780411db617dc9868e3c8c630ca417a840d0e6e1ce431887fb123a244c94e8de71c120d7c6ef87c518b6388c1e8811c9c13382440f8eb89c1338241638c5a9c130d941b48e910d0e38726f3c2f529ce377c6fd83331d79247612c82f504ea09c4139803700821e143c7878b29d231f41998e091b8a37bc48e8e128ff70bd41e187d90ff6244c139878b1f16539a63ecde71c863c2c780891d8d1a52ea3fdc7dd06824b0494e87c51bbe0974711800906ea321c74a47d9878e0bd439b87351bf60ccc75e878b0fb209cc48e92c30ff6172c41186691d6918c6194840d18fa4ad43188dfb06665362a4ec05b050518c617a949d01e2125c1ae8c8b06ee18c41998df68c6318c43ed8e9ca93b1cdc39c949d29da0cf4715814706fa0472a76c737066637ac1be8818a9d33c141998e0ca9cf3bc41998e02a93b0bd43fa87db19160d041bb837d0c614ad617a87370e7238447608f071dea0ccc3c2847f1e1209cc3ed8913253a0b541a0835d1c5a4a8e0a3811c98fb0ca417a840d18fa38447608ef5066611fc78487db0f1609cc489929d05aa52741ae8e9f0d0e38b263ec7370f52206440983c3127f1d7c3e646318c6238ac7118e190f1611fca4e88cf04e518c6053849704ba3a74497878b252609ca194c7070e0a37d41948e7318fa18c449f8e89254639dc1e1832f078e0dec1be8e7f095e3a0470b847f29b629da951cc53073e4ad2629c7a90e6e1f84409493f8c6239cc3838705127e3a046298e7707860cbc73f84af1f1711fc63c4c5390161cdc39c839f07320e54054806929da)) (q (ReplayFast.packedGroup 6 0x1cdc7718f090a7218c2784cee30e6e206476c4f058f6a0a62771cee31e0a3c2470f8e5302a620b47694f099dc61cd472985311d9a0da4783cd03114e3402782c7370e72047470f92a506d23c0622a8ecc9dc71cdc39c83d30a5e14e408e8e15254a0da472d4de78166379a770c069052d3ae6290834b19dd3a7676687070e0a3a94257847f180b358c139c27318093a267158e931baa0a9473b4e2b9c560a8c1548dcc9c57373c1578e6e980b33a439c84ed18090a3e39c8c05051e339a714c7350e720942496c7070e0a24b2713ce7f1d920a8c74a4dd38f5e374a6fdc063053537de2988e531c8e0a8415182b1055e392c6e3c299052e1ebc0318de498fb018c14b42d385a6371a61cc06311ef1ebc14d481d91ee0ce4a75881d127923de39b8c5311ee24f649e8c391cde0ac474d4c3985560a8c742493d9cee3b541538e92922b316c39b880d19351fee737834f1d1111562988e528013002423384548f434cb4a67467b824a015c03e44978e722ff462d84fb18d9115639a83ed994a0f464538ca68653116c63c8c3918d9086e629839a8013138c00480bd04360ca41f683c3066e0f4416e845d1c850fb619484e30e0e1c141f684e7285a321a1f6c32905ea10341e883c71c1e396c723837906da0dcc70a8e4f092e392a1e8c3291bf6138c00480bd0e720cdc16e83d10886145a1e8ce2b04350ca610d8dfb09c6002405e840d06520cdc1f683d109061ce422a8c7d17da13c433d43d187820f421f6c739093a14621e8cdf704350ca610d84e306520a7c1f683d11c1e37da1f6c7070e0a138c2578c871c1a38a472d4329864e138ca6c421b80120bd420687370e72320c194821b07a2383c08e88191c8e385473494cf12264b0494e83ed0f8a392c72782bd064e398440f8e6484370ca46418dfb09c6002405e833f066e1e841e08e530ff60fd424e8e5b0eaa0d2c1a88e691c96086c70a47fb8e7214644fa8e5b06a238523d0c32919dd1d563aa83530ff51d563d08ecc8653320c2718009017a0bd4206834107860cdc16f832907831cd439c846b04a10ca639b87391c8e394ca678915127a0f0409181310652535c3aa4e0d9c1e396a6fdce0d1bf61cd46c54e0d9bf6229c6c64dfb89c61c1c3828dfb1c1e389c70684ad1c52390c2414e998f1e212c4304e438e72390c6a084ed1839390e39c84e909e23082716cc0509e2339a715c4e30907120c7664e298e6e0f440b48151078e321c40c8eff1df238943048c9a9c4f37ec709c7350e7253ba708ce770a4e39fa707c7350e72094a706c7070e0a1ce428b851b05ba12c26fdc00909c639646fb8dfb1c1310d464b4dfb9c62083c5c34df789c6396439c845d0a46149c72d8e530786146a6f5c2511bd339642938e529bbf396472985211cb5374e14d8dc580461dea64bc7050df2227a643cc79190631f639c84ed17f926ee02c8c86923b13dc6b147fb86820da41b28e1f299a3a4a3d0c34106aa0d3c71294cd1d2d1d5639a87390246094c6e543298e6a1ce4091812704a6385216ac4f918510a2e3da829a85031cdc39c814d023909fe1ae80a704b90026271800884e71ce427984eb1841002619482f5081a1cdc004839f050209cc01b827112262454960929d127a09fc145833f1c22314c7068c7d06822062145c2f500120a04139840d065200dc13889132582245449e929d04fe0cb414583410e6e206416a44838a4e3b9a22ac73909e62ff216ac2f500120a04139840d065200dc13889132582245449e929d04fe0cb416a428b85160f04293848285171cdc39c812302560a2c08e838905ab20ec784428b923a38b213fc073073e096417a8339066e0a2c6ef845504fe314c16682d50fc2314c39b873510261e843fd89b910863a642f88e4b02be19a216acc5300e61cdc35b87350d561d5416a80e1028a05242d98e5d1b1e52f464b42d5a9be0b523aac123026e0b5639c87370152046402a87e10e6a204c3d082831d3217c45f1427f8e6e1cd439c8ef51d3e016413f828308721d5416a847b08fe3bfc28b851f0782048c09b8dd288ab1cdc39c8455015201a408c812102460e3c1c583c11dea148477f44558e72371477a8e2d025626ec1e0847b090211fc28f8ee31dfe115428b4ddf8e6e3aac7608c531d7226e474888f7071a0e3c7578e1d0a4204ac1e0428b8e6e1ce41a08ddf0152048408e8069028a392c1a18e4e84e70a04004839f06521034145833904e60cda6efc3410e6e371c47b8ddf1c3a0d0c70c4ddf868e0d347484dc79d820d1c716427385ea09cc7608de91bbe0bd43d38e2d092e3a7c02387370e6a371c78388431ba752547814dc780c60b0c04c85a71e0604bca6f47a78e6e1ce43d342738e6e1ce462982731d7237946e387a71c51371e62984971b8a3a6a139c7370f0a09cc489929d1bd6374c6eb8df71b8e125c4dd8dcf08fe23dc1c68dd89bef1cdc39a8843103200042f8814917c537ae39b87391b8a37dc6f587a781521e9a6fbc7370e6a17c40ad86689bd7210c75a8e27092e3a626e2c7e10e6e20de3da881285170a04004832905ea1034145832d1c2237146298e0d0f0a09cc48992c1106e31f663e8df70706207263ec7370e721e94141805500b637ac0598389024120de39b8739068223dc6fb834d1bd602cc63e428b850200241cf83290e6e1cd419f828b1bf6) (q (ReplayFast.packedGroup 6 0x29428f87350e72383477384b908d609540ae84828973002462484b918f1383648e845d190d21864308e46929702b417548619ca60bdc727426b84d6218439a8739188a22ac62148618e6a13b46bd88ab1af109ae004826b19b61cd4990426b814a09ac74088611d9a252c0ae8e5a9297147c70648c3858e24d462983e107b2051c1ce4861861e0bdc77e8c4f1d5d09ae39c851f0a2e117422f8439086610c4214840d0e6a2bd41288e4704d6147c39a873904a239b472b8e3102f21cd442583ef1296230c4318861115638265f48e05831a2d8a6ffce471cca0c3c7294ddf8e7230042768cbe8a3314646f84dc58896325e3d78298980b212c16b4b9596da37fc701830b1be92db65ca8e77062239fa052c0a50a3e1cd439c8b6d29de147c00487070e0a1ce437c851b0a2e136444f842d09620db49958c05172a3842602cdff0a4e380a5cac30d062e3b225b6cb6d0a3e002435b86b90e6a1aec39c86ab04a6094422f84d9123a381474092fb061a0c047668eaf02d24ed477c882d1dfd2db628f80090e0e1c1435b86b90e6a1aec39c86f90d563824128845f113e10b4256891d1c0a3b9c7408e41172a0c5c10788ab172d2bd639a8963994a22ac653484984024cc2318c37f0a350b0e1618630903b01fc465891a84e71d9c40440a59be2029413943e78a3e002497d40a587ce029428cce59062e391a1f3c00907ce39642918e5b0a32207438387050df20db460284b0903b39642918e5b0a3e002439c851b08ba0f6228cc735092322b45ca43e78a3e103439c8431085210cc7238e311cae39b401e878f04f205e4425891311f20fbc16b843908f613a474f42739be2147c20687391ca6149c2928e591cb610c421484331c8e38c472b8e6d007a0c343c7827902f2212c48988f907de0b5c21c847b0a2d086e16283e0814b086c26c8e5b0a3e2474139881d06d6029210dc51f04361244052421b8e7214641b680a59c9e0c047234009814a002410d837b078a0f1c27187370e0a1cd437c88a1100e19a47078e69105a397216fc7070e0a50b210dc4e30e0a1be445082df0436029400483c509c61c1c38286f9064e12bc44f85c710b210d457a85231cb10b7e72d821b814a00241e283c71c1d002600482a10436377c16f8e2b07ce1d5222acdd7055e39fa16fcddf086a1aec383842d030a086c5b6845b0a3e138c0528009054210346ea8e771c6e3b1471e82a50f2a3a4c22a87af053a01a400a826102f239dc76482f51d9a11f46e282df10920b5c47c891312c626dc2658ed7041e325a6e2c33918a60e6216fc2e105be0a546e2829c8eab1d546f282af1d091d561588754906f20dc1c94c97865a37fa612c705113d086e2718c9716da116c27180090542086c7648e271cfe18c4612421b96da11a422d84e3014a002470c8e2d0a620a8439a8739049e055c0b2814b066e0cfc10d893d070621144178f02843718c410d4e2d8542391c15182b11c9618c47304e19886a1aec383842d030a2db4234845b0e0a138c052942f0a3e00242068ec51c7a3c04150847d1c3218c4749843b1a81386673b804105420bd449e8ed504c21e1471682791bfe246410785c50995384e2d3809896db384c7488e1916da002439c8e9d08be3a7e28b8e5a9d3b0a8423b8e9d0896396a74ece4b0546391a748ce531c2738645b687391d22384c7664e919c322db400487391c52117c0f885171bb20abc7404e4383d60942709ce130a2d0a563b58295005d38de73b8dd505663b52716c04700c6025414e80d725093866383870509c6029416e84b11bef10b464b4de78f5e0a726efc4e3192d371e031805f072d30961588eee96db138c05287070e0a139ca1684e709c61cd439c891d16da117c1288dde96db24742738a2b09c6029435c86bb192e10b4435886708b20984149877b247a0b8419c4af5923a1cd422f8af5179e362c6c48b4b0e363dea57ac73916da309457a818d1c6124be07a8e14923b1ce4721892f123a30a2497ce431a89207635c86bb085211623fdc7c5125e4a4c4db46318f5e1486031829c814b138c0524353921e4b92052c0a5073e002440e84cf1c4e0d4c22d863105461fec29049cf82ae0952318c009014a0e7c1a9845b099e38ac713881d1d3e371c290c52719dd0d4e00480a5073e133c713881d05ea1ce44e782a31d3e18c428d8e970a420d4a318c0a50012133c4e782a3073e207474f8e2705ea147c31883529b8f0d541a48e191bce3a421a9c40d0e0e1c1474b8353051e11ec25684cd085a10ac4b28ea11c6e4a4c3c7804104f1273e00480a5099e0e7c713881d0e0e1c1437c87fb1cde273c3188e81051e30e62568c05885a227a4e7ceb9139d18c61cf8df6899f0a842678299052e1ebc03186311d0a1d5615a8dcc8c630a8415882af1b8d133e150845b089624b416a8e8105620abc77d8c391bb1029631880090e72029476484cf0a363b3474e881d1db21d547168cee899f117c31880a51c52394a052c7371032029216cce4b1c8e0a946e540a5980a3b8c17a840d0e0e1c1435b86b90d761be435588a1113e0c9c199842d086a12bc16a8ee71c0a39047578edf014a083c3ee848105b24a7c2674ee38e0a1be47714c058e0a1be46028ee3853e0c9c4504c058e0e1c1437c8eff05aa12b4257842d064e228a16ac73904e6301416a8cee8c63) (ReplayFast.packedGroup 6 0x9ac052800919822e543d0870307820f5c16c83cb0a320a140ab8e890eaa115431887af099e0be4185831307f60a747398e8700460ba495d43cb84d600240528cc10e6a1ce41e5825305090f2e1358009014a33041e0873519021cdc63f86b90c7a0f2a35cc26b001202946608b9502be0a1216cc26b001202946608b9507823b2473b82ff06323a9476b80ad28621ae41bf82d91d12320a16cc26b001202946608b9505b20a1235cc26b001202946608b951cee3b2418c8ed70f421c0c3838705095a10ac71e80a50d6e1ae435d86f90d5610b44e48edb1b1219f476787d9809e1e6c97347a184d600240528cc1172a1f647648e7705fe0c6475287a11dad1f661358009014a33045ca87d91cfe0be41898e730f423a1a3ecc26b001202946608b9506160bdc25c8eab0f4302b4a188c4f0a1624b2381c7390a2e24741f3451980120294660826b1c1e0a121e0c009014a330413583c105090f9e7408ee706163b321e5c3e71d050b6639a873903e2273a14fce3f1dee19f477442918e061be42d385a10bf909ae148826b0a5e14e472d429184d60a7c05280090e6e33046c3829105b20db41b88e251dfe30e43048cad1cb50b6614880a50e6e361c39a8d8b0012330416c83cb0c7a14640b48eb51c160c1477545198f42393a1e5c0a50e6e361c39c8c29155e383c49742d9852200240528cc105b230e44dc8e1c85b31cdc6c387351b1605740b0863d1cb90a4600480a5198209ac14f837906de1f62135c29f014a0024383870509ce09ac1488cc105b20dbc57a42d9814a0a4439b8d870e7230a4135829f05b22abc7078dca85b30b6405282910e6e361c39a8d8b0012330431e8cad1c290b66052829f04d60a4428c87371b0e1cd46c58009198230e41e58c830c7a32b472e816705b132b60ae81691c163bac18b8e8295eb12bc7558d6309822f3a28cc7371b0e0ddc1ba836b1c3a3b0461c86091c9e05a475a429195ea146414f826b079a116c65682911b9a14e46e54dcd955613dc5524dcb925e0dbc72742918e6e0a446b84cad8e72321e4538c4495eb1c1c38284e7095a1be4367c42d13d1146614f83cd09ce1c1c3828519095e0dbc39b87350e72310c5688db901ea14e470a45198e6a1ce4367845b1ab909ae13585390e0e1c1427382cf095e146423f8009197e146417f8e4691871cdc39a94948a3309ac29c8e5884d70a7c383870509ce0b3c2578519014a00246608c8715ea09ac1ce88c31b9e39fc3d383011c05230e16782ff060e0c147438df511861e9c6e6426b8e0e1c1427382cf095e09ac23f8d6284d73a5473f826b054e314c7774af580120294660829f0e0e1c1427382cf095e0ddc1ba89b91ac611fc77a8af518731cdc39c8c291b0e03d45574af58e6e372c6c349b99c460bfc70b451985420f24706429f8e0e1c1428c829f09ce12bc16a845b051f1ce41478af528be13e46a047a19be20c1472c429f8f421cdc39c829f1c4a04740a88e5a8f4314643d0829f0fb33abc6ef8ee6853f1464297829e8f4302940048cc10a5e14647578009191632b41b08efe8a330294004840d0fb25364a6387e719160bb4177847b125a007c05685191d023b9c7128eff1c0e0c5c65683671d2e0a5c15087a08a331f6461c800929b21f9c17780ad137214e428c4dcb8c1239640b48eea9873002465680090e72300400484f909f632fc4968cb895eb1ce4147945f183926e63ec8009187226e4a518af5014a396c7348e1506d233ba4dcc9b9187300241e083d895eb1cdc39c92a28fb300243ec852f07b11f6639c852f0fb126e600480a50a323302277c0ad28610f5e3838705075f099413184b084d709ac75583031de109ae17f83191d7909463f9877a814b0ebc28f8735014a11ac39c825104d637a2142ce531cb20c2c723425b84b626e2135c0a508d61174150851f081a1cd439c82c7058a0ae413582550a3e1ce47258e471b96398412d803700b21e143d2827712264b044dc8285068213bc28d8e5a84d7029422e826b0a3e1c1c38287390df20f2c28d8c39075f136413540a5814a147c00483af07ae2bd41f0815902ba0b626e7cdd71cfe0a9474a4dcd9b9e39bc74282ad1b99373e6fb8dcf054e37926fbc2a505663a6a1ebcaf5014a0ebc004851f04d637dc1eb815902ba1c1c7238dcb056639843d7829908964a626fbc7070e0a0dcc1b584af085212ca6f5c159282537560318094875f09ac26c83af04d6147c6fb8630942338b472947558eaa38da318c7070e0a1ce425684b1089618c21f3ced306163baa1d7c0a5075e011c7448af4875f0ebc13580a50a3e1c1c38286b70d761be426c889f1bd210d42168185095a12c413180ad1dca142c1c2847703e201c4508802e875f0f9c1d78e9304d6029428f87070e0a1be426c889f1bd210b473b84ad09620a940568dd51dca07c428584769bb3098c1788771005d124617b8e7e8907006c076426b8e72147c241851708be117413580a500121cd46ec8deb02ba124472c4deb84d61ce428f84830a2e117c39a8dea9bb3147c39a873907c209546f444b99de23b241878e7e8907120c15080a50a3e002425c8e5b1c5207c46ec8e81055e3b340ae851f07c1377e17f8e808973148c241826b014a147c00487350e723b9c6ef891d075e3b2422f8e5902ba0952241c4830a3e383472d448384d6)))) (q (q (ReplayFast.packedGroup 6 0x156aa32c0490355517e33083f2a8a31c840668216a6634cc4111544d81063a6c0b8544b85d212a2a1dc78504f150c617184b0a85f031c10b542d8a16135aa15c069022d135e26b90a08cff151c33f93d4a84b0cdca0ec5b501cd014e2a989fd0b6a014a9eac62f27a94e762dc939d0bad504e3598714990b1efc3de8c84a7cf03840ba53e38cc60fca5a6d3e312dd2926524863f0c9a2d32524ca490c72292a784c6611e110a261448478a73f03d42dc93e7042d2616064939f1c8119fe4c2867e98df1efc637467f8d961c7433f540583823faa9f4c5b926654d1e43a93469cef1e6c2ac456b8ad6196473b53db90d6219c3bd52d98c824b624ccc6490196266499953a98dbe4caa2aed3a90ab94f0e3f885c8a78318d492f43a9875204f206ac6d901a9235e2a088d6a7531e6c19c4999827a23944cc5381910e12bc92a82e910114d6e2a285d8a69f237409e533b8db216d4843528f93164a3a999c64901961fe42ed53319ede04f2995c6570e854c863c987ca950f232c03f4943836e250c9ab8411150d4c66981854a975b18cc07c8baca51f228444f8865247926164d089aa8d3f16e44cd89850d3e4a3a988c03105393a7e3b5877510ee3a7a978c7630ed61f2a973d44f0f9532063b585410ee2150c64052c38eca1db43e652bb8eba515a95bcd5d09f6340295ac05f022d2936584807914994abe2a39124a54b151c5a052a380ee31ba94fd4ab0ab14a66216886ea50b1d7c97852738f321ae2930c5a70fa9481e32c945093eb0e144fa52038152045a8e9c17f0811472e43a88732479463662783928ee71d943b98808a297513c9925149852e0a640368030a10f1b6406a936907f541ee2cd89fd0ab918c64438630a00b02e41794feb8ade37927d7d28d0e293e6e3f382f08bbb098c19b45d98bb21ba42ee4f8b9af213dc6ae4f5b8f7e3d6a7bdc59926b53d8665083bd15993d660bf84ac9e470c9c6974f0b81e60eb409e4f098cb61722781c05f01293c065af854716a53bf60db94008d571aac38a4ef98f321e6c34a4ef78fce0bb2778c2e3095d3bae13384269dd34acc71e4ee786722214a594ee38e6e15ac6f24edf81660e6a76dc4f910913b66078862a9daf018c04c4ed5a5b624b2769c4a9088a0e52767c6270c5615ac3364a898ebe2a22762c0f304453b064fe81f8975b20345d64ebd802a005c08b46f38dd61bca75cc71d26793ad643a857124f53abe6008cd101ea2a2a755d16b1c3a470a752c8711a893a8675091d7240e12049064ea19d42474c23e91ca9d43121c23f92029d3f150433986c29d3b52a43e1933a9d37035c06e802e9d2f1b740cf934e8ae715cc3324e93a00a19f47d44e91837a0612743c1c100e13a167d78fa7061e3ea2741c6ad255d373e2b7807095eb023c6e78af49cef16cc2d6879725a539ce02f804701312b1632486450c662b12043c1c1010e07e2567c50f159d342e11982350e02342a737c659270d39a60e5851104691d1632d87450d5a1ac43128711045d398638e943a9cbb1db413082630ee6204c1ca4e5b8f7e1ef45824dd384c2374a720c721262138fe0dc94249c7b1b5c95b4e378d925132428c6c910a138b636b93f48d731f9c35c429584c20a52715c63d297938a602494929c4b1c5c9e04e1f8d5a4fa2684c3351a11387617b94649c331604a254e1789a650ba70ac6d72701384638d93da9bd70aec6f54e0f8e4a522a706c1bf291d077e03081de9c171fb4a574c15847e3052703c50d280909d612c8274938f0c9c4e34781807e1e02701c6c70e2e4f0a6f4c1bf1bd10fee36c83fa9bef1b84a4445518db615426fac88709b2171a6f4c23b1951379633893188fd31c5405a87e89bbf081c39c88870e5a1c526ebc0772839373e3b587630f99372e29f8543266532b636c8723130526fe4df8f59055a0acc8a54c81902a18aa63fc713114130e622d886e937f3e6c8db82a5231924b67a5892d137e45241578f6095eb14fc2a086e30b612846a508fea939f51ec18c949e9373128438a49a5920a0862498c07b1e611c0e38f8702925f023c37185ac925b3d2c7ba9169054a468248ec77b0f4f12e451f47a3897e07fc10a47a1a4de49847cb474fa7520882381c19303fa1d3a35cc327101118c645084ad050a12c228cd059082e4142267d08720da0a8c83d44b9914e28ea248c5650e421b542a3818d262a1e8c4d2899b1e450fee391869087af1b34498432981661fb4a6142d99ca638541aa8e6885a70b4c7528ed906c2387a147c28f05b23aac1858e7285b30be4248428f9d9239dc17f8ea4850b02b4a188501189d029605282d904d600242338c49051e14c4142428f8df21c1405282d908ce09ac0048c49113e10b438383e7095a0ca2052c2d904d60f5c234845b127a3a2415080a50782314c1428b950f4e011c1e087070e0a14c40ab83e707360254147801f286212ba052c00904d60f5c16c846908b63a2405283fa87af0a8413583d70eaa11563d7948487af0b6422d846907ae09ac052800907f71c1450885c70c150f5e16c845b04d60f045ca82a107f60f5c15082d9008e018c234809487f709ac1e08b9505420b6400486b70d560fec023815b00c60b0c14e875d0ece11a404d85ab0bee20221fdc2a104d60f5e3aa83cb8f5e4c921e0c4b907820c2c18c8ed6878339dc1898e8685b3) (q (ReplayFast.packedGroup 6 0x229c2708beb0d3206fc622469982ea18b40b580f103fa087c29d890d09ce268434c874f1b52533c6d946318e2e1c6438d8bd6892f0f4c24b80dd0c62138419f4631811e091424b801507a603740b5801709c21ffc318833710af091404794d51bd20bca318c3d3066e0e1429d45b3800e0a743d785b08b5f02cc19b44978b5e125c3ae8245011e0f4c371810103f2118c23481b100420a74453892d194d16be24b87930ad71e54270889c892f0914234808f0dc607e408083d3257a515c24b856d0b621ebc2b58677036115aea278e8907a1125e270824508c611a404786e303f204040d88021053a05fc33b83d3257a515c0c38af505a6125c19c898b247a1f348a585af0b6218b435e856a892f0914234808f07a64af437181f90202515c0d880250cee05f40bf849708c6008414e832d048a023c1e992bd0dc607e40809457030e2bd416987cd125a16bc2d8862d0d7a11a44c5856b10de22722b5c85710b2229c7128c9e892f091404783d3257a1b8c080856b15ea0b4c19f83370f9a1f9c2d885c90ef61af435b888310ae224c38a42d38202091404783d3257a1b8c3b2876d003600ac23692d308d2040c0d881f88207023c3e68aca8203023c1e9810108da09149f1810304c21db43b28a0d034b1f344964103820209843b68765011e0f4c23687cd125a229c5074101820211b457a4101848a023c74b867107a64af43719513017a037406b8e9b11ae021c0e08187034a11b423184e10aa21caca87930d0202040ca8b832d18ae313424b806905a5125e39582450382118c2368087034a023c74b86710dc6373c8a581490b664c9496d8769289e101c3838915092e18c4a208efe989b39ec6e7914b01e22fb46268b7903764dd273dd14905321da43d784070eaa39ec6254c5787a6035c371808f048a021c0e0846d09c21cac95e85512a1e4c34a8b846327c619c4743938518ae16648a587552291545e19c88a3249a22141794e87848a021c04783d3257a11b42a8950f261a138437184630ce20cb49c281491d0e0b4e8a48f0505a54e1604381a503824f8c0478e970ce21b8c0b985b300d24c948a58769289e318c2038e7a820313840478e9b01ba035c46b81011d0e0a549c2537583fa4dd4a7041038e72040c8a48e86aa2b02cc1795513811e09141e981750cc605ac371872b29a6138474b867108da0cfc19b80b3005e0704034914b07d954464538ca4a2973a248a5892caa1f023c37185ad0b6205243e687af1d0d46761d3919caa1b02cc175550b8cee19c40d8537991324de2760c6dd03463b024bec84f0809248602b8033024a01fa3c1c78304b615244be892093eb0cfc4fa8336a96b4a2c0c989af120a0842644d4b51911524634e86a30b1d3b7e1768edf05e1014e36d80528fdf1fbc1785073897a0f941339170819f007c14d403b8076083c0674fd380b60d34141403fa92200fc7d380431fa500fe01d803f20e552d6a8594b506160c3480754b5aa16400418b94b4aa170c6418d830f1fed3226a858c891f960c74a5a4c8986263222a85d16b1fb20c448be5509a186414433e90b8aa0f00c42bb54f98a02142c23954b98fde0bb2473c18b09f9065e4738196a77f266c7b493bea5c34b849434f019e022d5aa34c17d03514f96a3484728e8b04243a282410dfa1c0431286bf045d18462dc863501ea1c8406481fd043e1844484890d1326238c9f252a380ea4a8a3f8c7f105dd529e0c6945aa81b35c42768d86a777266c7b493ba87730ee4a065473a8e611ca3a2c2410e894fe610494f8a78b21cc9e24e618d923982739c1431ce5021e3718086a00b1fc480253f38e3e52e2342c6390d09410639593f89f9f0c2ca534b258c762c9245ec6cd117933de36493f2916f4f9c45b44918c661242488c0f501e633da308c0f512221842644c3151f9d29fe53f807719113e8e7d1813120815416541807719194ffe33b8675080d4d862b8862487d7193c9ff422580f60faa111c99b1ed203d411282230d464d82a81d4db0b5d54063d88876875303cc1d454ff8d621162a7ec3a5027d4a9695288670ef621ac95254118ce65042a7dc67510dd53e61fe8e908cab042c32a85bd0c4d53de40388a2930323ac4c054138b7a504c31545558aaa1a42a7ac36b095153ce04e875b8faa24b22ddc5bb0eb54eee07a93bb0d46184a6ebc0f31bad410e1de87bf208519462de865127b932ae3bd888b195553c62dc93bf81ea4efaa77cf91230e0a948d9409f813e0482a76c5710d8553ae26483f0a9d313ec0fe9356a99f16e4a6754e7a326226a459c50b11651a0e0c68682a9cb02f4a6754df803600ac0d454dd830e17caa6dc79b25a5536618190dea143136c85054d7863643e29b4c69126d22722952c3f7178e228a892c7bd22492cfe9528b3ea9ab05ac0ba86590241534e37181a300a5522e1e3948aa99f05ac0ba80f10c5a183aa66c86d01a950b61fa942ca9871c8427e54bd83fa062ca2d54af90ca4f12a54c2a91375528e5da818f17c94f9e132826309514af632f93e68b1b1594317858ca46b06ec27d923504fa4af2955c1d925564b92a50c04d035524464d18911043d524e31c856501f2524aa4ec945257152563f38498a92713e44069416a6c715949b15249836e492410f548f80be00baa45c2dd066d4f4e9e985fca9131ba410b455b8bda) (ReplayFast.packedGroup 6 0x208486b444da15a105402087d50af211343be87970f2a1e4c86790d921aa19f424093fb0a95113685684b507c6113421b8041089e435c3ea882121aa17cc44993a701ba11a45c188a716ca37040c68bea970738246df40dd81ba22a44538d8a89030c644db444da15a1054020844f175e10e486b8e491c960f8c41090d50faa4c942bc8769090226f44a488f92606244c5eb878f0f224364867886f24e209b422686b917052f5e13c82f5062e4c047da85cb0bee1524867448188f611f424090cd138e43125d7c4b507c611c423a852f219a11f45d7444f8f52113a5d7cd371a2a3dac3a29442970712d42548d14965f11f424090e095eb1ebc3e648b1800e0a7403686c2892f415c85890c70f5e09fc565849711620a7423b8a99810e1f52458c7af1ca6394445844dd9a6e347c4558d34892f415c85890c70f5e394c728827f1596137424b88b18872114422283e921de43cc458931321f922c63c88179082a19f442587ab91620fba24bd05700821ebc7298e51053a11d4010806d03a2021c1f487d121e61d843be8795080e43f48778421092d137682b90b10082431c3d78e531ca209fc565845b000e0b0c14e8015003e0154034806d0d860fa487987ab09ba10cc21490fd21de05e40098fb901ca168c0b947aba18e2b2c3d7845b053a008428f87cd21e2103485890570ec21e543c9843721f2102c18c847b265a26da26bc50109ad09fe13f8acb0f55235648d867d26311eae3d58453153109fe5659053218e09fc46a4917884226da46acf35006a1eac99290d50d7a1abc3ea87cd0af21df43cb8795215a433c2d690d9084219f42a59303123626dc17a831b06323ed486581610ad714d41f0444fa64a43543ea87cd0af21df43cb8795215a433c86c84210cfa152c981891b136e283c17a831b218a3ed40568e0a84ff2b2c3d590c7264a43548298917219e010c46a856b089e433457a837d06e240843ea87cd218a169c3ca87db21a242b486c85cd06064b8c963827e95eb2b2c3d5932521aa435c3ea85a712db208c86848d58f56245c867932521aa048c0a6815902ce40847da90d10146173c3c487d50af21524856896d06362354068456b8f564c943e683df0ad60f6a565c2c70582431a48bc5a1122d2a3e0978609151d2a9e55390fb165e40ba553caa706aa0d9c8634aa7a04a0d3c8104aa1954220b441c9138954344c4410912e889f113c3d582cb15331f343b08876941f0c0c4db49f58086437416990ec93cf0cc41f049db803e005c04c49339266415c82882a320a524ce49990b5041e3eca499c8bb041e3ee41518fb4917743c415190ca885f24cc21788bb083a103c84b49339266276c8c0841922e1276e208841f22e924ce836906f082641da45dc42f212a105c84e442f8842106c20a920484b3007c00b80948187080c0c240c1a8f6527c18e83071f9102fe0ac804724e9004e210867d04b21e3429e80c104f202fc00988bb12da23ac97180cd033502fe05f80c3085e066a060c67d0a7a244c48c891b115e23ac981819b01824b8a0ccc1790331168e2d187d487df212c1f748db8f1e108402082768f8b029c3e280fb11b624ca4d2c78504ed26065d48b2b0b59256e1208d0e922f1e5c3e849158cc64d7246bc2471ebd215e36a8f128fbf03d49dd934e8e8b09247af469993363da40fe94f08b871c8406a8cad030e15149ce82108b67196c3a2454f811e1b8c394854f04da197ca6985ad033e235c06c9382892f05e433e884b0332279c431442f93021532169c67d1096276a10ccaa715422a62081c42f245d04062e1862a81bb36344568dc281af023c12283d3020211a410c8de909a614ec28080d702d616bc2b794d481af086412283d309a614ec2808d0f020611b457a846308d2125c1698101011e4af437180dd01ae2e0c0d8856f03c216cc33b817d0d323b9437c8717925a513ca424699aa22328a2b7c015004206c404341038432134c2368af508c611a41698101048a023c1e992bd0dc61a642b7808703f206f420387610ed21dbc08192d3066e522c00b88568adf023c12283d302020b4c234846d15ea1a640ba865902d608642698de908c64af4371817f245e1d843b487cd28ae16c42b781b1002e522c090469981ba1f7c5c1421988d2086424b82451a1e34d210cc6e3011e09141e992bd020211b423182d315ea1c5c5c180dd08d206c401085b303c2061c24b80bd122a1a646878219182a03fc2958917141e356c6bb919917ce269467f49179a962f646b489f519e508661228d0f08c6125c080808f07a64af410c8dad1a962f646188d69122e369a10cc2451a1e1c5c08082d308da2bd45c183d3011e4af424b80bd122a118c6e182451a1e061c05e8acb187635545f08d730402376c39084bf0432240c4ad4acb830e2b2a5c1c08f0dc6021c0fc81bd1d352b2e42f871d048a343ca1a8d28941f1b8c04782450d324c8c0df8c15036250d401085b3141e1c7442f8f4b12c1283e6aa8be11ae633ec4fac3e5134b12fc13e91a2922b1b8c122846908da2ebc64e8c9119462e0c6318c750e3a064c94584bf03fe1d3e4d289ae8e2f09141e984e10a76023c12283d302d613844fa4699880625a40c081f88b670a7495d85b28c6305f41064497820215ec1698101048a023c1e992bd15ea125c0da81bd03823a6c0ba86590c62))) (q (ReplayFast.packedGroup 6 0x13f26d3c57f0d85362e2b285b929ca497a309c5650c76184a242c50f09090fde44183f69aef1cb440382509ae7063498a4d698daa516a45ec1b71179355608380ff0b6a27f40b546838e3e1a0a694c6f526e133ee0c58ca3a63e084264fc187299932764368cac98af063436693f2989b1c8c36c932a98772194443922f095930c600f80e697cf1c9432985fc84271c7c0c6821297c3136c44f4bd9a55a08425ebc0c9042212d49254baf8486164a5d4c72101924f025c1c07726512d3e395871495eb1cb4a094acb895212bc10494be956b1c9c3a143a9949a3dbc1d44a9983fa032431a939e94ff1a6447d4a4d89e63b12507c107159d27fe4ff88fe93d71cb440393ca937b17b45d449b78c3620623e7cc7909f22ff235fc6b70d5a1afc359944f0592165c3e7496d858e1f3a156c96d228e0ab4a77496d856653ba4a4c1fd01ea4922307c5b925c2183a49fd28d0fce2764178491789be21b439592cb195a227444f879b0bd6221440448fd89b227aa46cc4f109da34fa46ac5b72665233e1328263096522e616387d4844f21c40dd84f70da603d41008b25044d22be05a811a8ff73ee40928f388f571eac85847c5861245323d5d0db06023ee23c3c7271ebd1e063c094671c3a46ea3c0d16122fa0bf48a84609821252da2a6c0190815132ea63889c892f00bc9848ef08903159431d80f5282d11c6041808f03ce15da237c71f25ad113e31f93ba889b0b046f34005a292114400243e98f160c6ca6242d785c600ba169c0fb096109fe438923484d7081c287925484bf01bc14d4251910e136c4504199831648ea0cac8fd26ad038e4fe936881b7036c071802e81f70bbc28082f081433be434a89c90bee1b6c9d640878ce619d4384870b04a101b60368a7f00f601d455a406d949a2d3a02ac7970abd004e2e685850a910036565827f092e004c050800d032a1ebc02a840d00da0a6414d844521661a5c2108535221611e43ca80870fa101b61bb805501f61ebc0368e47218227d401a8823217501b620680fb0f5e108420d806d08f211c40e184451cae442c3ca81990fa101b629a86971cb2060488c405581f61ebc12f82c30532379c1b5837700da0b4c3ea808708ee14d413587cd006a0fa43ca8821218243ac7a3913d225244c4181858500a90b4e54c93e484bf03ec34387af088a114472b90b3204e00d41f480410f16441488185cd04be0a6c00f80631e7616142a49303123626dc507882305ea4374a0c910884bf0dac1bb90dd22120c0c3fd4195801a02840ca90c883331b8c70f86c2832b42b4020844f21ae392472587d50af2060486c819500aa433c2cc896c832b0bd418c83032196431429a8429092613920c0c7d50f2a4d44216884f0f9a513c36d886e80ab1e2c02088d5122d003605080551c96392485690c921aa01043c987d5264a15e43b482d32196106c0cc825f219e168493885991e6a111c0c0935121a2102c86c847b0f1e09e448c891b11d6171494b81951f6a083c00684cb03a2147c23b4195866617dc980400d841e04cc01d800d0329097e020879127fa097a169c535175d097e2a585130cf24a6486c41999c92392c17a82ff062e4c048628fb5189e221c25288e881f71ebc33b86750e161c3472a844511720a649ff840b06d610a425740558d0e1ebc49a90bf220e398c732902d008211144fa82c30532379c01a83e91e8a0d041b5837700420154897912721d244e495f8585025a1e440538609227603ec46c85128143414482c9053088a028412f4013959609fc24b801320a6066412fc93520c506667178e310f5e27d40cc803520be208c83287cd04bb1d7c40a41999c5e38c43d789f506ee41947178e31006a208c82f40a18d0e40647178e310f5e27d416182991bce3ca41a0836b06ee015482a9065006a0c0c82f812d0c121f12009cacb04fe125c22687af2626066434387af02f2097c3ee80131cd6430c8188e6d13ea0fa4020878b225614f401a91330b9a09747a480570b0a15244bd930311f222bc48d80a1014e26dc87682f506d60bac14c847b087226f212ec7af0586018c225829b06820dac46740358b2a1f52009c7dd03321a1c3d781790f0e004c14c829b1b8a10e42288015003e018c1f7894911f24c0c489825d006a26dc17a893f05dd00d67238e451e660fa401a9509217215343c085cb1f660c94076425d90961f740bc83e304ba283c80f90b706ba0b5a12ed0af1c9e393424083e921be11bc87140138f0e212c34387af02f20d041b9836b05ae09747278e4d13ea0fa4871867d002610e43d540139c9a393c3d789f507d2438c02081791bce005400f805500263edc16985cb0b9a43940b080e693eb1ac422888b088df27d42e585d30b9a3edc872832f02c203aa12eca0f0fb60c0c489929d08de0974053902a85af407c85b90af0fb60b5a467c7dd2186448c8768a0f119e11ba3eec4150832430a3bec6f90e0a226a0ccc19915e911f6597910d08fa121c86f41998d0e1ebc0bc877d0f2e1e543c99127227642fc8168421109606641a0837306d60ddc88f90e922721f7416bc0a7090e0b6c96f82d68333108433e804302f20a6414d843900c60fbc7a2894911f24c0c45f89130a96066403d88da889b2b2c13f8497089a432c29a8b8321aa2ebe19887d526024ce406e4b839596125c8568041089e) (q (ReplayFast.packedGroup 6 0x7f407988508967006ca6f9086844307f4708849f044112ae25584b28207213c081492380924e6246dd477133d21461d680c926611a2e8cd903f06b246ea305c1fd0d9a529a2f9c6d11c7d132e9a884ca8ad738a402493968a9b0a6477082970ed60054082447790da1cac2f9869527ee153421b41d9a842182c345856b18924dbc23b92fb0e4e164c6fb93a70e921b143168851196e334c58a8cc50372063403d81d911e249b47308ccb0ca627dc9558cce90a3182c39393a725f637dc23b936f0d1615ac62488510f8621f46598cc3260a2c42428c60b26de335430587270e9218b42b5868b25f637dc9d3859308ee31244288b0f19661e1c03d8cb520ba168c46d48518e4e1d2431693a71bee15ac6248851198e1e1c58b48518e4e4e9c4918851198d248e6fb8b1690a3164c39387490ad6168c438866f0c5a1b149d38df7189206e403d938d10a241744668cc890a3312403d88da8f0f01ec0c6885088ef182c345856b1246147c3c3847692473304305868b0ad637dc5cb8c490e4e4e9c5c687c30e9218b42c9936f17261b2c3378b8b10e211d456c81b909be01ec9c68b91119a194c04e85a3171e4a7c2a38f8e8c1715ac97d940712461a2c30582492841182e28f84751626245c30549238ad61a2c0e8847508ee147c305891728411a2e97d868b12da248ca10497780ea4cda491c72712464e9a4b6cb990d164bec231845b19b615ac6248b171962331c36b818b0f8601eca10892326de335494589a70e3e3432491c24318011a2e97d8463162e2e64491868b036e336c36b92fb08b615ac6248cb1198e32fc0c5930f0f8601ec9b58cd511ea2324395928113f227a442c887f0d42163c31692cb2841248e0db821d25f6116c66d8b9903fa32c40c5930f26d63354477872b1ed2087ca108915189a3aba345d2fb08b6336c4b6868b173206dc100821d1962062c987892326d6335466c88ef0e46313448a8f691d5e087a345ccc712da4bec22d8cdb0ad6312403d8b99036e1b5c0ed88f10b3a32c498789231f2e335466c872126de1b64666824b1c1e1a2a4b6d2fb08c62c5a47ccb4d0a51236e04e8f42919b092ca3c482380ea1f6e10092488ad715ac23092fa8f131c8454c456b8ad611b497d456ba84215ac239947327ca336c65c8b1726de090c60081bb04961b6436b8b991516062c0fe92b911de23c47b4859d28023e546688e0f19991a2e6638b991516334403b89488ad7119c97d449597f62514997448f83fa516a245c69b0915066636a819887df1c8447343d988625332184c57b0a624dba0cac3bf03290b6e247842908090a2e2cc896c80730ddc145401382c20b6a006c013092a0c2417e800d0fea0bd4734803921623ecc85c868b106a42ec16dc5ed01d500e68588fb3217a42e429a82c70f2e233485d8823259a4302009c49506120bf400682f50ad620cc1f780390f121f6c8588fb3217a14d416388cd2176004c4bd929d07c20f640a38341203e029c41182db218211ec1bd90b7090e25dc85948cd82c20f821f7c56b092a0c2417e800d05ea42c47d983ef1e651e0e36e89828d17058441a90ba8bcf011c0ac93e08ad700343fa8e688a27161c01c87f90f05125600690ae88f3010c289400d8fea0bd4728830f06060c6c86d8fb7001a3cdc1f7c1590ad5018603081e7012909be04b817f803e0392006c30f0606436c3fa8e510a6a003472c831b1f6e0bd40bf82c707c209bc0b0858521c909be01b878b07c20f640b0826f21ca0a948628377104643aa137c123028e058481190e500ae2334009417f8fea1a2a03ec2c708f1003617a87f51ca2398c187830306363edc006807d03a2436c0bf8e570a6a09bc732842111b6244c48c88f92592125421490dd02f20fbc21c8e9908ee0b1c43e8e54892b236c48988f908420c0c18d8fb71c9e1fd47318e5105ea139423d88870bce437424a87970d1720cc72a45e782f23012137c04f1c9e223c44b80af01da17b441c90e482ff0bd43fa8e511cc60c3c181831b1f6e003403e81d121b6393c0278535086213940d6946913aa221c3459230801b013c29f90db1c9e0acc152800d21ce43143cb8535086209843d784e50bce222ca73407d86060c6c7db804f006e0c3c86d878b0fea0bd473690551cd605fc13b891b119609bc03e417f9ca2013c7278e6305ea10342f38e65082e437429a817f09ca06c439588871135179e027930d0d1a17d42f381b102fa223c38a4e6d86060c6c7db830f21b6393c3c587f51cc6394417a8e6d081a105421090dd21da14d43ce888f092b013c2729193092a4b72736c04f006e0bd47368276801b0acc152800d21cd39b648d88cb04de01f4735c123009e03ac9f085ed204604b4872426f80ae408c054826e9cb3396485c4e69a15e42fc18390b49ccb43b4181913a9cc739341818e629cb3449c18190e29caf4ecc82a4e55a1ce0c0c89a4e519ca20c64a6c4e51a1d20bfc88a456b858a15aa4f3c535058e279a725c87d1c89392672490af062e437a724c305060242d2722ce45018e032c5ed4e45958203345314e319c623edc17b8fb29c630c3417d90ae9c5f0bd40754e1f9ca20bdc7224e1d81ea07f406383b5027a382646e88df277e1674a444de7848236ca6edc2411169373e1ba942a9b8b1e442a593fb04e936ce0838e689b531c7c0c684ed0976) (ReplayFast.packedGroup 6 0x3ac4043854b0f2a19f476149c980ae04ac03f4335866a17c44e44ef1809a542a772c1571c993b4e09281311c3639341168ea29d5f3abc7264ed1808e19cc33b80a9291d3b163338ab31d653abe338867703d206aa749c31905fe3aea355c6710cee528228dc6a90d550c5628d830d062a0bec8ac451b8a363f6417b8fee8a370bf41878fc886f33a4c6c1425d8eba0972011c0230052045a116c22d06f214cc28d822d06f214cc0a8824d08ca0f7a74cc6c91e8136466c886490c8a2ada6c8cab10c9e3642428c64910a1187639b86b30c3a1c52749c8a91b613a1e3d382529cf7008401281169cdb1e544374e6b8ca6094a4dcc4a3137100e615d80389cd33a4c7fd47ab9c621eaa6e2c33107b9300660091fd106647fa600c821104e47ea547c7bd1e85282e1db8a0a93eb02a40a4861b00d23002360c6c113e91a161aa8a8e8b5f02a42d7467b8aca1a1213ac04504e900ce019867a9ae71b5ca1e4a058daa28124dec0451b8922263668d728187090c06142db88860b6a3c6c14913791a0e366868288f31e3423c4873911221ca640cc8100590cae19594949ccb02e49e147f181721fc26e5cdcb0059398e1c092c50ece532a72cc72d2549395e36a92aa93330edc4cc469f8e621a7a72ac50b1da51a1636486849ca31b748204e4f8da24ae2439c873295d22ce43a88b29c771c8c99d4e2983e20b32110c1870441378e263942e9bb3137ca214db3808e4f826c5cb33031a2ed2686c8a91a3d33e644493c48ea7322419f81d884eb1e443a982748073018c01c45158a2a1d1428e48d1871e53422e8c5d111a20fa22e8c03d0ba204a40684cf1861e0c547d945558e521552674c3b303b1338e18781d899a7334c67191670556461a671c2a7054647e2669d1b3233e0ac48a34cbf84c6278c51d8dd905d6008c08881049477098c00b80290166041251ad14122da0d9c8194a2b8712538a473c8e721ae0d2486248e7869e0d0c875448ba19643c41a79116840312fc1f284f7040206ec473848f0dd6122a510c50114130f3429d4a058c765152501cfab1f520c2c7d347a78e4e1d2455a86e1049900b63d38a0319c628243938ce9005a3d7c5158cb90e4e27a442c8a051f0e28d2501cce3145628fc4538a029417031c09e4a0399d21354443802d14761c9c6fb824b1412227c65c8a05140621644698a34805b00b45108cbf1476334c5054ce9805a28825ccc72b1731338e4548a3e99c3092c6874cd983b233562638e1c99a71c9c5cc4cd1831a3e92667c1b703fa503a666c2431c7500b60168a3e9467092c9b74a2d8496417225cc71b24c900b665a8a33097237dc5048cb9003a00b40d58727140a28d40c68ccd274e4bc451687bd20c133360c686d70486092c5058a0328922e8a665c6db19931cac29f801d005a1a4465b8982998f06fc60a4cc585a209f41d091909987473c8df830b22a932fe39d87a6997314fc00e802d07f632b465bc86d035132d651f88a9145532ce120905c9963151c34049858e422612411c6d7104532a637082470b2531fe120945e989b0804a494c3d9bc64e32602c0f729f930061c7811a965f4434597910093d713844f54ba384023bf25cfc23f1b65273e0ec80c1939e03025c5cb8b22c6454c17d8fd0890320842404b9d83fa251c95c4b99910e1ce41039410972739447344233847e08ca5c8c1fd26e64faa5c7c70b0e0a1b0a5c6c6f90df6513a5c5cb8b061a0c048de4b8b9ff20bdc7f44b4da5462d1a592c4c1285d2c6e3808c7e961f221c5874b179b0e20346774b15988a36c43c48dba9627237494347a18e361e82588d49d04212c3e7b588a094271cac4c149d789e613ac62292391af527260af80ea93630dd496247458a62030c2848f0681874edc061850919e1030e2848d030a12030c54a89c913621d1467a8df716461a9c5d347458a121c944eb87451645275e39285070a12339c43887bd01862a5432689c90d9219bc0dc8077271a33e4329874893934dbc2848cfc9363140c2848ce892fb1b249798e6092d3049c78748c1973a2e7c2a38ba28d4f07fc36a8547019206344eb458d8b1a2bfc03b8c508b1b01d403c8b1a85531cc42c640c381860aa411f85091a0216cc5d78cf90dbe1b6482e8cf119fa33d42488ba68b1b18bc2b2866f0e3a151c46089b10d4e264c4c389a10b19030e061850916450aa628488a71a05030e23485030a1233a4283850919ce14241548ce10a12030c5878ba485530aa42848ce28553030c28489ad174d030e283850919ce284c284850319d22c4423685090a0e140c11f846919fa19c439c86dd229206fc74f852b0a5e247c3958ce318b60f9425f82a903f227244aa897d01850aa60f689691ef2477c15491a2962314245d34b0f935a340a458cf510552450a265c23f0e72041c5079445182a0f34265870d040a1ac436088b10ece1ed41788398899708fc0838a0f288a0f341c9839b040a4a82119c207110e32a428184d5046612b425784cb187927ee4fd89fd01291846078924087ef219c1fb460f81ea0efc30886a30c1d2b664c885da9533081c3f4425b9da2096a4e8c04d13a206aa4d9c1b70c2116362c680731b151bc659289b30de2500253fc1fd14fe3e52545c0f50c7615940db93ab10ad27de3928744934f1c7c932497b8e4203240fe9423246d25b6968950690a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x374438586750ce20a9474787af1ba60a6c00a881925a620043f940818066015445c8ea280ff0154751825b1ba200cc02a8ea30d0e3a3c152807f006e09c448992c106624ac203fc05509863a8a02cc0551d4600cc1638dd1006e01640aa86871d1e0a94138891325820cc426183de80b3015475184c31ba2386c02b803300aa3a8c1638087006e004c17a870d0e121acc35a807f07be016472682711236232c10d8eb1010215e4336866b0c560dec11b8e6a810300dc38687090d661ad4040827503a2172c12a8669046e0dec315421b8e121acc2cc8797051619ac3d4862a80ff01542ad8ea280b3374402a8ea300660b1c19a83de8067021c6e880371d6e0acc138891b119601fc09180590af2162410d80771d6637e401983731c363aec40f866b0c363afa02cceb704ee3acc02c852484ef01fc6e880551d46004c0998df9066620d475d40599d6e01fc0918dd1006e0acc138891b11960154751808700b2386c02b80811c9a074429c825680b301547518eb700fe048c6e88037056609c448d88cb12264b0404380130d661aa4198861b17c619ac28985b11bf217ac769833d1d5a14d41ef82b91d1e01649ac8081087210ec0e88f1308e501fe6e88037056609c448d88cb252e0154751808700260bd413b8eb3104e3afc2a5807f00ae016470d8e8f05721ed44d8454b9ba215e410d8df90a96172c06880a31c360554a0d454b8af2156c33642778b1201fc02b80591c363a3c15c88d110523afa02ac2771d660154293c8311d7d015613b8eb300aa210c75b40559ba209dc7598137006e0abc138891b119619c43d4852713ea098400d8e8f00b201fc2bc858500aa3ac2293c2771d6620f475d42779ba20e7c293857904ee152c4258eb70f524c822a5cdd1073e149c13b8eb70af2209475f45279ba200dc15782711236232c1cf80131392386c2938df9067604c403f80591d1e205c3c645279ba20abc01b82711236232c4e48e1b010e05242898be30f19144e00982f50a4d09de009821b06e60cea043cdd104ee021c75b84d190823a8a043cea30a2600dc157827112264b0443184d11d7e1e2c74782c1010e198c2a58df902622a122a5c037055e09c448992c109a23afc3c58e8f05821ebc48d88cb1392386c03482610a2619cc33b80a9005e01344d28e38810f3a8c01b82af04e2244c960878b1d1e1ebc160891b1196272470d9303002624ec19c833b010e3932268c2af006e09c448d88cb1392386c28993031232171400982f50c3626ec747805900fe0204091813103a237e43558e3909a23b14293c5cb0bda09d475844d180260bd42cc8eb10f2211e42a58ec3031a063c16d84331d52149c26849a5806e0abc138891b260626942cc8eb108f24c4c76149a5855e00dc138891b119627244d249bb85822342431c57910c5269670d884b0be2199c30d878c90c73a8c4128ebf0f524c84751884b90763aea412c037055e09c448992c10f163a3c16087af1276209475d478b869e52a2289c6fb0d521d0a13bcdd100260cbc13b82a1058e0f0c75b803704e2246c46580130df61aa43a18833104e3aec75f83331bf20dcc49089b71c350dce33885790b0e3ac42f58e76865f1bec35485390e8d09de6e88277065d09c600982f5245a09c43c78785081a3b0c16d8eb686630d041be83751d7e26ec747432f87be004c38586fb066a0dcc1988df9065e0ccc45043319da604947568e1b06fa3afc64188210a463aec1988ea886e729e44548a82866b004c15982a51d6e3a3c343837706e6386c75f8ead10423aec19883331d5237e42918125155d09de37d86a91095086e33883348027004c10d80dc84b70544726401384ee1aa437d87430e8e05a42898ea90436004c42c870b11361e2c4f38dc507c23adc1a082a1058a0ae479b825a8a27004c42c870b0df64c9a10dc01310b209dc38586fb0a6a227a009c27709863b0c00988951d5209dc10d81d9062e144c6fc484b8e8e05a43a1421b84361034009878b04ee0f841ee82a1058e0b1415c83411d6e096e6e88e8f04b6269210dcec30026225475487990d520b6c75b81d9062e37e410d8ab50be227c4292c8271d7d086e13b821b098714e4726421b84ee004c76182db1d6e19c444a8ea903b20c5c6fc87d90a4a086c7588eb70d661aa46e885b10b0e130c69088ad1a2d130e754870d0e16130c25e8eff095e3582292c161107e3aca009c1d91d263aa413b8ebb063637e4009853501b9144e0ae8e4c85b719d43388e6c802714d43548ab502c2004c75883e107ba0b1415c83411ba23a3c28982c71d6d0b0e0f88e4c84ef3a8c78782771d8622546718eba84ef3a8c0ec830d061e37e475d827705420ac415182af1d6e3a3c6e882610f5e0b0c6fd8ed113ea112c1cc42779e1e0b6c13b85371c990b6e20684211de238e213bc78b0f1e3c3c13b8919259219c43ec8eb105b610a42188ea71c72212c33e886285b719c43ec8eb10cea3bc471c867d10c634644258ea705b614947564f378ce2103420b84211d4e38e49ff846503593c4e2148ea69e1f3aa418581d89dff19dc206840f083a3a9c7618443297d27d633a86730f26500a3c6c82f1d7d1e2e3388045007a3ac43ec8df88ab705a472643358af2161c2c48eb10ab63aca043c6730cee098403480a9005e013471c87af066a3aec3c5878d13ea) (ReplayFast.packedGroup 6 0x41fc18790688cc7031ca5a465d83161b5c58846378c6e164c125870a8c6f18dc54b865c8c6f1aa435584d50e4e1cd412586630c6e135417a8891127e38c2331c72704961d2482e86b10d521aac26a873505ea05243c5889125d603b433980190cc61f8a3c5c4d50c6f226c44286368e170edc54e46ab912a223c26a87270e6a0bd43238a890a6e164c3a486a90d62126418a86738e6a02bc17a8a970cba05243308f0901da1c5400c8663841a08d41d187448cbb0edc1d98a748c8f14dc9b746378c6e42fc17b830d21d206bc7e14637801a06bc67845d1a5961c8c36c86710e6a27f404b865d2752166c1fd825b28d251aa2e7c2dd03b117368038f33054e3cd22e2c07515c5081603b8bf48237017c08e811b040a383412c45ad840e12ba2c4c09d0faa16222acd36f036111fe389870127e111f63b492f888531cb4a7b432f92060842161cb2f08fa0b0c23f90dc806b16b429a852f006a15641e783d3078a0cbc6fb936f28e6164c39386af0d62227c4508859064e20144378769109e116425492c51a161f3c21445ad806a15641e783c5065e37dc9b794730e26249c44387cf18b5166662d8c7909ea31b22acc3cf07d90cbe1e783ed065e118c29783c507a60f3c2d6872726de4e9c3a4809d0faa3cfc88e8599118e097440c89b70ca640ac2ac911b0b0e31440798a7a8b5b249468593a70e921f544db8599a242209c88e432f879e0fb401a83cf1bee11d201ac00907a60f3c65388a708d232945868a85065e164c39386af0d621b7c3a480350b0616266478077151d161658385471611160e2068469152e02722c0d029041e40622adc7210a59152e0c688f31bb91526323940b0326270c2ce8bd68a4f0c548b591c30602400225bc527098a12dc5e44527976612ec689452591b2306c2748c1e84170bbc3f882ed04161c5224cc4991f5d144e18d85d0800702bc00142378fd208da268c1cb0a224f42261ccad24c6035223cd2671cc111be18083051cf909ce3ae827288671cb430043c7878e33ac4548cfe885329cc57f8bed16f2234c62a43c7914e22b4676437d8e5a17f21b9c8a10e5a039a19dce190b021b1c3668b60866b20ec41090fa86631b646a642c388fa43fa145d09f210a121c84b4283802a4e5a13cc18b12ed09de47d846e84e30acc85a425b802e4e2a12ac077291908960c580771945086e3258224833b0f4c0ec419b8f2e1e544c14179803202620b1c0f311f105564aa81f881772454126408786b20d848d74081866e01fea3181d880b30ce43c081d880af32240ec40558ca616f49c99340808b143c9e84041870a543201dc59b26f900de73e82b11dd900ce3c782788027138c0ec400b9ce2002c02c8e38801739340228e1b008200ec75b803300160b140b1853900263a3c15387a500b609c448992c105060d041ef4013806600ec75b80390a49002e01981f1008a386c0058ec3008200ec75b80131d4600dc158804702ae09c448992c100aa3a3c15f8dd480ab1e947e9404580163b0c01d8eb71c9a13440198013008a00ec75b82c50a720f7c1be8524808b05340a18037866e225419d400b8066002c01b814b1c9900de005801305ea010401d8eb70f0a108413c891b260600cc01b80451d6211e42c18eb302ca3932022c03300261c3438486730cee012c02b8e8f04c2018c74d80ba806f002c01b80328017004c17a804100763adc3c2842104f2244c960803300163ac40228e8f00ae0b1402a405780763adc3d282a70066012c48992c1002619c47518fd31c36015c2af859b10863aca02bc7650f363b4419d405580763adc3d282a700aa386c02d8fd305063a8c1a083630fae3ab202ac0330096015a022c03300960afc03182c30129002e00982f5008200ec75b8785084209e448d9303123223ac48992c1006619d433886770cfa4b8c23c8acd0af2011415082c5057e3a8c74787a51fa6386c02a939b008e37e4064819b001605e49ac8ea70872101c214833680ab00cc15f82c5007638a472640458b9619c40408acc807700cc00982f50ce20b2ca5d8eb1008a1e4402a80591c7200ec03f8ec30cfa2b34210827912364c0c45f92e308f2172c2bc8081813a276c0e8819d01922f146fc407f88660b6a02cc03300923aba01dc05500660b2c01d8eb30b4e0b0c04e403b80660b2c009803b1d460ce496d852680af0b0c781403b8c5a004c17a80330ce252ec75880450f223aa420d827912364c0c94b80550e121bec01d80571bf217f410785cf14be19342a440578e121bec0238333015217ec073403b8c5a3ac417a87090d661bec70d8625007637e41998ebb0bf617342a485791d8900ee09480a30075015601980550ce252ec7588e4d002600cc02b8e391bf2048c02282f502ca058c0a58eb306760cdc70d85cf112a028c76180d112fe4b8a02bc6710cee07b4a3240559dca00ca01bc1631c9900ce38486b30df61aa46e8803300b23acc03f8e1b025a020401b87930f2e3aec2fd8eb10b5a17342c28ab0806f00cc6e88037054a3a3c3d780551d460b1c3e64037810201647598dd100fe386c09680570d661c2431280551d4600cc1638087006e09c453e8a81123618dc543408180b23acc6e8807f1c3604b402b8037010215e40aa881d04e1055601986a90d66016404085ad0f2e004c02a8ea3078e1c2403f8625058e)) (q (ReplayFast.packedGroup 6 0x366c5af93650c5a1f6c6d580c30cce31446cd8b5f159a01dc0648dc119fa1ef41d6814111c2243c53494911c7a15ec2c440c38fb636ac12185b31b6a2ebc3588c15103207fc9b28721018616e4398862d19fa20349ea8fc51cce26744d081610dee264c19a86f2818716e45d786b1182a090c9b2862d0d8a02f406681d909c20f4c2bd853b0186141c53d8aa7091603c4107937f133e29a40eb81b91ab1047e6ba8b5f023e268c3ed88310e4e36d49d48c3f1b36370456680771b56192406489b31ab2312c9238e14936706dc5668bb308c2212671e92a9171120c639388cd1b69047e6ba8b5f0fb636ac08f89b31599047e3ed89a30496343c2c993650d8a1cc461f8d9b1b8206dc2b287bd189a33f41e688310a76139c282857b0b462124a1c8e5f023d20c626f84e11a6220c40ec4c518486142408a8d0a936726cc61f469f8c6a1a7a625cc3f277a356260dcecf0cd1306667e8ccf1b692fb6387871109592f1637e8b2f8e1e227a3edcb2f0fb627dc6df47db96be2f944d187250fb61d24329862d0e8e1b1482e8acd249e366c6e08db500ee1ef4972898f119251bc6ac845b1eca34c23edc7db178a268a5ebcd7703b12f169278d9a8fb71f6c4d18243187d1f6e5e285bd0fb6268c392824b1c1e2b3435686c524f203c45af8077110e146c0fd92488fb7268c9278d9b1346090c1258bc51c1e1ab4362927901e22d7c61f8acd00ee1f6c6ba4bc59346092c566824316be36d45458c3e93472cbc6df458f8c9a1594309899f1346243c472858f108204fa5d9c461194122ce0e188b2975708445cdd2ad02812e265668ca11ec24bfa592c1ff16492de607c93629167221c28583f509b222cc25482e91cb12d86315802c8c0701343014b4f81b24c5a5a0c5ed067d2cfe4a28e10967b031c1084b2f914e3702596c33307b52ca60799248964f07f40c58d68963319340798dd716233dbc9bd45858b0a2c12584cb09162245ec18e8fd696230c6418d900c961340548c58317243525b673289b8915f25b4018887683f31b8411e81bf03f1187603586b30e2a18744574b0787f617b49654add880e10ba551d463066e3122547c81d1a0d12c644389e90e0212c2543ca87151e0c2c1869012951f52948f84a87a30245bc1888fdc950741ac20f916e93eb1b740f680e293cf330c4fa82ff13cd27d64fa917888e307dc23844199c6639e420c8e8a95033ae40c786a512c129f69d08d988b3324b42cc4a7b9dc231f40b54a79853a03b600a801f01d929d635686af0f75291e8ea8355207927d666182f922cd279e8e782f723d1274e4dd89c993920bfc18590da939342c417c90ae937742d486f82f721e126c62a085430c4600b24d2c1d90f031e044d289b105f20c4c8ac49b1a2d60c1c8a649a58f02519c18c8eaa92ff3e1c60c43f987f24bda4bbc0ad189e24ee3f788a0924b3e2c62147e3815a1f8a48cc0ad05e1244e26f806d171105c62988170920701b40ec48f382760762475c4d52761236605680fa917f1c7474c48b98dae52f2447cb3f1679218e77b94b911412186395888310ca227a425d13f22820be48a148439086465417b919a90870c2c17f9190907b096c01280170e56353434a86db27ed20d64ea80a0906313246e08dab16be033432e482989921972412c1fd036e27fc1094483804e120a40fc51b13052076012801901d90bf617e906a902f0d348ca48018ce22d3a3f9d14d090e457a100c18b040106c600d802b03611fa60c9928b24ce53aa3ebc021002a06c2036c4df176a01b45998df7288d1f3e4538d368f1b12e4056813a8e9f064c38f874f25151dbe0c9818b168118de9e781048c631dbc3c645278c82151c2ec44b9801a18c431b406d89be01b460884df0a6a2a5c3e781ff0a6e135463385270fae12e41d990da8fc7011c07644b99122225444c81d10a6e135427084df096a4a347cd832b004a08c428d8d351a9a12e469847d78a6a2a5c31b813b18ce517419a83b321f118de00690e88a4f14dc167800d0a4e18c687c82f7217d149e16781d100da14dc26a84e109be226444a88911c3e1eac43092eb0a4e028469887d9031a542417b90568a4f18c447489d4827704ec67890bf061a3f0a118c7270a36164a09dd0b129ae3ee2036c52b0fc614dc26f853504621f5c39393a71a16041c54b809d00da2b745d58a5916f601ec1d88f3880db1f5c39385350a6e2a5c26f8baf0e9218b41188d0b022a041c07893a70fc604ec54b86d909be06b429b8727274e18dc04e90571e720634036413b96622ca45238b2d1602031c1d8807923624bbc09d4231896a137c27084d50a6e1f3c3f185350fae2ccc5d786d91a161ac40d6950d152e08c40fd852705a22ed46988c67031a0e8483f45278e4e4e9c625852719be337403d8b9b0e3e4cda293ccdf1736063458c4315862a149a3f1cdf70faf137c6ec8d368fa30baca8680b7045d1f3e26a84df1a291a5639586948f8b1f8492c45278a4e1f3c18d87c48f9f3f2c1818fe28f1b1e348b147a5831a2c9a17dcfdd05f645720c1c0190306274a17ec67305fa41d23cac88326a61fba25cc6d1031a527425c4791a89e1f423c7c025003203923c6d1f3060646f23c5c01723491d863af876126a60bc23b7c76f230a0bdc8eb476f85fa2a8a385c40508061dbc01282f08d570c0c8474673a106) (q (ReplayFast.packedGroup 6 0x18e41d5852912de3da4a3a8c4489d733ac393851f049a1d1a009c16319d61b645b28d030c2213ac6d88c7f15a62de42c78d3710da533465689a9030e004c6d0458f99d61b640c586430a52275c9278e0f01e236846dd86d500ee20342c7464392e629a40e98077249e3682308c4bb0d02381c6bd44eb8e4233ac681816316ca1b6439384eb1a6e21b470394cd195a35ec0c3854512ce2404471899707561d0c2c9862d04822b4c651948d175203c403b8dbb24b63682275cceb03160eac30884eb13ae35ec0788ddb19462b4a308c72119d62b642948d7b12ea376c91c88e30c222b4a009c0770e4e1d0c31685eb17562274063801289e74fdc4438cc317350eee5ac818b1a55058e675864319d64a4465786810776340c62281fd09e6058a340c4c51a6d190e39388d715a518e62798c44877711941dd42398e6e21d4a764155837e08e448f8154892b062c24a45238a3e148a2aac5410a862d82291cdf508e5145e434924c8957222c255877a893f448c85b84172201125659f8e4e890b068c2aa448189523b7425743d78ce227ea022c2070a1e233c02243b999e6352c13e8c9087531894016427784c2098c1c9422384ee0ea46768ceb0a3e0ee465487a70dc2088c6228ad31a0635ec2408a4d1b6224349278e0f134218e46d043a999d6147c13b83b919521e9c3168223188a2b4c68181fd09e621441d48db1018e2f5a1dcc277188a148c5b2427784ee088c675851f0e4e4a4424a8d7b16ca2b4c68183d709760634366837919460ee407b93a91b750f5e675924f0e4e088c5bc871f1af62d945698da103fe12ec0c686cd0d0201dc32683d7090a15145d5885903b202f45af4495892a33ac94882770a3e2d945698379031a2f646af8e07247234dc07884c5194512566759291044609dc5bc924f1aee131c0ec848596ca2b4c6d0818d018e01dc3268baa84ef33ac2d9895b0482417413b43b98e3e147c6bd8b6506f232c46d0427799d6147c9488b6506f236ec2488da0844733ac24a86e1156a18b4242929119da21246bd8c4515a612ec27684811b62194c1dc8dbb1a6e088c13b4481897618b467580c90f1239046dd88fb11fe240432b8f69121e265c6d088a50d92151c29386a317110ee62428ceb092a4a443708ab510922b4c2408c45249e194c6d08dbb01ea0ee451f4481988a35ec27684bb19da33ac38f851f0a2e357c24f81bb12f6336c6d884e3100e493c329920d1b4212046dd4495890a190c2428495039614444248ceb0e3e19bc28f8d7b16ca2b4c0ff84bb265e0f5c47d885919e22e0c6d04cf18e4e1b7c4cf924f156a36ec1bc862d0b721cc49e38984947f1174653484999d61c9c46b848519d612546f386439af62d946d48c44892b35ec24a8b648c1f190c653448599d621242428c4503fa1b8428f8727156a235c3168ad3147e34dc2628cfd06f203243078cf719e133f66758ab50c5a383c6bb8dbb1c3a336a51fcceb10921c9c46b8ad30dc22ad43168887090a311428f84d911fa228442c87f5147e0de4064860f120e33c66dd86571b4128fe67588490e4e235c5698887090a311451e8a3f0e3e22cc62c8d5f093e336a424cb6519d6148c622884915a606341358bd919b62cf46af8901298248e44718dbb01e218fc50546398c7236ea398c73127b1125624a8d5e95f31c0457c4ced83fa07fc60f4ceb8a3e0372291c18d0a4511e6064847886370c6c7dd4be19aba329413e8d008c87190c03c948c88f311e41084ad989762b622f1c5e301d52f664438727260a2f6442c8be099c7193c09f4cdf8c9252325cdd34724792c965cd8b2496bf201c9d28b5e97b306345fd8945167925ae5ec813c8a47182c29181fd0e3e085447f8a6912d50156392805499bb192436480790f82151ca4692ef0b212386329936684bf1b0c018825e877318fc364807907721f041a9c35311c12cf62638b3d03b1335e6a78e0f1aa5333e0c98d8a998707340e393092861328661a8bfd194230b2651c0c917b24902650c7c11c6d127e0fe923f093e378a62cc4e3284d0eee1d583bb18b131567fc900306ca3f7a5bcc3ab077e2a4a31cc63916f13146392865326812a8e4968aa28ea31c7c6ee87511111313682d910f0cfa44624e6d03f139a46ea625d01d20fe0d6483c448b8c6a122a61fc373067915de01081bd0aed30c619c89a4983320e48f44be5832619ea5d9c70d045d2eb68d5883323592e26419858a96bf201c3474b118cc23d524ffc1b703fa063438f89ff04292b664b887a2944301dc31d813e941f203407b8612936707fc25d8216934733040788a0a898f131c0ec40bb81764e9a4cecdc1115226724cfc11519ae49424cec0c31b1121261208a0e90632eb49ca8cce8fb71b5c03b936c8def0a8c8bc46f381e63e7a061c0c31bee268a061c0c317c9162638787111c2d047e00a8c308187030c4d18ccd023e2d7a245c0c90e4216e434c8ad8823f268c06187db1b56047c5668589187e1924064848b19f9162606189a3023e30fc3ed8dab159a030c26a89a30a0215ec44387271142227c3cc938103f6032439081b727de36d49d487db1b562b3432480c91b362b346e088491941047e39384d50496343c46693650c5a28846cd811f1b69122e0798b111e150cd627d8850823f30fc67e8c19272a2de2061cd751346047c1218727274e) (ReplayFast.packedGroup 6 0xbba1a1c347207a0d0c81d4347868e205a09bc1370262402a3e5c7cb1efe04bc790485190a240a242ac4a710aa102a2e4cb690b92295a452c8e111471ab4707488b816621ce08c887325a90e06059838086ab0d548d7834d20990d3e1a788c09113222478881271e41222609581311f410e1639b83850c2e26e4a8a487380ce0462428c12b1e7921265238349068e4132407c30f243520364068f51056a45ea406c2b1055e3e023fdc8b1055e0a8c7ae4355869e0d5481d42758b0e09d21c0c38128551f2e09b812b208d1e9e3d391ed104247ba3d3c83b105e487a1b9c98b06e51e563f0832706e21d9677b820b910e082a3a3c371136d179e1b887ed0d810e760ac83db07c2179c297839c8d830c94a0a40419372010235ec161066603aa229c4530d851ad62d386988d57011c0ad8e128d03193c340469f888a3daa340c6450d011a660b3866c8d03192c558467f8f364eb2339ca5515ae01dc5be42a98d920aa2321c0471e0518e67158d970c82368a308c641157d183e6dc880d1a0108161028af700f22bba300ca8d00f629ca07cca4501f2292a102c075040917ee52a8ad717022a2c5be45df8b92298407c8a568b9303cc07a8ba08b7f2dd43de8b6e8b632e9c4068bde8b1f2f742a38bd28aff1f9c802857393b20bca2b1cfa51f7a19f47e3455fa51a17ec300804f0abe1d7c0d743f3995a17ac1f942fda0ae4144187906285ef0bf433982f70d55003600690628ab706a4a348f588aa7003488a454d8b7e4a3407d8bec81830bd492688a30fde0302296c30d21690c6e88a831b216909be023826e8a531b6439192cb26de2c440af816903930bd40e44525847e22d21d8c267076242c2212c4251201148e8bf9011060247520e4cc8928c6072494d451389f603cc55241078ce2041a288c7c11e8513ce28484f1848614ea170c2e1067913b688b835b21bd08de39c823689d72be492a44e989b210b4a2593da89a300b40848c8089973dc4092903e898f4fdc19f44c58ce23fac2b986c28337066c3e64431802e10c225dc67f11b64f5225bc71f0e4236aa02ac25d00a912ce26d825127ce48f2255c0fd1a09122633e85d8890b51340b944318b824f4a212c9970bb10fde03b807916190fd631a8a7e87df129c3ca43bf8146144a12ac50904a90eee35a86c0876b18d434c433189c2244a18ac1431b650ab638f888885131b74242427790da30ea12acb9f0995088e130854c834301cc15641998e6e2bd20cacf170ff604ac4b44107815e507205dc42d0951004e4548223133a0c540098ceb26de02ec11e8caf04ee33b425b8195188902ee009827719d64b2c316872301760cc443694cd195a061c2a28db1275e237c12a93a91b760fd40d040bb84ee0fd46758013062a09dc965833110da53346568187020e17ac44e84e303b22cf41da8970802733ac9b7828919d64dbc1df801304822b4a009c27707ea0c546758013299a061c6d8855b1889004e67592cb0a3e4dbc126865b062a514c39180bb04ee004c292862d07de0fdc3908199247e14b44848f69030e0eec4c9896f07f616e42948545107617520cccafb1856066460743f798662d546c98b271a4d0fbe5a28d6b1a260fbc60f43bf99d64b2c3308ad2862b004c6af427799d64b2c316936f0db20c546fa8277047a004c6af8c45077e36c4340897a877f33ac7078d7719b236ea198c01325d90c56675936f04ee0a261238ad281ef244460180f7186d0656278819484ef004c29140458afe0112086c0770c760502083c4e91af5040608382771aa9004e111899d020233ac39186d9002604346f387431e5e493c707862d1b762b4c144831510da533465685eb0862227218ac4b71af62d9469b8da103fe062c03b86d50aca074c99b88ef11ea1ba44cd92810c1a209c972428999d6004c0868de70db2040456987230e8618b433892391bbe09ac1df80f10bbe131c0ec8691018e061c4b5416383361f2a086c10119d61c8c36c851f0e864dbc5888e0f0c5a311412681fd15a636ec6578cd503b235dc25b80f5077e35ec27688f8820333ac00981631bce14440e587230db219c439a851f0e863cbc3168cc91b620404a6082072472381c443887304d6199c6dd871501e204344678f1d01d6131c0ec93470b7239942e487e50956391418a83fd09a227f4029855300fa061c2d882110ac64fb447d410199d6004c0b18db10e463cbc6f3851f020218445698dbb034316e4064872119d61b6439187430c5a170c42c886d1af62d9469b83bf03fe26cc4c2818b11f6208456c842509121a7a080c7231e5e1b646648511039604544cf8eb5248a06842598331252a21a4432877b101e040435e828908b109566d08b65077e192412a41a18e461b6443694cd24d6069c0d087651e3a1c4c268416382c633ac28f936f049a32bc3408ceb02c6147c9b7824d15a631140fe87231b622c541df8e41275224046d088e308ca183a1d5c19f27f1058e67587230026245446b83ab098a131c0b183f5897635ea1d5cc4503fa0eac5b28d371b6236840db895c875737d46758c45299a2d946bd8db1030e13b4a614163a85a34da009c223133a058c67586d900260eac6758b1109d50eae67586d902c6332433887270e6a0eac25a84bb098e1a0443694cd07ee069c6568a3d1af60fd427993c88757058c0098d0316ca)))) (q (q (ReplayFast.packedGroup 6 0x14ce06e80610b2d0d7e1af882d108a47ba1afd1e9105e48621adc35f06b614c447340878a661afa030c061010d11be41f882d2439002e005846f1c0103be60d85a90dfa1c3c0774629a22e20b4888406180c20f2406e45a990121f9460d4597872a14c488b882f21e1018603083ec872f209c180d17b201a0c048e843338be21af2030c3330102174c2cb83330102174c023868b01ba00f403083970d16174c71392c3264a49842d487ad0d323b447108ec71de618a434243979b8e1aac1cb45a9a64a1f542d4944e8d7f39247dd46b5835a267a199c0dd14c20ccc043c0871e0d0cce06e833313f649841e281d90a4620b45084651914e2d921cec8a715a50cce01e80dd06660e744fd459782ae22ec85a4397872e0e542848dc7015239cc08c85a90b2e19444c0435ba33646ec1ad91ee8d3347a437b91a88d17237c8cd949723d5174e4ad87fb2335169e3c986bf0d6a169c2f08ab084eb46bc90e82a722fd016603181e708c607dc988403d807a09d43d380590aa71ed41c18010899721244e643c78e0a22821dfc80d22c23dc415991ea81471f2c0518f70868f236c79e412d825a25a213ac275057200f213ac03d04ea0dac1a3803d08aa29121a3c7b50021033e3da80cf28310af63ae875f068e0a6a13ac96b077e244c01e82b9077e132c8be82f5007a0f1c3da803906ee0a6c7c1811f057a172c2e9921b0bda0acc13a9212878f2914265803d04c21ebc3438555078e03721dfc3bf0aa620cc29c91128ba71ed414d89a11031132e01e84cb06ee0ae41ed4553877e154c0b0883884e309c479e4553807a132c1bb82b907bd132e1df8a4484e309c488943bf807a0efc15ec2bd0d0e0ddc47b87eb02c2047c1f4c25d1032495c96743bf81ba00f415e86870f5e09842aa83bf03b20f4c1e3c3c511ee005400f941f131630fa1dfc55301b905fe00a817e858b1cb4475403d807a0b143a943739112132a162c03d119e0b1406e803d06e6057c29d87a700b21ea41c3801086e700f434542c5807a233c06e803d121a205c02c87a70f5222741b98cba83e74ba429d40d18e2a26e405b881a814724448f4409390a243c201ec03d13b62eb201ec9db007a20e40b489ce807b205c523803d01260f3c53f4093879e292a01eca4713b6205c41c8a450e8e29141b883dd05ea179c41c82a1078e024c90d900f209645f43bf803d298a246c94b88cb03e60b12049ca4506e20f7417a85e710720a844199049201a45ec05183e9007a246c94b88cb03e63e041df809301a10efe2e585d30d32166c90841f38146049449080d10af2172c336409385423bb47779049201a25d41df9113024a485412b82531f02024c0df81f30cd6186436187b100212a2e54583571fce04cc8e74a8ba41204cc804435986b23f9a523c81701ba0f3c5234a4d86c60d9c9078ef513710b161628f8293b70b1c40b491382ba445246dcfbb024a40a2096c12d20160494823412d826604b47d0468b91b630648f6434386861a2a40bc81713b6233e467891323d9276e40b8a8d0f4d276617a80e493673a444aa495b8ff6256c8b0499f989a030a40bc9b301ba205c4b58a8b07a60f144cf94271aee221453982f3149a166c4ed499f81ba2a2c1e989b30cda14e401a89d90b4e267a558c62b0cd529fe53f81d8936720e44d98a8da83e4b32545c1d901ba205c53fc539063529ce37f93a4939f444c419911488671c3c2194817902e179c4e781611365273e40b8325139e292e075872d11d625da4e7c817064a0f840ae815913b213b240bc9cf02ba03741e98816939f0fb452580dd078a273c12e92cd14c314e44cf4a4d93f614e401a4a4b87c2291e2a981d8939f273c522ca3f2436208490e49cf936649844e74a3f904e20cc90f4a3d82b2011c76b47eb8f52206440a825d0fd64e1c96749fb8a7227668658f3d054a42d2458c539172517fe45885fe93af19346c849cf939e20848be91ad054a3e0a4e7d1af22fe0a947c248399072485c4199214907320e441f921a936726cc90c8821242d26ce4168839243d26862de94c8930b3d9c1ab8f7c92df45fc18191d492d33dfc78881291e41259e4b391a88c03261490e904906d2482a2c6c58d0c0229123c2c96f12d10efe90d917b077e40323bfc77f0f0a45f24b9c9732435267e85a90cb054e444a4b7c96f20760d5c81e496f86c60d748ca4969a08a469c1ac91cc92c725a490b4361a43a47441b0904889db258c641422d92de3f82043c08706be08b4276498592f60acc7c28f2106d23df24bdd17f206a0da48bb497192e20a9c4bad21d06ce41224b9d17b060647422a9c5390aa513b627690ca86bf25cc1af91af06ae47524b9d1cd241e0d6c8d3435f86ca0d7c8ca4971a2fe0d9c81a496fa0220d9c7d0496b867a273a043c087235e46541b0903a810f25ac043835b209925ae8ea8367207925a68e7830322f1259e90c8367208d0816079820492bb2ee45dd495b854a3dc2489c83323d5132e2658ff6922304b481f41e383e6078c3614373a83e1ea42bd846d0ea61cac36d8ccb0b6a02b41b948ab979e2fa44558bea921b098c02c48f990c215ea04dc01f002e026a2b9ce6512da15ca2fdc5fb16cd237e46f82a3055645ea46fd143056246aa46dc83b108a485a467c83b1082486a460d40d184522c639c8da6902f154c0ec4347803e) (ReplayFast.packedGroup 6 0x3c1a099c041001604a401e80ef0082002c1c6813301ba0fb429d8157077d04ce3da932481df03bc06e410f872e148a077c10f01de0104005803d07a60f3429781d9126a0fb4783897b0c02099c63e845b288d04a622a8684821f002c01e80ef00820f2c34240ef80161ed401e87e1021e03ba089c7b50fc2043e1bb881481df002c2a980808083002c15c804081a311bc4139218808300f400580411902024c054c2610fc21ed412e847d0ef50106005804101270b0434240418082002c1468261007a1f842a9838d0102037429d846708da15ec0af88610e5604bc5e3891d13aa3be2020c0dd0126002c1468555007a002c13080408127024c005828d04c200f41c680dd0a7601040af812e8127002c1468261007a02041c1855500820372043c78f0419010647c923c801704a401e80410fc2037400580870126322c3e28819102a188430f876b0eda1ec405480d10af61cac2bd867101020b34515814b137214ea068c03d0252037400580870126010464587c5103218843f088150ed61db43d880a9136e165c09980810af60ca451580b30ce21cac403888715324ad2054c0a902860b32054c0a908da15ec33882cd00be011c04b86db0bfd024e043800b00820e2404080dd0252002c0438041072215ec430853b08c200f40a280d1100a201c5f1835b01ba15ec338846d0fc2314c3d48d050126204c990891d24e2044c08a802b039d034606e800b010e01041c8853b028a00f409484670af611b407585f70be2024c0cc82cc81271f843d488132642188436d8c06810f024c043800b01ba04a4020803d08c2119c236857b0ce21cac0878c8b10323c1c1a18061100e03bc11681650c2a14ec4dc80d102da206a077c6710e56322c030880709de1f8440a87b10f6620642cb80ef0cda185436d859b1bca284c348888d03be1c54103857e821f0374094800b012615ec4308087007a01043f0810f0102098c1c3853b026a2014403891d1022078c2cb866901dd04d606e800b0082043c04083870a7604a4049857b08da021c01e81d9172a04d40f1c165045904d639586710fc2165c07781e30bc204d444688871352082c1784135826a24fa0f1c9f10aa219b2087c0dd0252002c049857b10c211840438041007a043c403832d0726142413a872b045a19a446186190cda204436d859b10ee1a440ef8de4821f0374094800b0af61cac2368467010e010401e81d9021e17dc2f48199296214ec1c389ba821f15ec4308a9708da119c23089f10f3214ca049c087059604a2043c00b0252010401e82cd0afa1f843e287a910264c8492b89f101ba024c2cb8e6f240e19642c48531231a05ba005c041025203741e4803d079e07643e288191e0e0f542cb87e1102a1ecc1398087136e531c2de872d0f621db43b58c8b0522017c18a85fd0016012c35f81e30162025c2f2859f171e043c1274291808204a406e83c9007a0f3c0ec87c510323c1c1ea85970fc220543d98273010e26dca63847d0a7214bc2308467152e432c1488a8b13090a46054878f271e101c34b40878b7a1cb492b86250be20f2464582c9018e0f541e78291010e1e5470593b51c423bb41058de901e616fa043c0870f090b267f08e011f421e541ac427582b608b61168845107e47aa116d1e910824852115cd8f0c7104d66de871481270dcc049832d0a620e4a094c041007a4b6c1f6868b07da037496d8a6081df03bc09a81288333011c072820b04b609b2097c5410a860ea2077c0ef1f4104a681f812923d101863f3876480830104030868481df3fdc097900a80c303bc030803d298e010406e83d5079a0fb4783827512e2209c8d540ef807a018419380dd04560f2477b888703ba02dc3f887e70d820764a6385971e0e08b406380ef0e5a06642d891af1de6293482640ef80c200f4a638327008203bc2378966852314e41a3422b81ba010453083ec8417007c43c416d911a20f205fc6171cc9010602082cb017e0104930835e817f0374020803d00c21f9c164832704d21cb405f816d079a059c3f885fd0b421f520b6c061007a0c9c02082c9298e1f9c13485a701ba02fc3ea85a105221aac1be87090b8206042a64135826a049c823413789fe1414176412d9cfa3b1c1868e00808300f43c980610fce098c06e812d0ba60fb42bd846d08c219c4430872b1a0a05b41af8041100e082c11583670a62054c1cd8f0706aa04da1b3c53b070a05aa115c02d0f921992105c72b0ce200f43f385970cd219b41b983851dc614ec115824e8083174c1f6846d0af619c40b6872b007a01843f381d910122e542f08367008214c40a98edf0736082a020c53b008205aa1b3c03d00c21f9c2cb86bd0a763b7c6de8cbc82db00f403087e7189e13bc1968285101214ec1cd85e9028a377c127412d81ba00f43c980610fce098c19394c704d215543968747025a178437b83d507923c1c43181dd110e02dc0cc866b0f8e32ac74a8ef506ce388a096c12d0b2e14e40b64747807a018406e84ef07921bde4fd83ec826f466c8f7836523cd04ce37b813323d204dc7bf4133826604d47b846f79fee04dc78846bd8fce0a1407d80b306e51aae3968b2f06f91a663ff891c8d0b1a148f7882723d51a164178841243916a65578013115514ce4ea881d15b90d6e59582cc80c314cc06e806106b63c1a2cbc39d15a1)) (q (ReplayFast.packedGroup 6 0x36ac0cc800d17b901e603c8d8d057201e60ef86e1001a12d44548d83179e289451480c90e4e4a442c98ab5185218b43c481fd1b0e390432b88ff120235fc487875711c6265c4ef87bd1e1633bc0c48d89195e038c68f819109ca358c3028d4503863ad40b1813900f207ac71d40799e2a01e40958c8307863ffa09ccd7f027201e414841918dc22ad432b81230c5a1c9c0648721001a1cd444384db020e39446608895076e1fe49998a0b108e40542db80f110164f7c31541898f7a1b4c06487210a8e11e496c88bf0a4e175c0c881890ace15a442e885b0fee16ea071c1e901c5077e0ef8d8d03be2d2c15d81df050212d410882f509c62f3c06482bf133a4b2c31682c1044a07fc72088ff121e29a46bf87bd1a3e01dca48947e844b34441128d6085834b2c31682bf01921c8439385792752347c6b18d8703163e5c0ff85c311fe240413c8859129a265c21389bd24bd0afe06494b51a3d084615d81df050212d427283d91982032c4ce871d179e063423c821111fe2404534899717f606cc15f8d4308ba31ea15fc72727524fa46c342bb801a0de215cc01317d50a060ef8281169200346c08bcd01921c8425a872709b613646608d1d031608444808997057235f49d493e91b090ae606482251a390a060ef8b4b03be003439a84b509b2221c26d8cc106f2032c5e787211a3e062c331865d042226746148901040e265c46a880083bf004c0ef400d801a27dc140827117d60a0614080130e4a003437087430c5a383c79789f711ae493c1168d7f155e361c07a82291a8a0ae44c391b105210ae66bf80f504523514227882f13c20a462328c82851b03d40fe80c71c12282a140c00d13ee09d64548bce845315943698733037621c437889f2801b003482e824b04ea08a45758013169108a6006822904ea4174125828084eb003458886c520ba09041258661259612d413a899d17d6004c38f818d173a309a13ac00d0cc24b2c114899d20ba092c12084b513fe08b60098c2884530034454905d04962f3a02ac8a324f1003600680550e4a194c29b8748801b00341148b64833313840ec866300d900360cc80550e4a493c11484d509be138429b81d90e924dbc03681ad03162b4c0638fa50be209bc0068f2912960104a8283c905f908a60cc8055096a138429b81d926de01b406193cd04ce198c2bd8a8483332bb40cc8a63249e2f4403b805509be0cc429b936f018606b40c7857b17a202743ea8b85042f1f04798419980aa1c9492783310a6e1d249b7862d01862f4c5ef8a65031e217c36b80770f7a395c46280a98d4a21fa02ac725249e1cd405488a50ca616f4707874925963a1c35486ad24f208a408a937900a902a60f1828103c6004c054824d26de2674927818d0332078c054824d26de26749278217045a09d2054c1e301520a060098b4a8153078c054827580262aba054c1e3015209c60098d8c8153078c009924f042e08b44ce8d870c9a01dc00987db131e2324472946f1a8a09c46b181ff0026074c054818b1a3d09c60098d77134648e2116c0131b0e193400984b50fb626242ce926d134e4a2c0ff8d1f09b2358a054c013096a138ca668cc1030e031c0e989450151085e0098d7e83c72f3c0efc8a917d506665568d7d1b0a2814613416da7464e22032c06524f105365d18f6f0299054641b8398829b18fc3034135818e2c92099c6d3246502a610b82110e3e02a2094c7dd22161084859411b8ebe2a6a089c07b12f9043e79c90f7056642c2077cb4b13fe30a2068c0791e8502d64f186368153327c4ce40938c9a01dc00083dd1ee50106020807500f22d42020cab900f6293a01ec03d0f86171452e403d97a201ec5754039aa0a2c2a01bc3f7191d002e005803700820dd4049814d05760f7c00580370082024c0a68375057637ec3dc8c7d007200f405485070236188c3888539124d02a61ba811d1b9e02d4311403d801600dc0208093029a0dd415d803d07b6201c0348c7d012a37ec3db87b90ed21d7414086690cda16946f28b8f04721bec61c889e812b072c0e18ebd0129024e054800b006e01041ba868701260f7c0a8827109d902a601b804100161a1c087809380820ae40054041801600dc02088d10251018e234824e8083002c01e8041058203bc3424041801600dc1c78092806f002c05480d1057600dc01c806311ee00f402083df07b60c9c78383610a72209c88b40d1801602a4031803701a237ec47b87b50d09034600582bf015300dc020803d0152165c0688b2d0152002c22a83bf07d903461b983470a720f7a054c00b057200dc01e80a901a103be3f089e481a3002c15c804106e6165a01bc0dd006e034402083c50792044c077800b147a37ac371803d01d617dc2f885ab0d661adc02c4113806e0f24068810f87da14e413840ef806e0f140ec800b06ee0dac068810e806f00dc06e40a388a2114a01bc0a301a2010400583ed077e018c089933f01de016401b8ec68227002c068868507060202051c00b057e0374005828d0082098401e859701460dcc2f8866d0af621842a8869901d503be7778ec9056239fa068c0d1007a0f2c00540d18582002a020c03d00160104077813302c2056409a893502ba044c277827118b603441b0413581de04cc005837702c20574314413381de00f409980a989de002c64080a90996) (q (ReplayFast.packedGroup 6 0x19149378a712571088e0ef8c4484071dac3b888151361077e39d811101b90716a27892c816b142405a4111838a11b40e284691bd21cec088852b033504561c887ce8223071423481df1bd208ec0df89e3046a100c088853504ae0f4408a836f05860ae208ac73b07320ae48f28f0682231cec1f681c5047606fc7068701044608d408a8e5d005a278c1438111005e3b04061820308d2077c6f483990f9e0ae429d83b1135a138466d42238e760fb41018223038a077c11d873b07324c6c7834223838a3834386823b037e08d409181df0e721cec11188d100d2045422693110dc6193c335912d226220ac87a425786ea088a101c73b0b2e04260e2846d038a0a346f4873b021213840cdc3970f9d055625f800a8213071466384d1051a077c6f4823b0e76066c04781ed03ee095c08481550a56100c50a83990572076483983ec833707146f4823b198e06fc3e8828d03be1cec0cd852f13c6100c1cc87cf05723c1c98581d88337071411d8cc7051a077c39d819b0e8a14ac1f681bf0e720e9c17681ef040624b43ea80fd290a3414a27856d171a2e3c16d889e85db4c8c3ea810e833737a411d8cc7037e1f4470689e304461c043868403033624b46248c5b18ce31b49858c78833706fc39c87d526461b8c3ea80fd289e066c43b8d070b2a05d2146c4690389080e39c8ee117664522084c1bf0e72080c373822f080a04243b4885305d9095e0448cc709a208ec0df87391c1a08d407f870d02121db43bb887708e1077e23181c58712077c368873b051a004c0e2871b04ae16a41bb8d4484af077c1c4873b051a071412b88b50b52004c32787a11ac5077e00981c503bd0e3e4538d1c838b1944146838f038a1cec368871b0b2e0ddc1ccc8a71abd0dde71f8a69138a193c9aa41c586ee0a34328838f153a071454b871b07d6319a1c7c6510712062c146873b071e135491c80f1001613240ec826b08c2165c78383ed074a06cc03a88f511c6338a1c7c3890ca20a3439d8597071e0e5e0058391897e0ae21c7c71b0e7612d429b892703f609e423083ec850301b4140438986ee1f3a1c2cb990e5648f428b877a85231324005428d851a19441c483770466229c69b86d10e360e1408482911c7e253c53489c526aa192c3228d6724ae35b2148c3851a821e843258645052235221c2c6d10e360e1471f894f14d235c44e2863d26a90e166a083851aa50e36403889c871308fc1bb88b50c1219444538dbb1a6e35ec1c2c63d0f410e0e039934286ef04ac146c73b01b9040611f8509182a0404a22419d875a0a32095c73b033a1944108871b114e119c1b3845b0256165a1b3c509047e2822095cca707d6357a03cc12300f1032e317812a815718cc065409580be025202cc46d00b1021e055808686c31b2496c42eb8e3a0baa01dd07b00750d7e09189d686b700342944359801a13ca112c8690449033e1c180ce86ab050c32143478d760eea1a1c2110b8d0cc61088436865317dc33f431584223bc2052c2110149060e012818285fb084423b42fb877a3372176c6770aed0bae42f8a80859719343ed42c98d6e1872160c84310950afe26a84b085773fcc17d42b9914e35ea15bd4631f363222156c211100e3b9c62c419d8ca20674453845b0b2e1c6c6af83eb08ce329a0cec8a70466084411f845b081a002c7838d7b1abe13040ce8a97194e0e9c13e90c708aa31f40874291a4ae353a146c3bd15fd0a06260800a84eb18fc146422d926e2402112c5570d29084626f81e9801a03720efc8a71691026ea8682eb1296026c0b54199845a2dda0c8cc35277a353a0c4c91f09a225520b1c7c100f60ada080c7010d62040209ec9471ae504e65278b39066a2c82065c3b7019603d42dc813d1332237437693be8257151c36485650975038e6fb8ae480f3074403a8672801b0034071813902c601e4670824b1466030c25b812b09aa13849b281d90c5a01b406681931b42151c73089ab135e265c482925f29d607fc67685b31add04ae00681391b6101e60b180790256191c566412b801a04e403c8ac102c6038c25a872709aa13846fb8537274e2aa40ec8a4f02562ae20b1c13904e2038a09cc0e3001a12d409c84e10a6e164c9b281d926de1b14316806d0186064c42f8163019a1fa437a87f926e1058e061819310be4a2c4d789511dd615ec64a41398e4e038c009800d096a062446b891503222674965936f0cb609041bc87211afe2d2c6c38c290da6058c09c8d1e83231c9c0c4891511ae038c009800d096a0de46bf8b4b0922361c2d980ee8313038c0098079155d058e965862d096a138c43681d9019a170a095c1ff025504e60c58b9c8257151c0c682ad24ce0fc2071cbeb04ea038c03c800d0e4e37dc29b93a726de030c53288cd17ba2f4c5768bdf294619ea071cbeb09be09d203cc0790c8e01e46fb807901c604ac061800d024604e40d684e10a6e03ac0ec806d1c8a064c7d2413989be01e2095cdf7001a2f6c26f812309c21c9c29b9365066203ac5cb80c315d606b49d38e45031e2f4403b85471e1a00ec7d640e380f237dc03c8123001a12d407184d509be1384393853726ca06b407581d901864e9c316806d01961c7442f812b02724a2c3a789ab0dea07fc4cb888f0bad04e657187f9120d04ae036885f031e3ec429a88951d09038e03c800d096a) (ReplayFast.packedGroup 6 0x134c29d89e90e4e1cac12780c307da06b40058f070b2e0e9405f81df16c60634849906b083a34d2081c3a7077a295a033c88709a6019c280925502422be2033c88709a6019c297853901222b2c1938b0f109e22dc033852f0122134c4438acb064e2c3c95f88a10e4e14e473d8091110e134c4508b0f0e5634bc0818325017e08ec5688f07188603cc2c08f9e8123134c4f48f231139019e033800f0121039e2b685710ccd024623a806b9bee0fb2033c00f03ea134c00781070b5e088c6bb8ebd01ce3b8495a806b00ce047439b8e7b08ea024429881e50ade50144308d051259079695a875a812311d46fb800b0a7608740f5809108fa097443784071ed627a2048cf070b2e024411d81e4843b19c436e86c3095624b2083c00f020e07d66f4847483cb0e9c62a80c9041e0ee483c41c5866e0ce408f87c5267e24b2083c1c51aee14c46408887001e134c23a821d19163c1423e825d2a024b340f2886f0ce21b74395810704a2177491e87b30d86079c49641e5801e0974966847d2a023c146458475110e134c57c889d075e48f43d981e503ea0afa10ec00f08ea37dc0e28d770a6208746fb8c7d052e047c0ca8596843b2a9c78341f5801e11d46fb84d313d2227437c86fb065a02fc49981ef03c207b438b41e5a7fe101c0de86c303ee24b20e2c00f08ea320444384d307123dac256870d0e0e07d436e91490a7621840f281f1038a12ca0fac88709a60e2425687070e1a003c23a8df70a7607d48a4821c8713003c23a8df709a64ffc10a853b03e207ac10e86931d120604496421d812208ec10e8c4281230244045438391a23b521bed24726f50d9639a86710db24b2c30d8872869b3034604849118150d2e616807b19410b665208adf15aa0e2456d42cd8bbe16c4793427f8bd62d0213bca5514a6296c00c8a56845303d411442238b5e045a10ecd0115a22f8495b9282842b0a6414b87690042101a104c1fd1aba340413f8dc282f72bf460e83eb14dd022e0bd8b74809301242ad4085811602140e3802f07fa11620bdcbbb00322e9209cc22b19a5007e014801f002e00941bb4131821e0ac41578f42803313ec13e919c801f134c2bd846108ce2a5c23683cf001e04c436c872314660c244438cb9199a00644308251024212cc3ff8209095a07ec5f58d3915da2ef45328b77174e1b5c27d83ad1286479a098c00f017f2fac048c8a717d1003e2bd8671079e11b454b846708c2134c098872b110e003c39a86d9197228cc66692cb061200644308d770c5a0484259809107f615146228afd031630745378c35277235ca048c2830ab601240bd400f8262003c0488503188502462bd872b110e04c40078671079e11b454b846708c2134c0488b631e0e27a44308d7704a2062c240832d18861ce41038233100212b413b859707c64afc9a89245046e02fc09c8dad075a310209ccd5d286a35cc0dc88ef12a610f421f836506964242048c88708c204840484131801e11b454b84610af6134c0fe872b0262139c280830910c235dc12887ff00163c1c5b1818b297a51d411186c50daa242c51c8a371ab636b46ce8a69066a20c43e481d30b2e0e0c6db41318af61cac443800f079e11b454b846708c2134c4f488611aee094409084810ffe0cb417182cd197228cc96584b3041204e410a8d031abe062c27d94e9297a242c34d8a69043a074c27e91e7201204c43908ac0842b062c0db86d726d652f447788f11ed216749bd851303fa0df47ca8a948273085409c8b54842b50dc59d8b2303fa13eca74821d121248048bb859d082a08543908b56843b08740dd84fb29d2242c4ab843d08821044207907122c60a0c1a69433206d0b360fe800b1e0e2d8c6e18223a86a357436b84fb128505ee0bd8ce5289e0b32104c6d90e6a19c495f9351004200c4a2785d10599048626982dd1c2e12a410492be801f003c11140918af61cac4f440199aae4bdc6a6400f801e15ec395846d152e119c23084d313d2221c432848105ba0064368865080331cec1cc86511e0e13eca5e400f83be321c2bd872b04a21ffc4f488691aee134c43085310a02139c1e7846d152e119c230839709ce077c39d80190d2e003c95f849d004a509200cc1870ca21b44247400f8ce21a5c95f8457001e0084012801926d202443e39343059a20640908ce505b23c1a1cbc6c5297a1942011c02319010e467ad8c650f82348a1c4c27d09f64a0a1beccf509f6353a1bbd3e7092d080e640815304050dd63e18c6e80c7018c29d423b83be321c0fe80c305da1f3c0c9823b0a921b1c32788a71c4a1cbc7018db110b202f4063854513d607620bcc02102f10b6e270890284af095c005423b873a030c1ba819304761b1c39d888709aa002c26481d907a6509c11181fd05b60e640dd8377048a14ec27393570e06270442f8db086ef08ec06182ed044651cc16dc4d508c60b6a1bac7cf05db030c234821103be321c16dc8a716ca06dc7c38a010ea2209442c862d0c8a151405e8bc506fa36c2161c21107f10a369018aa6850f229c60f42578992076211dc2b9018608ec38d873b114e088c2cb8d3703261e8c47d859d1ed2270c9de940b073218f4322864b1b7636c46d08c5f08c63c1c76d86508447229c111423b8e76103414081d90422030c36388a7044611a4328818d1f0e216444e88071b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3ae87690ed61d5401081c1090a21bc36e84c4807b35dc3ea8887127a24b40f68089010607dc0f38e9f007a00fc437872b13e900fe3ae880510ee228419c833f0df61bf40a1815b00ce11c201ec777109e4c2474882d725f9008e00a8245004500ce01e803313d21cac39384ff002a003c23a850309ce00fc19881870676018a01fc0c30a060f4c269849d066e02f405f80a304762094621403d806627a4393853109fe140400a800f08d200fc01e83ec807f134c44e83d314f6085419682be807b005400780d70faa221c2698af9075e27a439386f9113a2f1427f842907a624b40f6808303ee079c74f803d057e3a441718954807b24b424e833702863a6c0ad840119a600f491e403389a613ac2698887003e4f9c214801507a6003c019824b040627a444e86f90df61cac7b58d2f065a00fc67c91cb088e111491e83ed0496091411f806f0faa1b94496823902ca04e2037c33b018602149a3892d017e028c2d1823b031a05bc62192b901e20df2033c6250c4e15c4008405182de4f7404f403f806627a439580150496003c1f6824b047e02fc11d8209188500f69b0822a80670054011c3d328d9006602884c6802b221c269802308b6005429782c31aee024495f886b09521ae458740158046116c2348009081a221c00780330e4e33346bb89e90686216421a842d0186135c00a8531274e160c00c8b0d170e3e1c9828bf0803353cc14b8ee1023e06540378a64802b3334061872713d221641288d77110e134c23d82f517da12a4256832d03f61c3400a8b0d170e01cc03340158a76030c28f80191e0a31f464b82971dc2001c8a4862b077e005436f874115661334a6d8965007e4a4c01e858d00f201bc1028fa280f3299403c8aec807b3d4ca1d8f9080331c9ca7986df27522ad4316803d00de0064039cf87260a315c60b401995fa2cec00c8b2280df2944033cf87260a29aa01ec08b04ee0b64081807516d638f447a88e3027e17242ef8c0516e500ce037802308b611a4007803310b221b421684d7007a140c298806718fa325c0878f07074a165a033c0c31e0e165c05f80a3263608ec4bf403d804600cc2168469110e134c0f940338046116c2348009110e003c2698429006614044f48bc5113a0d0c37d803d1e0a31f464b82971dc2452400a8c1b2a061b9201ec02308d2221c01983430676134c28185310a02139c214800f007a0cc40c38063817e028c247823b188500f624e8337038a047c1468f068067221c0118de10046221c269803d040e12b421584af04d611a4206847b05ea147c061889d065a018c0058597017e028c266818d12ca3ea4849906b252603140194063820604ac1d383bd152100f626980630047134c03384ff007a14e404880230e4e4dbc0398250804700f41e280670a7222d401184ff012235dc01a84d3110e007c9f38463001e0254338872b10c221a412884b30d72472c25484af088e1114383871103023c1c2cb80a300ea03dc95a85cc81ef03dc40c87b31dc6472207bc7bb131a15b404e40a38ca22d8a04ac4ff0122216445a80c30b2e02fc11d8b6311a6310a039c805064e21bc1ff84a8807b134c443806709fe007c231800f007a09ac92a82dd2142395422484450726014c03983ed06ca2be458d8805012901ce03384ff007a0b748508445072611242698e5524aa09ac443801f08c6003c0398365023a2be2039c26b09a6093c29d4053900e0ce201ec4d3110e019c27f801f27ce118c00781071aee00f403987350e4e33341288023100a472c04a86710db24b2c43084b301ce1b0c0da8447038e12b40fd8c5b161a2e1c6538a850146061c0c5805317de2c6463040a3a6d623c42ce8f951929025642c84ff09a6030c43783ff095a07ec04a8b0d01463e1c5338c5717ed028e5b381b7170a2b5c75c8b7e812b2c045bd8f8717dd01ce01e806f801e0fb201ec06709fe134c6bb810710b2221c00f93e708c6003c09087350e4e333412880230fea20148e5803d0ce21b64965886107ae18b425980e70d86028c0da81cd088e071c08b84ad03f624b4a7992cd2752014c0c3806f00e607d404a80f700ea3c6478f82a31e3502565368a93158e20c456040739e9601cc36b936b11e223242ce89f910fe1a8404a80751f2a30d40ea8da4812b29bc54a8ac310622b22039cafd14a206740398af1146a3c7c152903880e72c741fa8b1e80df2bb4037807514c901be1668b76807b134c03384ff27ce04843938251199a008c8e588050fea1cd429d8d77020e21642318887001e030c0d6886f0ed219d41ff80fd08fa2fb425484ad065a07ec039845107020a6c6fd825f00de1b7c3a0862b156600f404a839125ea461c1578f90812b064c853908b1056429201ecbb5188e00f42c69221209e0da491340738e4e1164a79892d0d6206d49d48073012a2ad431681e5260e07d4599819301f2133a0facb55149e2d642458afa81f3064c57e8f8d081e3e9c80d906b024e03e20f2cbb503ca2bac5ba8ba514c61b3459441e583ea079456d41f58d964cf475c81db0dd22dc45ea8a5f277e23ba0f2ca4115e2410a090c06709fe134c29d8d77020e4f9c2318887001e093c6de87392472072c25784ad05ca213c2248445023a19c43958385046e0b240c087ba823b213c437941f100a24b41aa833e820f019c23184ff001e) (ReplayFast.packedGroup 6 0x329c5fe86d709ee123a045c05100aa07fc019800d001e030c04581b9012b2a14983854b10b20e3464a408b9bee2c3202ac00f001231e2028c05508c22ef401980550af61b642338009175e2f2c0288bea806b090c01a801480ab003c5c3403b806637dc21c847480670024270803b08c22a5c019895d02aa3502019c03b079e2a5c01984e1001202fc02a81551af101560e881df129e1b4412782870a76139ca5e403b801e0fb2019c00f0066119c2348b0c80670024007803309c200ec54b846d00aa229c0aa8b4480ab05545a1403f98d2118c581403b8012003c019803b18ee13840aa8c6480771384007800918f2229c0aa8c628067434c2368aeb114e2ba2007c03f00aa003c393845b05420024019803b00ea022c6af8d7b077a02546228243175e4d949d385a30b0614446d0409583724ef40a6890b1b7629a49d488571b41022e0078009007e0154019803b00ea1c9c22d84e10542022c04a87bf013e30741218baf26ca4e9c2d185831e85027e22d87bf077a01d41508823029a03cc6a98ce727520f143ea85831ee9025600484e1007e116c02a800f006600ec04580750e4e0a840dc809504862ebc9b2936f274e168c0618583260e21f47a1409580ea38544778f69119227e447a88e3077a1efc7168859113a201c66f8190811701d46a083bd0f7e385447a88c911c627e47168859113a201c66f8d6c8077002401f8055001e00cc393846905422d943df803b15fa090c5d79365274e168c2c180d116a500ee2348009168e07fc5b287bf08b650dc59d872709c206ec27b923527d62c8c48583c512ae110413d808b01861b6496594cd193a069ca55827f00763dec496408ba7d6242c4da890913261b2c43f8859113a1fd44038b570c9203242448b9080671c9c22d8469054229445698aa503721b5ca1f87bf006629bc1218baf26ca4dbc9d3862d0b46030c2c18abb00f630f43c38ac90ca62b0a019cdcd091e21ec00fc187299a030a007c03f00aa1c9c22d8469054200245328bcb17d62bb400f807500661efc5bb8243175e4d949d385a30b063dd429783c5001e3e22039c4690145015600484e1007e02fc22d846900aa07fc051859700ea01cc061886d0116370c6ae8e15077a23d4471889d100e337c6d7408b83be1c6c368817b036e076c959839880e7116c270867905da35740dc93050a9621641c68dae80ab35e46a08aab168e1c6c1f5403f89c20a84004803f0a7201546fb87270b264d949b793a70b46030c0d6809d00e601045f5808b012a0e447a14095897e064c796408b9a2635940c9821680e70a8404e80730116333c04a8d2528fa24c45994095897e4f3479682b321350246150837481170a8404e8aab169a1efc7a140738542027474e8aed176a299403a818f1e610156270800900aa024405f40558012138403980be809301e4005403f89c20a840048049007e022c6fb8475002a015469b8df7097e0a845b28ad3031601d41de90891ee215ac878405599da344c5548b45183e062c0d988ef11e23da42ce8efd26f63e546b780f100aa35aa048cd7b00cf055469b403f80120124048808b012a0a8423a80150e4e00fc6088b33153a1efc1de8075029a019c696403f89c20124048808b001202540ff82a108ea005425f8f8d018619c436c92cb26de18b4298809f007e01d40c581d319f623d447180c5077a04fa062c0bd01e2049c1b9856b211100fe3938735054200fc3df83bd23d61f54a428455275221d43d4839511160e6a04fca5114de1b5c0c58b9d0cba1c8405e8ac3100e0cfa04ac2a108ea00546108d1515562d1c0fe818b00ea1b5c98781d31292030c4788d710db216747078f951ad9022e02484e1001201bc0cd808a8123012427080091bee01ca045c00b097e34d2042c00b1af201e625f944280e7002ca2184bf00df0ae46bc404997d60a840248475017e0054393800915da29945e580750542007c5bb87bf029a2f7c033d3a9269901465da860516ed01266fb80be807f2bf459184f9074a479a00ac00d002900ce5328bbd15da06ec774401f877a299200ac50709e1003e5de8ba709ea2f2a004c01507a6003c269800909fe008c00f83ec8047092c29d401f801213fc00a83d3001e134c00f82dd21420ce472a8445072614ec0a58382803f134c00484ff27ce116c00a8525004600cc42c83d3110e003c6bb803f0e56219429d8251040648f405f8f070146019c621801f0146370c1d3867128861efc0c58daf211a20c434480491b7224b42288238803f4f9c3958251239619c4443801f08aa1f5496d86db010a3a240c084a917da36bc196883100a219646dc40678f9e321c368818b297a393c47788f114d23da42ce89c526f6538493780f106ba0d8c1b48351017a18b40b78049212241e42a9907e80c703f473640098012008c0198859002a221c00784d308ea21b421680c316b60fb4393824b145a49f44668b87161a3e1c5fa8bf709222fe2004c023006600541e98887001e134c23a8009085a135c6bb80630e4e092c93e88cd04a214ec2c987490faa1ffc3548573066e056c01e4063802a008c0078475006621b442c8233007f030c05f823b01463e1c621403d821e04c479982b52179008e0078df707da005400780d7048a37dc231846900660f4c26980230a0235dc3ea803d04c20a6463e82971dc2)) (q (ReplayFast.packedGroup 6 0x8e4115411f82421cac0e1846508c61b742da8ec10512047c0ec824707c2072208fc12108c632bc08f4121801a118c06e411f9156095c26e411d88c6045e39a80dc8077118c01d411182220c6418b8fc282233ecc18e90be80771cec01d8111017d00ee00481d90e7600ec005806d017e028c24a8c86822b0764089c5350f5503ce45887808077116c079873b007503ce079873b017d03ce26a80090e7608ec12b80f2821f043c185831921f1043e8588313217d042626482672169041e7dc8fbb06163eca081c3a122c645341ab914081fb3224191878081f33924a4186be81ef0dc41b78554806f00dc54240f39bea1f3a071c7290f05035e32087c10f0d03461af86810c222ada062ca6714aa3e1c521401f8c16007c247409f8e4e4d949d38666812b06346948c5681230e646ad408b8e564a3a01dc0bf0076511a042cc111666234c5da407993164d12033c71f2516064c934405595be077c59b405396c6044457640518d96217c0c993f2807f067c0c240359d9a3b2c12f4033925a0fb2007cc8718850026019857b001e28cc54b84670012138401a800b007712fc08a8d78806b00cc007857b146602fa019c00f006628cc061824b006a00ec5c28df70e4e28b4585927d119a324c6468491193100ee01a800f006628cc061824b007e00ec3938a2d24fa2334024cc95191e124464d403b9466030c00683d319c22df43938a2d253e23343ea8e9d16fe00ec5c0403f9466092c0068ce11bee28b494f8b050b0a1f548924035801e00cc51980c3006a00fc028818d0092116c1258727145a49f44668db100a6351c2488d5080a706e40898da080a301242348b648093116c234866f049628cc00683d30d961c9c0118a2d0b264d9493e929f09ce18b42d18051031a182c02980490f861e1a024c727049649f46a481b910e2092c2c993650b461ac439388cd24fa28b400683d300461b2c004834b0f7e0d64024405384961c9c93e8a2d1b2a353c03d8a2d04961c9c93e8c850b264d942d1862d0d62233400683d30046002443881b900924e341ac8c2e80a32d5c5a987c3255d00fe5f5803508b611a400780331466030c337824b001a0f4c3658727145a164c9b2927d119a4a7c31685a31d3a00fc69c8bbd03722f4c03d938d17bd0126273851d0a2a206448f827d0882254c4f6887f10b2227457c87ff045e0bcc7709197236e0d248d0403f81c62b8c573803b8a8e032c41791f6806b00d400780331466030c125800d07a600ec23a803f00921c9c0118a2d26ca49f4466801509ce18b4028860b118e30ac3c38c3280a32cc45aa8b5117ca2d62024c051007e11d451981ad0186092c0068727004628b42c9936524fa233400a84e70b46182c024834c80a300fc51980c3035a092c006859326ca168c5998049897e064c9e690890562426a01fcbeb08ea28cc0d68aed1466030c125800d0e4e008c516859326ca49f4466929f0a0a112c2d18e9d103200fc0c78bb4807f4234851907d069e42a201dcdf7006500d600780331466030c12583d3001200d4234845b007600fc5a28d3f031a06e43938a2d24fa35ac0898d64807f116c234824b001a0f4c00487270046164c9b2927d09ce168c0488b47031a182c01f843520c100fe39388cd005a092c2c993650b461ac435786ad001a0f4c93e8a2d113a2be444f888306960d6411788191dc205243dd85dd247900ee51980c304962f245708bb710e206e43938a2d24fa23345e08bbf05522f0a01ac00f006628cc061824b001a0f4c00480351bee11d40d687270046164c9b2927d002a139c2d1803b20c20244463860b168900ee3b787a4806b00245e5403387da00cc6e18033017e003c27083d3001200ec11f803f006a012422d94351aba028c1b3853b03723c1c273827d088225644a9892913be27b413e87bf074e38b40b188591b3e22745e282ad0fea272c6d78db90c1e18cc423403f89c200242348084807700cc05f803f188613840048d790092116c0ff8f8b1aba028c43d86d70186516c436803a807f02fc2708469001601e401ac033001235e2019c3ed017e08ec007810909c2002401a88a7007e116c019403f88ea0ae41cc8c870e36194410d892b29ba368201dc18710c2227440382fc806b13840048469033500ce03382b8801f002401980510076003c2bd8461152e11b436c92cb175e00d459d8d5f0c5a1b6436b8c1d031612fc0ff92b9173a52f447786e90e4237349df8cd6806b2cd469f8a9f1826062c36b81fd257223bc4788f690b3a3bf47ca8d3d0ca634ea007c03b001e00d422d8c6c806b00cc6fb8051001a003c01f8053006a1b649b78baf0a7207fc6538a8517fa319c36b81b7031612fc0eb865d11de03149bb4035818601440198053007e07fc6fb800d001e11d401a8095036e2ff2029c0331bee003c586403f806600ec028800f001229dc634803f18ba00d40c58c7717e61b5c98781fd2572030c47788f125963da42ce8efd1f2a31cc3298c7080770144019800d001210e401d857b08ce2a5c23683cf06121b649658baf10c2101402a81ff097e0f9490084f715fa31140dc818b26d604f447786eb0e42257c2468c35059e014a02acb470372062c5558d7b18424dac0fe88ef11e23da42ce8efd1f2a35c43298d6c80770144019800f1bee015401d808b0db253345d78187161a) (q (ReplayFast.packedGroup 6 0x39444c823b0c8a077c0ec80cd00da1fd408581ff129e53ac57e89010f06265c9ad410b89aa077c14340e5801a03946d7803b1a9d03965ee84d5001a52640068daf001207640368895096a08ec4a781df186a2d5c0dd84f704421a4a03fcac500fe18f431f8abe80ff2b1455e864f1b4500b6006894080570aec8e2916e803711fc0ec40138036289c0098a06804f098c2ee807e803700b4006800903b2098c00d802704ca14d4295802b14fa0d140728f0704c60984085402b805a14ac29a84d500120764036800d04c600ac00d811f022e287c1f2848702422e2c31881a9295a225405081270af6283208bc1170257002467441278076286a08fc11f005a14dc13190ae8243118c50d411f822e00b429584d5001207640368263004e099420b8415143e047c44a8ff30516120c0d894df1a12038a08fc00903b200b403682670a6a0034131812105ed045e016852b0a6a135400481d900da0034131811f04ce105408b907f0243537c23683ec823f098c130826522c61fcc8a08a1d087600ec50c41178a5614d426a800903b201b41318417143e121c318889523e900b608b8a170a5e00240ec826328c61e043b9802d04ae281a08bc11704c609942548a1e822f285c00481d904c6099425e8117023e04847f2917106063a843b9800b005b002400d80270059048608f8a170012076425e802b0036121c8bb8539082a002c2ac9098823f285c00481d9097a098c015801b04ca471c8a88415210214e42ac800a822f00240ec82630036009ca3180e50012076450b84bd0046002a085ce5d02160e4a07bc6ff16b901a614b8a7b00d203b43c085f102e50236047808d07221f548e040e9910e52e206dc2850a7502a668d801317610266654944680af0c5c8ab402d945a0392014c5030b59007604c802d003a1dc43ba877900521dac3b1891d0e4e03a406d8dcb00ae194c40380e501521d22074c727005a00740148009119a039402b8a3081b728bc4548a2281331d8c3b587790eea1dc448e8cb5005a1c9c00685cb003a1dc401487630012233440480e9013102a60af8145025d02660ec8771005225ac64480f705dd015e016853f0a862f9a022c5f11ea900d640888e08063072c2838234805f0b9c02240198d3a02a2002c4630ce21b740e18005022e4d1a002c019073e1b7433881c3047221d43b48005195e1cac017846508c600c401a80570132474c204936902f23a5c40384450886094c39a927b289e1ecc06d89bf03c6004c08f88c1155e35fc0cc91b91b19047e41088272445036e5c380131905026601a812108c611940178019000a070c36e86710756026428583de8133221c43a876b06ee15d436182df07bd015e01a812110ea1dac00281c30dba19c439c86c30aea015c44383ab0a1a0dda02bc005038619c436e88750e721b0c2ba802f08ca02640188463195e1da48e981f901b900d62318465005e0f8400c403188ca00bc00c8463038621d4018845905260f7a018c46308ca00bc00c83e108c607a4225846308ca00bc00c86dd0ce2070c11c88750eda1dac002805706f60db43ea87bb0aea047c01a80db0062037201ac66b0cce00c401a40db8e561b7419e80db26d207ac550411f8e5600140e186dd033e047c9b44079a36a0a947cc405788c6119401783df003100d606d833c80631b744038667156900be231872b11ae037200cc46303d2006443a81c30dba19c42318465005e00c414987af089611143828707095a0b54740803507ce3bec1588c48805f119423186dd0e5600bc02b80791d1224f40f685a10d2101e62318465005e1cd427640578e6a13b43ea893c805f006403c805700f20064395802f110e25dc4d2402f80f2001400c86710dba070c43a86c30aea1db43b587670e5602bc01783ab05e2269203cc0050032118c23286710dba070c9a3944f10ea1b0c2ba81270eda1dac395888d00f20ca40578f930d2101e6002801908c6119433886dd03864d1ca2788750d8615d4093888d0e5604ac03c89f5154504ae3b6876b0dba1cac338812b0d221794984893f28c64bea095c1eb03da3d7c49684ec824f1d7439586930f06067c0f581ed24c624b4624812707e613b2093c76d0ed632245a780fc8033006439583c7000a19c436e81c3268e21d436185750f6600c4a278019001208e43b6876b0ece1cac19f8339015a00bc1d5819f29664da4070846501323a0c496811f073621cc11e84ec823f110c23f8184823b20bc41d92288033201c00281c30dba1cac3388019065a047c3c1811d0ab9047e00c880710ea1db43b5800503861b743958671111a047c05793470d864da42ba819f1d3648aa08fc009022d00664038009000a1cac19b8019111a045c03c4019900e070c36e872b0ce21a4c3c18019023b30949a340798dba19c40e182391cca21d43b6876b268e1b0c38a93690aea02dc7c940058dba01e4002846308ca2ad42764079823e04840d1869310ca0894395801d003601e433886dd03861cac76094d3051208e433282470ccd00163388caf0dba070c00d801d0e5616d40d1822508c611943498865023a048408f800529a61e444fe8ec10512049c496812b02d201e411c8666800b0014018877b247a0b82095c1a129de1f4c7a94127823e04840d182250e56534c33881c30dba1a4c4328289003a006c3168079156a) (ReplayFast.packedGroup 6 0x1aa43938735001207641a083a1007e13fc4b689e908ea01a421a892d029e312a02acb570c1630d200ac0490496164c36f800d004628b4519857b0186001c00481d9199a095400a874501360e84034803f1ada33146a7403f819a00fc2608b4701ae359a024ca330496164c36f8a2d26ca196c2bd80c3000e0124586403fa11227447fb400788da01ac2348006807b02fc140806e800f02640038df70012095c05f40218042462c17f91da80430c641839156800f14d4122800903b2001c25a800d00060084036889504ce00fc01e869301c607b42f58174807b02fc00481d904ce00f201fc0bf0bee038c01ec0c304764f346e14021848a008400488f280430074003852b000611a400984630542091400481d901b2008404781ed03ee079c0ad8e7312aa19dc26a872d0972157c4a5945d0e161a4c432803f0736195438388ae80430914234800700060024231803d003a004c15087d50dc6023c32f854f02ea018c2b7805b169e113433b81bd1d12513c3e6879701ee1a3a003c2a1048a002401087d5011e001c02d93010cbe05d2003c009000e0a8401081d919124a1412280eb0a75008600e800708d2004c150800903b2015405680210782022404789550cee0164046839104ce020ca4b9142811b02348bd880f23d50236046830b063247ea046d18b062645a2044c2450079020e15083910992010a02ac00708d20a84122800903b2453c02a892d1cc605aa02ac2a1011e0e44084804385423a743e08bd08043007400384690026118c1228009189e02b4010808301122554984867700aa129c2008043127a060a021c08f065207dc0f6846308d20a8400481d9014e148437c875d0d2221bc04c80c304ce0a7c746841f1c6900861508009125a398c0b985f104e629e2003c46308d20a8400481d9051e518c618805b0086001c05383bf011a0404944827301320d1c14e8267004239d443b84070d86457c0f7841120d50406150800903b2518c618828f0086029c23182450be201a40b9838b0a75029e00e84690026118c1508009010601642908677169e09ca046d1c1056a0ac41df82f91e99010e00481d90542518c618805b23820b04155804280b74c9498087d50ada17dc2f8892e80870a84234800903b20b0493b8c3128c6118c0e891c1125a0a9ca4b808f03da0234739914d09920ca483580b52066459420880430f32016c053853d22be52fc427817710de19e40cb40eb80122362034cc7d00d103961bf82bc816b2a0c8b04055803a07b44d94053a2b60c5c7f8402b82220c6a001c2db09aa00ac00180318012076429a8537097100ae01580530062002429b8535000607646ff801d015a06bc004894b0a6a4a34075881d00aa083412a81010af501561088801151100c629a803080a714dc29a8003001201540ec4031800600240ec8537027500ae00480030a6e00c4395889b0fde14d4015403180a6000c004877d042200343c582f10fde1d7c3b3889b0df614d40d687d7006207bc0f081ed0af6118c98881a480a700240ec8003001a14d40298267016a030c0729075107641aa072c193017d02d629a80090a6e02d40ec4053801214d429b81d900a602d6395889b00ab1e343f74053801a00c62bd83ec805700243c681d8800700741088013001a00240ec84d51122226444a806d0a6e042c00187e706564a3477b8f9b1012146c00b87611e3a02d4061878b0a5615ec01584630062063c0298e35083224fa015c925093d000e001846300124a2426a810b03b201b4108800d080a14d40158a7d1af20f946ae402b80060024139846d264a0844295853509aa4a24202810b0a6e0764036889500260034075881d01da0a740158925037e09540c485988057003400481d9228a460c1f64003800600240ec806d001a00ac029c26707d900c600680a2805714d400482110a6e076444a88990f5620d454787d92a12030a001c0030216002444a889909aa084400681d90a6a14ac2bd8461106a24945c54003801a02fc0018461042213540049289080a03940ec80cd0006042c036889511321fd400680a31af2062c0ff803129d6240449b80530af620d453e84170055014e00684b5001207641cf83c9063e0b447834031803a00240ec80cd0422003425a81ff29d623fc480894d126e0c84018839f1a0215ec2118101076e0862018c4b507460c82001c0092512135407282730422045c3908031080a000a018c53700120764036800d096a00c4283892707da07ec051826704f2165c5cf8f07258a14d4081400381ca00240ec84d50216045c066806d0fea003425a8003168631d40c5826707660c8419789388007039400481d90216045c066873900da226444887f5001a07fc02a83e500a632940c5826720da39e40018fcc80ab033400684b500aa31ac0c58267076653ac11683208217042c08bc00d017d045629b80090229042e01d80e5001207640368895113213543fa84b5019a08ec0ef810b0c8a045c60981ff0f422bcc3498783030e151421294ea822f033438c81fd28a224042ce89971386176439e85450d8a284a085c0091132225411d80e503b2033410884d5251200ec202853700da1fd425a86450a56042c0fe9451093e23fc48084f714d2265c2f985d9168e15143c1410b8012225411d81d900da042c0c3818b0d261942085c009112a)))) (q (q (ReplayFast.packedGroup 6 0x38bc00183330a5e14e41e6936509de002c0a1845b0095050e0048143037a12a469792bf13d106f69b28040834b069488940d1837a313203fc62d00fe494c06841bdaa120c5c2b141b9a1ca444417f90ba8367258c0d98307063245520d9d1d905fe46220d8c5eb0271069687382ff2179040e0d881b30012003408185390055040e0048103001a06cc29c80f880af0c0402b83050349040e00487270366531c93989e9003e040c08f8539036f164c04f86ad24b906ce004800d03621d4c04087e7290e1e4c3cc819e8363002400f8e2e8353477490f82ff231d069e80b921f062e463a0d2c2ff1fad068e3f28bc503431e64a434021804225ca0cfca8710fa453a0ced0111fb60c2c801419b81f2049c0154199a76e1f5202bc0571fd9065e2f88e2e824b0c5c81981251e9d06567e78fca832703c49a54191801223ac09f8752831302cc0a5408f89aa023a0c2c63b0451008e00680228307004c02c4137826e002207dc0fb0011060602c88a082ff4b2c4ce416d82fe06040b68f4e83030c3c1898f5082ff3ddc7ab830b1f0505b618c8f70820f05b408383110a5905b608390f1062e42c2091c40b0661042e35794fe812f126c0854065a2223efc18b90ba80bf0edc3928579024607442de86530126017c0b6809680bf017c03240b58e7202d2094c1290a32419a0bdc5ef248505e60068e4282ef459c8f18415211505d6006800901b905ce7238e53061a37c2054c211001a05cc16d80a882e7084445682db071d05be103850f1e55007617a801c80db0bd4036409b85ea026a04cc2f5013105ae17a891881d30bd407440e585ea0392045c08b03b103f617a80fc801300240ec416785ea09ba0b2c2f511d9024e17a809282c70bd43f1415585ea05fa030c2f500c104de17a8136810f0bd4043414f85ea178a0a6c2f5271d052e17a81dc8293509c0ec414385ea2072076c2f501d904fe17a8976827b0bd4431413985ea09ca098c2f507dd04be17a878e82570bd424c412785ea24fa090c2f5197d047e17a8f9a82230bd413440fb85ea03ea085c2f50fdd042617a87f0820b0bd477b410385ea4ed2080c2f51c1503fe17a93e080bb0bd402e40d385ea034a07bc2f52519038617a83da81b30bd417840d785ea0bba067c00d113902e640381d8816b072c9a340af801a52ac4348cac814f16dc387931c813b03840ec4083904a030a013c009122d00769c783150f161ca40574015803a00240ec8015014d0076013801d017a00240ec80d7005e322422d80990075009e00481d9005e02f4a318c89003a035c18b83111cea2db48a7845b08c6009c15b80b32066012c12d808304b241ac49f8f4f041e223409280b514b1009e00e800903b200bc05e845b229e035c0258027010702f464488930e5a392c543404b8012076400f803b817e1324a234027805e00240ec80bd1912221c44f8799003a00eca3187e708b6453c06b87bf00120764041806d017e1324699401d8012076405c80d7062e0c44067892d003a07c4858401d81b200240ec80d7062e0c4401780bd1912518c3f38475013a096415b80fb110e37d429d80c3003a01b4435802c803b00240ec82b7110e3224a3187e701f60b0c0ee80271b7a093c047801d085a10ac0258a8720d619f48b240d98012076406b83170622001c00f8475017e130410790b100de41ac2988887058637d4a3240cf805e00240ec80bd0172453c06b83170622518c067882722d902e6017845501b200bc00481d9017a3224a3187e70f26202439680d7062e0c448a08e7516da02e415b80fb13d2458c0c0915f087602463a68090817339d400481d928c632243f3879310121cb40308025016e02e41738715111a2154543915f00de104c14080be81b300240ec802f017a040464440d78012076401780bd1912036406b80f7001603fc080c009013103fe00481d9005e3224005801f1bee45848a783bf054e02748cd924f04e6148207bc02f01b2458400481d901ae099c00481d90016007c22d8bb501d7031c54e40d9801207641d980d7805e00240ec800b003e029e5c380c71509026e7cd893a81331f549279300808300240ec800b00de130405f4039808200e2047c88700120b4c795406da49e202200ac01507d900a64438028805f14d429b800903b201b4006800903b247841f6401d803a00ba045c01d0115022600e84e880d700745a74069803a22ca031c01d01fd016e00e810480b300744c54055803a2f1a01fc85912c1007e6708015079a00fc40c801f07aa28cc125800d26ca28b494f816102ce01543ea800903b244dc8948f471f8a161c0668c851b2501563ea88272226209c3ea800903b23f0418b90bc8093396c5a887c1161500fe1259470803f338451980c3000e2bb4366801507aa2e1c1e6839f049600240ec8bd300f61f045168bdd0b1e1c7432087f90b222624487899313ba175442385b7101616c432d94090e95005600a8a330af62e1c67080150086092c519857b0faa04ac87b4015809228cc006824b0b261b7c516929f0186001c00481d9002a063478083b321e50056024800d0046139c12585930dbe1b145168a330af6030c003800903b2005402a8059003e0ecc01f401f89ce140427f89791646007c23a4059800e28cc061824b145a003401184e70092005402a93650cb615ec2c986df0faa) (q (ReplayFast.packedGroup 6 0x30a46a281fd03764fd419a89ed13de33bc7b489931022087c0538ed8803301dc0c588c5003201f2033c8a91afe1b4c5e7801b06f21c8402f80dd001a289c3938d8700ce26749b780af2596022c26186670ece21b446b81690482054c0818b4b1852062c45c8831173a139c67784bf02a2173c6b140678aca16e436986410a8e032c4108758803722a45e7805f01ba0034513872717ae02e400d924f1ac622746bf81ff012a02f404e8aaf0156361c0498b4b1e5e30a41138d4500ea3624033845f020502ae92793350ca64b2c9eb40938c9a037445482cb130e263c04988e5105e043204ac8a901ba493c6bf86d3001a017c05c889d10b22f5c6b1801b02922f3c3938c5114e610cc6c38545295618b433085650b16261c4c4898f24da2324472809526de3d7c6c48683169502564548aaf1336283c67780dd0e4e024c417809516963cbc61482271a8a117c0764095955e0744a378a21049a064c6a240939336283c67785650da6184c227860d01e230a4377934b25223a946a28f25169501f636b857900ee215c26188f51192216494089f9026601a6350887e80bf017c1bc87f9012603bc42c80dd001a1c9c4548bcf019a01a4557864900fa3cbc61480ab1b0e4ea46bf8907133a32bc68f84c9201a403c08d811080fb017c1bc88a901de01a45578649179e03343fc885916961b5c03e886d012a362203ec8a901de017c1bc8069155e0edc5e780cd0126037400681030992403403e8ff680d322a45e780cd0ff2216406e87270209017e077885901ba22a45e7805f155e2ffc3308cb316964b2c6148f871b11017e4548bcf01ba493c6bf86d3144e1c9c06383b70c9a017c5a586e11e5e383c6148d8704ea06143ef84c10992351458b8d6300d2040a02fc64d076e031c02f807702820d4c6c3409381de03744548107249e35fc92780bd10b22f3c0968aaf025e04d40498b0710da4a9a09acbcf001a1c9c3708f2f1c1e01146148d87114209d444384c11ac5024e5e78d890e3e2abc32683b7025e2d2c0b394a111a601dc0c68093185204d46e4814f1bbe358a096cbff0cc232cc5a592cb185236240fe811d8d06499c1094107817a216406e872711520de43fc8e2f020b24546bf8641120e0d6c4ce40ef81ba0034393802d113a22144438105189e03bca43941f238238bc199815d0e9103be08288a901ba00b44438d63001a22742f88045249e4b2c3708d7f179e36245a581ff09821c7c077818d266e01dc55741059152041406e802d110e358c006889d179e13040838099023a2abc33080ef02fd047606383b7058e3fda077cbcf20ba090412380ee820f003480680c7155e417412082470cc230a45a592cb13fe3622082c0dd005a221c6b18885001a2274a438379283e2f3c26080cd2019040e6868d36813f2a24437948728b101ee04f8ffc80eb1c8c0578861000a016402a88a0806f00dc03d8abb00ea2d4a06cc1a901b20c1c18c915a81db21340c1800510dd01ee01b83f700f62942072cd87155e18d46c14079863203941b5807905660a9c7b140e586320bfc01082b31ed903664b781a8808f20cc06c4039817a493c4fb8009001a037c023804d02da2c1c061857b0faa00e40468e9d118e209472d40db93ee38ba06cc8270351034e6008841023900ce019812d06220c5c73a40538fda1f84618403381a604b2011c02300a600cc068c5390a6e0202019c0e501a200cc02982430fce008c004853701b6521c54387930016453c42088271f96067420e8553152e3f3c1f640d180a600cc11f87e70046002429b8e45290e1e4c3cc80d88067014c00480330496040c722803301a203963f381a10011034639387e700a6092400489e9023e009406880272691034600b80530492003401180090186536ca4d94870f2614e4068403380a614dc01940d39bfa0c2c6f9403380a600cc12787e700460024a43879301b60394069846d00290396004914f0aa638a40f88f4b07d9034e00480d3229d036e29c805280230dc400840d98a72067c00440d19cd221048a7409fa3d20c5c8b3403380a614dc00380090a7202fc05180330016003c260846700de00546fa808280ff140c51d405380a64d7c004805300062a5c032c291017d014e00480530fce521c00181a300fe008c068853b298e027c0198003001203841b88064813f531c001800903461cd49b285930e7e007c04f86a90d5a1e5431540d18f321e4c06c8887005a1e4c29780d081b3002408289c7070e453c00a80d3904e067203fc46900fd0346004853b002a453c07283ed001621040ca407f800600240d180530fce521c3cd87990046041ca63846700fe0f34082814b1bea005c01280c30356034203fc0030012041c070837101a6036447e806580fe306c03240d380060b9c0db804080a7008c004800301f1012e2918053060a0bfc7ed4023801238bc011815702b64d940b18159000627240054023801238bc001802308ce15ec51980338096002a011c143001238bc001802302be036c0a18003001238bc011815f13a60022011c00902724c940a18009000638bc0df802301da14ec0d181bd028a189c069803281db06fc0a180ec837f050c00480030a620a144e940ed801204e400180ed1c5e14ec0a281bd09de1f9c62794871026221c3cc839b113e1a7c14e41bd93ce20fc8e041438012) (ReplayFast.packedGroup 6 0x3f52016c02d01b60022016c0091c5e493c01b402b8006274a010c0030055007600180f28037000c005401980062e4a009c89d000700bc0018005001214d425c8005004600642fc80210026225405040138026006c29b81788037006c0ba8211000a008c016804d0bee00744ec889500d1007600d8005004600b42fc85f70bd200741088007035a2254448881e803b006c00280230a6a05d400187ab02fa1c4c383821100a20072009c02f002600b6001817502260012009c1750422004c026802f005a14ac002402f8a6e0012016c06300b5006e00180310009006608a8003802207a429a80050006006c19580ad012e019c44a80230bd217e428d85f70422260c00c80570299006e00d80218af600ba00dc53702e6000c01187290ce222443f384d50255000e00184d5005e15ec29b813b015a06bca2e80970ece1a3c025826d1976034a00cc0a90a6e04a2008c009000900360068bb50036014c0238021073e4d9401186530c5a4dbc6fb81ad0e4e4e9c061800d003e0024075801119a22cc2008c01f153a2ccc6928d2d28fa0062006cdf7001200b426484bd007e2f2c23a94290036003427f853b26de004400f800910de164c42780e129ea042a01fc01b26bd00b603c804f00364dbc0088009001a1cd403e805f151221bc01687270b2637dc9b28883013e01b43b4884f0bc2194c1189461102600fc093806109420f241b5810b08e901f6006801b00a6008c39287490bd627dc9b786b480f3006c0238053819e00b600d936f0022004c43787690059013e00d936f001a14ec2bd8021008e30c405680fb001a014c0049285147e0232023c0230be21c943a4402180364dbc006853b0ea6020401187e713ee04dca39401b8022007c0048013001a1cd41218249004219c439186d9008e01f455a801b0ece013c011888d00da383c2f5817b0d220a0c12d892302fa046429c808100ea0214045837315a62aec03c87bd002a453c23081cf25cd022e2648a65076e04947e5840f1fe9021629c800d009e008400d80090022004c03e876700da2a5c1c88099229d01e600482490486007c5288a9d14ca2b4c4148a6e809f008436c87230012003400f8539009d006e0108249003e0024097801b1c5d013e07e85b50ea5011e0108009003e09249a4812f01aa096c656872300260034965807d03620302010c539004100b600687270301008612481ad018600240068021005a008c92780470af600545019461229e0e440c78048808f00b4011924f0042216412481ad0186090c008801f0012003402285f110de518442781bd050a15eca39810b0aa6013c06283b3008e2a72027c3b7010a011e0bb883f105a47f2016c01f001200343a98c311c5e1c940c84021819e09240d680c3003e002400680230e4a493c01085eb0be202044f4802d023e04c4059820b085e2a741db8373024a39a2010c023249e1c94004800d004206f42bd80988043008c00489e9189e10c408f40118022200c0114011801a507c3af8009003e011c717875d004202ac40980110492493c0b3812f254e1e74006804f0a720232027c0091082209c4198a3f1802036491290ab231e3e74360858700f2106c1e48c60808f0044006804680430044006879f0042011e29c87528043007c004800d009e38bc07e92750bda06cc41f802080231d7400f8009008e1e7c0088e2f0bea17b43a440118012003400840478eba0024006804700232c24006896b0ea6002400888271066069a023c75f0eba007c004800d1c5e1c94055881311d605ac023802080fb1c8c0068861015e016445080550045016e07f805a80ef313c25388e880eb1c4c383870d0e021294093406984b6038c3c540678926047a02fc67129f5015e00381ac80a3001c953404b8096158444b88950152003408b81e9001214ac29b8535005e15ec23684610d1a000c051806f01220f941009173001e048407b86028097225444b88eb03d100fe025882700ad006e9538b06800b001413881e280331b5403b8353021900164548bcf01ba22a400287bd1afe493c1bc87272752361c2dc8915155e21f441f88271066122c39080c91852176c9488991132a2d2c4cd8a690eae183434186a3133a4dac0c3818b299a040a002c0dd0e4e22a45e7801b06f200149d489151b0e2abc00c8b4b1e5e30a424580f5076a20ec589401991522f3c00d837901ba1c9c0028915155e03249d393a901ca1b7c02f800d144e07441268019133a19c4057808b016a351401f886d299a260c0c385451ae64e44478403f9152017c06e8727000a24549d381d1049a1b7c00c899d015e289c006808b0ce202d4239401981ba1c9c0028915274e074412688a9155e4ea46c38bcf00360de4390818d05d6040c00c81ff1ac6381c47e8ea5007d00660c6866f0e423e5462b88fb10b21cc4440802c800b006c1bc88a9179e03743938d7f00ce00146c48019005a221c6b1806900a22abc46b8241169622f46144051915203745e7801b06f235fc0028d89003200b44438d6303fe0bec353805119062d2c235810280d31d247af865b16961a9c5574019915200146c48d7f00360de442c88bf24da27bc36989ab250201a41b0400580ce22a46bf86d300360de43208bcf0e42017c06e800d144e1c9c05792cb0116130c32d80e710b221b45578103019200645a58f2f000a))) (q (ReplayFast.packedGroup 5 0x13c25084a30312008c0bd81708027002c0068001000e002400980230e5a119c6fa89e9002a030c018801d00ae028c0c680be803b002c00680a50026008c00880090e5a1b3c02d870d00c202dc4f488591bea030c000804b1006009c44382c30052001c0ab814501be01ac14a857500e206d4034401380160034029842d0025003e298802a801b00ec0044001809a14e4004800d008e007402780230e5a000c0308001001600ec00786cf00b100360008009001a002c1628e2e801b008c2f485f9003a1f9c05680010016003410388031bbe27a4047842d00bd00360078001809a14c429c801d04c6002439a800d0492090c233802f017a02b40aa8e2f005a05344ec81650e4a493c58380390faa030c2778c4f008a065c2f486a90d5a000401b833110b20224019803503f6292408e85fb0766010c7ba402f809a090c0068467049214e4004804f004602649278041107e231c024802f0bd632740618015104a010c5c3404d80ba4dbc006846908b61cd400e8009009a1c9c2c9806500c61aa4012949b00420144033404d80ba013402a801d04c6002428082e7005204041b58501001a06642c9942914ea022202ec04d003a0024005850105d200a402e8acf001f002c004800f017e165c01d80c708d237d404180a2807700ec00d40558792119c2368029001a53e4005404d803a0024026800b0e4e0152026c009003a0134074810900de052c0c4807f016e08c4036406f80120074010804d81d213bc0268e2e803b00740088022803b0074004406d9e0e165c05f800f018e1bca034c0a3260e02fa019c88d0e29000e001803280cf000c0cd40658006026a031c003027d016e0018f2a80b3000c0b740578006280a02ac0030279014e0018b0e809f000c3a9404b80064f9a023c00317290106001914e807b000c0404029800614ea005c06f0006002c00484bd0079009e001872d00b2009c433889e804f000c02c805524fd00460018041000a009c008802b172617c402381b9001620b441f8029079a051c1ea81a507d243ac17f90c08053000c0088027000a01045c98047009e1cb402580291bea27a405f800f0b2e030c42c88d300e5012e0018b93008e103401e40418006012c013c00501a2000c002804f0e5a009c4f48531017500d601a80b124f1009e0018011000a013c02980410bd21cb46fb8a2d004e090c022812f010e146ca50845b00a1014e00180050a7230c2028c883111a048a027c005009e000c00680650021013e0069446809b000c93f404b81f2004201fccb7035500de03a8076805f000c0179480806300140018435001a02fc1489446805f000c03d830b0622) (q (ReplayFast.packedGroup 2 0xf3400480230e5a004403080a50075004e277801300c237bc18b8e34802737b418b8e32801f000400680030012003c0ae81610032179c550400f801a000c00485390041003600f80008007002400580130a02000c00684ef001d00360098009003614c408740038016004c280800d014a0004004803d0006) (ReplayFast.packedGroup 1 0x1400680bf001200040068003079a003c01180110e5a002c4f487fd01ae00940038017007e006c00980150ce2030c11d8e04802b0034001800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37856 : (runProg 6 (evenMask 217) (s37856,get4 s37856 0) p37856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h63 h64 h78 h82 h92 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2770,Z6978,(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3881,Z7697,(R u45 Z634 45)⟩,⟨Z1299,(R (R Z5221 u63 63) u127 127),Z1299,Z1299⟩,⟨Z1993,Z6066,Z1993,Z1993⟩⟩,⟨⟨Z165,Z3105,Z7218,Z165⟩,⟨Z958,Z4794,Z958,Z958⟩,⟨Z1471,Z5377,Z1471,Z1471⟩,⟨Z2177,(R Z6320 u82 82),Z2177,Z2177⟩⟩,⟨⟨Z329,Z3455,(R Z7345 u16 16),Z329⟩,⟨Z1101,Z4939,Z1101,Z1101⟩,⟨Z1600,(R (R Z5580 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u109 Z2317 109),Z6640,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R Z7459 u82 82),(R u65 Z446 65)⟩,⟨Z1186,(R Z5081 u78 78),Z1186,Z1186⟩,⟨Z1847,(R Z5765 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z2842 56) 64),(R Z7054 u16 16),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z4552 u63 63) u127 127),Z7803,(R Z747 u16 16)⟩,⟨Z1327,(R (R Z5267 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2041,Z6134,Z2041,Z2041⟩⟩,⟨⟨Z194,(R (R u126 Z3208 126) u128 128),Z7272,Z194⟩,⟨Z989,Z4844,Z989,Z989⟩,⟨Z1506,(R (R Z5407 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u43 Z2222 43),Z6396,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z352,Z3500,(R Z7374 u16 16),Z352⟩,⟨Z1121,(R Z4976 u124 124),Z1121,Z1121⟩,⟨Z1627,Z5620,Z1627,Z1627⟩,⟨(R u45 Z2338 45),Z6739,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z495,Z3684,Z7507,Z495⟩,⟨Z1202,(R Z5108 u78 78),Z1202,Z1202⟩,⟨Z1879,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1879,Z1879⟩,⟨Z2575,Z6892,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u56 Z2858 56) 64),Z7112,(R u1 Z43 1)⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨(R Z1385 u28 28),(R Z5304 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u56 Z2061 56),Z6204,(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨Z256,Z3327,(R (R Z7304 u16 16) u82 82),Z256⟩,⟨(R u92 Z1024 92),(R Z4880 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1527,(R (R Z5472 u63 63) u127 127),Z1527,Z1527⟩,⟨(R u107 Z2240 107),Z6440,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z379 u16 16),Z3553,(R Z7399 u82 82),(R Z379 u16 16)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5662 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R Z6773 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u107 Z547 107),Z3758,Z7573,(R u107 Z547 107)⟩,⟨Z1222,(R Z5140 u78 78),Z1222,Z1222⟩,⟨(R u109 Z1925 109),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2647 56),(R Z6927 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2968 u62 62),(R Z7183 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1444 92),Z5343,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2090,(R Z6276 u16 16),Z2090,Z2090⟩⟩,⟨⟨Z289,Z3394,(R Z7324 u16 16),Z289⟩,⟨Z1072,(R Z4910 u78 78),Z1072,Z1072⟩,⟨(R u126 Z1560 126),(R Z5518 u124 124),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2275 107),Z6520,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z395,Z3591,(R Z7425 u82 82),Z395⟩,⟨Z1164,(R Z5048 u124 124),Z1164,Z1164⟩,⟨Z1782,Z5708,Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u92 Z594 92),Z3830,Z7635,(R u92 Z594 92)⟩,⟨(R Z1253 u120 120),(R Z5178 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6950,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2783 u120 120),Z7001,(R u1 Z8 1)⟩,⟨(R u109 Z663 109),(R (R (R Z4188 u63 63) u78 78) u127 127),Z7770,(R u109 Z663 109)⟩,⟨Z1305,Z5238,Z1305,Z1305⟩,⟨Z2006,Z6076,Z2006,Z2006⟩⟩,⟨⟨Z178,(R u109 Z3150 109),Z7229,Z178⟩,⟨Z967,(R Z4810 u124 124),Z967,Z967⟩,⟨Z1479,Z5384,Z1479,Z1479⟩,⟨Z2197,(R Z6340 u82 82),Z2197,Z2197⟩⟩,⟨⟨Z335,Z3462,(R Z7350 u16 16),Z335⟩,⟨Z1105,Z4946,Z1105,Z1105⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z466,Z3653,(R Z7475 u82 82),Z466⟩,⟨Z1190,(R Z5089 u78 78),Z1190,Z1190⟩,⟨Z1856,(R (R Z5778 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6858,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z2846 56),(R Z7059 u16 16),(R u65 Z30 65)⟩,⟨Z752,(R (R Z4587 u63 63) u127 127),Z7843,Z752⟩,⟨(R u92 Z1334 92),(R (R Z5276 u63 63) u127 127),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2047,Z6152,Z2047,Z2047⟩⟩,⟨⟨(R u65 Z221 65),(R u64 (R u56 Z3282 56) 64),Z7284,(R u65 Z221 65)⟩,⟨Z995,(R Z4856 u124 124),Z995,Z995⟩,⟨Z1513,Z5418,Z1513,Z1513⟩,⟨(R u107 Z2226 107),Z6414,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z357,Z3512,(R Z7380 u16 16),Z357⟩,⟨Z1129,Z4982,Z1129,Z1129⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5631 u63 63) u127 127),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2360 109),(R Z6748 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z506 u78 78),Z3710,Z7533,(R Z506 u78 78)⟩,⟨Z1209,(R Z5115 u78 78),Z1209,Z1209⟩,⟨Z1883,(R Z5825 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2602 113),Z6905,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2893,Z7140,(R u65 Z63 65)⟩,⟨Z822,Z4742,Z822,Z822⟩,⟨(R u92 Z1390 92),(R (R Z5326 u63 63) u127 127),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u56 Z2065 56),(R Z6238 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z262,Z3339,(R Z7309 u16 16),Z262⟩,⟨Z1034,(R (R Z4888 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1536,Z5481,Z1536,Z1536⟩,⟨(R u43 Z2244 43),Z6460,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z383,Z3560,(R Z7406 u82 82),Z383⟩,⟨Z1152,(R Z5018 u124 124),Z1152,Z1152⟩,⟨Z1754,(R (R Z5679 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2485 u128 128),(R Z6777 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z3765,Z7580,(R u107 Z556 107)⟩,⟨Z1232,(R (R Z5145 u78 78) u124 124),Z1232,Z1232⟩,⟨Z1939,Z5962,Z1939,Z1939⟩,⟨Z2670,(R Z6933 u82 82),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z2989 126),(R Z7189 u82 82),(R u65 Z126 65)⟩,⟨Z895,Z4769,Z895,Z895⟩,⟨(R u92 Z1451 92),Z5352,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2099 u120 120),(R Z6284 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z296,Z3415,(R Z7328 u16 16),Z296⟩,⟨Z1083,(R Z4916 u78 78),Z1083,Z1083⟩,⟨Z1573,(R (R Z5541 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6576,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z399,Z3608,(R Z7429 u82 82),Z399⟩,⟨Z1168,(R Z5059 u78 78),Z1168,Z1168⟩,⟨(R u43 Z1793 43),Z5727,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),Z6810,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z602,Z3849,Z7654,Z602⟩,⟨Z1266,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1266,Z1266⟩,⟨Z1979,Z6020,Z1979,Z1979⟩,⟨(R u113 Z2718 113),Z6963,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2832,Z7006,(R u1 Z16 1)⟩,⟨(R Z692 u16 16),(R (R Z4312 u63 63) u127 127),Z7777,(R Z692 u16 16)⟩,⟨Z1313,(R (R Z5246 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2020,Z6092,Z2020,Z2020⟩⟩,⟨⟨Z186,(R u126 Z3193 126),Z7235,Z186⟩,⟨Z979,Z4821,Z979,Z979⟩,⟨Z1494,Z5392,Z1494,Z1494⟩,⟨Z2203,Z6352,Z2203,Z2203⟩⟩,⟨⟨Z343,Z3467,(R Z7364 u16 16),Z343⟩,⟨Z1109,Z4957,Z1109,Z1109⟩,⟨Z1615,Z5598,Z1615,Z1615⟩,⟨(R u109 Z2326 109),Z6722,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z477,Z3671,Z7489,Z477⟩,⟨Z1194,(R Z5095 u78 78),Z1194,Z1194⟩,⟨Z1863,Z5791,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z2850 56),(R Z7066 u16 16),Z35⟩,⟨Z773,(R (R Z4648 u63 63) u127 127),Z773,Z773⟩,⟨(R u92 Z1345 92),Z5287,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2051,(R Z6172 u16 16),Z2051,Z2051⟩⟩,⟨⟨(R u65 Z231 65),Z3318,(R (R Z7295 u16 16) u82 82),(R u65 Z231 65)⟩,⟨Z1002,Z4868,Z1002,Z1002⟩,⟨Z1517,(R (R Z5442 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u107 Z2230 107),Z6422,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z365,Z3522,(R Z7385 u16 16),Z365⟩,⟨Z1136,(R Z4988 u124 124),Z1136,Z1136⟩,⟨(R u92 Z1657 92),(R (R Z5642 u63 63) u127 127),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6759,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z510 u78 78),Z3716,Z7544,(R Z510 u78 78)⟩,⟨Z1213,(R Z5122 u78 78),Z1213,Z1213⟩,⟨Z1887,(R (R (R Z5836 u63 63) u124 124) u127 127),Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z6915,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2930 113),(R (R Z7173 u16 16) u82 82),(R u65 Z70 65)⟩,⟨(R Z826 u78 78),(R (R Z4750 u63 63) u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u92 Z1394 92),Z5331,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2076,(R Z6246 u16 16),Z2076,Z2076⟩⟩,⟨⟨Z270,Z3375,(R Z7314 u16 16),Z270⟩,⟨Z1044,(R (R Z4897 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1545 u62 62),(R (R Z5493 u63 63) u127 127),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u43 Z2249 43),Z6468,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z387,Z3570,(R Z7414 u82 82),Z387⟩,⟨Z1156,(R Z5026 u124 124),Z1156,Z1156⟩,⟨Z1771,(R Z5690 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2492 49),(R Z6784 u82 82),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z565,Z3774,Z7600,Z565⟩,⟨Z1239,(R (R Z5162 u78 78) u124 124),Z1239,Z1239⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨(R Z2678 u124 124),(R Z6938 u82 82),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨Z139,(R u43 Z3009 43),(R Z7194 u82 82),Z139⟩,⟨Z904,Z4784,Z904,Z904⟩,⟨(R (R u92 Z1461 92) u124 124),Z5365,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6298 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z300,Z3433,(R Z7334 u16 16),Z300⟩,⟨Z1093,Z4923,Z1093,Z1093⟩,⟨Z1578,(R (R Z5558 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u45 Z2308 45),Z6588,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z403,Z3615,(R Z7435 u82 82),Z403⟩,⟨Z1178,(R Z5065 u78 78),Z1178,Z1178⟩,⟨(R u107 Z1827 107),(R (R Z5737 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6820,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3860,Z7658,(R u92 Z608 92)⟩,⟨Z1279,Z5196,Z1279,Z1279⟩,⟨Z1985,(R Z6040 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z6968,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2837 u120 120) u127 127),(R Z7037 u16 16),(R u65 Z21 65)⟩,⟨Z696,Z4470,Z7784,Z696⟩,⟨Z1317,Z5253,Z1317,Z1317⟩,⟨Z2028,Z6116,Z2028,Z2028⟩⟩,⟨⟨Z190,(R u126 Z3204 126),Z7257,Z190⟩,⟨Z984,Z4833,Z984,Z984⟩,⟨Z1500,(R Z5400 u124 124),Z1500,Z1500⟩,⟨(R u43 Z2212 43),Z6380,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z348,Z3493,(R Z7368 u16 16),Z348⟩,⟨Z1113,Z4966,Z1113,Z1113⟩,⟨(R Z1622 u127 127),Z5611,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u45 Z2331 45),(R Z6733 u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z483,Z3679,Z7501,Z483⟩,⟨Z1198,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1198,Z1198⟩,⟨Z1875,(R Z5804 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6874,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u56 Z2854 56) 64),Z7083,(R u1 Z39 1)⟩,⟨Z808,(R Z4700 u124 124),Z808,Z808⟩,⟨Z1360,(R (R Z5297 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u56 Z2055 56),Z6182,(R u56 Z2055 56),(R u56 Z2055 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3322,(R (R Z7300 u16 16) u82 82),(R u65 Z239 65)⟩,⟨(R u92 Z1020 92),(R Z4873 u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1521,(R (R Z5453 u63 63) u127 127),Z1521,Z1521⟩,⟨(R u107 Z2236 107),Z6432,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R Z375 u16 16),Z3533,(R Z7392 u16 16),(R Z375 u16 16)⟩,⟨(R Z1143 u82 82),(R Z4999 u124 124),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u92 Z1668 92),Z5654,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u43 Z522 43),Z3733,Z7567,(R u43 Z522 43)⟩,⟨Z1218,(R Z5133 u78 78),Z1218,Z1218⟩,⟨(R u45 Z1892 45),(R (R Z5846 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R Z6920 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2946,(R Z7177 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4755 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1412,(R Z5337 u124 124),Z1412,Z1412⟩,⟨Z2082,(R Z6260 u16 16),Z2082,Z2082⟩⟩,⟨⟨Z277,Z3384,(R Z7318 u16 16),Z277⟩,⟨Z1067,(R Z4906 u78 78),Z1067,Z1067⟩,⟨(R u126 Z1552 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u107 Z2269 107),Z6484,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z391,Z3577,(R Z7419 u82 82),Z391⟩,⟨Z1160,(R Z5039 u124 124),Z1160,Z1160⟩,⟨Z1778,(R (R Z5697 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R Z6790 u82 82),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3817,Z7619,(R Z589 u28 28)⟩,⟨(R Z1249 u120 120),(R Z5167 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1966,Z6000,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6942 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3053 64),Z7203,Z160⟩,⟨Z908,Z4789,Z908,Z908⟩,⟨(R (R u92 Z1465 92) u124 124),(R (R Z5372 u63 63) u127 127),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2155,(R Z6306 u82 82),Z2155,Z2155⟩⟩,⟨⟨Z320,Z3439,(R Z7339 u16 16),Z320⟩,⟨Z1097,Z4930,Z1097,Z1097⟩,⟨Z1586,(R (R Z5571 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u109 Z2313 109),Z6608,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R Z7455 u82 82),(R u1 Z414 1)⟩,⟨Z1182,(R Z5074 u78 78),Z1182,Z1182⟩,⟨Z1837,(R (R Z5746 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z6830,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z613,Z3864,Z7673,Z613⟩,⟨Z1286,Z5201,Z1286,Z1286⟩,⟨Z1989,Z6050,Z1989,Z1989⟩,⟨(R u56 Z2750 56),Z6974,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z2777 126),Z6979,(R u1 Z4 1)⟩,⟨(R u109 Z657 109),(R (R Z4048 u63 63) u127 127),Z7701,(R u109 Z657 109)⟩,⟨Z1301,(R Z5232 u124 124),Z1301,Z1301⟩,⟨Z1994,Z6068,Z1994,Z1994⟩⟩,⟨⟨Z172,(R u126 (R u109 Z3137 109) 126),Z7223,Z172⟩,⟨Z959,(R Z4796 u124 124),Z959,Z959⟩,⟨Z1474,(R (R Z5381 u63 63) u127 127),Z1474,Z1474⟩,⟨Z2178,(R Z6328 u82 82),Z2178,Z2178⟩⟩,⟨⟨Z331,Z3456,(R Z7346 u16 16),Z331⟩,⟨Z1102,Z4941,Z1102,Z1102⟩,⟨Z1601,(R (R (R Z5585 u63 63) u124 124) u127 127),Z1601,Z1601⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z449 65),Z3639,(R Z7463 u82 82),(R u65 Z449 65)⟩,⟨Z1187,(R Z5083 u78 78),Z1187,Z1187⟩,⟨Z1849,(R (R Z5767 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6852,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z2843 56),(R Z7055 u16 16),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4560,Z7808,(R Z748 u16 16)⟩,⟨(R Z1328 u28 28),Z5270,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2043,Z6136,Z2043,Z2043⟩⟩,⟨⟨(R u1 Z195 1),(R u126 Z3209 126),Z7273,(R u1 Z195 1)⟩,⟨Z990,(R Z4846 u124 124),Z990,Z990⟩,⟨Z1507,(R Z5409 u124 124),Z1507,Z1507⟩,⟨(R u43 Z2223 43),Z6402,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z353,Z3501,(R Z7375 u16 16),Z353⟩,⟨Z1123,(R (R Z4978 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u64 Z1629 64),(R Z5622 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2356 109),Z6740,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z500,Z3688,Z7513,Z500⟩,⟨(R u56 Z1205 56),(R Z5109 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1880,Z5818,Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2859 56),Z7113,(R u1 Z44 1)⟩,⟨Z813,Z4735,Z813,Z813⟩,⟨(R u92 Z1387 92),(R (R Z5306 u63 63) u127 127),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2062,Z6220,Z2062,Z2062⟩⟩,⟨⟨Z257,Z3328,(R (R Z7305 u16 16) u82 82),Z257⟩,⟨Z1025,(R (R Z4882 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1530,Z5475,Z1530,Z1530⟩,⟨(R u107 Z2241 107),Z6442,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z380,Z3555,(R Z7402 u82 82),Z380⟩,⟨Z1149,Z5007,Z1149,Z1149⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),(R Z6774 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z3759,Z7574,(R u107 Z548 107)⟩,⟨Z1228,(R Z5141 u78 78),Z1228,Z1228⟩,⟨(R u109 Z1930 109),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,(R Z6928 u16 16),Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2971 u62 62),(R Z7184 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4765 u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1445 92),Z5347,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2093,(R Z6278 u16 16),Z2093,Z2093⟩⟩,⟨⟨Z292,Z3395,(R Z7325 u16 16),Z292⟩,⟨Z1076,(R Z4912 u78 78),Z1076,Z1076⟩,⟨(R u126 Z1563 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u107 Z2277 107),Z6524,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z396,Z3598,(R Z7426 u82 82),Z396⟩,⟨Z1165,(R (R Z5050 u63 63) u127 127),Z1165,Z1165⟩,⟨Z1784,(R (R Z5716 u63 63) u127 127),Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z6802,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z596,Z3842,Z7637,Z596⟩,⟨Z1254,(R (R Z5180 u78 78) u124 124),Z1254,Z1254⟩,⟨Z1973,Z6009,Z1973,Z1973⟩,⟨(R u113 Z2712 113),Z6959,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2787,Z7003,(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4252 u63 63) u127 127),Z7771,(R u109 Z664 109)⟩,⟨Z1306,Z5239,Z1306,Z1306⟩,⟨Z2009,Z6080,Z2009,Z2009⟩⟩,⟨⟨Z180,(R u109 Z3151 109),Z7232,Z180⟩,⟨Z968,(R (R Z4812 u63 63) u127 127),Z968,Z968⟩,⟨Z1489,Z5385,Z1489,Z1489⟩,⟨Z2199,(R Z6342 u82 82),Z2199,Z2199⟩⟩,⟨⟨Z336,Z3463,(R Z7351 u16 16),Z336⟩,⟨Z1106,(R Z4949 u124 124),Z1106,Z1106⟩,⟨Z1609,Z5593,Z1609,Z1609⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z471,Z3654,(R Z7479 u82 82),Z471⟩,⟨Z1191,(R Z5090 u78 78),Z1191,Z1191⟩,⟨Z1858,(R (R Z5782 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6860,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z2847 56),(R Z7060 u16 16),(R u65 Z31 65)⟩,⟨Z755,(R (R Z4588 u63 63) u127 127),Z755,Z755⟩,⟨(R u92 Z1336 92),(R Z5282 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2048,Z6156,Z2048,Z2048⟩⟩,⟨⟨(R u65 Z225 65),(R u64 Z3283 64),Z7287,(R u65 Z225 65)⟩,⟨Z996,(R (R Z4858 u63 63) u127 127),Z996,Z996⟩,⟨Z1514,Z5423,Z1514,Z1514⟩,⟨(R u107 Z2227 107),Z6416,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z359,Z3517,(R Z7381 u16 16),Z359⟩,⟨Z1130,Z4983,Z1130,Z1130⟩,⟨(R u92 Z1652 92),(R Z5635 u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6752,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z507 u78 78),Z3712,Z7534,(R Z507 u78 78)⟩,⟨(R u56 Z1210 56),(R Z5118 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1884,(R (R Z5827 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z6908,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2902 49),Z7141,(R u65 Z65 65)⟩,⟨Z823,Z4744,Z823,Z823⟩,⟨(R u92 Z1391 92),Z5327,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u56 Z2066 56),(R Z6240 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z263,Z3357,(R Z7311 u16 16),Z263⟩,⟨(R u92 Z1035 92),(R Z4891 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1540,(R Z5485 u124 124),Z1540,Z1540⟩,⟨(R u43 Z2245 43),Z6462,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z384,Z3561,(R Z7408 u82 82),Z384⟩,⟨Z1153,(R (R Z5020 u63 63) u127 127),Z1153,Z1153⟩,⟨Z1755,Z5682,Z1755,Z1755⟩,⟨(R Z2486 u128 128),(R Z6779 u82 82),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z3767,Z7584,(R u107 Z557 107)⟩,⟨Z1233,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1233,Z1233⟩,⟨Z1943,(R Z5968 u16 16),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6934 u82 82),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z2990 126),(R Z7190 u82 82),(R u65 Z127 65)⟩,⟨Z896,Z4772,Z896,Z896⟩,⟨(R u92 Z1453 92),Z5358,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R Z2100 u120 120),(R Z6286 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3417,(R Z7329 u16 16),(R Z297 u78 78)⟩,⟨Z1089,(R (R Z4918 u78 78) u124 124),Z1089,Z1089⟩,⟨Z1574,Z5546,Z1574,Z1574⟩,⟨(R u45 Z2300 45),Z6580,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z400,Z3609,(R Z7430 u82 82),Z400⟩,⟨Z1175,(R Z5061 u78 78),Z1175,Z1175⟩,⟨(R u107 Z1815 107),(R Z5729 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3854,Z7655,(R u92 Z603 92)⟩,⟨Z1275,(R (R (R (R Z5191 u63 63) u78 78) u124 124) u127 127),Z1275,Z1275⟩,⟨Z1981,Z6032,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z6965,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2834 u120 120) u127 127),Z7007,(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R (R Z4418 u63 63) u127 127),Z7778,(R Z693 u16 16)⟩,⟨Z1314,Z5247,Z1314,Z1314⟩,⟨Z2021,Z6096,Z2021,Z2021⟩⟩,⟨⟨Z187,(R u126 Z3201 126),Z7236,Z187⟩,⟨Z980,(R Z4823 u124 124),Z980,Z980⟩,⟨Z1497,(R Z5394 u124 124),Z1497,Z1497⟩,⟨Z2204,Z6356,Z2204,Z2204⟩⟩,⟨⟨Z345,Z3488,(R Z7365 u16 16),Z345⟩,⟨Z1110,Z4961,Z1110,Z1110⟩,⟨Z1619,(R Z5605 u124 124),Z1619,Z1619⟩,⟨(R u109 Z2327 109),Z6725,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z478,Z3672,Z7490,Z478⟩,⟨Z1195,(R Z5096 u78 78),Z1195,Z1195⟩,⟨Z1866,(R Z5793 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u56 Z2851 56) 64),(R Z7070 u82 82),(R u1 Z36 1)⟩,⟨Z774,(R (R Z4672 u63 63) u127 127),Z774,Z774⟩,⟨(R u92 Z1346 92),(R Z5289 u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u56 Z2052 56),(R Z6174 u82 82),(R u56 Z2052 56),(R u56 Z2052 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3319,(R (R Z7296 u16 16) u82 82),(R u65 Z232 65)⟩,⟨Z1005,Z4869,Z1005,Z1005⟩,⟨Z1518,Z5445,Z1518,Z1518⟩,⟨(R u107 Z2232 107),Z6426,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z366,Z3524,(R Z7386 u16 16),Z366⟩,⟨Z1137,(R (R Z4990 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1659,(R Z5644 u124 124),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6764 u16 16) u82 82),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z511 u78 78),Z3718,Z7552,(R Z511 u78 78)⟩,⟨(R u56 Z1214 56),(R (R Z5124 u78 78) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1888,(R Z5840 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R (R Z6917 u16 16) u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u113 Z2934 113),(R Z7174 u16 16),(R Z87 u82 82)⟩,⟨(R Z827 u78 78),(R Z4751 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u92 Z1395 92),Z5333,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2077,(R Z6248 u16 16),Z2077,Z2077⟩⟩,⟨⟨Z272,Z3378,(R Z7315 u16 16),Z272⟩,⟨Z1063,(R (R (R Z4902 u63 63) u124 124) u127 127),Z1063,Z1063⟩,⟨Z1547,(R Z5496 u124 124),Z1547,Z1547⟩,⟨(R u43 Z2250 43),Z6472,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z388,Z3572,(R Z7415 u82 82),Z388⟩,⟨Z1157,(R (R Z5028 u63 63) u127 127),Z1157,Z1157⟩,⟨Z1772,(R (R Z5692 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u49 Z2493 49),(R Z6787 u82 82),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3794,Z7601,(R (R Z586 u16 16) u28 28)⟩,⟨Z1241,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1241,Z1241⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6939 u82 82),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z141,(R u107 Z3041 107),(R Z7195 u82 82),Z141⟩,⟨Z905,Z4785,Z905,Z905⟩,⟨(R (R u92 Z1462 92) u124 124),Z5366,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6300 u82 82),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z308,Z3434,(R Z7336 u16 16),Z308⟩,⟨Z1094,Z4925,Z1094,Z1094⟩,⟨Z1580,Z5561,Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z6590,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z404,Z3616,(R Z7440 u82 82),Z404⟩,⟨Z1179,(R Z5066 u78 78),Z1179,Z1179⟩,⟨(R u107 Z1828 107),Z5738,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z609,Z3861,Z7663,Z609⟩,⟨Z1280,Z5197,Z1280,Z1280⟩,⟨Z1986,(R Z6042 u82 82),Z1986,Z1986⟩,⟨Z2731,Z6969,Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2838 u120 120) u127 127),(R Z7038 u82 82),(R u65 Z22 65)⟩,⟨(R Z697 u16 16),(R (R Z4510 u63 63) u127 127),Z7787,(R Z697 u16 16)⟩,⟨Z1324,(R Z5255 u124 124),Z1324,Z1324⟩,⟨Z2032,Z6118,Z2032,Z2032⟩⟩,⟨⟨Z191,(R (R u126 Z3205 126) u128 128),Z7260,Z191⟩,⟨Z985,(R Z4835 u124 124),Z985,Z985⟩,⟨Z1501,(R (R Z5402 u63 63) u127 127),Z1501,Z1501⟩,⟨(R u43 Z2213 43),Z6384,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z349,Z3495,(R Z7370 u16 16),Z349⟩,⟨Z1114,Z4970,Z1114,Z1114⟩,⟨(R Z1623 u127 127),Z5612,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u45 Z2333 45),Z6734,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z484,Z3680,Z7503,Z484⟩,⟨Z1199,(R Z5102 u78 78),Z1199,Z1199⟩,⟨Z1876,(R (R Z5806 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z6875,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u56 Z2855 56) 64),Z7086,(R u1 Z40 1)⟩,⟨Z809,(R (R Z4708 u63 63) u127 127),Z809,Z809⟩,⟨Z1371,Z5298,Z1371,Z1371⟩,⟨Z2056,Z6185,Z2056,Z2056⟩⟩,⟨⟨Z244,Z3323,(R (R Z7301 u16 16) u82 82),Z244⟩,⟨Z1021,(R (R Z4875 u63 63) u127 127),Z1021,Z1021⟩,⟨Z1522,Z5459,Z1522,Z1522⟩,⟨(R u107 Z2237 107),Z6434,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z376,Z3545,(R Z7393 u16 16),Z376⟩,⟨(R Z1144 u82 82),(R (R Z5001 u63 63) u127 127),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨(R Z1675 u128 128),Z5655,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2435,(R Z6768 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u43 Z531 43),Z3735,Z7569,(R u43 Z531 43)⟩,⟨(R u56 Z1219 56),(R (R Z5135 u78 78) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z1899 45),(R (R (R Z5851 u63 63) u124 124) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,(R Z6923 u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2949,(R Z7179 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1440 92),(R (R Z5339 u63 63) u127 127),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2084,(R Z6264 u16 16),Z2084,Z2084⟩⟩,⟨⟨Z283,Z3388,(R Z7320 u16 16),Z283⟩,⟨Z1068,(R Z4907 u78 78),Z1068,Z1068⟩,⟨(R u126 Z1554 126),(R (R (R Z5507 u63 63) u124 124) u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2270 107),Z6488,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z392,Z3578,(R Z7420 u82 82),Z392⟩,⟨Z1161,Z5042,Z1161,Z1161⟩,⟨Z1779,(R Z5699 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3823,Z7623,(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1250 u120 120),(R (R Z5169 u78 78) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1967,Z6005,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z6943 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3057 64),Z7204,Z161⟩,⟨Z936,Z4790,Z936,Z936⟩,⟨Z1466,Z5373,Z1466,Z1466⟩,⟨Z2174,(R Z6308 u82 82),Z2174,Z2174⟩⟩,⟨⟨Z323,Z3451,(R Z7340 u16 16),Z323⟩,⟨Z1098,(R Z4934 u124 124),Z1098,Z1098⟩,⟨Z1589,Z5572,Z1589,Z1589⟩,⟨(R u109 Z2314 109),Z6612,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3632,(R Z7456 u82 82),(R u65 Z434 65)⟩,⟨Z1183,(R Z5075 u78 78),Z1183,Z1183⟩,⟨Z1840,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z618,Z3866,Z7678,Z618⟩,⟨Z1287,(R Z5205 u124 124),Z1287,Z1287⟩,⟨Z1990,Z6052,Z1990,Z1990⟩,⟨(R Z2759 u62 62),Z6975,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2778 126),Z6980,(R u1 Z5 1)⟩,⟨(R u109 Z659 109),(R (R Z4120 u63 63) u127 127),Z7703,(R u109 Z659 109)⟩,⟨Z1302,(R (R Z5234 u63 63) u127 127),Z1302,Z1302⟩,⟨Z1995,Z6070,Z1995,Z1995⟩⟩,⟨⟨Z174,(R u126 (R u109 Z3139 109) 126),Z7225,Z174⟩,⟨Z960,(R (R Z4798 u63 63) u127 127),Z960,Z960⟩,⟨Z1475,Z5382,Z1475,Z1475⟩,⟨Z2179,(R Z6332 u82 82),Z2179,Z2179⟩⟩,⟨⟨Z332,Z3458,(R Z7347 u16 16),Z332⟩,⟨Z1103,Z4943,Z1103,Z1103⟩,⟨Z1603,Z5589,Z1603,Z1603⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z455,Z3641,(R Z7464 u82 82),Z455⟩,⟨Z1188,(R (R Z5085 u78 78) u124 124),Z1188,Z1188⟩,⟨Z1850,(R Z5771 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 Z2844 56),(R Z7056 u16 16),(R u65 Z28 65)⟩,⟨(R Z749 u16 16),(R (R Z4585 u63 63) u127 127),Z7827,(R Z749 u16 16)⟩,⟨(R Z1330 u28 28),Z5271,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2044,Z6140,Z2044,Z2044⟩⟩,⟨⟨(R u1 Z200 1),(R (R u126 Z3210 126) u128 128),Z7278,(R u1 Z200 1)⟩,⟨Z992,(R (R Z4848 u63 63) u127 127),Z992,Z992⟩,⟨Z1509,(R (R Z5411 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u43 Z2224 43),Z6404,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z354,Z3503,(R Z7378 u16 16),Z354⟩,⟨Z1124,Z4979,Z1124,Z1124⟩,⟨(R u64 Z1634 64),(R (R Z5624 u63 63) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2357 109),Z6742,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z501,Z3707,Z7514,Z501⟩,⟨Z1207,(R (R Z5112 u78 78) u124 124),Z1207,Z1207⟩,⟨Z1881,(R (R Z5822 u63 63) u127 127),Z1881,Z1881⟩,⟨(R u49 Z2579 49),(R Z6901 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u56 Z2860 56) 64),Z7137,(R u1 Z45 1)⟩,⟨Z820,Z4737,Z820,Z820⟩,⟨(R u92 Z1388 92),(R (R (R Z5311 u63 63) u124 124) u127 127),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u56 Z2063 56),(R (R Z6234 u16 16) u82 82),(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z258,Z3335,(R Z7307 u16 16),Z258⟩,⟨(R u92 Z1032 92),Z4884,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1531,(R Z5478 u124 124),Z1531,Z1531⟩,⟨Z2242,Z6452,Z2242,Z2242⟩⟩,⟨⟨Z381,Z3557,(R Z7403 u82 82),Z381⟩,⟨Z1150,(R Z5009 u124 124),Z1150,Z1150⟩,⟨Z1731,(R (R Z5671 u63 63) u127 127),Z1731,Z1731⟩,⟨Z2483,(R Z6775 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u107 Z551 107),Z3760,Z7576,(R u107 Z551 107)⟩,⟨Z1229,(R Z5142 u78 78),Z1229,Z1229⟩,⟨(R u109 Z1931 109),Z5956,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R Z6929 u16 16),Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z2978 126),(R Z7185 u16 16),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1447 92),(R Z5349 u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R Z2096 u120 120),(R Z6280 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3399,(R Z7326 u16 16),(R Z294 u78 78)⟩,⟨Z1077,(R Z4913 u78 78),Z1077,Z1077⟩,⟨(R Z1566 u78 78),(R Z5529 u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R Z2294 u124 124),Z6528,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z397,Z3601,(R Z7427 u82 82),Z397⟩,⟨Z1166,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1166,Z1166⟩,⟨(R u43 Z1789 43),(R Z5722 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u92 Z597 92),Z3847,Z7639,(R u92 Z597 92)⟩,⟨Z1255,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1255,Z1255⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6960,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z2797 56),Z7004,(R u1 Z12 1)⟩,⟨(R Z665 u78 78),Z4294,Z7772,(R Z665 u78 78)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2017,Z6084,Z2017,Z2017⟩⟩,⟨⟨Z184,(R u126 Z3189 126),Z7233,Z184⟩,⟨Z969,Z4817,Z969,Z969⟩,⟨Z1491,(R Z5387 u124 124),Z1491,Z1491⟩,⟨Z2201,(R Z6344 u82 82),Z2201,Z2201⟩⟩,⟨⟨Z340,Z3464,(R Z7362 u16 16),Z340⟩,⟨Z1107,(R (R Z4951 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1610,(R Z5595 u124 124),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6714,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z472,Z3656,(R Z7480 u82 82),Z472⟩,⟨Z1192,(R Z5093 u78 78),Z1192,Z1192⟩,⟨Z1859,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6863,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z2848 56) 64),(R Z7064 u16 16),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4620 u63 63) u127 127),Z758,Z758⟩,⟨(R u92 Z1337 92),(R (R Z5284 u63 63) u127 127),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2049,Z6160,Z2049,Z2049⟩⟩,⟨⟨(R u65 Z226 65),(R u64 (R u56 Z3284 56) 64),(R (R Z7293 u16 16) u82 82),(R u65 Z226 65)⟩,⟨Z999,(R Z4865 u124 124),Z999,Z999⟩,⟨Z1515,(R (R Z5430 u63 63) u127 127),Z1515,Z1515⟩,⟨(R u107 Z2228 107),Z6418,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z360,Z3519,(R Z7383 u16 16),Z360⟩,⟨Z1131,Z4984,Z1131,Z1131⟩,⟨Z1653,(R (R Z5637 u63 63) u127 127),Z1653,Z1653⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6755,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z508 u78 78),Z3713,Z7535,(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),(R Z5119 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1885,(R Z5829 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z6910,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2924 113),Z7142,(R u65 Z66 65)⟩,⟨(R Z824 u78 78),Z4745,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u92 Z1392 92),Z5328,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u56 Z2068 56),(R Z6242 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z267,Z3359,(R Z7312 u16 16),Z267⟩,⟨(R Z1038 u82 82),(R (R Z4893 u63 63) u127 127),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1541 u62 62),(R (R Z5487 u63 63) u127 127),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2246 43),Z6464,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z385,Z3566,(R Z7411 u82 82),Z385⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨Z1756,(R Z5684 u124 124),Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R Z6780 u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3769,Z7597,(R u107 Z558 107)⟩,⟨Z1235,(R (R Z5154 u78 78) u124 124),Z1235,Z1235⟩,⟨Z1955,(R Z5972 u82 82),Z1955,Z1955⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6935 u82 82),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z2991 126),(R Z7191 u82 82),(R u65 Z128 65)⟩,⟨Z898,(R Z4781 u124 124),Z898,Z898⟩,⟨(R u92 Z1456 92),(R (R Z5362 u63 63) u127 127),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R Z2101 u120 120),(R Z6288 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3418,(R Z7330 u16 16),(R Z298 u78 78)⟩,⟨Z1090,(R (R (R Z4920 u63 63) u78 78) u127 127),Z1090,Z1090⟩,⟨Z1575,(R Z5548 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6582,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z401,Z3613,(R Z7431 u82 82),Z401⟩,⟨Z1176,(R Z5063 u78 78),Z1176,Z1176⟩,⟨(R u107 Z1818 107),(R (R Z5731 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6814,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3858,Z7656,(R u92 Z605 92)⟩,⟨Z1276,Z5194,Z1276,Z1276⟩,⟨Z1982,Z6034,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z6966,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2835 u120 120) u127 127),Z7027,(R u65 Z19 65)⟩,⟨(R Z694 u16 16),(R Z4458 u124 124),Z7782,(R Z694 u16 16)⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨Z2025,(R Z6108 u16 16),Z2025,Z2025⟩⟩,⟨⟨Z188,(R u126 Z3202 126),Z7239,Z188⟩,⟨Z981,(R (R Z4825 u63 63) u127 127),Z981,Z981⟩,⟨Z1498,(R (R Z5396 u63 63) u127 127),Z1498,Z1498⟩,⟨Z2206,Z6368,Z2206,Z2206⟩⟩,⟨⟨Z346,Z3489,(R Z7366 u16 16),Z346⟩,⟨Z1111,(R Z4963 u124 124),Z1111,Z1111⟩,⟨(R Z1620 u127 127),(R (R Z5607 u63 63) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 Z2328 109),Z6726,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z480,Z3674,Z7492,Z480⟩,⟨Z1196,(R Z5097 u78 78),Z1196,Z1196⟩,⟨Z1869,(R (R Z5795 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z2852 56),(R Z7073 u82 82),(R u1 Z37 1)⟩,⟨Z775,(R (R Z4692 u63 63) u127 127),Z775,Z775⟩,⟨(R u92 Z1349 92),(R (R Z5291 u63 63) u127 127),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2053,(R Z6176 u82 82),Z2053,Z2053⟩⟩,⟨⟨(R u65 Z233 65),Z3320,(R (R Z7298 u16 16) u82 82),(R u65 Z233 65)⟩,⟨Z1008,Z4870,Z1008,Z1008⟩,⟨Z1519,Z5446,Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z6428,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z369,Z3525,(R Z7388 u16 16),Z369⟩,⟨Z1141,Z4991,Z1141,Z1141⟩,⟨(R u92 Z1662 92),(R (R Z5646 u63 63) u127 127),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z512,Z3719,Z7557,Z512⟩,⟨Z1215,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1215,Z1215⟩,⟨Z1889,(R (R Z5842 u63 63) u127 127),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z6918 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨Z88,(R u113 Z2937 113),(R Z7175 u16 16),Z88⟩,⟨Z828,(R Z4752 u78 78),Z828,Z828⟩,⟨Z1397,Z5334,Z1397,Z1397⟩,⟨Z2079,(R Z6250 u16 16),Z2079,Z2079⟩⟩,⟨⟨Z273,Z3380,(R Z7316 u16 16),Z273⟩,⟨Z1064,(R Z4904 u78 78),Z1064,Z1064⟩,⟨(R u126 Z1549 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2251 43),Z6476,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z389,Z3574,(R Z7417 u82 82),Z389⟩,⟨Z1158,(R Z5033 u124 124),Z1158,Z1158⟩,⟨Z1775,Z5693,Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z6788 u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3810,Z7602,(R Z587 u16 16)⟩,⟨Z1244,(R Z5165 u78 78),Z1244,Z1244⟩,⟨Z1964,Z5984,Z1964,Z1964⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6940 u82 82),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z158,(R u107 Z3045 107),(R Z7198 u82 82),Z158⟩,⟨Z906,Z4786,Z906,Z906⟩,⟨(R (R u92 Z1463 92) u124 124),Z5368,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6302 u82 82),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z309,Z3436,(R Z7337 u16 16),Z309⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨Z1583,(R (R Z5565 u63 63) u127 127),Z1583,Z1583⟩,⟨(R u45 Z2310 45),Z6592,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z405,Z3617,(R Z7442 u82 82),Z405⟩,⟨Z1180,(R (R Z5070 u78 78) u124 124),Z1180,Z1180⟩,⟨(R u107 Z1830 107),(R (R Z5742 u63 63) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3862,Z7665,(R u92 Z610 92)⟩,⟨Z1281,Z5199,Z1281,Z1281⟩,⟨Z1987,(R Z6044 u82 82),Z1987,Z1987⟩,⟨Z2734,Z6971,Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2839 u127 127),Z7041,(R u65 Z23 65)⟩,⟨Z724,Z4534,Z7788,Z724⟩,⟨Z1325,(R (R Z5257 u63 63) u127 127),Z1325,Z1325⟩,⟨Z2035,Z6120,Z2035,Z2035⟩⟩,⟨⟨Z192,(R (R u126 Z3206 126) u128 128),Z7263,Z192⟩,⟨Z986,(R (R Z4837 u63 63) u127 127),Z986,Z986⟩,⟨Z1503,Z5403,Z1503,Z1503⟩,⟨(R u43 Z2214 43),Z6388,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z350,Z3496,(R Z7372 u16 16),Z350⟩,⟨Z1115,Z4971,Z1115,Z1115⟩,⟨(R Z1624 u127 127),(R Z5614 u124 124),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u45 Z2334 45),Z6735,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z485,Z3682,Z7504,Z485⟩,⟨Z1200,(R Z5106 u78 78),Z1200,Z1200⟩,⟨Z1877,(R Z5808 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6878,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z2856 56),Z7098,(R u1 Z41 1)⟩,⟨Z810,(R (R (R Z4726 u63 63) u124 124) u127 127),Z810,Z810⟩,⟨(R Z1383 u28 28),(R Z5300 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u56 Z2057 56),Z6188,(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z247,Z3325,(R (R Z7302 u16 16) u82 82),Z247⟩,⟨Z1022,Z4876,Z1022,Z1022⟩,⟨Z1524,(R Z5461 u124 124),Z1524,Z1524⟩,⟨(R u107 Z2238 107),Z6436,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z377 u16 16),Z3546,(R Z7395 u16 16),(R Z377 u16 16)⟩,⟨(R Z1146 u82 82),Z5003,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5656,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6770 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u107 Z542 107),Z3738,Z7570,(R u107 Z542 107)⟩,⟨(R u56 Z1220 56),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z1918 109),(R Z5854 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2645 56),(R Z6925 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2960,(R Z7180 u16 16),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1441 92),Z5341,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2086,(R Z6272 u16 16),Z2086,Z2086⟩⟩,⟨⟨Z285,Z3392,(R Z7321 u16 16),Z285⟩,⟨Z1070,(R Z4908 u78 78),Z1070,Z1070⟩,⟨Z1556,Z5512,Z1556,Z1556⟩,⟨(R u107 Z2272 107),Z6500,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z393,Z3579,(R Z7421 u82 82),Z393⟩,⟨Z1162,(R Z5044 u124 124),Z1162,Z1162⟩,⟨Z1780,(R (R Z5701 u63 63) u127 127),Z1780,Z1780⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3828,Z7627,(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1251 u120 120),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u49 Z2694 49),(R Z6944 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨Z162,(R u64 Z3063 64),Z7210,Z162⟩,⟨Z941,Z4792,Z941,Z941⟩,⟨Z1467,Z5374,Z1467,Z1467⟩,⟨Z2175,(R Z6314 u82 82),Z2175,Z2175⟩⟩,⟨⟨Z326,Z3452,(R Z7341 u16 16),Z326⟩,⟨Z1099,(R (R Z4936 u63 63) u127 127),Z1099,Z1099⟩,⟨(R Z1594 u63 63),(R (R Z5576 u63 63) u127 127),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 Z2315 109),Z6616,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3633,(R Z7457 u82 82),(R u65 Z437 65)⟩,⟨Z1184,(R Z5079 u78 78),Z1184,Z1184⟩,⟨Z1841,(R Z5758 u124 124),Z1841,Z1841⟩,⟨Z2522,Z6848,Z2522,Z2522⟩⟩,⟨⟨(R u45 Z622 45),Z3868,Z7679,(R u45 Z622 45)⟩,⟨Z1292,(R (R Z5207 u63 63) u127 127),Z1292,Z1292⟩,⟨Z1991,Z6054,Z1991,Z1991⟩,⟨(R u126 Z2768 126),Z6976,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z2780 126),Z6983,(R u1 Z7 1)⟩,⟨(R u109 Z660 109),(R (R (R Z4186 u63 63) u78 78) u127 127),Z7708,(R u109 Z660 109)⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨Z1996,Z6072,Z1996,Z1996⟩⟩,⟨⟨Z176,(R u126 (R u109 Z3141 109) 126),Z7227,Z176⟩,⟨Z962,Z4803,Z962,Z962⟩,⟨Z1477,Z5383,Z1477,Z1477⟩,⟨Z2196,(R Z6336 u82 82),Z2196,Z2196⟩⟩,⟨⟨Z334,Z3460,(R Z7349 u16 16),Z334⟩,⟨Z1104,Z4944,Z1104,Z1104⟩,⟨Z1604,Z5590,Z1604,Z1604⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z459,Z3652,(R Z7474 u82 82),Z459⟩,⟨Z1189,(R (R (R Z5087 u63 63) u78 78) u127 127),Z1189,Z1189⟩,⟨Z1853,(R (R Z5773 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z2845 56) 64),(R Z7057 u16 16),(R u65 Z29 65)⟩,⟨Z750,(R (R Z4586 u63 63) u127 127),Z7834,Z750⟩,⟨(R Z1333 u28 28),(R Z5274 u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2046,Z6148,Z2046,Z2046⟩⟩,⟨⟨(R u1 Z206 1),(R u64 (R u56 Z3281 56) 64),Z7280,(R u1 Z206 1)⟩,⟨Z993,Z4854,Z993,Z993⟩,⟨Z1510,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1510,Z1510⟩,⟨(R u43 Z2225 43),Z6406,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z356,Z3506,(R Z7379 u16 16),Z356⟩,⟨Z1125,Z4980,Z1125,Z1125⟩,⟨(R u64 Z1640 64),(R Z5629 u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6745,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z505,Z3708,Z7531,Z505⟩,⟨(R u56 Z1208 56),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1882,Z5823,Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R Z6902 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z2863 56),Z7139,(R u65 Z62 65)⟩,⟨Z821,Z4738,Z821,Z821⟩,⟨(R u92 Z1389 92),(R Z5324 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2064,(R (R Z6236 u16 16) u82 82),Z2064,Z2064⟩⟩,⟨⟨Z261,Z3337,(R Z7308 u16 16),Z261⟩,⟨(R u92 Z1033 92),(R Z4886 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1533,(R (R Z5480 u63 63) u127 127),Z1533,Z1533⟩,⟨(R u43 Z2243 43),Z6458,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z382,Z3559,(R Z7405 u82 82),Z382⟩,⟨Z1151,(R (R Z5011 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1742,(R Z5677 u124 124),Z1742,Z1742⟩,⟨(R Z2484 u128 128),(R Z6776 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z3763,Z7579,(R u107 Z554 107)⟩,⟨Z1230,(R Z5143 u78 78),Z1230,Z1230⟩,⟨(R u109 Z1936 109),Z5960,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,(R Z6930 u16 16),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2979 126),(R Z7186 u16 16),(R u65 Z125 65)⟩,⟨Z894,Z4768,Z894,Z894⟩,⟨(R u92 Z1450 92),(R (R Z5351 u63 63) u127 127),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2098 u120 120),(R Z6281 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3412,(R Z7327 u16 16),(R Z295 u78 78)⟩,⟨Z1082,(R Z4914 u78 78),Z1082,Z1082⟩,⟨Z1572,(R (R Z5531 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z398,Z3602,(R Z7428 u82 82),Z398⟩,⟨Z1167,(R Z5057 u78 78),Z1167,Z1167⟩,⟨(R u43 Z1792 43),(R (R Z5724 u63 63) u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),Z6809,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3848,Z7652,(R u92 Z599 92)⟩,⟨Z1260,(R (R Z5184 u78 78) u124 124),Z1260,Z1260⟩,⟨Z1976,Z6016,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6962,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2829,Z7005,(R u1 Z14 1)⟩,⟨Z688,(R Z4302 u124 124),Z7773,Z688⟩,⟨Z1312,(R Z5244 u124 124),Z1312,Z1312⟩,⟨Z2018,Z6088,Z2018,Z2018⟩⟩,⟨⟨Z185,(R u126 Z3191 126),Z7234,Z185⟩,⟨Z970,Z4819,Z970,Z970⟩,⟨Z1493,(R (R Z5389 u63 63) u127 127),Z1493,Z1493⟩,⟨Z2202,Z6350,Z2202,Z2202⟩⟩,⟨⟨Z341,Z3465,(R Z7363 u16 16),Z341⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1612,(R (R Z5597 u63 63) u127 127),Z1612,Z1612⟩,⟨(R u109 Z2325 109),(R Z6715 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z475,Z3660,(R Z7483 u82 82),Z475⟩,⟨Z1193,(R Z5094 u78 78),Z1193,Z1193⟩,⟨Z1862,Z5789,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6864,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u56 Z2849 56) 64),(R Z7065 u16 16),(R u65 Z34 65)⟩,⟨Z772,(R Z4640 u124 124),Z772,Z772⟩,⟨Z1343,Z5285,Z1343,Z1343⟩,⟨Z2050,(R Z6170 u16 16),Z2050,Z2050⟩⟩,⟨⟨(R u65 Z227 65),Z3317,(R (R Z7294 u16 16) u82 82),(R u65 Z227 65)⟩,⟨Z1001,(R (R Z4867 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1516,Z5433,Z1516,Z1516⟩,⟨(R u107 Z2229 107),Z6420,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z363,Z3521,(R Z7384 u16 16),Z363⟩,⟨Z1135,Z4986,Z1135,Z1135⟩,⟨(R u92 Z1656 92),(R Z5640 u124 124),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6758,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z509,Z3715,Z7536,Z509⟩,⟨Z1212,(R Z5120 u78 78),Z1212,Z1212⟩,⟨Z1886,(R (R Z5831 u63 63) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z6913,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2928 113),Z7158,(R u65 Z68 65)⟩,⟨(R Z825 u78 78),(R Z4748 u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1393 92),Z5329,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u56 Z2069 56),(R Z6244 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z268,Z3372,(R Z7313 u16 16),Z268⟩,⟨Z1042,(R Z4895 u124 124),Z1042,Z1042⟩,⟨(R Z1544 u62 62),(R Z5491 u124 124),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u43 Z2248 43),Z6466,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z386,Z3569,(R Z7412 u82 82),Z386⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨Z1768,(R (R Z5686 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R Z6781 u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z559,Z3773,Z7599,Z559⟩,⟨Z1238,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1238,Z1238⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R Z6937 u82 82),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2996 u124 124),(R Z7193 u82 82),(R u65 Z130 65)⟩,⟨Z899,(R (R Z4783 u63 63) u127 127),Z899,Z899⟩,⟨(R u92 Z1460 92),Z5364,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6296 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3432,(R Z7332 u16 16),(R Z299 u78 78)⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨Z1577,(R (R Z5550 u63 63) u127 127),Z1577,Z1577⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z402,Z3614,(R Z7432 u82 82),Z402⟩,⟨Z1177,(R Z5064 u78 78),Z1177,Z1177⟩,⟨(R u107 Z1819 107),(R Z5735 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3859,Z7657,(R u92 Z607 92)⟩,⟨Z1278,Z5195,Z1278,Z1278⟩,⟨Z1983,Z6036,Z1983,Z1983⟩,⟨(R u113 Z2725 113),Z6967,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2836 u120 120),Z7031,(R u65 Z20 65)⟩,⟨(R Z695 u16 16),(R (R Z4466 u63 63) u127 127),Z7783,(R Z695 u16 16)⟩,⟨Z1316,Z5250,Z1316,Z1316⟩,⟨Z2026,(R Z6112 u82 82),Z2026,Z2026⟩⟩,⟨⟨Z189,(R u126 Z3203 126),Z7246,Z189⟩,⟨Z983,Z4826,Z983,Z983⟩,⟨Z1499,Z5398,Z1499,Z1499⟩,⟨(R u43 Z2211 43),Z6372,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z347,Z3491,(R Z7367 u16 16),Z347⟩,⟨Z1112,(R (R Z4965 u63 63) u127 127),Z1112,Z1112⟩,⟨(R Z1621 u127 127),Z5608,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2330 45),(R Z6732 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z481,Z3675,Z7496,Z481⟩,⟨Z1197,(R (R Z5099 u78 78) u124 124),Z1197,Z1197⟩,⟨Z1873,Z5797,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z2853 56),(R Z7074 u82 82),(R u1 Z38 1)⟩,⟨Z776,(R Z4698 u124 124),Z776,Z776⟩,⟨(R Z1358 u82 82),(R Z5295 u124 124),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2054,Z6180,Z2054,Z2054⟩⟩,⟨⟨(R u65 Z237 65),Z3321,(R (R Z7299 u16 16) u82 82),(R u65 Z237 65)⟩,⟨(R Z1014 u28 28),Z4871,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1520,(R Z5451 u124 124),Z1520,Z1520⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z372,Z3531,(R Z7389 u16 16),Z372⟩,⟨(R Z1142 u82 82),Z4997,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u92 Z1663 92),(R (R (R Z5651 u63 63) u124 124) u127 127),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z519 43),Z3721,Z7558,(R u43 Z519 43)⟩,⟨(R u56 Z1217 56),(R Z5127 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1890,(R Z5844 u124 124),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z6919 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2942,(R Z7176 u16 16),(R u1 Z89 1)⟩,⟨(R Z829 u78 78),(R Z4754 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1398,Z5335,Z1398,Z1398⟩,⟨Z2080,(R Z6252 u16 16),Z2080,Z2080⟩⟩,⟨⟨Z276,Z3382,(R Z7317 u16 16),Z276⟩,⟨Z1065,(R Z4905 u78 78),Z1065,Z1065⟩,⟨Z1550,(R Z5500 u124 124),Z1550,Z1550⟩,⟨(R u43 Z2252 43),Z6480,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z390,Z3575,(R Z7418 u82 82),Z390⟩,⟨Z1159,(R (R Z5035 u63 63) u127 127),Z1159,Z1159⟩,⟨Z1777,(R Z5695 u124 124),Z1777,Z1777⟩,⟨(R u49 Z2496 49),(R Z6789 u82 82),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3813,Z7608,(R (R Z588 u16 16) u28 28)⟩,⟨Z1248,(R Z5166 u78 78),Z1248,Z1248⟩,⟨Z1965,Z5996,Z1965,Z1965⟩,⟨Z2681,(R Z6941 u82 82),Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3047 u124 124) u127 127),(R Z7200 u82 82),Z159⟩,⟨Z907,Z4788,Z907,Z907⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5370 u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6304 u82 82),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z310,Z3437,(R Z7338 u16 16),Z310⟩,⟨Z1096,Z4928,Z1096,Z1096⟩,⟨Z1584,(R Z5569 u124 124),Z1584,Z1584⟩,⟨(R u45 Z2312 45),Z6596,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z406,Z3618,(R Z7453 u82 82),Z406⟩,⟨Z1181,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1181,Z1181⟩,⟨Z1833,(R Z5744 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u92 Z611 92),Z3863,Z7668,(R u92 Z611 92)⟩,⟨Z1284,Z5200,Z1284,Z1284⟩,⟨Z1988,Z6048,Z1988,Z1988⟩,⟨(R u56 Z2737 56),Z6973,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z2841 56),(R (R Z7053 u16 16) u82 82),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4550 u63 63) u127 127),Z7791,(R Z746 u16 16)⟩,⟨Z1326,(R Z5265 u124 124),Z1326,Z1326⟩,⟨Z2038,Z6124,Z2038,Z2038⟩⟩,⟨⟨Z193,(R (R u126 Z3207 126) u128 128),Z7270,Z193⟩,⟨Z988,Z4838,Z988,Z988⟩,⟨Z1504,(R Z5405 u124 124),Z1504,Z1504⟩,⟨(R u43 Z2216 43),Z6392,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z351,Z3498,(R Z7373 u16 16),Z351⟩,⟨Z1119,Z4972,Z1119,Z1119⟩,⟨Z1625,(R (R Z5616 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z489,Z3683,Z7506,Z489⟩,⟨Z1201,(R Z5107 u78 78),Z1201,Z1201⟩,⟨Z1878,(R (R Z5810 u63 63) u127 127),Z1878,Z1878⟩,⟨(R Z2574 u82 82),(R Z6885 u16 16),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u56 Z2857 56) 64),Z7109,(R u1 Z42 1)⟩,⟨Z811,(R (R (R Z4728 u63 63) u124 124) u127 127),Z811,Z811⟩,⟨(R Z1384 u28 28),(R (R Z5302 u63 63) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u56 Z2059 56),Z6200,(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z255,Z3326,(R (R Z7303 u16 16) u82 82),Z255⟩,⟨(R u92 Z1023 92),Z4878,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1525,(R (R Z5463 u63 63) u127 127),Z1525,Z1525⟩,⟨(R u107 Z2239 107),Z6438,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z378 u16 16),Z3547,(R Z7398 u82 82),(R Z378 u16 16)⟩,⟨(R Z1147 u82 82),Z5004,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5660 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2472,(R Z6771 u16 16),Z2472,Z2472⟩⟩,⟨⟨(R u107 Z545 107),Z3756,Z7572,(R u107 Z545 107)⟩,⟨(R u56 Z1221 56),(R Z5139 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z1924 109),(R (R Z5856 u63 63) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2646 56),(R Z6926 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2962,(R Z7182 u16 16),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1442 92),Z5342,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2088,(R Z6273 u16 16),Z2088,Z2088⟩⟩,⟨⟨Z286,Z3393,(R Z7323 u16 16),Z286⟩,⟨Z1071,(R Z4909 u78 78),Z1071,Z1071⟩,⟨(R u126 Z1558 126),Z5515,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u107 Z2273 107),Z6504,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z394,Z3589,(R Z7423 u82 82),Z394⟩,⟨Z1163,(R (R Z5046 u63 63) u127 127),Z1163,Z1163⟩,⟨Z1781,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z593,Z3829,Z7634,Z593⟩,⟨(R Z1252 u120 120),(R (R (R Z5177 u63 63) u78 78) u127 127),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1970,Z6007,Z1970,Z1970⟩,⟨(R u49 Z2700 49),Z6947,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨Z164,(R Z3076 u28 28),Z7215,Z164⟩,⟨Z957,Z4793,Z957,Z957⟩,⟨Z1468,Z5375,Z1468,Z1468⟩,⟨Z2176,(R Z6316 u82 82),Z2176,Z2176⟩⟩,⟨⟨Z328,Z3454,(R Z7344 u16 16),Z328⟩,⟨Z1100,Z4938,Z1100,Z1100⟩,⟨Z1599,(R Z5578 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2316 109),Z6620,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,(R Z7458 u82 82),(R u65 Z440 65)⟩,⟨Z1185,(R Z5080 u78 78),Z1185,Z1185⟩,⟨Z1844,(R (R Z5760 u63 63) u127 127),Z1844,Z1844⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u45 Z628 45),Z3875,Z7682,(R u45 Z628 45)⟩,⟨Z1293,Z5209,Z1293,Z1293⟩,⟨Z1992,Z6056,Z1992,Z1992⟩,⟨(R u126 Z2769 126),Z6977,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37856 ok37856)
