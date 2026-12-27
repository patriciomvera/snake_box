import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s20057 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810743593928343580) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 1144014369366638646) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8389369941) (lf 3359063)) (node (node (lf 1206980094170578948) (lf 6862963501421172195358) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 1044909887320424456) (lf 133603213631667) (lf 133603213631667)) (lf 16040960235) (lf 105564055535644)) (node (node (lf 12550660251) (lf 9297996775047603634216) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 8707628904894762926116) (lf 102816351084699) (lf 102816351084699)) (lf 8523817079) (lf 4832067608)) (node (node (lf 57727649128487) (lf 819750797746552878) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 15570108472) (lf 5302198343) (lf 5302198343)) (lf 3211535) (lf 100063611633688))) (node (node (node (lf 1409359877) (lf 98964099989532) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510351) (lf 1144016568390189114) (lf 97318524510351) (lf 97318524510351)) (lf 1990887) (lf 3441009)) (node (node (lf 13892706439) (lf 9297969747952281223198) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573477) (lf 91268860657676) (lf 134702322573477) (lf 134702322573477)) (lf 15906676909) (lf 864785697394393132)) (node (node (lf 4362330141) (lf 783720897994670124) (lf 4362330141) (lf 4362330141)) (node (lf 69823350956063) (lf 792724797640802342) (lf 69823350956063) (lf 69823350956063)) (lf 16980599019) (lf 86869471903768)) (node (node (lf 97318121824393) (lf 927837186387722286) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695947) (lf 13153992772) (lf 1695947) (lf 1695947)) (lf 3277089) (lf 5637734424))) (node (node (node (lf 13221798021) (lf 1144016568389681180) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 8053751880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7852564517) (lf 3391869)) (node (node (lf 11812323464) (lf 9298023791147809767454) (lf 11812323464) (lf 11812323464)) (node (lf 12282380454) (lf 91268994875406) (lf 12282380454) (lf 12282380454)) (lf 1144045712428351662) (lf 864793393975787578)) (node (node (lf 95119098552453) (lf 9297996777246626889772) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 11408965674) (lf 106115691372703) (lf 106115691372703)) (lf 139105000128748) (lf 837764092583575576)) (node (node (lf 129204227498123) (lf 9371783757939645825076) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465414) (lf 1099005860212703312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3309875) (lf 783713199668314140))) (node (node (node (lf 92368171745412) (lf 8053751836) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879702697) (lf 134148203896888) (lf 11879702697) (lf 11879702697)) (lf 15638257831) (lf 107214866432024)) (node (node (lf 12080816260) (lf 774711499716657192) (lf 12080816260) (lf 12080816260)) (node (lf 66524279119913) (lf 107762072190996) (lf 66524279119913) (lf 66524279119913)) (lf 7852679219) (lf 113262784577614)) (node (node (lf 100616656707719) (lf 94566053740588) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 107763951239216) (lf 1581121) (lf 1581121)) (lf 3252619) (lf 1135002771930857496)) (node (node (lf 59926672416781) (lf 9372080995515052818484) (lf 59926672416781) (lf 59926672416781)) (lf 974943) (lf 3260741) (lf 92363808899100)))) (node (node (node (node (lf 1204357) (lf 95662343831580) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 864793387868880954) (lf 26941189316623) (lf 26941189316623)) (lf 1040479) (lf 3391835)) (node (node (lf 11610988677) (lf 774706002963824670) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 127552476479496) (lf 1482805) (lf 1482805)) (lf 16846282987) (lf 113262784528412)) (node (node (lf 1946329101) (lf 864783495485456424) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998013082) (lf 8707655926492527198244) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 66528306077753) (lf 138546786828312)) (node (node (lf 31339370061861) (lf 837765193840148526) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 1098982770468175928) (lf 40136939708425) (lf 40136939708425)) (lf 3408153) (lf 102259413696536))) (node (node (node (lf 4630618117) (lf 864791188308672540) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 105561169920064) (lf 131403519221927) (lf 131403519221927)) (lf 1925315) (lf 3277173)) (node (node (lf 96217938911371) (lf 819742001653530654) (lf 96217938911371) (lf 96217938911371)) (node (lf 134152566751380) (lf 96766418878476) (lf 134152566751380) (lf 134152566751380)) (lf 7449960527) (lf 878307492130979886)) (node (node (lf 303139) (lf 9371729710346070769708) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 11140530214) (lf 34638576082975) (lf 34638576082975)) (lf 17114816699) (lf 819747494782369816)) (node (node (lf 128104984289445) (lf 1144009971320127534) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906463941) (lf 15570108496) (lf 15906463941) (lf 15906463941)) (lf 3309861) (lf 113255335444504))) (node (node (node (lf 9597689991) (lf 105561169854492) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 1144052852273938504) (lf 1450033) (lf 1450033)) (lf 15638241477) (lf 3506557)) (node (node (lf 12013707411) (lf 1144001175227007006) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 9530114062) (lf 31339772813337) (lf 31339772813337)) (lf 7449944145) (lf 107214866939962)) (node (node (lf 8412526040113757855906) (lf 864785692092792876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 105015911309471) (lf 11409162282) (lf 105015911309471) (lf 105015911309471)) (lf 14093884496544365527102) (lf 94563637493784)) (node (node (lf 8633859947400709554314) (lf 864790092555223092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13893189774) (lf 3178809) (lf 864777994168942620))) (node (node (node (lf 5033517067) (lf 139646433427484) (lf 5033517067) (lf 5033517067)) (node (lf 12953460909) (lf 78074452492296) (lf 12953460909) (lf 12953460909)) (lf 8121032777) (lf 107215269134360)) (node (node (lf 1677910025) (lf 9371720700947792756776) (lf 1677910025) (lf 1677910025)) (node (lf 66524816023577) (lf 130851816718356) (lf 66524816023577) (lf 66524816023577)) (lf 68727597867093) (lf 138551552344148)) (node (node (lf 6715398561535624495238) (lf 1144008871808794668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047669808) (lf 130853695766576) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 3547567) (lf 864790088797028376)) (node (node (lf 130304007577771) (lf 9297996782744185028662) (lf 130304007577771) (lf 130304007577771)) (lf 12618104422855913029654) (lf 3490121) (lf 1144006672784883740)))) (node (node (node (node (lf 1204359) (lf 1135002771930857500) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 9298023806540972556346) (lf 61026049810447) (lf 61026049810447)) (lf 942183) (lf 3514795)) (node (node (lf 43433863667727) (lf 7084333437505344225310) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 8781695088973470040072) (lf 29140480991253) (lf 29140480991253)) (lf 15772246187) (lf 138551552344092)) (node (node (lf 86441664369572064459407374) (lf 1134999473396187176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244527) (lf 104464611000356) (lf 35738356244527) (lf 35738356244527)) (lf 1693419988264484920) (lf 783713199668314136)) (node (node (lf 57728185999397) (lf 864786791604420654) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1071984262045827128) (lf 44535120437257) (lf 44535120437257)) (lf 3391773) (lf 1135009369000722456))) (node (node (node (lf 10000343173) (lf 1135007169977434140) (lf 10000343173) (lf 10000343173)) (node (lf 105015105904807) (lf 927847084408291392) (lf 105015105904807) (lf 105015105904807)) (lf 8929278100447367282850) (lf 3424633)) (node (node (lf 9597722761) (lf 837756397747126302) (lf 9597722761) (lf 9597722761)) (node (lf 1499191) (lf 104463000387596) (lf 1499191) (lf 1499191)) (lf 69826438094895) (lf 878307492533633076)) (node (node (lf 1351843) (lf 819749695819005996) (lf 1351843) (lf 1351843)) (node (lf 69823216672815) (lf 104464745218086) (lf 69823216672815) (lf 69823216672815)) (lf 14020088513050675347548) (lf 927833887449874456)) (node (node (lf 1044931881915957412) (lf 6863008549512073887796) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15839346884) (lf 130857453863016) (lf 15839346884) (lf 15839346884)) (lf 3227943) (lf 8053751832))) (node (node (node (lf 1122313) (lf 5637734428) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 9372081009808703979598) (lf 4362477615) (lf 4362477615)) (lf 15906676901) (lf 3408255)) (node (node (lf 29139004497941) (lf 1144001175227105310) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 91269397528596) (lf 66524816023607) (lf 66524816023607)) (lf 7315726385) (lf 927848738507571264)) (node (node (lf 1368103) (lf 927836086473392172) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 134151828045866) (lf 140200551866527) (lf 140200551866527)) (lf 17114816703) (lf 810743593928343576)) (node (node (lf 26941055131685) (lf 98964100153396) (lf 26941055131685) (lf 26941055131685)) (lf 5436465225) (lf 3350935) (lf 86869471903772))) (node (node (node (lf 13624254603) (lf 7084306415907579953182) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 7231862342004387381256) (lf 32439284441139) (lf 32439284441139)) (lf 108807751456828358694338600) (lf 10939727896)) (node (node (lf 3825410057) (lf 7084360464600666636328) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 1071938082557263892) (lf 1531963) (lf 1531963)) (lf 68727329169461) (lf 86863432089624)) (node (node (lf 8486322024707295297670) (lf 7084360467899201519662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 8707908134668730171440) (lf 614467) (lf 614467)) (lf 3260681) (lf 98964099989528)) (node (node (lf 97318390243469) (lf 864791189650931766) (lf 97318390243469) (lf 97318390243469)) (lf 680011) (lf 3457359) (lf 837764092583575580)))) (node (node (node (node (lf 1335443) (lf 864790088797028380) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 102262635135034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1990885) (lf 3342697)) (node (node (lf 11745222795) (lf 9297942726354516951070) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 6493992581253686394892) (lf 64325255864357) (lf 64325255864357)) (lf 139104127639725) (lf 107212987596830)) (node (node (lf 104464276209806) (lf 1134999473396580392) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356211743) (lf 129753378816036) (lf 35738356211743) (lf 35738356211743)) (lf 8389615675) (lf 864777994168942616)) (node (node (lf 57727649128457) (lf 95663149350958) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532530700077023240) (lf 127556100358206) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 3359007) (lf 105558753935384))) (node (node (node (lf 11074117765) (lf 927843783054671900) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 1135012667535818816) (lf 131403384971407) (lf 131403384971407)) (lf 7047258181) (lf 3539321)) (node (node (lf 96766553849992) (lf 864777994706092062) (lf 96766553849992) (lf 96766553849992)) (node (lf 93696104730989123407757334) (lf 129751768203276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1144045712696983758) (lf 927848737836482614)) (node (node (lf 55528894341157) (lf 7084387488397454164012) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691405487) (lf 792726996664057898) (lf 106115691405487) (lf 106115691405487)) (lf 14020088513050675347548) (lf 1144006672784883736)) (node (node (lf 1400875) (lf 9297978767246163886132) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1071961172301447230) (lf 1695823) (lf 1695823)) (lf 3457327) (lf 139646433427480))) (node (node (node (lf 9740205143286557491204) (lf 113255335444508) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11215908654132681343016) (lf 1144052852273938552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7449944167) (lf 3539327)) (node (node (lf 98966046916740) (lf 6420241649148895789096) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953542185) (lf 97866467393556) (lf 35737953542185) (lf 35737953542185)) (lf 1657385143260479536) (lf 1135014321366990912)) (node (node (lf 88859811120682653817520134) (lf 1144008871808401452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 1062946276330897456) (lf 140200551768223) (lf 140200551768223)) (lf 17114833089) (lf 95662343831576)) (node (node (lf 59926403964965) (lf 98964100251700) (lf 59926403964965) (lf 59926403964965)) (lf 12544308438262509879364) (lf 3522881) (lf 783718697226534940))) (node (node (node (lf 13624500363) (lf 9297915704756752678942) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 93467615510536) (lf 100617462112403) (lf 100617462112403)) (lf 15638249640) (lf 107212987154460)) (node (node (lf 3959660571) (lf 819747499211669544) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276715) (lf 91270471270436) (lf 105015911276715) (lf 105015911276715)) (lf 138554908754100) (lf 98959536390168)) (node (node (lf 22542605918217) (lf 6863008546213539004462) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 134152364916786) (lf 55531042054213) (lf 55531042054213)) (lf 3195149) (lf 864791188308672536)) (node (node (lf 1062946280693907620) (lf 100061195862070) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 2056395) (lf 3424597) (lf 94563637493788))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819750793317302300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1135007169977974838) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3424599)) (node (node (lf 1206988890263601156) (lf 7084324430306089467934) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8929061901273753084066) (lf 104462731952136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16846266603) (lf 107215269134364)) (node (node (lf 12550627475) (lf 9371783751342576058408) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 792723698129174564) (lf 855786745484361882) (lf 855786745484361882)) (lf 8121147495) (lf 113254932381720)) (node (node (lf 31338833174537) (lf 9297978763947629002798) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 15838576696) (lf 6912811079) (lf 6912811079)) (lf 3244303) (lf 1135007169977434136))) (node (node (node (lf 2483101701) (lf 1135006070465789980) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221931) (lf 9372080998813587701818) (lf 131403519221931) (lf 131403519221931)) (lf 1892547) (lf 3457393)) (node (node (lf 11745353871) (lf 9371756724247253647390) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 6494019602851450667020) (lf 134702322458773) (lf 134702322458773)) (lf 16980484269) (lf 878307491996762156)) (node (node (lf 4362330137) (lf 783720898799976492) (lf 4362330137) (lf 4362330137)) (node (lf 34638576148527) (lf 96768163708966) (lf 34638576148527) (lf 34638576148527)) (lf 16980598971) (lf 1134993975837704216)) (node (node (lf 128104984289447) (lf 927837188803641390) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925323) (lf 127556503011396) (lf 1925323) (lf 1925323)) (lf 3178789) (lf 8053653528))) (node (node (node (lf 1006706695) (lf 105557948629020) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 138546787287112) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6778560549) (lf 3416479)) (node (node (lf 11812307080) (lf 9371810767442782191646) (lf 11812307080) (lf 11812307080)) (node (lf 12752183462) (lf 93468018163726) (lf 12752183462) (lf 12752183462)) (lf 7449976937) (lf 878307492936286266)) (node (node (lf 99517145063557) (lf 9371783753541599313964) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691307167) (lf 855777391849963562) (lf 106115691307167) (lf 106115691307167)) (lf 2089087) (lf 864785690750451736)) (node (node (lf 102816082649227) (lf 864790089333997620) (lf 102816082649227) (lf 102816082649227)) (lf 100948774286038799349235726) (lf 3359031) (lf 810734797835190300))) (node (node (node (lf 1006739467) (lf 138546787287068) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 15972810835) (lf 12953460911) (lf 12953460911)) (lf 16040911015) (lf 105557411520536)) (node (node (lf 2080579607) (lf 7600833269868454576168) (lf 2080579607) (lf 2080579607)) (node (lf 66524279119897) (lf 9932767252) (lf 66524279119897) (lf 66524279119897)) (lf 16443662515) (lf 113262784872526)) (node (node (lf 127005875314855) (lf 1135001672419541036) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592313) (lf 11811815472) (lf 4362592313) (lf 4362592313)) (lf 3293443) (lf 1144009971319816216)) (node (node (lf 59926403915789) (lf 7084387493895012302902) (lf 59926403915789) (lf 59926403915789)) (lf 974919) (lf 3342661) (lf 927833887449874460)))) (node (node (node (node (lf 1335429) (lf 927837185984806940) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 7600923351756606799930) (lf 34637904994319) (lf 34637904994319)) (lf 778271) (lf 3440987)) (node (node (lf 1155205) (lf 774706005379743774) (lf 1155205) (lf 1155205)) (node (lf 31339638579237) (lf 129751499767816) (lf 31339638579237) (lf 31339638579237)) (lf 16040943819) (lf 10939432988)) (node (node (lf 10478164980977407000588) (lf 9371810772940340330536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126002723126591642) (lf 97867541135396) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1693419988264583272) (lf 139646432673816)) (node (node (lf 26940786647049) (lf 9297996778346138517550) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 127550328799288) (lf 57729796874311) (lf 57729796874311)) (lf 3424537) (lf 927843783054671896))) (node (node (node (lf 4630683653) (lf 100060390408220) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 1135012667535720512) (lf 105015240155279) (lf 105015240155279)) (lf 1925283) (lf 3252619)) (node (node (lf 96217938911367) (lf 9297978755151535980574) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 8560081960708442816524) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8523735119) (lf 1135014320159031342)) (node (node (lf 319523) (lf 7084360466799689891884) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 855775192826708006) (lf 69823216705583) (lf 69823216705583)) (lf 16846315707) (lf 837761893560287256)) (node (node (lf 128104447385737) (lf 1135002771931463726) (lf 128104447385737) (lf 128104447385737)) (node (lf 13624713357) (lf 15838576720) (lf 13624713357) (lf 13624713357)) (lf 3326245) (lf 113257751363608))) (node (node (node (lf 11208302727) (lf 1135012667535654940) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 113257751412814) (lf 3288719405) (lf 3288719405)) (lf 15638241445) (lf 3539325)) (node (node (lf 12013756563) (lf 927828390294700062) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 129751902421006) (lf 66524279136309) (lf 66524279136309)) (lf 7449944113) (lf 1135014320964337722)) (node (node (lf 8412490009117514285188) (lf 864785694508711980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 127554758180906) (lf 140200551866551) (lf 140200551866551)) (lf 14093884494345342271550) (lf 94566053412888)) (node (node (lf 8633913990596238000266) (lf 9298023803242437673012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 130855776895118) (lf 3359035) (lf 86866250678300))) (node (node (node (lf 9597722763) (lf 1144052852273938460) (lf 9597722763) (lf 9597722763)) (node (lf 12953460905) (lf 81372987424776) (lf 12953460905) (lf 12953460905)) (lf 8121032745) (lf 13086818328)) (node (node (lf 3825410071) (lf 7084333443002902364200) (lf 3825410071) (lf 3825410071)) (node (lf 66524279021593) (lf 134150351650836) (lf 66524279021593) (lf 66524279021593)) (lf 68727597867061) (lf 139651063988308)) (node (node (lf 8486322024707362447522) (lf 9372080991117006307372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575601) (lf 134152230699056) (lf 12953575601) (lf 12953575601)) (lf 3178761) (lf 98960878764056)) (node (node (lf 95119232770189) (lf 9371783759039157452854) (lf 95119232770189) (lf 95119232770189)) (lf 778333) (lf 3244363) (lf 783720896249823260)))) (node (node (node (node (lf 1597575) (lf 1144009971319816220) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 9371810782835944980538) (lf 34637770711055) (lf 34637770711055)) (lf 106994141370981130044981282) (lf 3162467)) (node (node (lf 9961448981879698046982) (lf 783713201413275678) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412517) (lf 78074720927756) (lf 64324987412517) (lf 64324987412517)) (lf 1941613) (lf 139651063988252)) (node (node (lf 105014032031887) (lf 927833890268758056) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 107763145932836) (lf 35738356244511) (lf 35738356244511)) (lf 1693419988130267192) (lf 810734797835190296)) (node (node (lf 57727112224777) (lf 864786794020339758) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1099005860212703288) (lf 57729259970569) (lf 57729259970569)) (lf 3440925) (lf 1144016568389681176))) (node (node (node (lf 11074084997) (lf 1144014369366392860) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 9298086860234290741312) (lf 131403384971431) (lf 131403384971431)) (lf 1876069) (lf 3449251)) (node (node (lf 11879440525) (lf 837756400163045406) (lf 11879440525) (lf 11879440525)) (node (lf 31339772796967) (lf 107761535320076) (lf 31339772796967) (lf 31339772796967)) (lf 140203773485231) (lf 1135006073083625524)) (node (node (lf 1368227) (lf 819749698234925100) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 11140726822) (lf 69823216672799) (lf 69823216672799)) (lf 1711436586065756268) (lf 92364614205464)) (node (node (lf 1044928033423917192) (lf 7084369478396991160372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13557596300) (lf 134155988795496) (lf 13557596300) (lf 13557596300)) (lf 3309863) (lf 138546787287064))) (node (node (node (lf 40133852209157) (lf 8053653532) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288703017) (lf 138546787582036) (lf 3288703017) (lf 3288703017)) (lf 16443547845) (lf 3441023)) (node (node (lf 46731190542357) (lf 1134993975838441502) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 6494019607249497178132) (lf 31339772715033) (lf 31339772715033)) (lf 7315529777) (lf 105564055699520)) (node (node (lf 30239724216359) (lf 94563637723180) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015642808479) (lf 8781505956480817807402) (lf 105015642808479) (lf 105015642808479)) (lf 17114718399) (lf 819750793317302296)) (node (node (lf 26941055131661) (lf 1135006070465953844) (lf 26941055131661) (lf 26941055131661)) (lf 696403) (lf 3375425) (lf 1134993975837704220))) (node (node (node (lf 10403045515) (lf 756691603649003550) (lf 10403045515) (lf 10403045515)) (node (lf 63225878470707) (lf 8560027915313891016712) (lf 63225878470707) (lf 63225878470707)) (lf 15638249700) (lf 13087211544)) (node (node (lf 10330428896601853558792) (lf 810740299956912168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 8781695095570539806740) (lf 34638576115755) (lf 34638576115755)) (lf 112434676543674628493180980) (lf 92361661317144)) (node (node (lf 1384489) (lf 810743595270570030) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 11945836594) (lf 1614019) (lf 1614019)) (lf 3293449) (lf 1135006070465789976)) (node (node (lf 130304007577765) (lf 864791192066850870) (lf 130304007577765) (lf 130304007577765)) (lf 1007691) (lf 3490127) (lf 864785690750451740)))) (node (node (node (node (lf 1597587) (lf 98960878764060) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1135009369000935482) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1876163) (lf 3285391)) (node (node (lf 13892706443) (lf 7084360459103108497438) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 90169349013516) (lf 64325255864341) (lf 64325255864341)) (lf 15906726061) (lf 107212987891742)) (node (node (lf 12751986830) (lf 1144006672785539112) (lf 12751986830) (lf 12751986830)) (node (lf 69823350956087) (lf 130852890460196) (lf 69823350956087) (lf 69823350956087)) (lf 8523833403) (lf 86866250678296)) (node (node (lf 57728185999369) (lf 95665565270062) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 129755123646526) (lf 1663051) (lf 1663051)) (lf 3440927) (lf 105561169854488))) (node (node (node (lf 13221601413) (lf 102260219002908) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1144019866924777536) (lf 131403384938639) (lf 131403384938639)) (lf 7047258149) (lf 3187075)) (node (node (lf 9530605704) (lf 7600923336363444011038) (lf 9530605704) (lf 9530605704)) (node (lf 105015642841255) (lf 130851279847436) (lf 105015642841255) (lf 105015642841255)) (lf 1144045712696983726) (lf 107214598209590)) (node (node (lf 88255274378863047984037892) (lf 7600896322462261133356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691405471) (lf 96768432144426) (lf 106115691405471) (lf 106115691405471)) (lf 1711436585663037532) (lf 783720896249823256)) (node (node (lf 32438747504683) (lf 9371765743541136310324) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806735) (lf 8781695118660283990078) (lf 61028331806735) (lf 61028331806735)) (lf 3178801) (lf 1144052852273938456))) (node (node (node (lf 9740205152082650513412) (lf 113257751363612) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524526761) (lf 90165523972132) (lf 97318524526761) (lf 97318524526761)) (lf 7047274535) (lf 13086457880)) (node (node (lf 10000416900) (lf 6715389554328785485864) (lf 10000416900) (lf 10000416900)) (node (lf 35737953542169) (lf 9932570644) (lf 35737953542169) (lf 35737953542169)) (lf 1657385143260282928) (lf 1144021520621748288)) (node (node (lf 88859811120685952352403462) (lf 927836086876094508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9371810785588751548590) (lf 1071953475719856176) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 2089153) (lf 927837185984806936)) (node (node (lf 59926403964941) (lf 1144013269855010868) (lf 59926403964941) (lf 59926403964941)) (lf 12544200348022960848916) (lf 3547567) (lf 819747494782369820))) (node (node (node (lf 1155085) (lf 9371702681051725103134) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 96766150443016) (lf 133602945179827) (lf 133602945179827)) (lf 15638233256) (lf 98966985670684)) (node (node (lf 3959676955) (lf 9371765736944066543656) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276699) (lf 8560036937906308562980) (lf 105015911276699) (lf 105015911276699)) (lf 134706416615604) (lf 100059182235672)) (node (node (lf 57727112241189) (lf 7084369475098456277038) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 12751192120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3244301) (lf 100060390408216)) (node (node (lf 8707655931444491223180) (lf 927841584434233398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1663131) (lf 3473749) (lf 94566053412892))))) (node (node (node (node (node (lf 1106053) (lf 837765192095219740) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 1144014369366933558) (lf 26941189349415) (lf 26941189349415)) (lf 8389369885) (lf 3490135)) (node (node (lf 1206988891270258692) (lf 774706002158518302) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8929061900174174208146) (lf 107761266884616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15906726091) (lf 10939334684)) (node (node (lf 12550627467) (lf 864783492264230952) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 96768029491236) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8121147447) (lf 5637373976)) (node (node (lf 57728185999399) (lf 9371765740242601426990) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 15972810808) (lf 44535120453701) (lf 44535120453701)) (lf 3293455) (lf 1144014369366392856))) (node (node (node (lf 4630585349) (lf 1144013269854748700) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155303) (lf 927847081589669952) (lf 105015240155303) (lf 105015240155303)) (lf 1892515) (lf 3482023)) (node (node (lf 13892837519) (lf 7084369466302363254814) (lf 13892837519) (lf 13892837519)) (node (lf 99517749035156) (lf 93467883945996) (lf 99517749035156) (lf 99517749035156)) (lf 1135037413930598572) (lf 94566053412899)) (node (node (lf 4362313753) (lf 783720901215895596) (lf 4362313753) (lf 4362313753)) (node (lf 34638576148511) (lf 8560081975002093977638) (lf 34638576148511) (lf 34638576148511)) (lf 17114816755) (lf 1144001175226662936)) (node (node (lf 128104447402121) (lf 9298086850338686091310) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 129755526299716) (lf 1663115) (lf 1663115)) (lf 3195173) (lf 138546787188760))) (node (node (node (lf 2617319431) (lf 927847081589604380) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 139646433132616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15906709733) (lf 3441021)) (node (node (lf 3422724115) (lf 86867056328734) (lf 3422724115) (lf 3422724115)) (node (lf 104465887019174) (lf 9529917454) (lf 104465887019174) (lf 104465887019174)) (lf 7449976913) (lf 927848738104918074)) (node (node (lf 99517413499013) (lf 864785691287486508) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117023) (lf 104465013653546) (lf 140200686117023) (lf 140200686117023)) (lf 14093884496544902529118) (lf 94562832187416)) (node (node (lf 6862972516324592599178) (lf 7600923348458071916596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 100949364644900102929432590) (lf 3424567) (lf 819741997224149020))) (node (node (node (lf 2885787659) (lf 139646433132572) (lf 2885787659) (lf 2885787659)) (node (lf 106114751766697) (lf 76974940848136) (lf 106114751766697) (lf 106114751766697)) (lf 1908841) (lf 105564055535640)) (node (node (lf 3691192343) (lf 774711500521963560) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 127553281785876) (lf 35737953443865) (lf 35737953443865)) (lf 137455330025650) (lf 1135020368882270286)) (node (node (lf 127004935774343) (lf 1144008871808499756) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592305) (lf 127555160834096) (lf 4362592305) (lf 4362592305)) (lf 3482023) (lf 819754091852234776)) (node (node (lf 97318390292645) (lf 837769591886659638) (lf 97318390292645) (lf 97318390292645)) (lf 581655) (lf 3424585) (lf 92367030124572)))) (node (node (node (node (lf 1597573) (lf 95663149137948) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 864793388674187322) (lf 25841409253391) (lf 25841409253391)) (lf 843877) (lf 3490139)) (node (node (lf 1417357) (lf 9297933719155262193694) (lf 1417357) (lf 1417357)) (node (lf 31339638579221) (lf 130851011411976) (lf 31339638579221) (lf 31339638579221)) (lf 16040943787) (lf 13086916636)) (node (node (lf 1302559) (lf 92364614467624) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 11006312484) (lf 1564735) (lf 1564735)) (lf 1693419988264583224) (lf 756691601501437976)) (node (node (lf 57727649128485) (lf 864786790799114286) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 130849266335800) (lf 57729259986953) (lf 57729259986953)) (lf 3490073) (lf 102260219002904))) (node (node (node (lf 4630814725) (lf 100061195714588) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 1144019866924679232) (lf 131404458762415) (lf 131404458762415)) (lf 1990851) (lf 3375481)) (node (node (lf 113811198828687) (lf 9371765731446508404766) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098977826827436180) (lf 8707655913298387664908) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8523735087) (lf 837768497676632116)) (node (node (lf 352291) (lf 810742498980167724) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 1044926379994841126) (lf 69823216705567) (lf 69823216705567)) (lf 16846250171) (lf 864783491727163416)) (node (node (lf 128104984289417) (lf 1144009971320422446) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906463885) (lf 15972810832) (lf 15906463885) (lf 15906463885)) (lf 3162407) (lf 1135020364117164056))) (node (node (node (lf 11208351879) (lf 1144019866924613660) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 1144027563506171982) (lf 35737416622121) (lf 35737416622121)) (lf 16443613413) (lf 3359103)) (node (node (lf 97866870849683) (lf 86869472346142) (lf 97866870849683) (lf 97866870849683)) (node (lf 35737953558569) (lf 130851414065166) (lf 35737953558569) (lf 35737953558569)) (lf 7449747505) (lf 1144021520219095098)) (node (node (lf 8412526037914533249156) (lf 9298023798844391161900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911243935) (lf 129753781469226) (lf 105015911243935) (lf 105015911243935)) (lf 115457101795695841518534718) (lf 1135001672419213336)) (node (node (lf 8633913991695749628042) (lf 9371810779537410097204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15973605518) (lf 3391803) (lf 927828389891653660))) (node (node (node (lf 10403029131) (lf 6346436652957855711262) (lf 10403029131) (lf 10403029131)) (node (lf 864788446912544936) (lf 666607517010395144) (lf 864788446912544936) (lf 864788446912544936)) (lf 7047028777) (lf 113262784528408)) (node (node (lf 1677893641) (lf 783718698971414568) (lf 1677893641) (lf 1677893641)) (node (lf 94298575369917379513745432) (lf 8781505944386189901844) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 66528305913909) (lf 139651063988344)) (node (node (lf 8486285992611741450374) (lf 6715425586424339398702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953567408) (lf 8560145030894435418160) (lf 12953567408) (lf 12953567408)) (lf 3211529) (lf 927840484519739416)) (node (node (lf 130303739125925) (lf 864791188845625398) (lf 130303739125925) (lf 130303739125925)) (lf 761931) (lf 3359055) (lf 810742494416699420)))) (node (node (node (node (lf 1204363) (lf 819754091852234780) (lf 1204363) (lf 1204363)) (node (lf 61027123585063) (lf 102260219117626) (lf 61027123585063) (lf 61027123585063)) (lf 1892581) (lf 3228003)) (node (node (lf 9961593105863866925062) (lf 783713202218582046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987412501) (lf 81373255860236) (lf 64324987412501) (lf 64324987412501)) (lf 8389500973) (lf 878307491057238046)) (node (node (lf 10671571086) (lf 92367030485032) (lf 10671571086) (lf 10671571086)) (node (lf 69823350956091) (lf 11006509092) (lf 69823350956091) (lf 69823350956091)) (lf 2056315) (lf 819741997224149016)) (node (node (lf 31339370061833) (lf 9298023799943902789678) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 107764890763326) (lf 57729796874249) (lf 57729796874249)) (lf 3490077) (lf 105557948629016))) (node (node (node (lf 13221568645) (lf 864793387331960860) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 9371873836529263165504) (lf 105015105904783) (lf 105015105904783)) (lf 7315726437) (lf 3473785)) (node (node (lf 11879440521) (lf 9297996769550045495326) (lf 11879440521) (lf 11879440521)) (node (lf 34638441930791) (lf 9395896332) (lf 34638441930791) (lf 34638441930791)) (lf 140203773452463) (lf 1144013272338382900)) (node (node (lf 1400995) (lf 9297978762848117375020) (lf 1400995) (lf 1400995)) (node (lf 69823216607263) (lf 127554489745446) (lf 69823216607263) (lf 69823216607263)) (lf 1711436586065756252) (lf 92367030124568)) (node (node (lf 1044931881915957384) (lf 819754093865517108) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15839346828) (lf 130857722298476) (lf 15839346828) (lf 15839346828)) (lf 3162411) (lf 139646433132568))) (node (node (node (lf 40134926082057) (lf 138546787188764) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477613) (lf 139646433427540) (lf 4362477613) (lf 4362477613)) (lf 16443547813) (lf 3473791)) (node (node (lf 46732801155093) (lf 1144001175227400222) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136297) (lf 93468420816916) (lf 66524279136297) (lf 66524279136297)) (lf 7047094321) (lf 107215269298240)) (node (node (lf 88859811120685952419553314) (lf 94566053642284) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833775) (lf 11811618864) (lf 140200551833775) (lf 140200551833775)) (lf 140204511707326) (lf 837765192095219736)) (node (node (lf 59926672416811) (lf 927840487338524724) (lf 59926672416811) (lf 59926672416811)) (lf 942163) (lf 3408193) (lf 1144001175226662940))) (node (node (node (lf 11476787339) (lf 756691604454309918) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 91268592222216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 128108541542568) (lf 138551552344088)) (node (node (lf 1269787) (lf 7084369471799921393704) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 6494001601647080685604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 138554908754148) (lf 94560953008152)) (node (node (lf 26940786663461) (lf 810743598491795502) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 104465550524466) (lf 1663171) (lf 1663171)) (lf 3326217) (lf 1144013269854748696)) (node (node (lf 130303739076749) (lf 9298023804341949300790) (lf 130303739076749) (lf 130303739076749)) (lf 1007643) (lf 3375445) (lf 94562832187420)))) (node (node (node (node (lf 7158066364012550996100) (lf 927840484519739420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 1144016568389894202) (lf 97318524510375) (lf 97318524510375)) (lf 1876131) (lf 3375473)) (node (node (lf 10671480967) (lf 810734799982854174) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 7231862344203410636812) (lf 64324987297813) (lf 64324987297813)) (lf 16980484325) (lf 1135014319085289502)) (node (node (lf 104464276209806) (lf 9372080988917983051816) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356146207) (lf 134151425392676) (lf 35738356146207) (lf 35738356146207)) (lf 17114833147) (lf 927828389891653656)) (node (node (lf 97318121824421) (lf 1135002771931070510) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 130854635290686) (lf 7181295691) (lf 7181295691)) (lf 3473695) (lf 1135012667535654936))) (node (node (node (lf 11074183301) (lf 102262634922012) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 1135012667536113728) (lf 131404458745999) (lf 131404458745999)) (lf 7315693637) (lf 3219847)) (node (node (lf 96766553849992) (lf 864777995511398430) (lf 96766553849992) (lf 96766553849992)) (node (lf 104465887019174) (lf 134149814779916) (lf 104465887019174) (lf 104465887019174)) (lf 1076488969238724782) (lf 1135014320695902262)) (node (node (lf 88255274414891845003001860) (lf 837764094328520748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117051) (lf 8707655929791062081578) (lf 140200686117051) (lf 140200686117051)) (lf 16980599021) (lf 810742494416699416)) (node (node (lf 90068884478223274941366282) (lf 7084387492795500675124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 9003074065242245660740) (lf 43435743043599) (lf 43435743043599)) (lf 3211569) (lf 756691601501437980))) (node (node (node (lf 11342520455) (lf 1135020364117164060) (lf 11342520455) (lf 11342520455)) (node (lf 106114751783085) (lf 679992) (lf 106114751783085) (lf 106114751783085)) (lf 7449927719) (lf 107212987154456)) (node (node (lf 12080816274) (lf 6862963506918730334248) (lf 12080816274) (lf 12080816274)) (node (lf 66524816023605) (lf 1098959680723943444) (lf 66524816023605) (lf 66524816023605)) (lf 1657385142991847472) (lf 138551552344136)) (node (node (lf 100617059377319) (lf 9298086849239174463532) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588751483038) (lf 1098975073886732336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2072769) (lf 95663149137944)) (node (node (lf 26941055082509) (lf 1135006070466347060) (lf 26941055082509) (lf 26941055082509)) (lf 12544308438262509879316) (lf 3195205) (lf 837761893560287260))) (node (node (node (lf 24740957888517) (lf 6420241643651337650206) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816485367955) (lf 97865662087176) (lf 102816485367955) (lf 102816485367955)) (lf 7315742795) (lf 102265520603164)) (node (node (lf 10671579283) (lf 7084387486198430908456) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 6494019616045590200356) (lf 105015911211163) (lf 105015911211163)) (lf 138554908639412) (lf 102258473926680)) (node (node (lf 31339370061863) (lf 7600878309163263246382) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910645915652) (lf 13153894456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 3326221) (lf 927841584031383576)) (node (node (lf 1062946280693907596) (lf 100063611879478) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 2056347) (lf 3490133) (lf 1135001672419213340))))) (node (node (node (node (node (lf 1138821) (lf 864786790262095900) (lf 1138821) (lf 1138821)) (node (lf 34637904994343) (lf 9372080996614564446262) (lf 34637904994343) (lf 34637904994343)) (lf 778319) (lf 3359067)) (node (node (lf 1155211) (lf 7600833264370896437278) (lf 1155211) (lf 1155211)) (node (lf 8929061901273685835922) (lf 9127460872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15906726059) (lf 13086818332)) (node (node (lf 837756402512576650) (lf 7600923341861002149928) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 8560081973902582349860) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8523800631) (lf 8053293080)) (node (node (lf 57727112241161) (lf 7084387489496965791790) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 16375513144) (lf 57729259987013) (lf 57729259987013)) (lf 3375385) (lf 864793387331960856))) (node (node (node (lf 2483134469) (lf 837769590141796380) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 105558754000960) (lf 97318524477583) (lf 97318524477583)) (lf 1990891) (lf 3506545)) (node (node (lf 13892968591) (lf 819741999237611550) (lf 13892968591) (lf 13892968591)) (node (lf 134152566751396) (lf 8707628891700623392780) (lf 134152566751396) (lf 134152566751396)) (lf 1957999) (lf 810743601377476654)) (node (node (lf 158333969612824) (lf 9297942734051098345516) (lf 158333969612824) (lf 158333969612824)) (node (lf 69823216705591) (lf 8707655927592038826022) (lf 69823216705591) (lf 69823216705591)) (lf 17114816747) (lf 774711497837576216)) (node (node (lf 97318121808009) (lf 95665565368366) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 130855037943876) (lf 13893197963) (lf 13893197963)) (lf 3227941) (lf 139646433034264))) (node (node (node (lf 2617368583) (lf 105558753935388) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 138546787582024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16443580645) (lf 3473789)) (node (node (lf 10403094675) (lf 86869472247838) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 107761669537806) (lf 35737953558581) (lf 35737953558581)) (lf 7449976881) (lf 107214866645050)) (node (node (lf 6641602578041397330052) (lf 7600923344060025405484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309487) (lf 107763548586026) (lf 105015911309487) (lf 105015911309487)) (lf 14093884496544902398014) (lf 927836086473162776)) (node (node (lf 8633913991695816810658) (lf 864790090139303988) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 15973605578) (lf 3522871) (lf 837756396002066460))) (node (node (node (lf 2885804043) (lf 138546787581980) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 7231754255613330292744) (lf 11879686313) (lf 11879686313)) (lf 7047258185) (lf 105557613084696)) (node (node (lf 3691241495) (lf 774711502937882664) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023593) (lf 129752305074196) (lf 66524816023593) (lf 66524816023593)) (lf 2007157) (lf 13087211604)) (node (node (lf 127005875364007) (lf 1135001672419835948) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 129754184122416) (lf 4362543153) (lf 4362543153)) (lf 3514795) (lf 837768490630152216)) (node (node (lf 97318390292621) (lf 837769594302578742) (lf 97318390292621) (lf 97318390292621)) (lf 974871) (lf 3457353) (lf 1134999473395925020)))) (node (node (node (node (lf 1138823) (lf 95665565057052) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 864793391090106426) (lf 61026049810471) (lf 61026049810471)) (lf 876647) (lf 3318163)) (node (node (lf 1171471) (lf 9371720695450234617886) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 134149546344456) (lf 64325255864371) (lf 64325255864371)) (lf 16846250155) (lf 13087211548)) (node (node (lf 4228112399) (lf 92367030386728) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244535) (lf 1044925280483213348) (lf 35738356244535) (lf 35738356244535)) (lf 13872496543863466164280) (lf 774706000279355416)) (node (node (lf 31338833158153) (lf 7600923345159537033262) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 134148203872312) (lf 57729796874309) (lf 57729796874309)) (lf 3522841) (lf 102262634922008))) (node (node (node (lf 9463472261) (lf 100063611633692) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 927847081992372288) (lf 131403519221903) (lf 131403519221903)) (lf 1990819) (lf 3408249)) (node (node (lf 7600842271574514024582) (lf 7084387480700872769566) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134152566636692) (lf 9395699724) (lf 134152566636692) (lf 134152566636692)) (lf 7449731119) (lf 864790095440904244)) (node (node (lf 417827) (lf 7084369473998944649260) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 1071947978161717286) (lf 34638307647519) (lf 34638307647519)) (lf 2072701) (lf 92363808899096)) (node (node (lf 792726454291169416) (lf 9372080992216517935150) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15906414733) (lf 129757942218856) (lf 15906414733) (lf 15906414733)) (lf 3211559) (lf 1144027563506122776))) (node (node (node (lf 91268995678343) (lf 113254932742172) (lf 91268995678343) (lf 91268995678343)) (node (lf 3288719401) (lf 1135020364117508174) (lf 3288719401) (lf 3288719401)) (lf 15906676933) (lf 3383707)) (node (node (lf 1220629) (lf 1134993975838146590) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 90169885884436) (lf 35737953558553) (lf 35737953558553)) (lf 7315726417) (lf 107215269199936)) (node (node (lf 8412526040113556504708) (lf 9371810775139363586092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 130853293113386) (lf 140200551866543) (lf 140200551866543)) (lf 17114816751) (lf 1144008871808172056)) (node (node (lf 1417261) (lf 98961684234292) (lf 1417261) (lf 1417261)) (lf 130855776895118) (lf 3522875) (lf 86867055984668))) (node (node (node (lf 11476770955) (lf 6862945487022662680606) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 90169080578056) (lf 1466419) (lf 1466419)) (lf 66527500509225) (lf 13086916632)) (node (node (lf 3825410069) (lf 783718702192640040) (lf 3825410069) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 1044916484390387732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 68727329300565) (lf 1144052856904466556)) (node (node (lf 8486322021408760414342) (lf 6862999539014284247086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 1071953475720052784) (lf 565315) (lf 565315)) (lf 3227913) (lf 98961684070424)) (node (node (lf 130303739125901) (lf 7600923349557583544374) (lf 130303739125901) (lf 130303739125901)) (lf 1007709) (lf 3440975) (lf 819749693805658140)))) (node (node (node (node (lf 1597579) (lf 837768490630152220) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 927843783457488954) (lf 61026049777679) (lf 61026049777679)) (lf 1925349) (lf 3211625)) (node (node (lf 10671480971) (lf 783713204634501150) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 6272631652368769122316) (lf 31339638464533) (lf 31339638464533)) (lf 16980484331) (lf 927848736225869854)) (node (node (lf 12751986842) (lf 1144006672785244200) (lf 12751986842) (lf 12751986842)) (node (lf 35738356211759) (lf 127554355527716) (lf 35738356211759) (lf 35738356211759)) (lf 8523849851) (lf 837756396002066456)) (node (node (lf 57728186064937) (lf 9371810776238875213870) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532530700077023300) (lf 12751339582) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3522845) (lf 927847081589604376))) (node (node (node (lf 10000375941) (lf 102259413696540) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746027) (lf 105561170018368) (lf 131404458746027) (lf 131404458746027)) (lf 7852597349) (lf 3506553)) (node (node (lf 11879424137) (lf 9371783745845017919518) (lf 11879424137) (lf 11879424137)) (node (lf 93696104730989123407855638) (lf 127552744914956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 140203773255855) (lf 878307492667850806)) (node (node (lf 1466531) (lf 9371765739143089799212) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 129753513033766) (lf 106115691405495) (lf 106115691405495)) (lf 1711436586065690716) (lf 1134999473395925016)) (node (node (lf 1044931881915941000) (lf 819754096281436212) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15839297676) (lf 134156257230956) (lf 15839297676) (lf 15839297676)) (lf 3195179) (lf 138546787581976))) (node (node (node (lf 9740061028098481635332) (lf 139646433034268) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362477609) (lf 1144052852273938516) (lf 4362477609) (lf 4362477609)) (lf 15369543845) (lf 3506559)) (node (node (lf 46732801187861) (lf 9372080983420424912926) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 96766955749396) (lf 66524279136281) (lf 66524279136281)) (lf 1657385143260479568) (lf 107215269593152)) (node (node (lf 88859811084653856798556166) (lf 1135001672419442732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833759) (lf 1044931877552980016) (lf 140200551833759) (lf 140200551833759)) (lf 2089213) (lf 864786790262095896)) (node (node (lf 24741897609229) (lf 9298086853637220974644) (lf 24741897609229) (lf 24741897609229)) (lf 64327135043605) (lf 3440961) (lf 774711497837576220))) (node (node (node (lf 11476885643) (lf 756691606870229022) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 8560036922513145774088) (lf 102816619602099) (lf 102816619602099)) (lf 128108541542568) (lf 139651063988248)) (node (node (lf 2080612379) (lf 819747496795750440) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957843482) (lf 747687701855387684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1135041812513980596) (lf 95660598853656)) (node (node (lf 31338833174565) (lf 9297969756748374245422) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 129754318340146) (lf 1613893) (lf 1613893)) (lf 3178765) (lf 837769590141796376)) (node (node (lf 792728653582860428) (lf 9371810780636921724982) (lf 792728653582860428) (lf 792728653582860428)) (lf 104576584825608356753915930) (lf 3391829) (lf 927836086473162780)))) (node (node (node (node (lf 872488965) (lf 98961684070428) (lf 872488965) (lf 872488965)) (node (lf 105015240155307) (lf 1135009369001230394) (lf 105015240155307) (lf 105015240155307)) (lf 1925351) (lf 3408241)) (node (node (lf 11745222791) (lf 810734802398773278) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 8707601870102859120652) (lf 99517816152213) (lf 99517816152213)) (lf 139104127590573) (lf 1144021518340046878)) (node (node (lf 2080612377) (lf 7084333445201925619756) (lf 2080612377) (lf 2080612377)) (node (lf 69823350956079) (lf 93469628776486) (lf 69823350956079) (lf 69823350956079)) (lf 16980599027) (lf 86867055984664)) (node (node (lf 128104447402149) (lf 1144009971320029230) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328513094792527882) (lf 134153170223166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3490079) (lf 1144019866924613656))) (node (node (node (lf 13221666949) (lf 1135009369000722460) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 1144019866925072448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7852564549) (lf 3375485)) (node (node (lf 11812323468) (lf 864777997927317534) (lf 11812323468) (lf 11812323468)) (node (lf 12752183474) (lf 90169483231246) (lf 12752183474) (lf 12752183474)) (lf 1144045712696787118) (lf 1144021519950659638)) (node (node (lf 99517413531813) (lf 837764096744439852) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372719) (lf 8781442906086034505770) (lf 106115691372719) (lf 106115691372719)) (lf 16980549869) (lf 819749693805658136)) (node (node (lf 102816082665643) (lf 9297996781644673400884) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197556239) (lf 1071984262045827152) (lf 61028197556239) (lf 61028197556239)) (lf 3162419) (lf 774706000279355420))) (node (node (node (lf 11342520453) (lf 1144027563506122780) (lf 11342520453) (lf 11342520453)) (node (lf 11879702701) (lf 127550328823864) (lf 11879702701) (lf 11879702701)) (lf 16040927463) (lf 107214597963800)) (node (node (lf 98966046916740) (lf 7084324435803647606824) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339638497305) (lf 104463537258516) (lf 31339638497305) (lf 31339638497305)) (lf 1657384043480219696) (lf 139651063988296)) (node (node (lf 96218610196615) (lf 9371873825534146887724) (lf 96218610196615) (lf 96218610196615)) (node (lf 9371806279240076607646) (lf 104465416306736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17047716032) (lf 95665565057048)) (node (node (lf 59926672416805) (lf 1144013269855305780) (lf 59926672416805) (lf 59926672416805)) (lf 12544308434414017740820) (lf 3227973) (lf 864783491727163420))) (node (node (node (lf 9887652997285959254020) (lf 6715389548831227346974) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602810945683) (lf 9127264264) (lf 133602810945683) (lf 133602810945683)) (lf 7181262891) (lf 107214866432028)) (node (node (lf 10671579275) (lf 837761897721184296) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 93469494558756) (lf 138001528610987) (lf 138001528610987)) (lf 8121147507) (lf 105557411463192)) (node (node (lf 26940786663433) (lf 819750795330633774) (lf 26940786663433) (lf 26940786663433)) (node (lf 125357547602052) (lf 655416) (lf 125357547602052) (lf 125357547602052)) (lf 3162383) (lf 100061195714584)) (node (node (lf 1062944631225090188) (lf 1135007169977679926) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16778870938) (lf 3539285) (lf 1144008871808172060))))))
set_option maxRecDepth 524288 in
private def p20057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25343a182eb128a01544a480d311c232042fb83e70c8616240794c8189d22384436850e812f025c04e801c91c310144704c7d87420ec263bc5010a2e10142758bbb0a6931be317850a85b3155c16c4c5b8aca0da20a4c13102910b6662d82d90e4e31bc63b81250e961d3c28084090a360c5463e4c7f824a1d3a63ec2570a8e31ee2e983688a43095c1b4451f8a42147c2184c7987fa15022f2c6330bc9165e2ed859698ef04943a04c75824a1d2a326c5110c5a193c204864d0a8d306628d8409064e141c2a345cd98321732624c51b064e312262dc2d912721c9c4a5874305d611ac62d8557129d316e4a584090a361404288862d0c9e19342a3832d18b6220a639c2d518e314142884c5b8a3610242a38545061a0cac255811b18b6247a636c08b00390f6e1e983da85b30b640908c6c98df0b9c172874a98db0b6408f874298d70e041cc46218c6218cc31045fd82620a9a2b1c2a70bfa0aa2001c0030c1e158a634c3a507fd24b61e980cf07b917f601e814a85b30b6444181250e1d17b630885fc8b87193c2f642d98b8604043938c6905ce0b3416c8933125a0d2461a4c698b8631a43934c358a4630d2634c1250e961d142378bc7183e1cfc2828101061a0d441a6874f0e761024288862d0c9e19342a584b1022a02943a34c65881214046324c2d826a30b22e1c94b0e4e170c5e34c678662317a2e1c74305d60c341a88349069a253c497891f0a0203940a982b90b86193c316894508de1442632c4ad09ba152c631cc2b0c3918961e980d709da100c1ee46238c4a188a630c46b0a21317e0a982b898bb19542dcc6250b71316e056894697771434320cbbb0c81316620283d301a613a41ee8c5790da1432470c3d301a6238208ec101023931561d083fe91b3100446c4bbb8c8618ba46cc5170a020f4c27488d891d31464473c4eb0a69238e1e988e189d20f7246fc46909b9237604f80c091b70d2c61448d987ba17dc2fe86430c2218bc32886490a161514261853090db2f4c31747d789da1432393c7d710da1f5c46d8c1f11ba239c393812511be0d0408d88e10146029446c88e30ab623a423c84bf065612ac2348bba98a7190c2e64c278a2e309a628c64f0b85313e615862c8c03193c30083e88bb3176c2ec4c4d8caa17c631285f091b71f5c46d886d90da047c3934c4b880a2396274853491b71f5c46d8c4b11be310446e88e10e4e23941e980d3189a156c4744c4d91ce0b5c07285050812146c19385470c9a194c32786330c5a161c301851101e60e341f44c4b824a1c9a624c2710609311e1a88bc6988b11a42884c4388c211da0a4c44b0291310619d8bc68b8b18cc2e2458b8c66162a2e9c5d30c9930fe2938525086130f629483510aa930ee1d083b2896b111425244b3896612d42184c3984ee0c0a61bc5190a692dd61388b74986b09dc1834c3385920ada618c341022d03fe07f80970229171e2ed85c6985f30642fb4c2d890e0722615c64f0c9930a613b82be984f102428383330a8d059e0b382c4984b190c3204c238c8a30841ee45f98bf214d43198644984318cc2fc4c1f86922f1a60ec4090a2e305c2a38c1b8c82306632186508b3f18442cf45918c8616422e9c64f0ba5305e28b8534827700b409d4bdd80de08cc5ee4c1580b616b62d6863b0ad5304e24684ba9823111423a45a78b4e18ac2bd8082981f121c03781ef0395055615a845d02a930262308c08981b01dc1ff4be580de2f925fbc13717ed302e02683c8981301340b84c07888a301623081a308e9300e1138461034616c2600c067041a06f20aac12902ee08540aa4bff80ea2ffa1bec36f06f92ffe11081c88b4716842d14bfd875a0ffa06cc0c9006e03625fdc1e703952fe609b841f084e05c4008828697ef003c00a817108420a1a5fac48109492fce0828103003915e631e857897e3109c25d4bef82060c1a314c4510949186e24783fe8b1f0dbc21f83d706f915a62b4858e8bc3117c23a44f386de0df427985e10c3618a22d8c04d02d9168631d85ac8ac315842d844858c361682241c483090a0ffa5f6c37507fd16de31e85b697d30674098821d17da052c20a841717d12fb6002800702da107c0e445bf8b7e18ec2e44beb86e6010422b837e8b6b18ec2da4be982da003c0e44be7874a0ed22efc57b0c56177a5f2c21f03892f8e098804108ae052a5f0c62b0b4d2f7e2488079039518562b0861508252f7624681c897b704b4023820d02ad16663278598918f117c239472985ce0b44174872890e70b5417587788bcf011422d81568b1b138c22384f48acf01d424381cc8acb18c431985d688f711ec439846b118d0f9631a86370aca159c2f3858d07320f940794bd98c6a2f5e31285e697ab1c6c234872088f711b4234887688f311ec20a84788a5b0e841e4452b891a12f2244c4890971122e296852b08611226245848907fd2f4e32185f68be7159c2f94bd18a462f3e0df8308979b148c2a044c1891a073225fc4c1083e12fa5e5c59f0c22195a182c0f905e90c0e18283fd06052f262238472893f125c24e84308933126424f8430978f040408b4bc585ae14325e1c4c9098a2eba1f5c3d307d60f7254ecbc3153a27cc16489c897871e6c3c082c70ee12a7616d82cf136d01c6036807107fd29c6094813a94cf29c4013802314cd29c654e801f14e1) (ReplayFast.packedGroup 6 0x1e3c27587908c9f14043274d2588be11cc691c417097934861f883c08d5b04dc09a83030d59347e1f983c09a3b18246224d1b8a2e34662868c4f0a89345e20f8472812f343c04b811a8133026404f801c9a2b017c02e801c99d700e46754d1387f20ec2688c0a10791343e07e81169a1b141c15b40cd81fa0332624c50d0c8214ea2e6cc490b9a3062685c0fd07fd34260df83029a0f148c1834d05823e2332681c11f11a5038628280e09a03039407187c499ff1414280883299fb0d0c31bc0a30235144631b85108acf08042b381f6990314146404cfb823e227267cc0910b3b16740884cf7895632721c3c4ed070d33d62828ce099e707140e5823917c3149c2aa457b97c215ea678c5050a02281a5ddc4eb1775161e2c38cf319e22cea679c1d103ba2a92678c1d71551161e582858715fd319e0e881df169931960ec8b668b0f074c54d4569807a11540a7438d88d231921c3c3d3070e17d42ff8bd30c0215a431780f3071a143a1f5c5070f010f7e1c08c668713313c288438787a60fac1ef838901e6161c2b486010c720e1a1c4c38907261804316850e99df039c072872099db0f2411e83c699d711440fa814e99d317dc60b4c878a2e321c2a34ce78a0214145004ce58a0214143c245399842191429c41ef83de30b2671c2650401171e2e3865899c313a42008c9e99bf13b427587b299bb163c66dcc4f183133666158c1897772eec47445bd8b6e16f2070cc8718310376070800901b9335e274850c99ab11840b84615895a152a1cfc615073d334e28b83e699a3123411981c88c53121c314459d8b3a0f12667c51b0656151a666c06f039132862758ca0870f0e1c2874ccb998e0f62664c07b198f0ddc1d94cc589e230da638c32b18e130a619b8c289987040461a4cc18072053a65fc277197b14a41834cbb8bbe0dea2d5c5e30b5532e631f8530996f0f6465ac86d0a1532ce28c8604996313c4657c0d715d518de2f58636995b141c1f4865299570bd42e7c5cf0c9532a62948554994f0fec1da44538076114c1bf40ab86fe113c1da40a9815202ac00e446f88de31ca652c50705b11636152858d055d328e1ab811699430b8c2864c9f98ae0f7264ec40901ca141c2f586570a89326e1e08c4d0a89326620080d509e20f7264bc357057d32561ab85549927145c536c50114d916762f8859c925b139c4964c71895a1522536c4ab0a89253e1d8803b06fd252e13d84e48387070c18449498ca2309431e494785c631da4a2c517127314042a2492f888e24ae5e4891f884213d2441c2d718e11d0e1d283b287870e041e146a3889a1292074c0e90e8625141e889470a5a029435147f38c12179428880f107311a8e441811f0fe51a861e28c4d0a91189e1e084d70be717cc31343e58a020b6628b854681d7046c08a810106b503a616c87430d421a8c074894907a60f9407880eb12960b5c171892f12561fcc08f8883183e03fc49c8a6d150e017402f801d128a031c08a8117014a028c1868357128e247c4a78407070212c4280851b18cf0fa4329854c94db29b402e805f003a03f44a6c279019913f604780ba87cb03a4077874281d31d0c4a580e918ce13f44a689450aae253c234850107ca1442633c7431292034c3f94be590da0f62074c7431292252c1e98be501d213f44a689450aae253c23484090a021444316862f185618045e9838907020f6c4a383ef0a8a30062538bfb87420f1a27ec94909d210041ee8bd30c5e2514234851289f313f420c84f897cb03b43a1487397a60f6a327c51b0a8d190e05383cc8c7b101461b463b82ba0b0a318c6310a1518ce0208457029d18c61f183968c570a7c0cf82c08c3309dc15e4613895a0cc42a544f382ba0af216cc2d90fe510fe21f84f28c23141c633413b888604ea307c1e717c9183609a8bfa8c1704ac60045e785ce21ca2edc1870bcd09d6097827482af04ac0ab415b8256056a0dec12d03790dee1b7837a87bf0f4c1ef43c3880e0f0a1eec3d307b90f661e983d88a8f10242a34111881604422a4c4090a91151620485448a9b10242a643c5880e0f121e0c407078104f6094813c8b9f176c2e746078c22181a2f5c6110bd5165630885948bd318442f4456f8c5615ba2eec63d0bb9169631e85a487d318cc1f446098c6618c2301c6430c05181632786048b97193c2e545d18ba218622f1c5d10bc5161630785848ae7183c2b944138c76104a2bfc63b0afd104e309841287ef182c1fb46078c1a0fda302c60707ed180e30483f687d3180c1f445eb8c0a0fa21cfc5eb073d2f1622d8159825605622a5c4090a95163e2828bc4805700ac2c74c09826630225ffc13517fd16c609985b097bb04d45ee4567826a159a260c1350981053e098814e829b04c40a6437f86e60dfa0a5c1310295051e098814682df04cc0b74171826605c20e2c135038905b6099816c82d704cc0b54169826605a20e6c1350399071e09a81c6839704d40e541c9826a0722142c13705090a1e09b8286850704dc1414c9186920472607c135181d300e0998c0297bf04d45ef4be983ca2fa2647c0a70a5932361d083b49917028c644c101069a0462643cc4f0a19321622384f5084211d2641c0e50571308e14d829d16190f9e27883d3080a0f9a2fbc5ed0c911626225847687cf14d406b8c2285b3252c393846b05b2)) (q (ReplayFast.packedGroup 6 0x31a461b8703011a191c1e886f50c46125426f425784ae048c090870b0246048412883550ded095e091812104ae1bca70fc0e301ce1e0a6bcc023027902ae05583b2983b13a461b43f387e600722a7c40109d2307204dc3a117f6026c2a9854f07fe35e40834d09868e342270ec4950a6538262598e089997100447143ed87da332a6f1c1230df10fb65c783ed09d6048409187050e16100460e43ed87da332e09181210df131a620083d3186e18fc3248cb30bda0e6c66543ed87da2e3e09181210e112e2604683b694c3190429943ed87da13ac16e84f90242048c5308b8f0bab102c38287010df61004234850501ce315c1c2851087db0fb427582dd02462e2463485d50bae3094304851308d21e243d08b93880230da5c4c3ed09f213ac16e812317262e241aac3550c752e26275875d0eaa1d642008de287db13ac16e834b09f22e240918121069614a42aa84a707d92e4e694847917250fb638086f708d236d4289870307a20e041f64b89863a2e22634c31d04a20da21f9cbf318d10f061cd83c087db18b431785c3184a0f041f983ed0a6917ce26e85f30789386e16882dd05d21d9270cc2e11c21385e189831913612436234890c9c2b11ac23489049c2714146244c5d9b62174c6dd421b98ba086a318c3d90bf62f4c5eb862f0c61384623585129c1f17941cb4db79b6e14ca706c4691105382e17182d7136537260ae8dc89c130d542aa45e988d2137a1f1c15d035d0e662988dc70c920f8c2f483988bf303542fc450d8a0a0b442864e07888a11ca310c12b008a3052226c2af089a36ba050c01d02c20174050804e89af144c31084d6995732ac61b4e058836108c2394c09835e30240db4e03846206c2700c62d1856152a6ffc48703990fde1f483f69bfb0b8c16b89b89bf7140428d832d0c9937e6256824b0a96318e63184d89bef00f46ef4df5827e0aba143c287054d0e26280854708d60e226f9c62d1856184a6f8c079039937be24381ca9bdb04c409a81f691ef04fc0fb47338e660bac16b88f69bd70be40fc490d88d62432671c13f19c51cce39982d50efd36a628b8da89bd3141428088fa9bcf105c21384f49bcb03bc5734cb98a3232cc65c4da99b520f926e7c4e31b9d378e47484691b9532ce2058cb29bc3121c0e34ddf88a2053a6eec0a7017d376e24981fc9bb3113427a4dd785ae141430485c50b1e0adc2738dd584de0aa20dfc1bf0481374e27c8adc9ba30cb43274dcf88aa13da6aac33f1aa937360dd82f69b9719042894dc9868e18626e3c50b0c8214c26e2c5050a0227da51cca3909d613a44e34a39939613b451c4dc397362d341798b769b83072c20b814e9b7f2d845b583d715ad36f66de836306ce2d7a6decb7b06ca2d52345c68b0d1a00726a3c4691a8d2f965f28512996703ec6594c1d8a020c8460e4dbb84aa0da2313c3810c4d36e61a9811a9b6f17dc1ec4db5814e12dc1e64db387920fec08a4d5d884a04cc09a842b09720902694c46b08d21cba68dc261013e017405c4cf38a02346a661c07519e5184e283861285370a6c6ae4c6583a2319265fc34b197d29de2468a76869300cc694413b8692330a094c1290275183e09a860e91b3102446c4569854615a26d8c51b062a151e280854698af13a462b83d89b5f0abc15284e309e936b60808d8e9b57040408a45f989e217e41ee4da98ca230942984da78ca2309460b4da39b460dca6cdc3750852108c6cd83c886e70dcc1ba83b09b4b17dc2994da3883610a42ae8da1894a367e1b98375011a0eca6cec1cd03ed366e05384bb078d36660d3814a9b2f19cc234866a9a7b34f45a442fd85fa0ffa6a5cd4b03f1363e29183fe8ac706a42b1460d8352363a29dc06f0c190e9e09f82a68137026c1d383c88a6714cc1f7853a9b2b125426d4d5b80ea12346ad4cdb99b6220a6c9c37f07613646194888e8bb728fc2588a3083df01bc0f7412b8256176a69ac0391a69363e2258d8d8072052a6c2c44b035600cc0a541a5834a36126c5c05b0ae616a26c4c1230f7d361e08f86689b0b1184025816e9b07179463549a5895626920b4c46302d5013602681689b03012c0b44d7f88c205b26bec04300ad35ee134836c9af309e415f45a384ba0db22bdc5a31ad501fe2bd807e92170cb44854d77862a21ea6bac10f012535ce0228d649ae3118c0b64d6f808a05626b6c049015d35ae02382171ac935a619089029acf03c402b4d6588ba055a6b1c075098116f62de82589ac3118c2d84d5f88d6093c16a8b569abb0a5c58e488186560cd444045df80520dec2ef808083d3121c0f48bfe8b7b16f40de4d5b847207226acc05b1aaf178c2ba4d5584c60db26a9c4491aa300d41bf4c718a3631c26a7c341023535365548b0503c62d9a6a5c1c7039a01bc1004d4988d21a1a68cc5011a3129de11181c894e729dc5878afb030629ca53bcd4902ee063c53b4d49950205e45964d4788d61f826a2cb4b162e07445b24d43891a33326a0cb17156e07745b24d3f8062018269ecb1503ae2ad2143c2af01920a1a698cd3d1a622a940ec8a9a9a63076c6984d3d95722c640eb8b4c9a77076c5d54d3981660f2200ac007002a036a69bc0050022036a69ac451029534ce58a8ab503ba2d8a698c1e315fd34be01c81469a5b088c695c48d038d34a60d3814687d7150c67283ea9a4f) (q (ReplayFast.packedGroup 6 0xa4456c829315d50a4614e829116f109d6270827491df10ec09e48778e6a21dc48481250fc921de39a87e5023e21dc65c891311de0f4448748ef8ab6246c25583b90aba246428b890f122a0e041e983e7193a23cc47c8c2911fe047c43b8cfd068223bc25f832b1771168e19c85a29c1301d40e64e01836e06c46fcc04b02e1104620882749be3140428289ba9bab00cc225814c9b8f01d40e24c4d989a0f126dbc08b018536ce07d80e7064a04426a6c043003e016a2d7c37b0bba16ba5a8cd4d16a1143e274850e961f03a409287ea891f123c0e54b0396f22c741458b8683032c0c587818115ed35366d98d4d03ba2ae26d9c1e303be2aa25a8cb1916a235326b4c3611c362a72684c5070571334624781c6997f0c7c30a432f8a0a0b541974cb9814a36ca65ac39306f532ce06b8a94892312440e44caf8ca6151a639c92311b2034c3f54c3f987e3822625c0fd02292fe62488df097ef0aec11882f917ee2fe40e64c359c620eca5ecc4f114312f2e16d82c913e92db61a78ca896a3078454d494b89e23872471c5170a6d1846169861091bb382c3b482cb0ef121ce1738e1090db2edc5a881d516d5199e25185408ccb1464331c4950a6d191e6ac837a8b3b13a428544ff83762ce226fc4ed0c4a21b428943f384c223721c3c8e30ca102be1d083a5015d0e1665a83dc86bb2f2c088432d8a36153a0e1cbf3038600720b3c46b18e5026e1ae809b070e13fc0b387690f2a155c3cc84690f3e189427685011969059e27f809b070e0d74205879907a6100c333879f0a021e54234832d02ce1de4073838509ce14fc2858cb70c5a0ddc30083b107020e843cb438586ba13fc04d8799070e100c333879f0f2a11a419681670ef22f3424984a301d20e143ab8613095a092c6314385865a026c5e6835d070e13fc3cc86670f3e14043ca840308d2059c3bc833301ce148c332866901ee102c1f9838504c2252c02e805f17e62ff41ff80bf0742023c3cb83d1070212ac2ce43858ef21e5423483d30e5a198c23c846f0a222e2c317838510e50fce06782a904fa137c130894b00ba017c1f944df8cc611e45c041678a46140413b816709ce14fc65b837707620edc1fd83a5074602343238c3482cf09dc29186650cd22f3426f8493094603a40b38757066a37e20b3c34702cd0cb627f835d0f2a11a4333879f0a020e1c3cc840307a603dc2058787065a146c2a386510ca616446298bd30c0618241cd850b09ce2db420183db06ee317c1d94b6d819e375417a494b8182030c04f808b17e62ff2340c0d307b91666251808d1c5d13fe08f838786ba026c20584ff0dfe038c421855708d22134423850107a62db441a859910521a0417183868b33038c20582d70666220c716854f0c5a0e041fa859912951a0640c85230a021a0c34081731c5609dc40382c1095a0cd40b1854b09be194c2738db696db140420580fb065a146c2a386530cae0fa42cf838112970444719884491c7314c17b46678aae026a1c3c0d5070d13fe1ae809b08161bfc71a84ff01c6210c2ab884d0a0231143168c2b108e0f4c2888381108a2fec29684a7014e152c19a88068cc7179c39682d711e913fe37f82eb0fbd0d76090835c873b08d405881f6836b01440da435d873a026c08681230cc60d8c1b384690aae1c2c28084ff0a96194c32a86090c46142c26e84d909ce0f442498703179a0e8429683b5076202cc053808b06fe0d742248b6c8cc7048c2ab870b0a020c8427f864c82c30584027464d9c023112315c34b197e09dc6548303020a334415e461f836a18ac0d745fb862635a22e4c313064221022a7c5010c9914ce04684a31919140e1c083d10be513fe25384ad09561bdc321870289bf252c24f8540858b04dc09982c4873b048c0908700873309dc6844379826e04d4181409b8bf6153c04d879c85db2f64622409b9c7213a42fd854f0dfe0bb43bc809b09f21da406e8cae85db17ec2a7879508d238e427484010a0a142c2998cb681370a242fd854f0f2a157c37f86630cce38e408682b101361e5c17688db0f0d0bb6234840109d20f44318837711c60de41e98519196632e462583991b8e0e7430f850309fe137c20981950b920bb204dc8db013538e62fd854f0f3138de3288c4b984a312a71ac46b0fbd0b861708c7698bf01ec085432f81ce0cbc62f4e33811e14b22fdc54f0bf6047c4254be5806e036a2fdc11f0a9e157c2fd8be505ae0b8c41488db10312f964218469108e13a42008be50a2614ce1bb862f184a14cc471c493092a0edc04680e88bf7210c23488470802043441a8cb305ae0b8c07780f110522064471809b0bf621145eb83d118d532ce28c84e908020f4c5f2851306ee18b43178cb3184a0e6c2988493076138c622784a49c5f04fc13382009c5b0b5c28285109c571f7c6e488189c530cd44c64e27811e02fa712c41f0949388e07381109c43194c6dbc6090a1531a624983771b6d30be1f28c2f199530de24a8a60971f10ac25245f9880217e2323c30b068e07222eac26b06d9153e5c7825784ae048c090854f0e090fb601a80c284af095c091812108161c2c37d850505a2039c3808469188a1c14316863507a6180431185d507021c0c6da8bfb0dee129c12884dc84af095c091812107da1c2c38084690e0a13a446d870508021c0408686fd0136) (ReplayFast.packedGroup 6 0x308c371493583563752447c32b15d9223606986e08c2328d4257899688830a64220439f83ca36621c1c38107060e7a2cec4690b3916f616b8c8688ff0f94274894888df32e4308846f06760d041a18345061a0d8425f888d12f226144be851b081212ac2a4865113020dac4018c2518a6101407c866305ee298c5c28b690c0611fc03482eb0b79223665c861108de0d0c1a2830d111a223c4cd80e5134e26b41e984090a0e329432983e90702268a447c2d70a0a31644d482d701ca0c3428b8ca5128e153c328865308ca11ac2348c250b8a198c684836b0d02054447681b1027e25ca446c8130a0e32943298609101e0b5c62288088c230d0c1a286110aba26ba308c33b068618442ae898a8c23146c2378341068618441a1855d1355184618685010a8e194c304855d13060b5c622899c88df0d0c237855d0ec111be1a283430ec60cec3aa83410ea630643288c250ebe1bdc31e84e90eb90ae60778c2e856329bc0bf8af882d305a456d80f114d505a607780ed14fd054e0a98cfd0d01054e39382b10406054c0b48e4505722cac39381690562080c72282b902a60c8c198855b12860474052895f097e12bc59742b985a60b543a541698e4e0c341a2833b08de0ae4169874f02a6080c158836b049e12b4591816916d111be3a0894301ca18442e28653194a193215cc345061a1c9c0a9888f0e9e0394446896905723144316846e911f0c3439381530a0e306432985c5057203943a587271832194c304846f88de1d12442c1af19aa06da3a3c7ef0e8e307c19587f090ff0c9c198887d8fe2322c3f547478fde36e43f545c7864e141c2e38c188c9b1d3443e887f0e8e155c3a28cb90aba03a43fd87f70ffe1bd4255831b0c991d1e2ab8cb90e8e25543a288850a0a223c49a893b128524d6282830f126a31fa4aac9550e9524ee18d8935988a11a4316854f0b8630ac28d895712751d1e62080e919161a042ab8745197204346d5808f18ea25740928746911f0b3c168874a911b141c282896890ff223443f8e3f01d121fe2ae874c90fb223443e887f1c9a1cfa43ec74d10fa221c720874a910f157404d487d910a222c3a2870f10fa155c447487d8a0a0b44622862d1856170c18d864d12ae32fc25388870c8621f2446c74d111a155c49a495d92be25661288469095e140a49ac7ff0aba31fc074488d8e9a24d44464955824a221249ac88512aa049449a495787020f442558d1f127125566dc89350f7e048c442494181a2100c5ec49358dea15740748db902421c3a493c17716ad22363a6888d124e1a0437a855d01d204843a3c7470e89249e446874a8e8f1c3c3fe8cb907a21d1a446c74d0d0212b42ae80e9063e1d1409287fb0c9b1404174864c910b157407447fd863e2b623fac3fb07611d363fa89351c76223460f89410e9a1d143fe812501d2353c2ad8e2b1b72023c4b5895d124e146c350c38106560f4435047f58e9a221471e45c78b8e1fd2442c74d01ca259c28282d712ce1d1465c895d080e0e044b183d308d214423fac0e504e230ca3a2c745110a03a409287f492a713a4709495181a62362442c7450fea390c442855b197225644a8855d12ae2554649865117a623844a94e4d823e1fba444c11f1111392e1108dc69c9310041ee4cf981ca18422b1c563054d0a162108285057d32d60128cb4965b0f4467c4b21965a06345904e478b7e29d271ece3d0ff93916026811a9c87047c3fa4e3b9c761d32720c11f0ff52dd61878b749c7f1cfc09287ee9c7b047c4464e3b823e1ff271cc20d008e2f6c04985850b6538d61148d708ba317442384159808a116c0c3815884eb0acc13a4d9980663662719c01f196916ae2d581289c630f441c086a09c5f328c1fe8c949b73028c6dc46a189621a82643c4e90a02321a712c0d307b52f46195865118a62f42708c51907a613a43038649172532d621c8cb48c1704042948351061116d62d085b517b6103c305454b8a02152a533c02514cd35e61ac80ad0aaa0fe41e74275851e09d2639c4ed193d319e297825697b313b41718c9e961f09dc19b86191c220c0a57ecbdf090e30340e5492997b2287a492c929124925d64ea84af12e928e6494889e924b249445049299252234c27888cc925313ac27688ce924b13a444e492383b62bf2490c4151c491a8e6f386a28faf28e451e8a3709e22722220c4411af11cee28087d68d03249458789271252156c07489230e760ba4490846909d21004289862f17a61a043f54929961e249c39d8c7312512c3e39d855d161d2f0e6338bc31752130c5d54c67975a2ec42678bb498cb38bc6338c65167538be5828b1903aa2bfa715c0a51a9d308e274863d0bee332a585c5011c4237422dfc18f03062be2177c2ef15b50a4e149828f05322c2a149cb0d05262dca177cc23170d05260d4814884eb0bbc2df8274989b12ac6268c928cc710143314e11854e2fa41b64e0b866e09dc1818619043a0db26bfc1a31afd373616b8c4499f30e0467c4cab984a19925e8c0f91b992ee628c8dcc96f314641824b1d82020d345e84ad984a20e3248ac0f905ed244e28c8caa921f14641388caa91ff17940788c6a8ba7174c60c48f38a2e1512196c32b065915ee0e48339039508f62a9823d097d0dee224837e853b0e441bd42958af604f2148c291159e2c7414a8b0a8523)))) (q (q (ReplayFast.packedGroup 6 0xbcc53a41178d26046408b83fd0a3a27243b4811f1136328c65c89b3138a270c16b84070702297430085f511c2271a28ec693022e147406e82c70d33035c06887988d27156c34981170dfd1a4e08b86930ab62062349c55b022e147406e82c70a4f0354423452585c603542768adc8233046428e81170ab6212a08cc55b02310a0e1648a028233046429381170a3a047c46041198a4e046408b855b0a3a14a4508852507fa328c14189f517961a4a293c1170a3a156c3ce4515823e22d2163c4f90fae2baa08cc1170a3a156c4e54117822e046428a851d07fa328c4dc89dd05a214a44df830f058d145608b81190a3a208c09088a08233145429481170d32386c1638119061e205c0928766823314a408b85150d32386c1638e170a4a0a0c29383fd023226c234cc1171042045c09287708a2b0ff465181170a2a208463387c28a2b045c28a8121113d145608b8c6704e304943894117822e09c416e82c78aa22dea138c5290d36045c34c82710a4a0ff46518283107a0b1c41742718a5214941fe8ca3050614541b08a9d16e604943c782710f011456202851505ba239c32585d906d209242a88dbc8d331a6c28a8699080a048434e88e70c9217b431286ab824a1c7a34ec6990242049439046998aa2045c34d851d0d321f4427584f9173d1a6663383e782461c1a179c6991669045e1fe811719461a6c28e852901ba0bcc27c83e685e70bcc092871f06261e321f3c4f115d6035c06a86fd06261bc218cc7f106221faa179c83b06261f3a08bc30d0a52149429383fd05060c6408b8b7502330c346b48dbd16e60bcc5a083e70232088470443e78f8a049438a4117861a0ff408b85290d360c6428a87c707ce22c218cc52906320c4c09088268d371a6c34e81210a3a1a7e09287228d3b0ff42a881168d371474433851d06c20ff42a8811701361f4a34cc19315f11a561d0894f19190b1e163869384e22dca348c95b09562592347c8811b22250a346c52f0c991a2e11a8dc68d0f113429f82ae8d071fbc3ff83330f7d19fe6c480e88cf3112c6214677890212f233ac0f1087916b62d680568cdf0eec336cd6b0b66161404a42ff96ce2aa40ed8b3a85df0bbc0ee81e103a62c02177c2ef153e074455342ef83aa077c54b429b882a105c25d429985de0a6c567829915d50a4e1498b0285fb0bfc17e423b834208ea334c0c901b519860808cbc8cbf100462b443d803e35f214ec43d05390df6221837c8c5307b43144441831e110232ec4810969196e0288a668c1b366c00645bd83e218322c6c1f51a69124603c84908aef03946eb439d816a0e722a5c40119890fce02e83f286fb00b41be423b809638d210ac23b1ac106061078215168505f62bb854b030205f40c28b068aef15dc590818903222c922bbcaf715ea065c57d454b82ea05ec493442988e606c2211c0930afe15da1b9c2391ac5006e25b8d78801b003400d8da30242361a12bc13f0b1903be214841b06e5006e6d186830036003421182570d21006e00688870845005e1b0809a801b03bc00686610cfe006c2ae801680370034077842300361b3433f86610d962544363401b8cfe19842ad8017824a1b0a006c65d183e0032009c4e919e5003632e8c470cba040432d8423001a31045e386690db21adc36a86db061a16f2006c4230cba040432d866d19162f1c186854b001a1aec32f86bf05d2321a006c30d06c219dc168800d0036005c0098c870cde0494345454b880e19d437486bd0d5633c436e86ef07a60394258838107d2194c2a545ef8bde194c4ab46018a0a039430046778db61b84349465d8cee1a5433c81250cb919de34c86790aba1a74211866d0ab61a7c28b8e3719250dce6d083728cb70dd46c745118956141c2a244b988da31aa211cd9f01de1b24211869b06ea36b4214841b094a0dca211c68f023e19ca077c0ef0d1e003400d86e70ce6036c06980ef0a2219b421484230ab61bb425c84ab15d103be006801b002e004c077868b0a2203bc32d855d0dd1196e336851101de156c28c84050dd6324c3288c250a6e124c1b940ef8a2219b4343851909d203bc32d863d0c7e30ac536855b0ced03be34384e90a32144433686a90d1a156c34984ab01de3462346c8d90ab61a4a343c00d0036036c288866d0d0e1a3433a80d31c0a1b7423483d115dd1a362ae85108d0f1574348466b983a190466b45118a2219b434385570da23814216841b09ea1a34092866b1b2e19bc33a83d109d22f02346cd490cb61a4434682e909d2372c5c946d781ca38b2343c5110d0e1b46368868e8d0f144433686df1b62140425586530caa182431186d70d0e049433546e1824a19da36fc6df08d219b41e88e0517511b5e622836707a2237a368c1250ce51b3e16a86c589d2335c320863c8a23144433446a981a6308a288c6d70d521adc16b80e50a0a1b1433684071c0a1b3c1c08a5f0a211aa636286d70cda10a421186cf07a238143688db90d5212f42578bbe8da3026c34a46c58dae11a436746b98a6a30946374521859a148234bc0e5195a3062344c51b09561522336c6970da219b409286888d2f1b1435c86e50a4619b45f6868902021a5a35cc6890cda1b1437086b9183e1a5e08f86968dc70bac1298b548dc319b4371850505ae316437046c58cda1b1434486e1111a1574372488d911a) (ReplayFast.packedGroup 6 0x38bc162809707f6022c1da83b3090200d425e8c350186117c133890d173119063208db9197226641e889a08c8322544628db507a2232a1f6c6d30daa22f465c8ca306ae38bc5178a2707f6046c04b84a7070211a41e8808f011617cc1d9824907d918d60868429015e026a2d8c68703f1106635b8650847b0fe41fd8306815f157420c80af047a3104466423d883202bc2ad823d1882339c38f88d1118a233c4538dcd0c5a182461585ef128a3004465423d883202bc2ad8c1f185208f220cc55d015e156c20c870510c62184432885108d214042d889450ca6182465088830a16207c41684e7161d16c625384ab17f6216220cc10d085203dc2ad85b1023e1ecc3bf87b501ce0ccc61385170cae10642cf874904d204440468e268b6302bc2ad811f0f661ed43d0851708d214042d88c290edd16c620284eb0d7102be2ae80af0f1a20ec50d86350b62279231aca15143211a428288830c5a30ac2ad8a1d0c2623cc32189888b63286c50c811f1162156c1a08a1d0a2e16c44c484ad128a194461286631af624f22d8c11f1b7222c225cc4c916c90fae15481fd019e317a1bec34106d90d766c185ee847b251c44e40af815e0d741be83eb047a15742ad892314ae1ed452a8a01148a198c67386411b9908f61f580af06ba0df42a1851b0aba10644938c1919fa08f43bf44198ca2194c61286090cc61ecc5298a4319e237344ff43eb86ba02bc20c83eb0ab612e43da43eb8ab60faa20cc35d015e0df407c854307d610a428083870832047c6aa875c885334143d844199aaa22521f5c55d0c1a0d046188db91972046c2ea82c507f612fc23c88df05862f0c04585b1083e30d21bec7450e922584234837d1262336c1f5437d86fa0fae2ad896486fb22242a183411b7232e434084bf0d221af21aec70506ba21d42ad886486bb218405787f906ba1f3c07d855b10ca14041c3893a86bb156c618886501ea14041c38db910190bb607c84050b9d05c65e88c70815f156c057835d02e221943da8a0114aa0b5c28281cf11f229145268dcd08d2101c1e8838105da18d436b891717ae04fc1cb837d14b505c6057835d05e205c411e871f0f621e842348dfb011a09a4399836d018602fc09f839d06bd08f643a811f114e233437088c482e302bc1ae851b05e208f43d883eb0efe1e8460c832708d2194c2a786090e66142c09f826509ce0a1c157836d0832108469b834302e210a211ec51b011a09a465c836d017e0c34237808f047a12b448f894f05ae336c5ad84d51719253e4fc8e3113f5247e5208e31149521d6430882d10a21b862348cda86bb09a41b6830d06820cfc1ae88650f6a23e446889a901f2038c52684af165a29121aec0af04d20db419f8341061a023428d855d017e023c1ae80f90dc2047c3d987b1080a0f943288c53184a0bdc29b81b91bb51b8628d88cd0e3e231444a891f119e11a41968651080a0bac612853710ea124c671435d8e0a1f3c4aa80e301f60d72142c46b05d60cb2057c0dd015e0a1404682690aba02fc27c808f05322fac1d983a1129e21943da8a010dc20b2456d494f929e17344fc89fb13fa27fc1c083d11899253e38285c710590a164da89db0ede306428386530c12273c6e689d8815f157406e894f04d2023417884f9050a030c05f8049015d25564328dd110c102be1b68299067e2fac05783b2928f1f3c38f88d1119e251c466494f85e2207c3b7828519f525266558650923f247c44a493b9aaa203249cc3f90765249e60c8c7112fd248e28d851914ad247e63888d08b9f19942e78bb88c87129c2558643142d246660f88bc879f0f3c006491389622512488c08718d923e608f8cb911a112e608f88d085db0f4417582ed09711b36366891891cf2ebc58b81e3156d237e1a0809687e3326c1f88c9c8973015425c48c990d6224e46b811f0f7522364438a51095e26ba443c4ad13491a6613485ab86760db2142cc3107f60d046dc8cb9001a0b1404b808b076600d4061826b05090df62d5837c8a4f1a6429386fe91032a5457381db15a91cb6060802f017d1ca668a80c08ddf1bbc58a404d809a360405c430b8a460c2a377cb4903a22d8a376c27d17dd1bae03781ca8dd301bc2bd42ff85fe1ba437581d315711bae5a686e983c2075455246e7895a2d4a34dc46909bd02a6054811a85df0bbc34d46e581f20e1a03bc07702290e1e28d81bb06560e1c66746e181ae03443da469b8d361b840f189228dc32a640ec8aa28dbf1b7c4b7832712d91b7e195833113611b760658bfc8db7115466046d9882a247a368c2c31c5e085408d46cd88d22442365c42117e11b262758517095a24e42028da68d8f145c6d385468ccf148c33346c3857e05aa35fc0f912250a16687811b05860a142d846bd86562e7235dc2cb18ed1ade6298b788a9b0f1c1e484a7011e0d742a6469d800a09ac0a1888487df0fbc68c469b85de2c2459e81d71559071e06e8669054d04160e48491038e04141ff42cd8d261ca417282cd0f01093612683688cc30d4433046938d261cb439487348d271a4c47a82d712111a4e167872911f11886310831f0642224a310c99f063a232221dc43b032629c2300c6f7095e1c0a272c01f0c4109fe13f84e488eb112c0d484748a3b13c406b80dd09f22baa08bc55b022d0906099813504810bce04683b48233)) (q (ReplayFast.packedGroup 6 0x36e426e8c4505a20d9c25e877c89bb18b43048c2b0bde36c43c5442981fa11a41558125071a32e4280852f09be1afc21485cb01f2146c6d88c450a16194417382d106ce139c629852105ea0bdc13784bd0eb61cc40dd85f0897b0f4426e438d997214046458c1f097a172c62282d106ce1d4c3be83d10719172e280862d0c1230ac2f78cbf0eb510a63c584290ea9148665c876d0eca0f446dc87fd0ea1137623484dc86ab0aac2ab87ab0556172c2ab82ab01fa137c29081250f4e32e43d783d106aa36e425f87630bd312bc5d643558a5e1e1467282d1061e0d5462287390c7216642ec8dbb0c99172e15585570b9604943c945cb81fa322c65c8dab011e04943b187a712b21eba2b2c1c71be914860928774893713a41ee439985ce1c4c0af870d1b921c5a155c2ab0a861c7a126c2e704990d560b385650a410aae09082ab0d3e1c7c31b871f055603f41aa81250e461d8465c83571c5e1eb408d84a7011e190c3d2435586aa0aac07e81250f221d843c1830f0a0a0b4412883690bae182462287a486ab048415581250f76311c39142ab82420aaa162c3d10bd10aae16282ab00a6049407e84e909be126c6dc871307321c5c3bf86450c1221cc1aa870c873337241cc870d0e1e30dc439449b8c6e1c540af85050e66197c2498377092a2e2438742c58556014c3d58c8b1b721eca155c0530e3e211c344812501fa13a426f82c50e261c4438b831101f21dfc611849b0c7e1914067826f0b9618245dc870f10e609443868109027e099c155808d17aa24bc55542c581fa13a4201835719720b140068ca3012e0fec04583b318d20ed2344c12501fa1ec4344871502be141433547b181fa04943d882510f691ec63d887528f6b32e409280fd09d2100c3da87770ea61df407c877f0622173c20386490e7e38442f6839b103e0f623dac4e90a0a0b443da866b062e1d52423c71f00a6049426f8847183e236c3894847824a03f42748c470e221c5418b82510f69207e0468cc68f6b0b4462d850c81570e9405547b18eaa14143d847b381fa049467287850f261ec6168866a8f57049439244df81fa0b743d5805309be11a43d881250aae1e9a3d8c0fd00a60a2427c84ed05ba2e1a3d5c0fd05ba140402987a98806035c63947a184a232fc18f8c7a89bb12ac26e861d0b8630ac4ab421b84a232fc256821a8cd71004335478d924a28e2368c3570da10b361b082cc8eff100460e468b8d16330a21dc02308751dbe1508dce8ebb100c712429d804a0a721c1c0af108d0dc61b883828e9310541bf41c386f2070a399c40112a51ca616b8c808e0b019c71c46d381aa2f620afc2d105d21c5204cc10317e602640af82468d7f0c7c18a87548d13048438b40fd81fa014a338c78f0ee217343dc427d84fa03322f8c3a70c99174e18d85d289670c3c5bd449b880a1afa241c49b1b390f1624184a487830f4457840fd8782048409286d309661c843c78cb9062a1eac3d1868909560f441c086550be20f1404780ff022a03f43388673897e2eb2338c3150ce619c46dc87810ba621dc13087288783048409286d30e66148c39087051972307c080875f0f561e043d184ad0c260f441c086550be20f041ff473389661c7e1b0855e8e0b322c39046e1895a1d7a36ac00d01311b4e25981250f711af611881ae8d6f0e84605816d08c62fea355c13f074e24b4152469184b623da31ac4bf173917de080834d179d174e2e98520897b0c7c18d875287bb33a41ee44b3824a12cc09285f70f1e12f431a875f06220d5c08d80a50f561e8c1e88b968c6b36e425945f7824a12cc60f84bc8bcb14bc2788dd2897b04942598125097a1e3c31b85e50aae1eda2f2c75f04a21e0418780f906c2100c2e7874b19721eac25787a307a22e5c2a98b6f04ce0b345c644bd824a311c259c1210e41104e209856a81530d5c161401b86b2006c687800d015101de260837300ed0f5621083d4887f12dc00684b287db17dc72443d5884e12f20a0c14100be2212196c501197d014e1f68053087e0cb43d882d10a0a0f543ae85570f6a184c35e865287ab1ec4090871f05a2155c3da83d519161e3221fc05307da0cb43bf87b102421c7c2ab87b5197236e43d087a90eba10a61e887fc87ab36c432986090a021ada1cbc5990c990cb60928053815e0cb43cc83ed146e27c4072852f023e22f465c8a27145e155c0298a3a865b0cb405784290f31014e280840908d20f441c085ef0c1217941f48c450a1631ac1cb83d505c6014c21f432d815e28dc3cc83ed141a047c45e8cb91b7228bc4c88a2708d20f442ab8a3b0bde23fc19643ed8d2218d434883ed015e1aac3bf850502420b4438f86d50f1a322c3ae8251062e1b4c1b446d582421c7c1688505061e1b4c1b482510eba18dc2af46d38bae1af630486b7988a1e82355c1250d2302bc2af80af146e0fb405789f10f32047c45e8cb9145e18dc4c884af144e1906203850505ae11a41e88c45070218b436b85c31a4118de1ac86368853047c48c43ed8d220fb460f84290c82307c63386aa8d230fb40578919013628da1f6c0af07da1e340928a0c8c870944281c4690a05190609287b287db02bc1f68a370c6b04943d843ed815e157c31a80af07da190432183110d560d5c5cb46438d5636e4092875c8c8303bc320820306221aac1ab8cb91946) (q (ReplayFast.packedGroup 6 0x2dc0b4407d839e32cc170888100fa18cc0a4834917d22b845728a6b15a20e4c65a8045030e3562141caaf161a075c5a0415f81ae0a0c0af80dd015e13e40698aeb023e1e3465c8cfd097e2ba44ba84e91119057e14180fd01ba057c4e3428381a20a0c06e82c7015e13e46588aeb09be13b408f878d0682307c6dc8adf12520cac4d5428381a2037416380af09f21494658828315b50b1e06e80d101fa0b1a170cacf15ce078c54a425d823e226a12dc11f117d035e12e825b0aba02bc20180d70ee61dc43b585170a0213a423486b884b70b8412d428b96320a2c5bb425b84b60972147cb1b1576075c5a7425b81fa1c643cd87690a02096c3cc80dd0a4e100c276862506aa0e142fa87791856307c3c38aeb0a3614fc2a284c315cd096e07e87690f361e74202851709d6096c29a425d815a0a3c2ae87b90eea0a3c3dd80af0c4a3084322894a815b02b408f80ad04ba1574170c0fd01361e6a12ec0ad05c2157c18287730ee21cf420285170a0202bc27c88e509d218fc35c838718560cd44a2875104ba132c5b543058abe035e05784f901ba035c65887b719be2baa170c7750abe0b843dd428f81fa1e7a056c28f0aba02b407e83051136273465c89c9138a270c280838108d20f443f985ee860b0c14056438d8bde11a4707430581fa0c141c688c3117e0e5c45e438d81a203f406e8adb05c628fc65c8db9097e2ba4191c4ad0956263a182c0d1060a037456d430585c62a72147c0ad060a0a3a0a0c00502810c161828323113e22844518405015e034c24d4323860a0c8c46988d7072e02ba191c0d1060a101405780dd09f21e341ee852511a90c16182832313c20e344e98c1f137e146c1a0811b011e32e46dc89d70d4225da1c6c9dd1bfa02bc06e80d315b50c8e20283050646307c05780dd01a60e3424d89d1197236e44ea84bf12ea0f021c6c9df18462702191c3050646145c20280af07a6034c24d89d1136e32e44ea838119ed0c8e4ef89bb1be20b5c62c80ae860b0c143a680d106460d0460f838d015e03741cb8a1f197236e452784bf135612ac44743978a0225021c6ca5914920b8c34d80ae86470c8c05780dd09f2149434c838c864729645038cf106450e3650185cd143d0c1618285170bf202ba182cc41015e037427c85f90a4a146451042e18a3a02ba15fc3d10a0e12ac1c083f0851f02b407e805301ba057e3eb84f901a62baa056c15f015906fe19b836c82bf14bc326855d02be03f438c8b1d1b720e320afc0fd02be157438c415f8aba03f43ab879b0ed21e7c280815f0f0e146c1958ccf0ca2194c6298609060a1e546228469051e142a0afc0fd0f3e1da43ab8523020212b406e852715d20ffc1d084be815b02b40df874d01fa03a43a5874f0e1e1cf417086bb0e4e057c39f41bf815a1a043a681bf0e961d043a784290e7906fe3a5874f0e1e1cf41d38c1f06621cfa056c0ad057d057e1a1863a815b02b40df815f1b721c5c39187130aca1c820afc0fd0f3a03f43c387690f36057c12dc6490bda18943cc41bf815a168c1a380fd183e226c46088c3117e145c28084eb072e18fc3228c2b0c121514253825b037e05741cc425b84b60e6670c8870815b02b426e839889bf13c42768a5889bb137426f8511080a145c05788e519a618fc3b28cd90ecd14463c887830b9a1dca26fc7bb0f0a1e4c3ba87b9080a33941658bba873302b41c64397880a305a056c0ad18821c5439285070e261c54390832386aa02ba056c0fd0ef21e743b4879f0e32101428b8c89015a1e5c3cc84f1182e306c28842bf857e0c8c07e83990ed21d443b3877506560e5c3b8439986460e642e585210f221d843db851b0656151c3288bd309bd1486290878f0ebe31c43288c250a9602ba290c40509d6148460b45cb8f761e4c3dc856582be148632485ed09bf1894057439981fa1e1c3ce87570f3e31c43288c250a961e62191c323183e1c4a191cc1f0e461c9438886c90e410afe15f838d06460e6426ec6710f010e661cc87770ea61d943c1842986560e9e275838687330e6436f8397872e02ba1ccc5cd1a4e1e443aa8331070d0e5e3b3847f0ee50c8e3dd87630f0a1e4c3ba840501f20c8c48784eb0ce10e3607e87870ed21de42e6879e85eb0dac5aa42bf85ea310415f872085eb0bd407e879a870f1014363435585961ea215fc7230e2a1c9438982bf0e210bd607e879d0ed21d5c3bc879f057f101427583311b4e3292155c13f0ac909c66ad80bc82cf140430a8c4f02cd0936173854e8157001c055415f880a23a2090c215058503f609080fc824b0a6c34a40fd80a6100c07e83d306aa09342808409055614bc26f839704e2049438b838d17aa03e428d8db1062a1944329854f18a6180c30482e702be0d9c17a839b0a161c3425e826f09ce1c741d3864d070e0afc6768710872f03f41aa824d0a020aac26f82f1024a1c6c5ea8397188a142c1cc836709ce1c445e68cbf095a124c63143978e3614043168609185617bc65f871d191e1c421c6c1250e35093607e82ab0a5e137c1c6812508521dac3c480f90a3636c418a86510cb2314c2ec82f709ba1dec6dc8759037609341cb44dd81fa36c432c85d9062a137c3b582ab0a5e0b442e98dbb072f0e5c3974429824a0e3407e8501183e322c3bd875905a21e821c6c0fd0a0232e4092838d0852) (ReplayFast.packedGroup 6 0x57a388c89902ce22aa197c7c10f8a059c3ea41c3865e070c362883102ce2042362c46b07c90cbe435832f05aa20ca1f2c50109d238841f2465f9bd60a9a29cc46b16150e2620188e109d2146429c43758ab63394362878307121eea070c0e10ab60dd4418873d10d50dd62ad8cff015e1004274851906ea197c3178377184a14c42498b8881c31bec38480af09d203842ad870a8bf302bc2ae88690a3617e443346a1823e22da2e3c46b0e51143e41e883f190e21021ccc86b1062208c2e3870886f30fec1d981f507610cbe43488130faa20cc1978c510c5a0dd667f846b0a1d0cce1cc87e883870cd41998802801b0de4294800d0dda070a006c00d014e0dd234ec3b103de0eca20dc5050b390dd620d83748bfb00cc01882ae8b2324fc47087408a8f04dc2fe442193ce27a461789ea86a3105c6a5428788421b64143411d86a2047217bc5190a8e19442c88c53184a0bda08ecc3d023a182a302c4050c09190e0cf867884370c7c10d45e785ae190a2e4c2e50bcd13966b486a087d703f42e44241815e1c4204cc2410131061e0c384e486630514157803703ed059e198816685ef145c07c8b79182e238c17b826f09ce124c0dc83ea87bf0e846468d1112210efe073850707a610241df83de8b371f5407e88c287ef017c34e43bf81ce0f4c07d838107d20fdc2cd83bf1b651d3624a824b09b11d261758c608e7b11ac66d47338496094c475473189d22d72397c3d30802180a393c50505ae3382302c51901f21812390c5170a3620fa1e7c0fd01a60f3a38fc11f0dbd1c7642e80fd14651c6e46080fd0fa50fbe17184ab07dd0a5601382948e2f146c17b43ef8a021b4c27683ee8e2b048c3e8471388d220aa1aec46907a20d7232cc4e90cb11c4645e80fd0f9d1c3607e87c68dbf22e407e87ca8ceb209433a870a8d9314b442f46c7823e235235fc5150f211aee0b888988d2f102434b46b192220eda350c8dd1539179e2f382d313e51a7e484809b10e11a6e08f88aa8d3319c4433425d84ba1e6a182c3050be1184620b8d1686470c8c308468990e2242c47e467581ba1492338c8230a4a1c222f2c82110ce1c1c06a85e48713146c1938388823b356c08e46599b4a23820b8c51b02e1190e2828c828c7703f409187c08c730c5462e4625897a202a30dc11f109117fe2f3869286430c843e0438380a60e0a2f8c40111c912c640788690962216a2edc5db1325177e1ca8d8b087515962b285de840f081c53245df97522a1c1c98ba0840f29e40eb8a6e840b08141038b448bb3074c55a45d3890e174c6f04035806a1d2423b424785fa091a2e9c5230209173608f87368b972c5c55b81d7169510fe5888b4503ae2ac2158c43f05622c8a0cdc4630466304a0cbc19716ca2d540cd8a7a831b06345828a7b03262d920ccc415082e06640b645bf83362e0a0c8c1911705149e5a48d3b156913ce6b585b30ae619d221fc2b109e62c120c1c183170510b624884bf1ab60f221e7c5270ed1076e53c8a8b03b629921bac42d06ea10fc1e7417782ee2e0a0eccb411706076458645af841a2d322c9c5931c8e2ca22c9c59302f216fc586459394de05dc53f4589963607645a745658aca2e8c1ca8a848acb0e3c1c88a888a8b15145d7454b94de2a2c0ec8a788a3f147c5d5417b82f62c5c537819b161905ee0bd818f03222a220bdcb81032629fa08cc17b023114462888b368a8b2c5c0ec8b4a82f729cc0bd818714dd14d65d58b1503c62ad2290cb1303b22d1a28fcb4903b22c52288caf903b22c7a279c17914f5137e22f8c128333003c0e44197832e2a240ca8b80832f06640cb8a7e89bb077c5d7418d831a29bc0cc8b16831b06340c58a8885630ac40c5817514e9122e09a848b091d130e0788ac48937088c24681e6805b110c0168179008a0e442d78d648913010c04a41e783ce3332214c45103e6366220cc1e51ab502160148cbb01090fd622f81ab0b110fc61c784390bbd0ad615a8bc487bb22e47148a2c872f0e5c25584ad10150f0604d8848874f026c38343998fca321c3f34397902612bc42f4355890e2fe460681cc869321242748382860b13a46e5430197f2186a170c8b5183222aa163ca0f013622ba138ca3d0136230212ec09b0e3103d62018ccb0bfe30842cb864502160fd447240d798320c9c20c40ad941a283c2748a1080fb057c06b80ad00fa037407e855d13920b1c29e853f138e100c0698aeb04ba0ebc5708ceb159e01ec07e8bfd15c603d408585930c1209c456b84d50496094c26681d1110625c44788ae915aa26cc11b8c0f060213ca138c0b714d60e444e1425d81a6073c54a849715c6097456b84d503ba074c2668ae5159e2b54574893504e1097606981cf04ba2b540eb8acf02922b942848ada84bb03f457e810519160972163c0fd0aba27344e485010d5e1ac44e3840301a62b9c57184cf098a0e145728ae909ce117c63c85410a3e12242248c7c80fb057c06b807d015903460e78bcd0a82123c632407d81ba1574068807d15ae014c163853f15d613b41708ceb05310b8607e8ad704a624240e78cb303ba074c5678ad51bbe2b8c02f84cd017a356c57442c7839e2b9c0ef81e103aa2b3c6598ad500721b6c0378bcd1b8101f62ae80d1039e03f402982c700fa14fc57584ed15c60a64319834915c229ac1c88a28858f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c47080da82a7193413284e90b1e036e2ad874e81af09943a2864d09d21aa431e86450c12106c39f4069806e06d449982650e8a036c49f864d0d4a03f4074874b00d2156c4b440698a3203e41e984050812306406b83270ca209cc6298c250e5e1c5c31e853708fa01a427783710d2d036e06d888b023e1d2a06dc0fd01d20cec2ea8152806f06d407e80e904d209dc142888b06820df46878c311a9e0fec3a5828701b600dc01f83b2850f02d40b4428581fa1d14074855b0c9a0994142894312a21d02142c64d04ca13a4354863d0c8a18243a785010b3909de0868269036a047c3a58265036a03f4074855b0c9a3554340868f0e9e11fc3a04269836a03f40748269066e186413b8c390c9a14bc1b68b0f17d20a946f38015039109a60da80fd1c1603a20dac6f5036a03a46c481b501d209a414287ef062e0c3c43e4285836a03a41348c1f1b720c620dac269036a1efc2ad87ff0e8e156c3ff81b50f7e21fc13441b584d204340da855b0d0506d60da8269066a35543f5426984d21fec326874504ca11a41f281b58ab61ffa079c5770bce220c067815108ca06d407942698ff609941e9864d09d209a43fb840701d21bd41748c870ffe1d141c084690dae144c3f7862f17a6309464c877f0fda18ac3f842698dea32e433f426584ca03f43fc4265815e03a2122ca0f01fa20f2118c6af01fa19ea0dfc7e10fc61f9425e87e8835f021c5f3416590e203f43de416391d603f43ec4145900e213419a87c88223058c160409f813e091207dc4e909e22082071c44b118d035607d85ce80931574024406182ca06ba024c269009235ec1a0834306760d1404680ab017e030c070809d0066018414380d507320cc206ac269009235ec1a1833b0682023405f809d018602ac070803300c20a1c1cc8269009235ec1a2834306760d0404680bf013a030c05580e10066018414384f9015e0c3433a82cb01c60354338882081c709a40248d7b068a0d0c19d8341011a02fc04e80c3015603840198061050e1c1c16c86f881c3120c100409f814e1b52026c0f71c45012627682690ab601341b6809f067e099404680bf018601242b3409f86be027c0468691046a02fa04fc08d017e030c1ce809f01c5013607084ed04d206fc2d1811110ee02340268479017e030c0be80498092038e0a2806081c303842ad84ed04d20db4057830d01c60cfc19b82650462224c17b85010812100c1e986bf01f2146c32786510ca6195430186090c461d241cd8761095a093c23584d909260bca132c269064908c619782310e721aa4481423189d20a143b1824f08d61d4c5b240e381c202bc201826906da0c34276855b01c60d7c1328cf105aa04fc2d880cf0d7a139c1c28465036208c4046869085ab02bc134889305aa0bde2e682f685ab0b5408f88b50e7a22aa16ac7830f220b541ba426586be0c3413285b1019e308c2108c2f19ea0b5c3c9426584ca0cbe23f86c5185e034c395426581ce0994142c6a90d41099667287930d9e1e12071c26906da0c34070855b09da0ce408880e31126095c388887884af173408f875081c702bc274838701c50446134836d067204fc1fb86d91c0224bc0e3825681c702bc07380e30e4a171c45640e79bd223ec39c82d718b1038e134811f0f0a1d8c16a8d5f049e1cc2070c55b09da09a407088670fa221a4205851706da02bc18680e7067e0cdc407883d0eca03ec32886570e5e167c1cd870701c60444047809110b6344406083cd0e5a0184365829b09ea0992073c0af08020c3443485170fa2102c4178ca50a0e039c328865317a61714142883d01f61cbc429839b077e153442d4285905e02bc1348339101e1c1c67c87e50d5604fc1fb82f90ea903862ad84ed04d20db4186865f01c20cfc1428325827e09946f38d4b089a00540468d9c850b0c944358709107e1f9c1428810864b02bc2748325065e1fa415c8332865f02bc13482eb190e204c127846b0e622d5a192c6f30dfa1c2c29c86f081c3197c134836d061a13b4057855b06be03842d886bd019e139c192875b065e21ac66e8830865f33fc6178ce105ae20ca192c3250e110386057832f0ece1d6c17580e08ecf1c2c36287088cbf09a41b6830d015e13b42ad8339066e070c197813f07ee1b647008bc91c0e197a197c7db06660b5c37941c383860cba276c4ed0ece227c410811f0ee11d9e2ad80af04d20db418684ed00fa19c6411882507ca11a440d44ed84d20db42ad82d902be02bc06e87070bca17e4164883d066e20ba16cc07d015e13b4134836d061a13e406e86750ce2140416c84011b4d1d96638883c8c3f11b452343518572321a143c13f050e0d421ccc55b02bd0cc61cc883e86030c040e64265827e099415780c9002a071c5f283311bfe338a15dc2af054e071c15d80310c3d1af609f81c7066200c435e43258e0e1c2c1928c2e8eb7209c41e82d70a1d0c9637886fd064a1bea2d8c13f0b62095c7014759899e2d921a8ce0108e6381c1a847558cd216c236cc4150db2071c6d7430389d236a211ec23d0d3a0c0a33ac67510d10b2e1658c2f0a0e20ba165c2cb05b230bc328882117a613c472442cb880220cc4128869059613c464f40c9855e032415347518ea21e0a3a9cc8516d51cc60578c850e611d463db876102ce1eea17bc86f10f21ef443d840505ee) (ReplayFast.packedGroup 6 0x1e9425e87b681e7013413180e7097e09ac057804908f22f0c35180f317622ecc27486e10f7103ce69487a308da1cd2073c55d009a098c02480e681ab23b4235899a81430354050804d04d6098c12480490aba11e413980e7097e03cc2568bb081e72024312880e81cf2fec14d8bf50d290356050804d04d6098c12480af0de61f64256855d0fca06fc1b587e709d233cc16b86b705861f6a050c04d04d61fa442b846d0e160154434847905d62e2c54083d1016a1b22048c46b0c3d0136057836d0aba0244050807d02de03ec02680d501e6039c48d40f3809200dc12982f516d613a450282d30f7101362ae8049006e013448e8a590dc61eea026c0fb0aba0db4024803701e614040268737023e21e42d5846f0dca240207dc36d061a15740248133006d0136201836d0aba0f4c024803701f6080c371804c81f7012401b82530aba095c38885ab19720a4c25f888705d62d6a050c09106da0c342ae80af009200dc050816f01f61c243f3886710d611ac175854f0e420cec19c8337038505be0248de70d4605bc10c845502963634003857b01b50866024803704d22d420b7c049006e00542b4857b18c903ee0248037015e15741b6830d0122028410c80fb019e34dc61787e504a6125413c803d02961054228844b046205b46aa816e84f3071c0188db681f701241578be301f5086638587e910d2094c27482eb16b903ee1868049006e125413c87e504a636fa050c0dd09f219d434c840101f612546d487e510421c1c16f85e481230db4186855d015e012401b809101ba13e403e86750d32100407d8495014236a441e88210bf21c1a050c30d015e0cec19c833704320ae437b409186da0c342ae80af009200dc0508091026735541be833702660a941498515023e1aea149c7b70ec20a4c3c842a5854a125413c878f02e21d7a152c0d3023e236444b82ed116504ce449849502661d8c1768792826719643634091814215741b680af009200dc048813314b2281c3dd82d7119216ac65c846f0686288c446824b03760b2a099c36d061a012401b81330f72047c46a85ab08de0bb45104133809200dc24a84e90cb2387467286450c1216743d340f781a61c9a048c0af0142100c1b6830d0aba0f4c06a80f3012211bc02680f70672047c44c40f78d360a9408f865305c10136237850108120c343c187610e460ce407b8e1f0f22193c28d86530cae181c1f4859f073601341de8ced0f590246057836d0aba028406a80f30a020c3402480370dca185432b859f02661e0c3c8833b0e46013404780910a5a1eb2099c30d0a0218543298049006e1b94069811f054a108419d88aa81e7012401b87b71406141c07986e5023e287c19d88d281e711bc68140d5861a012401b85170cc6125431f8279185632942a48781095a047c23788a881430db4186855d015e012401b80a101aa04cc07987090e0e125413c40f388de0c3468082b910ce2044418833901e61c8465742b988de0c3402480370802125413c880f0fa220bc19c8c2712921d6a13cc401060504ce10180af06da157405080d5061a012401b824b095a09e42d58cb9026612fc59f81bb0eb61bf213cc36d061a157410c870910ce20c4680861301e6194a10cc4ad009200dc1258409015e0f4c2008517092a152432886550cae309431185311b2a1d34274882f19de141c2f5838b10a5035602480370e1621ac4348833080212542748cff05ae3122050c0af0aba0db41868049006e35541be8337014221ac42087d51026100406a40a186da3554057855d061a028437b881106a2203a050c36d066e3554057855d061a012401b824b095a04cc05084ff0a1d04ce0248d2b16d102862568049006e092c1b68337015e157418680a1167e06ec37e883f057220f2050c0ef06da15740248d5502661b2c14d84bf09ea0aec0a18219019e0aa413c8bf50142021c06d421986da0c342ae83370e4212b42a486550b7202bc10c883f185e20f210cc4ad009200dc125836d061a06ec10c8ad302a20a7c16042cb96b634ac59c42a581ca03ce2e2858b0c120b5c07942938a021b92134c049006e0abc2268de704d23192148c41d171d0a1e0778910850b02dc1db4277962e13745b2427382e6351c236885284632d641188b7084d30124374426581de1ac211fc553053508c60c28b2683fb0a2403e41878c420f7206fc1f117c5035e0f8819d1b19029e1c981868033116c06b400b814e08c40988019001604dc06f81fd052107fe09a81311bda161c01b41f983f2319401b41fd885e107427d40a78aba029c2178131083a04dc27b82928267012401b842b026a04c420e84a518c9029e0248037026a04cc0fe86ad03fe156413282631aba029c11f42658d6a10ac09a84250d4e12ec0dd832b0dcd07fe0fe86ad009200dc2158135083a04dc35984a5092a370a0fec049006e10ac09a8131083a1574252836b18c906d6333803682bf10546914153900203f44b840ef81de155c30640e996ce0d9c5c140db85fe07f401b40d7821e1c12034c1ff1a6200de0da80370d1a057c0da80fd0ab603a201bc1b500d200dc06b80fd01d2036c39f81530a02156c49b41538c9a09944708bd30c5e16743a240db84ca1d14326841b01b603f4132864d01d218b43178c2b17a6309c2c888e118821c3a06dc0fd04ca193407481530c5e)) (q (ReplayFast.packedGroup 6 0x1fe013807e885f008c2ef426584ae097c13241f383e606a4134442d96c612e45b44421890e098a20ec2df0d390d4e25f828f064603f41cb41cf839e0b0c100409d85fa0d4a035cb6b03c22af200ec06b013a0072205c40b09a61d62205cba909a22d8a204cb6709aa2eba1bec37d156d100626784d516cd0fde037874287e707342608be087df030c1f4cd6d017d0e7621c839c87cb0d1c1efc09b0dbd0b8e10680a682b3011460a8158829f35dc43740398072112c0a742b581620ad213ec27d10920b8c37f43dd81fa0944408439d8726116c1ce847083ef01d403581f6879b16cc2c28d74878b04c409a81f882df110c022816e878711b451441cb8396097c0e642f58a460bd21adc35b05050efe683821f06150ef62c48bb4874f09cc1db439d8c2e177465a4399887210dc21a8bbc8717123424081f886670ccc0f8438780ee1da21becb4b03a62d92154cb490bb22d8a065c0cb018e0aa21bcc1d114f10dd626a84c916d10ce619c853d17f904960928bfa85db155465482ec86c3133c2648bb4830b2e0c0c28b3686a70bd41ff42ef975e16fc54541c58a7a0ce20ddc451007a052a0b0c2df05fa0b7c1768c0d0389054e1a08e06828701dc40c412180ee25c400ac55b002901de07e80771bc61f0a03bc0fd06ea03f437c8077102a048403b836101fa050c40a84a7095612bc4128153187a0d64259816082432084320881a80ef0bbc07e836100ee209460f8161062a36e408d8801014a12b431a4077988e0d4c07e8117192a0bbc1b081611b722004188811b00ee04845a281bb04ad0d4e62382ef06c20d4c6dc815286a70d840b0825106222d7a177c0fd103603f41ab835310020bbc1baccb910390bbe07e882504a212f441042b581fe025e62580d480bf017c04b414184ae05020a2c2c5028900361a7800c83f7061415a4133826a04ca0fbc2ef03f504de2c381f68017151c005404d826e138c026409984c2026217fc54705fd08065a8820086db289407e884e86b717fc166835b0d250dae029883a86b717243cd4347945203f4429432190aa03f4515431f853e0b5218ec0dd053109b60e7826d082e364a173c34718710b9617382e50e0d0b1607e82c50642204a16bc0fd0c761bda164c3a70de10b161b0831d063e166a13fca8b14f6077c537413388be04ca13ec0fd05ba0b6c3834035889200d2042c38f0872021203fc07f14e10996024816282c3205c07e89bc828735a437f8819059220a2089c0050aae00142a981130286044404e8131012e343c0208264828700140988143008200cc1a881f31b6d050e2a98096822700142a9811a822311441af40cd9876163463e40a1876e0ecc22883a304c5001600a855f01420014003803d007201040198c3b06e203346db836b06da02ec249853f04920e6c04780a304d2050c03e811302c20f44088416190ae2144380881b07de214a089c85910b61c0c292881c82230f0c2e1861d09b60b1425840a18abe2fac098809701fe0dc406684510a7e14f40a580a107fe0db46d6811300ba0fcc0b0835a814311440a582d701fe04c404b83fb022a0274051801d05be09fc050827d0cd20c2c088835a84fb09f44a6835a819b0dc409883b70762344c2a083fb06660a6c1508115019a0274143437184620d42151c2a30ede03321b6cd0b06cf04c400e828706cd0dae1fc803906cf01041d941b589ce06d20e7c1cf0dd504760e7811c86bf073c5fa4291839e0a42179c1cf1a5d00de17980368283050401b40e181c200da1a8cb89006d0d161bc80368687159c01b4049809200da1a0c1cf12410cfe0e7842c8333073c0cc433b839e174a073c1cf01cd0aae15580368673073c1e243378bee00da19ac1cf18590cce0e786da820b073c08243318a6600da197c1cf09690cae0e78e4a864b073c61a4319839e37ba186c1cf0cb90c0e0e7863285ff073c2b14149839e052217bc1cf19810bd60e7848e85db073c66842e1839e371a16fc1cf09210b662cc803685af073c6ef42d5839e37da169c1cf1b090b2e0e78d428587073c69642c1839e34aa15dc1cf14ed0ae60e78d5a854b073c345429b839e15a2149c1cf17fd09e60e78bdc84e7073c5f1426d839e2f7a048c091006d07d60fa803683e707cc01b414f839e053a0f5c1eb006d07c60f8803683db07b401b41e583ca00da0e0c1c1006d04fe09f80368297073c0a54147839e051a134c1cf04d907160e781c484bf097c01b41cb839e072a0e4c1cf03910806100803683f707ec01b4267894200da0fbc1f7006d098e0e784a484af099c01b4089811200da118c4a3006d0236046803684330c6c68641c3970614245d741bf8116025a0c0cbab162a077c5b1416f9b1604f2099c48d009903be0778c3e81e703bc1ef40e781de122a04cc0ef013103560778d14815f03bc5f9409781de025a050c0ef093d02460778498809b03bc218401d81de007200ac55d009a098c07384bf014209ac057804901e6034c099849312423044351836b012201f432c816f038606fc43b8169002a34dc0788055185a05b45c080d503022ca20e1c5fd0852071c22641bf950e1324544416f95d22e1469b80f11a7e2a32048c4bf111a02445798b911a6e03c469f8a908267013413180e7097e09ac23c8bc28123024436640fb81e22e0a079c04d01ce092407987ad0f76) (q (ReplayFast.packedGroup 6 0x745658019151600840008ab908ae2e941c98d4d0ada1774719401f8126000455c80191516007c00e8acb00860134573803d0042018c01b820304be098404a814b04e6160c2258ba50ade2ebc1c9805a81270064545804d15ce00f40108001157200dc00e8acb077200e45da805904be09840a58147053609cc219844b053e2edc5c18ba5175e2ddc078836f08b204bc270843d0952104a02ccbb500322a2c0008ab9003a2b2c02c8b37006a085c22b844b174a029c5d74059976a008401b801d159606745f48b4d042200540b14039809a2b9c01e803700b2057c25f8035166e0674231814d053e154c3614035806e00e412b803480730064545804d15ce00f4010803702960a6c0d48bb703862ebc1ce803880b30064545804d15ce00f40008ab9006e0074565825f04c2088c114827302962d3459b8ba508960b8c5d740198042007456580011572018c01b8bab00b22cdc03d8bb5013e024c1dc80a1169a02b412f822d05a62e6c00c8bae815b00dc02c8b37034e00d2050c39f04461054295409f803a2b2c0008ab900c6008401b8bab00b22cdc03d8bb5034e080c1068213169a2e6c0f282c1067e0cf41344093803a2b2c02c8b37008e00840008ab900c600dc04a85830b0215842db8157081e116c5d7844b05a60e7c0de8b4c80f7011c10b866e80b300dc0d3867900dd013601b804d033a19e402c806f84762f0a02cc037009a06740108a8b00022ae408480ed0de501365d58b370002007405d801d1596000455c8063006e069c084803504be0b4c1398baf07e22e9201ac015004200dc00e8acb04d2058c0f285ae804300dc0108a8b02e6013401a8284809b00dc0108a8b17562ebc2648bb504760612010c5bf175e05cc33c8183166d000601b80b7009a16f41778037016e2a2c5d5801d1596010c02680590b7a2ebc0f8806f000200840128ae7174a0a6c14f845717062edc5bb80d701f6142413a8b3680df00dc5d580b7151601342de8baf072a07c400a801d1596010c02d856b0b4201bc134820302562f0c1148b3680df00745658037016e2a2c0218bab009a16f45d7839500b615ac2d0819d17062cdc0ac845b03f60acc5ed8b9b16ee2d3417c860e80b316f45d7839503e20ccc18182f3176e0e645d28173033a070c0128b831ace2cdc2ba845b0ba10136026828900b101360268037170602dc5458b19004600745658043031e359c2b685a50ad61684477813d175e10340d18b371ad62f6c5da849b1699016601b80b715162e0c0788015070e2e0c58c828b052e0364573404d809a2c6401b80b715162e0c5d5801d1596010c0c7801504d210bc23c8bae809b00dc5c180b715162c640118bab003a2b2c021818f1ace15ac2bf8203009a2d34033809501260eec0878bb5045a2e6a026c037170602dc5458b19004600745658043031e359c2b585a1093608745da8d6b166d00de5b38037176a13345d54037809a2cdc01b864301cd00de0268b3708c62d9c00e8acb03f208041c5823300de066c13c81cd009236ac01b820b1bf20d2c5cd404d809a0164046820080b3013400e8acb16ce082402c8a8b017205fc0f58b4d0b6a16ec074825880b30fd4073404d81ce2d9c026817f02ea2a2c1698b18809b039c22f8b67078a0074565805915160b4c0fc82010716073c03782cb005e322c11b8b9b002a0d94087887100ba1c640578b83009a071c6f2405980a200de060801d803a005402c8beb040200ec0fb81f906fe114c1d58037082e0ae4068826d03922db42af4059975600742008baf16ce13345da8ba5002a01ac02c83e480d702940518d2480b300741c8838f15162ebc05884790356080200ec06b00b22c6400e8221175602d4545807b002a2ebc1348193085e011459b8215178501ee23c806b80b22c6400e80b5151602cc55c801f02e6095c15c832b176a2f0c6018b371706011422e8d670ad616840aa8d6f17360acc17c8b7680b300740598ab9175602d45458be903ca106459b8293008a107c02c8ba504e606a45e1405981f6007c1c880590ada17747198475175d010600a8268803b02cc034801d00732fac5d2401d86ee0eda006c557003a0a4402083af02a6124c045800d01fa0e0c01c80fd049601ac00d898713260e243ab403981fa0c84138856500360ad4399401d8082022c03d800d0aae03f41c1840304920f1413681f917d61fd40ea803900d6045400d801d054621b405683d701f2042c2cb864b049619944ca406b81fa0b1c138825d0d52096a020c557001a092405f82a50b0e2fac050400d801a01ac305807b01fa0e0c2ab827100820972035c00d00d60b2c0b082ec80d700342ab807b01fa322c12e827100a6010606980f504b500362ab824901fa027c06d820100d602841da804104e60b7c68d800c813f0924294843703ba074c04f8105026e04445a484cd169d027e294834f013e121c314832f086a2c5a21bc2490a5210dc1a78ab5013e121c314832f09aa350204fc1ff026e0c2408880a10206010404f4437849210dc09b81110552133455d44378a520416243810480d71f5c27c806b176d10d669984d5160901b60368bfc809f02cc05b804e8813009414e8d571acd07565d281d5168d00e601c8ceb060f102c073c4091755013622380e7009a0c1a1d1c3a3076110c60258d7e8417082c08783651121) (ReplayFast.packedGroup 6 0x38202fc015048a00e423488350f0e1ca41c14039802a32e407e8839048a00e4717882700be12bc31b880480bf190437e4039802a32e407e883907a20914234867d094e044c37e855306d6046c17481bf09d20dcc01c84d680b3005402c8c470489016607e805900be20ba02cc0fd1972216c0098db9101e0f44188805880bf03f465c885b00260c3c1e88059972e0d642a985e9101d00e62498068802700541a3801507be00e4086805901fa215465c80128073016401c80fd0aae215a01cc01500b203f401c805f106e0d1c28d831500da018438082e90c720b62036c01500b203f402f8837068e36c4329860900ee0b7439d885080c303f400b8d470499017e00a805901fa1c0402f81230dbd017e00a8039068e016407e8701183e20ac07282cf0a0e040434285231916202465f81670ca6005c30485c50b1e0864273826f0a820c2c0dc81ef0436023c05d80ab012d00e600a803880b300543ca801510861c7c00a80591456210c2af8347144e311c3548a0880b3005402f82031086155c51683470a02047c45c8cb900b2289c20180d30da6270c002800900da0ddc1ed85f51856184c03089ec80db10741b84061802a244c2808a2b199e04ec504405f802a263400a805f11720d1c3ca8843191636e450489ed144e00543548a2b0aae28b428d8327183219446298005001206e448a405f802a1e5408f88428027005407e80590dbe1c0407e885105d2017c42b84ab0025017e17480fd0d0a01844158357183e20dc28c877f060a19242f68ccb019e351c02f816880c30ba427480fd0a0a0394286866b0c5a20dc628866104de0adc18b8c8b1011016600a836c8073150c2af402187a22ea200bc01508f2005c07e89091c2a24145d483d1120e32e434f40178fca016400b85570fd1005e00a8017004214143ef82cd0f42058c18d86f302462dec3de834d0072351c66d4017802a1f7c03087e90a02005c3de86f305d21e846dc8162802f005400b87de80c3155c02cc0150fbe1f9c00e87e500b2319c36887bc80b300542af801500421f7c16887e700b21ef40308039061e2dec2a98359170a058c2578cb90fc5018602c8c470f79016600a8c670fbd015e5b18a7b07222d8201bc02f00660802010c0150fb603f447a401f83c20002005c4950001002600a8009003e0eb429e853f00ae0ffc0108be50d0d0026005801f0a7a14fc02b804d0b96016401b80070012155c1a98c3b1972315401f8107055a0bec21f8145058a061c12e846904b500de0268059003e12741bf8c3b006d016609b8261009a0d6c02b82e7026e0984005804d0b96155c6dc8d3d08f61324147822d087e01641f5846b0785002e00f800b08be381a005c01f1c0e11e4212801f0016301c29f805701920184027828680c3002c5fd804d04c200de2ab83528017007c29e853f00ae04dc0368bfd0016008414384791c0e03540304021818e1b74156401f83f2008400f8037009a07e403480b70a96097407881d8806f013407e801f0a3e0b2409186df07a21f3200fc55703f201a404580b3023600dc08a801f06f61fd202cc6890bf6053a02bc057002a155c02681fd04fa076429f831c80af00542ab807d02850136118808d00d10126024884905d61bfa024c0fd05c900e647e80fd0fb900de11684be806b27b44f989ef097a27da013c05308060e12010c55707422fec092822f0791007e034808d0a8a0ef4264851e803b00542af4011841e35cc2d98573008a015a007c3bb091100060108a8b003a2b2c0078baf00022ae40088b19004e018c00f85a70875007e00f8021151600d40208036803f007400080211516007c0078baf1572004458c802700d22b2c01c8b37170603c421e856d0ae2169424288ef05162fdc5cd810f06c6049a01cc021001e00440a881b28043007c000801100d200745658ab900c600dc5d5802104c206841358257166e2e0c03d8bb505860cfc08e80390aa62e6a01cc213021e0d8c4484021806e00040088069003a2b2c55c8063003e2eac0108b3700f62ed4111852d097e00dc000801100d2088c00f801d159600542a982691736084c1324021806e003c037401f801e2ebc00881911631003e0088b1900722a2c007818f1705003e0268021082a00dc00f8b37034605ac00e8001002201a420b816d001e072c6488199009200e45458449174a10cc55c8b191596018c094807f0b5215cc0b2811f0879007e01c8a8b0042111c5db80111632007c2d284411705007e00e8acb00022ae40088b1900722a2c0bc856d003d00e602680111632007456580011572018c01b843117562cdc02c80391769016600e8acb006e01342188b37008e00840d680011572004458c802700d2057c26f83b900b2084c11f8b9a80b3018c04a85810af2020c2ad8268809b000455c8011163201a400e8acb00c600dc111821d176a2cdc5d5803982ee01ea01ac01d159600040088069006e087459b8047043e2e6c1118bb504062c6455c806302f20f346b94021806e301459b802102e606b45458b83006a231c5da4035803a2b2c00084f31571008601b8c05166e004458c8177006e2eac6028b37000200745658ab900c601ec2f08bb4803f03ec21e4019808e085c3364011803e00442258643006a2cda008c01f00b200e40988037175e006401a8b37033a35c400880f28033)))) (q (q (ReplayFast.packedGroup 6 0x196c0328abb08ba083c0ab85b30ae6359c557406581da117c61d867680c700241af4047982a35ca01ec077005300a401dc007025100ae00383b6805306a423c400380ee00ec0ed8207000629d40ce81bb005208945418a7f14d62994084816906c60342014c077033a0102001c03b14f2076c1038451000e299403b803d000600ac53582d505fe04a2001c03d14fa0544532803b14f20194096820703b6001c542836f005201dc14d8a6b14fe031414682b3025204741018003008e29a411582bd021205a437d4003800616cc2e0841102b500f601d8207000e01dc01e82a1029204a201ec03b040e076c18f8a6b14f22994015c007150a2a3c03280290056178c2be8109010100ee03b803b03d202ea01dca650002001c094807703c629bc5f48a75000e2a1401481a9089601040a58203043e088401e8a8314d229ac02380630212043c2118080800f001c03b806900762fac08084490756364a080c0011786126c28f84cf0a8901a60038077076a0e940808beb00d1040600082df057609841398535098a04020a1c2610391040655d81e31635038e1cb80fd0201001e1d7844f00ee2fac1bf80070752038c24381c9043a09842c9801681c7004c69e8009040e0e5419286110b95022e58f81d7154101fe1fe81c480ef030c07183af01c601dc09484450116108403f80128133045408f8094811704a403b80e30186050c22f84610116021c1d68009056207bc60782f5002e091c11a809907fd01de06180e30286004c02b825500be0d0422883390aae026c03b800502d2024a0a1c1291c0e038a03fc05700fe1bbc0a7839103a22c4a071c0010186102c045837b0002102c009800100ae038c2698a8681c70004009805703be038c0a1818081c700040718146829f2d1c1c88b48829b0bd42a04147828e134c2628b68828f2d8c2638bac828b05140a38a7b031e2c120a3c195031229ba0a2ca7f161a062c5aa414387222c4a06fc14308f2005c06f81430002005c0a2819681bf00040a2812901be05ea0a2c0b70815050e0a18479075e04a20a1c0b7011a0ebc00b825308f204f60958012825f063400b412b96c62d941c78b6082531594009412780be026c0098497001202ac18c81c91916323c08880e707a212f41248d32824b0b841f981c11c1103b611c822f026d039e07380fd0f9900d642f80fd01d9005600a803480930054024411d802a07ca08dc01504f9045600a8142822700541644111802a166a086c0150e35042e00a83ce820f005412e4105802a1392080c0150645026e00a809a81f700546e240f9802a27da07ac015108903ce00a8a2e81db005451a40eb802a263a074c0150f2d039e00a88ba81cb00544f740e1802a1de206dc0151069036600a878681a3005437f40cf802a212a064c0150ed1031e00a8990818300544bd40ad802a1d5a054c015100d029e00a87c881430054452409f802a22ba04bc0151121025600a889a8127005438c408f802a265a041c015142501fe53d837914dd01de0638be480df0054075406d802a20e407e8a0a80bf017c037806d01fa01fc383405f80da03f41f3805f00da03f440784af00da03f43e8807707a2004a03bc03f00be0ee4339406d802a017c03680770bb601bc25f801307a22eb2030c015021a018203bc557002a01dc45f807b807e007203bc0150c361e6a02fc01500ee1e6c00a80771092017c31b825a80ef03f402f807700721f4203bc0fd07cd017e03d80fd0e0e005402f824500f603f4434851b010601bc09187d11b7201dc417408380f603f403fccb90e2901ee00a805f048a212451f879b00f601bc036ccb900d901ee00a851b023e22fc6dc89f300ef0afc009406f802a216c07e8a3080db005445f8061109101ae0be801680bf017c00a80fd191622fc030c11f04b9017e64587d1002a0f9c4244059802a00fc1e087c8807f00540098557007200fc425884908d218dc40386ff197221141e884af0c8220a47178d2507aa057c1a484f5178100fe00a8557007200343ce80150aae00e40068a3d002611a465c871d00a6101c1c083d30dae27d41ab8e2f023601ac010400d802a003407c80390aae004c202805307a601643cd80d300be139c65c8a31080e0f44571803f0c7e192430285950bda0e6c0858cc90eb900fe28c85370cca124c1a88beb007e071a02fc3ed0c79016600a805307a6101428c8c2309d21aa42f880cf079e18fc324864508d217b430486b907b2106c1f083770ef202a464b860504f60e6c1d883b31bb211342c6819f176500e601c80fd00be1bec1ab8059002611a407e8cb91b72046c38186f70c02023c1c083d104a217ca02fc00d00be146401c805901fa0ba40308713060a20b2030c05905d2003402f851900b203f40098cb91b7238bc692846900420c1442c402188d2008202fc0150072016407e8557002620c41ab8cb91b7238bc08d871d07ba129c0478502807303f42ab803900b20054009846910c60f4c65c871d080e0e0436b87088073016428282d1002600e468e85d68073003402c82d1061e0da401c850505a219ac07e8251101900e612483591b7900366238039001a03f42ab883e807300540068c470aae2842006cc47002a004c65c824500721b0441a8a0b070211a41e8805f13c636e41ab8e2f01fe046c253808f0be609240068113037e) (ReplayFast.packedGroup 6 0x139c00b800d027e095c044802880a303f40028557011e0144009806d86ba32e4034406b87f21502034c0050079019e228804d03d900be23b845f17f500a61a180bc8037004c014801b005e017c1ae806d0742011400e4063800e0dc202ec25f009d00be017805d002e0154009405d80a2000c12b80510006013a01fc493092a0d42014c03f005e00a402e811f005d017609180da80b70e041e8838c809f02340614045800e0234022404d800e1082025c00706bd011601983b48087001c1974041800e098a01dc007068100e6003830c8067001c118402f81b203f437e40298e1a027a00fc0e901fa1c0a00dc08301fa2102006c0070555001600d800d01fa0014014801e800b001400e4029800e0cc2002c05f0aae00b4002801b01fa014c3548106804703f400fc02f01d1001601c80050036001c006833101cd001600d80fd0052008c04f801f000900be08f80e68053008c00d802581fa0254016851d0481007e46d801c803732e400680fd01e600fc01a801b00da31c40b8865117a603a43ae837706e2007200dcc1f000900561e88bbe801b017c25783b90406004c1e880211a4a2eb2002c0fd001a001402f8053002a00b407b8106802b004c2ab805f01fa005404981111be6383200ac11f003d001610180fd007e004c03d805300be006407d8005000e0dc4118840301fe01340468377194e32dc0da8300801b006c07e800d0aae03e40098007040632e402f801501ca11a407d85ef049e182400b850b188a139c0a082ab02090036016801b001a0072011c09b00bd006e07e8029023e0382008c2a70cd20aba004cab3162607745b0400780060024008800705a60c1a004c01b0086000c043800906320bd40178023010e010c06a82870096004423c8024805f021c18c83ad005e1634675805d01aa1bb4057809c8013006c24e80870006010c004858d19d6035429f80cb0671008e0818bfc803f044c07e81068037008c008801b0026017c234801f05a6030a00dc01b004600442ab800517d602ac61d83ee8037124c01180110036155c009805f08d2026c0888beb1bba0ecc073839b07a212ac313401b804600440ff80a3017200cc00d80048047004402782008023019401d80230022149a01dc023001210a4001402380460984008801700be11ac23c8ba8804700ec0118011175a155c071403b8586148c15d80791819008e01d802305be010415c83c680830b7c1e4402380460e8469c4023807601040088023035234f2011c01100462ea201dc3a1007600241308273019900ee11182210795004600881af008a016c15d80630076019605b800280c700440d7805b029a2fac22a83b707461fd417b853b03ce0a841df405b808a0044004805b034e000a02dc00904e60a140944045802206bc0228009035216f41d3404588f218440a14011802211e413081a906760022008c011093a01fa008c53f008a016c2ab8bfd18aa004c1e8805f08d202ac03180050021018e004833504c20874539801680b702dc214804f8aae049a022c49d07f6011405b80479aa20eca022c013008a011c004833504c2087400b846d14e5011e02283fb093a011c67580d70196013c1b3404787f62fac1d9404580e601c405d4043826204d4004403b86c2239a00fcb65003e2ada016c01d007e0434016803981fa0182016c01d019e1c2409180390219003e09b802d01620e2c007402d805a0e2c12186ef06ea35140d2800e806f0264064402d884e107c20b842b01de00b41c581370162090c0ae8017083e07e402f8037182211ac6a24037884e10ac20f8091003900b61f18145002d00ae0db812e80531f1407e80a0804b06c40354007800e09dc011c013003311a402f4007800e09fc6a9820103f2001c13f8181016200dc02f8c7d002609b41e88dab0023026c073400780a2000e03b8029000e01dc0088003025208a40d18040800701dc0018011093600ec00c851f00ee000c008849b007600642a58007000214840128511008a0e4414e85e30aea00aa00cc44500c50046003812900ee000c00780df04c207bc0008011151a13145434011801e01dc00180df04c207bc0008173000e004400c84c51741006601280010166068c2628b331592011410b805a802301dc00180b3000e2e9c5d68acd0086037c0b9826103de2e142048000801f001c0078a8d174e01945d6400f800e003c0948a79000601dc0598a8714d20eec03380df02e6068c00c8a74801f001c0168023000601dc0078077000602cc003812901be05cc0d1804715822b0c2618010808f010c023805b00cb0e44009405b96662dfc6b280f10b59011e10b8211163d00f640580fd01d5003e5d08b4701662b1c021821100ce003c2c1856f01be05cc6b38b7c805b2c6c0038b1314de000c03b8b15004a2bfc1c8802d01662afa016c0430422019c00785830ade00ae02d817301bd000e05d803d005601dc0f4806501da0a3c113820300d2000c003865b1a7a00b45898af90722164c0228046805b075c045802d168d0196015807703d201a40018007007a196c02081730252068c032828f050603c406281d7011602045a3814f02dd031657f801115f1020609c81d701162d1c0a780450c8d01a6003807709fa2a4c0348c03025101a60038129000600f454d8aa102f20114015807709fa2a4c0f48aa5000e)) (q (ReplayFast.packedGroup 5 0xc4c5418b9707222e5200fc02904ce14a4654801f047a00841a281ed0611008609b802b0bc204cc1408c08803f00a41338ca917d6231c015401985e204941a18beb00ae04a412882050c86009c1948b3080230004004802904ce001c009800d002204dc5f5834512720c242aa801b00c6006401b802706522ac45cc8b9700a62e5200ccbeb0256094416b40118002002405f8001001a01d40088d6c8013000400980030052002409b82d300320df2004c48700ce010c0128008800f154c003400f806600a2003c00100522fec0098001000e008c1e880470017039c091801e800f00040068007026e2fac1d983a50015001e2a88001001a001c1fb800b87d2013a003c00d07520bf41aa4001811a001c016849500160004222803b08e5002e0468065011a001c00783af0015003e006808d027a09541258036801b003c018804100da00cc009800d00be11a40108b65003a154c25b8b9906ca011a020c03100be003c0038307001a012c2278013008212dc00e40418256008412a80468063017c0078261002e11ac0248b80801f017c007803100e200cc016849308ca11e409f805500b613ac5308512806301c42228033008224ac02c8031038e0162020c05d001f01c4222800f04c200ec23b400f80e201bc2228041009a003a038c06900d901be169800280db023412f802980520eda034c0070015018e22f81ab08ed00266998009071e3502030c037095e011a02cc299055e0152006c00d085a13542668bb0800b001402c4049800a012202dc00502350156002811480a700140424051800a1802023c00501e900fe00287c0806f00140544027800a029a012c44f008100362168ba909962eb2005c00b005900160138053001a001400d8557005a017c0858c22800b0094006800501fa037401381170aae13e4029802d1962048419b8036804f003403e4025800e003407e802700c20092011c0071a6618a41544011874232341338046801b00340088023000e00cc031808d04be00a65f58200804700340088c8f00a6100c009805f08d203f401684e900460f44318810706ee00fc32c4023801a008a008c00501fa025c08f80ac801b001407e8027001a0234009807b076e155c646801106ee023c034805b00bd004612f80a3017d0036013800d000a03f4014802d0aae004c02f853f0022028c05280c101c602b43208068802301bc12f80bf011207d400840298a5e01ea013c00700f500366dc800d00be03f400280ad018e1aa460f801a801b03f400280ad001a001407e80d3018d003601680fd000a155c047813b00be014402f8501000e03f400280ad002611a4036802700aa) (q (ReplayFast.packedGroup 3 0x3400a817304ae00ec0018677016a06840d38bad17522dfc55a8ac91666014458a846705b60a5200ac01708da2ea2008c009000e004c006800f0022005c2368005002a011403584e700be21cc3168c2b17520f4401e8557065a00d200ac00d0026001c004800f0022001400b846d1752002e1e8807b0015001600b846d000a018402384bf002900460348256801f001c23c8257035a000a004c001191a00240038445005e095c01c8bfa8013001c00083a1076632342278d511a222fac5fd804b04ae005c71a8118800f0004007801d0002003c03d8001002600340038009002202f400f801b068600645f58037007e) (ReplayFast.packedGroup 1 0xf002200240038013001a00040308047000a0f4412b803b0cee2eb2000c01100660024009800b0022002400380130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20057 : (runProg 6 (evenMask 217) (s20057,get4 s20057 0) p20057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h72 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u104 := (R u112 (R u102 (R u72 Z2090 72) 102) 112)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u108 := (R u112 (R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have good : Claims4 f s20057 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5102 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1147 u94 94),(R Z5697 u106 106),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u45 Z2335 45),Z3716⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5211,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1293,(R Z6843 u92 92),Z1293,Z1293⟩,(R u113 Z2708 113),(R Z4150 u78 78)⟩,⟨⟨(R u109 Z660 109),Z5371,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,Z7419,Z1509,Z1509⟩,(R u43 Z3005 43),(R (R (R Z4912 u76 76) u78 78) u100 100)⟩,⟨⟨Z996,(R Z5529 u124 124),Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3384,(R (R Z4999 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5124 u78 78) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1177,(R Z5751 u124 124),Z1177,Z1177⟩,(R u113 Z2512 113),Z3828⟩,⟨⟨(R u72 Z333 72),Z5245,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1342,(R (R Z6950 u30 30) u94 94),Z1342,Z1342⟩,(R u102 Z2779 102),Z4330⟩,⟨⟨(R u16 Z780 16),(R Z5422 u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1582,(R Z7502 u92 92),Z1582,Z1582⟩,(R u109 Z3139 109),(R (R Z4934 u76 76) u124 124)⟩,⟨⟨Z1021,(R Z5566 u106 106),Z1021,Z1021⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z3472,(R (R (R Z5023 u76 76) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5147 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R (R (R Z5804 u100 100) u106 106) u124 124),Z1196,Z1196⟩,(R u49 Z2531 49),Z3874⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z5275,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R Z7086 u30 30) u94 94),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R Z2838 u120 120),Z4514⟩,⟨⟨Z921,Z5462,Z921,Z921⟩,⟨Z1604,(R (R (R Z7588 u30 30) u92 92) u94 94),Z1604,Z1604⟩,(R (R Z3209 u94 94) u110 110),(R Z4955 u76 76)⟩,⟨⟨Z1078,Z5607,Z1078,Z1078⟩,⟨Z2017,(R Z7835 u104 104),Z2017,Z2017⟩,Z3560,(R Z5059 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5180 u78 78) u106 106) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u72 Z1233 72),(R Z6561 u92 92),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u113 Z2605 113),(R Z4080 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5318 u100 100),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1428,(R (R Z7258 u30 30) u94 94),Z1428,Z1428⟩,(R u49 Z2902 49),(R Z4652 u106 106)⟩,⟨⟨Z970,(R (R Z5496 u106 106) u124 124),Z970,Z970⟩,⟨Z1625,(R (R Z7653 u30 30) u94 94),Z1625,Z1625⟩,Z3322,(R Z4977 u76 76)⟩,⟨⟨Z1111,Z5652,Z1111,Z1111⟩,(R u43 Z2220 43),Z3637,(R (R Z5079 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5106 u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,(R Z5708 u100 100),Z1154,Z1154⟩,(R u45 (R u43 Z2394 43) 45),Z3735⟩,⟨⟨(R u72 Z285 72),(R Z5216 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R (R Z6851 u30 30) u94 94),Z1307,Z1307⟩,(R u113 Z2718 113),(R Z4164 u78 78)⟩,⟨⟨(R u16 Z682 16),(R Z5379 u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1516 u94 94),Z7430,(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z3067,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z1000,(R Z5536 u106 106),Z1000,Z1000⟩,⟨Z1841,(R Z7746 u92 92),Z1841,Z1841⟩,Z3433,(R (R Z5003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5128 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R (R Z5758 u100 100) u124 124),Z1181,Z1181⟩,(R u113 Z2516 113),Z3847⟩,⟨⟨Z340,(R Z5255 u124 124),Z340,Z340⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z6973 u30 30) u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u56 Z2790 56),Z4384⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R (R (R Z7522 u30 30) u92 92) u94 94),Z1586,Z1586⟩,(R u109 Z3147 109),(R Z4940 u76 76)⟩,⟨⟨Z1028,(R Z5576 u106 106),Z1028,Z1028⟩,⟨(R u102 Z1975 102),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3495,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5154 u78 78) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z5816 u100 100),Z1201,Z1201⟩,(R u113 Z2551 113),Z3878⟩,⟨⟨(R u65 Z440 65),(R Z5284 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1416,Z1416⟩,(R u56 Z2846 56),(R Z4544 u124 124)⟩,⟨⟨Z931,(R Z5467 u106 106),Z931,Z931⟩,⟨Z1610,(R (R (R Z7599 u30 30) u94 94) u104 104),Z1610,Z1610⟩,(R Z3235 u64 64),(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z1091,(R Z5614 u124 124),Z1091,Z1091⟩,(R (R (R Z2044 u99 99) u104 104) u111 111),Z3581,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5191 u78 78) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u72 Z1241 72),(R (R Z6739 u30 30) u94 94),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u56 Z2645 56),(R Z4084 u76 76)⟩,⟨⟨(R u16 Z570 16),Z5326,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1432,(R (R Z7262 u30 30) u94 94),Z1432,Z1432⟩,Z2958,(R Z4688 u106 106)⟩,⟨⟨Z983,(R Z5507 u124 124),Z983,Z983⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7657 u30 30) u94 94),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z3339,(R Z4981 u76 76)⟩,⟨⟨Z1125,Z5661,Z1125,Z1125⟩,(R (R u43 Z2225 43) u44 44),Z3658,(R Z5087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5113 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,Z5715,Z1164,Z1164⟩,(R u49 Z2496 49),Z3763⟩,⟨⟨Z320,Z5225,Z320,Z320⟩,⟨Z1315,Z6875,Z1315,Z1315⟩,(R u113 Z2726 113),(R Z4184 u78 78)⟩,⟨⟨Z750,(R Z5388 u100 100),Z750,Z750⟩,⟨Z1574,(R (R Z7453 u30 30) u94 94),Z1574,Z1574⟩,(R (R Z3077 u44 44) u64 64),(R Z4923 u76 76)⟩,⟨⟨Z1004,(R Z5545 u106 106),Z1004,Z1004⟩,⟨Z1850,(R Z7760 u92 92),Z1850,Z1850⟩,Z3452,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5136 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1185,(R Z5771 u124 124),Z1185,Z1185⟩,(R u113 Z2521 113),Z3860⟩,⟨⟨(R u72 Z380 72),(R Z5262 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1360,(R (R Z7001 u30 30) u94 94),Z1360,Z1360⟩,Z2807,Z4432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5448 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,(R (R Z7531 u30 30) u94 94),Z1590,Z1590⟩,(R Z3179 u64 64),(R Z4945 u76 76)⟩,⟨⟨(R Z1037 u92 92),Z5587,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R (R u102 Z1990 102) u104 104) u110 110),(R (R Z7788 u30 30) u94 94),(R (R (R u102 Z1990 102) u104 104) u110 110),(R (R (R u102 Z1990 102) u104 104) u110 110)⟩,Z3501,(R (R (R Z5044 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5159 u78 78) u100 100) u106 106),Z141,Z141⟩,⟨(R u56 Z1210 56),Z5852,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2555 113),Z3882⟩,⟨⟨Z471,(R Z5302 u106 106),Z471,Z471⟩,⟨Z1420,(R (R Z7206 u30 30) u94 94),Z1420,Z1420⟩,(R u56 Z2853 56),Z4564⟩,⟨⟨Z936,(R Z5474 u100 100),Z936,Z936⟩,⟨Z1614,(R (R Z7603 u30 30) u94 94),Z1614,Z1614⟩,(R u128 Z3241 128),(R Z4966 u76 76)⟩,⟨⟨Z1096,(R (R Z5622 u100 100) u124 124),Z1096,Z1096⟩,(R u56 Z2055 56),Z3613,(R (R Z5070 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1255,Z6786,Z1255,Z1255⟩,Z2652,(R (R Z4110 u76 76) u124 124)⟩,⟨⟨(R u16 Z582 16),Z5342,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1466,(R Z7280 u104 104),Z1466,Z1466⟩,Z2965,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z988,Z5511,Z988,Z988⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7678,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z3355,(R (R Z4988 u76 76) u124 124)⟩,⟨⟨Z1133,(R Z5666 u106 106),Z1133,Z1133⟩,(R u45 Z2306 45),Z3684,(R Z5091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5117 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1170,(R (R Z5740 u106 106) u124 124),Z1170,Z1170⟩,(R u113 Z2508 113),Z3800⟩,⟨⟨(R u72 Z329 72),Z5233,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1322,Z6934,Z1322,Z1322⟩,Z2769,(R Z4232 u106 106)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5415 u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1578,(R (R Z7457 u30 30) u94 94),Z1578,Z1578⟩,(R u45 Z3115 45),(R Z4927 u76 76)⟩,⟨⟨Z1008,(R (R Z5553 u100 100) u106 106),Z1008,Z1008⟩,⟨(R Z1862 u44 44),(R (R Z7771 u30 30) u94 94),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z3460,(R (R Z5015 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5141 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R Z5777 u106 106),Z1190,Z1190⟩,(R u49 Z2525 49),Z3864⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5268 u100 100),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1385,(R (R Z7005 u30 30) u94 94),Z1385,Z1385⟩,(R Z2834 u120 120),Z4488⟩,⟨⟨Z901,Z5454,Z901,Z901⟩,⟨Z1600,(R Z7568 u92 92),Z1600,Z1600⟩,(R Z3183 u30 30),(R Z4951 u76 76)⟩,⟨⟨Z1042,Z5596,Z1042,Z1042⟩,⟨Z1996,(R Z7805 u104 104),Z1996,Z1996⟩,Z3540,(R (R Z5055 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5172 u78 78) u106 106),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1222 u8 8),(R Z5872 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u49 Z2576 49),Z3886⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5313,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1424,(R (R Z7239 u30 30) u94 94),Z1424,Z1424⟩,(R (R u56 Z2862 56) u64 64),Z4584⟩,⟨⟨Z960,(R Z5480 u100 100),Z960,Z960⟩,⟨Z1618,(R Z7648 u92 92),Z1618,Z1618⟩,(R u128 Z3294 128),(R (R Z4970 u76 76) u100 100)⟩,⟨⟨Z1102,(R (R Z5640 u106 106) u124 124),Z1102,Z1102⟩,(R Z2176 u44 44),Z3619,(R Z5074 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5206,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R (R Z6809 u30 30) u94 94),Z1283,Z1283⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4124 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z5360 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1503,(R (R Z7402 u30 30) u94 94),Z1503,Z1503⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z992,Z5521,Z992,Z992⟩,⟨Z1745,(R (R Z7703 u30 30) u94 94),Z1745,Z1745⟩,Z3373,(R Z4992 u76 76)⟩,⟨⟨(R Z1143 u94 94),(R (R Z5674 u100 100) u106 106),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u109 Z2325 109),Z3710,(R (R Z5096 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5103 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R Z5705 u124 124),Z1148,Z1148⟩,(R u45 Z2336 45),Z3719⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5212,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1302,(R (R Z6848 u30 30) u94 94),Z1302,Z1302⟩,(R u113 Z2712 113),(R Z4152 u78 78)⟩,⟨⟨(R u109 Z663 109),Z5372,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1513 u94 94),(R Z7424 u92 92),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u43 Z3007 43),(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z997,Z5530,Z997,Z997⟩,⟨(R u43 Z1792 43),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z3385,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5125 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1178,Z5752,Z1178,Z1178⟩,(R u113 Z2513 113),Z3829⟩,⟨⟨(R u72 Z334 72),Z5246,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,Z6959,Z1353,Z1353⟩,(R u102 Z2780 102),Z4332⟩,⟨⟨(R u16 Z783 16),(R Z5425 u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1583,(R (R Z7503 u30 30) u94 94),Z1583,Z1583⟩,(R u109 Z3141 109),(R Z4935 u76 76)⟩,⟨⟨Z1022,(R Z5569 u124 124),Z1022,Z1022⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7777 u30 30) u94 94),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z3488,(R (R (R Z5026 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5148 u78 78) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,(R (R Z5805 u100 100) u106 106),Z1197,Z1197⟩,(R u49 Z2532 49),Z3875⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z5276,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R Z7098 u30 30) u94 94),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u56 Z2841 56),Z4516⟩,⟨⟨Z923,Z5463,Z923,Z923⟩,⟨Z1606,(R Z7589 u92 92),Z1606,Z1606⟩,Z3211,(R Z4956 u76 76)⟩,⟨⟨Z1082,(R Z5608 u100 100),Z1082,Z1082⟩,Z2018,Z3572,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5181 u78 78) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1235 72),(R (R Z6589 u30 30) u94 94),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u113 Z2614 113),(R Z4081 u76 76)⟩,⟨⟨(R u43 Z519 43),Z5320,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1429,(R (R (R Z7259 u30 30) u94 94) u104 104),Z1429,Z1429⟩,(R u113 Z2928 113),(R Z4664 u124 124)⟩,⟨⟨Z971,(R Z5497 u106 106),Z971,Z971⟩,⟨(R u16 Z1631 16),(R (R (R Z7654 u30 30) u94 94) u104 104),(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z3325,(R Z4978 u76 76)⟩,⟨⟨Z1114,Z5653,Z1114,Z1114⟩,(R u43 Z2222 43),Z3641,(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5108 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1156,Z5710,Z1156,Z1156⟩,(R u45 (R u43 Z2395 43) 45),Z3737⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z5219 u124 124),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1309,(R (R Z6852 u30 30) u94 94),Z1309,Z1309⟩,(R u113 Z2719 113),(R (R Z4166 u78 78) u106 106)⟩,⟨⟨(R Z696 u30 30),Z5381,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1517 u94 94),(R (R Z7435 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1001,Z5540,Z1001,Z1001⟩,⟨Z1843,(R (R Z7754 u92 92) u104 104),Z1843,Z1843⟩,Z3434,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5129 u78 78) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5759 u100 100),Z1182,Z1182⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨Z343,Z5256,Z343,Z343⟩,⟨(R Z1357 u92 92),Z6977,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u56 Z2795 56),Z4416⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5433,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,(R Z7523 u92 92),Z1587,Z1587⟩,(R u109 Z3150 109),(R Z4941 u76 76)⟩,⟨⟨Z1031,(R Z5584 u124 124),Z1031,Z1031⟩,⟨(R u102 Z1976 102),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3496,(R (R Z5039 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5155 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1205 56),(R (R Z5840 u106 106) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2552 113),Z3879⟩,⟨⟨(R u65 Z449 65),(R Z5292 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1417,(R (R Z7141 u30 30) u94 94),Z1417,Z1417⟩,(R u56 Z2847 56),Z4548⟩,⟨⟨Z932,(R Z5470 u124 124),Z932,Z932⟩,⟨Z1611,(R (R Z7600 u30 30) u94 94),Z1611,Z1611⟩,(R Z3236 u64 64),(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1093,Z5615,Z1093,Z1093⟩,(R (R Z2046 u104 104) u111 111),Z3589,(R (R Z5064 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5192 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u72 Z1244 72),(R (R Z6755 u30 30) u94 94),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u56 Z2646 56),(R (R Z4088 u76 76) u100 100)⟩,⟨⟨(R u16 Z571 16),Z5330,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1433,(R (R Z7263 u30 30) u94 94),Z1433,Z1433⟩,Z2959,(R Z4692 u106 106)⟩,⟨⟨Z984,Z5508,Z984,Z984⟩,⟨(R u128 Z1660 128),(R (R Z7658 u30 30) u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,Z3351,(R (R Z4982 u76 76) u100 100)⟩,⟨⟨Z1127,Z5662,Z1127,Z1127⟩,(R u45 Z2297 45),Z3665,(R Z5088 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5114 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z5716,Z1165,Z1165⟩,(R u49 Z2505 49),Z3765⟩,⟨⟨(R Z321 u8 8),(R Z5226 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1316,(R (R Z6892 u30 30) u94 94),Z1316,Z1316⟩,Z2734,(R Z4188 u78 78)⟩,⟨⟨Z764,(R Z5400 u124 124),Z764,Z764⟩,⟨Z1575,(R (R Z7454 u30 30) u94 94),Z1575,Z1575⟩,(R (R Z3078 u44 44) u64 64),(R Z4924 u76 76)⟩,⟨⟨Z1005,(R Z5548 u124 124),Z1005,Z1005⟩,⟨Z1853,(R Z7761 u92 92),Z1853,Z1853⟩,Z3454,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5137 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z5772,Z1187,Z1187⟩,Z2522,Z3861⟩,⟨⟨(R u72 Z382 72),(R Z5265 u124 124),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1362,(R (R Z7002 u30 30) u94 94),Z1362,Z1362⟩,Z2828,Z4462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5451 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,(R (R (R Z7533 u30 30) u94 94) u104 104),Z1591,Z1591⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4946 u76 76) u106 106)⟩,⟨⟨(R Z1039 u92 92),Z5588,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R u102 Z1991 102) u104 104) u110 110),(R (R Z7789 u30 30) u94 94),(R (R (R u102 Z1991 102) u104 104) u110 110),(R (R (R u102 Z1991 102) u104 104) u110 110)⟩,Z3505,(R (R Z5045 u76 76) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5162 u78 78) u100 100) u124 124),Z156,Z156⟩,⟨(R u56 Z1214 56),(R (R Z5860 u106 106) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u113 Z2556 113),Z3883⟩,⟨⟨Z472,(R Z5310 u124 124),Z472,Z472⟩,⟨Z1421,Z7215,Z1421,Z1421⟩,(R u56 Z2856 56),(R Z4566 u106 106)⟩,⟨⟨Z941,(R (R Z5475 u100 100) u106 106),Z941,Z941⟩,⟨Z1615,Z7609,Z1615,Z1615⟩,(R u128 Z3246 128),(R Z4967 u76 76)⟩,⟨⟨Z1098,(R Z5623 u100 100),Z1098,Z1098⟩,(R u45 (R u43 Z2103 43) 45),Z3614,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5199 u100 100),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1267,Z6788,Z1267,Z1267⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R Z589 u44 44),(R Z5349 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1477,Z7284,Z1477,Z1477⟩,Z2971,(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z989,(R Z5512 u100 100),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z3357,(R Z4989 u76 76)⟩,⟨⟨Z1134,(R Z5669 u124 124),Z1134,Z1134⟩,(R u45 Z2309 45),Z3686,(R Z5092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5118 u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,(R Z5741 u106 106),Z1172,Z1172⟩,(R u113 Z2509 113),Z3823⟩,⟨⟨(R u72 Z330 72),Z5237,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1323,(R (R Z6937 u30 30) u94 94),Z1323,Z1323⟩,(R u102 Z2770 102),(R Z4244 u124 124)⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z5416 u124 124),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1579,(R (R Z7458 u30 30) u94 94),Z1579,Z1579⟩,(R u45 Z3121 45),(R (R Z4928 u76 76) u100 100)⟩,⟨⟨Z1009,(R (R Z5556 u100 100) u124 124),Z1009,Z1009⟩,⟨Z1890,(R (R Z7772 u30 30) u94 94),Z1890,Z1890⟩,Z3463,(R (R Z5018 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5142 u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5778 u106 106),Z1193,Z1193⟩,(R u49 Z2526 49),Z3866⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5270,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1397,(R (R Z7006 u30 30) u94 94),Z1397,Z1397⟩,(R Z2835 u120 120),(R Z4492 u106 106)⟩,⟨⟨Z906,Z5457,Z906,Z906⟩,⟨Z1601,(R (R Z7569 u30 30) u94 94),Z1601,Z1601⟩,(R (R Z3184 u30 30) u64 64),(R Z4952 u76 76)⟩,⟨⟨Z1044,Z5597,Z1044,Z1044⟩,⟨Z2006,Z7809,Z2006,Z2006⟩,Z3545,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5175 u78 78) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1228,(R Z6309 u92 92),Z1228,Z1228⟩,(R u49 Z2579 49),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5315,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1425,(R (R (R Z7248 u30 30) u92 92) u94 94),Z1425,Z1425⟩,(R (R u56 Z2864 56) u64 64),Z4588⟩,⟨⟨Z962,(R Z5488 u106 106),Z962,Z962⟩,⟨Z1620,(R Z7649 u92 92),Z1620,Z1620⟩,(R u128 (R u112 Z3300 112) 128),(R Z4972 u76 76)⟩,⟨⟨Z1105,(R Z5642 u106 106),Z1105,Z1105⟩,(R Z2177 u44 44),Z3620,(R Z5076 u78 78)⟩⟩,⟨⟨⟨Z247,Z5207,Z247,Z247⟩,⟨Z1284,(R (R Z6820 u30 30) u94 94),Z1284,Z1284⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4138 u78 78)⟩,⟨⟨(R u45 Z634 45),Z5362,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1504,Z7406,Z1504,Z1504⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z993,Z5522,Z993,Z993⟩,⟨(R Z1754 u38 38),(R (R (R Z7733 u30 30) u92 92) u94 94),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z3375,(R (R Z4993 u76 76) u100 100)⟩,⟨⟨Z1144,(R Z5687 u106 106),Z1144,Z1144⟩,(R u109 Z2326 109),Z3712,(R (R Z5099 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5104 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,(R Z5706 u124 124),Z1149,Z1149⟩,(R u45 Z2339 45),Z3722⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z5213 u100 100),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1305,(R (R Z6849 u30 30) u94 94),Z1305,Z1305⟩,(R u113 Z2713 113),(R (R Z4154 u78 78) u100 100)⟩,⟨⟨(R u109 Z664 109),(R Z5373 u100 100),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1514 u94 94),(R (R Z7425 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u43 Z3009 43),(R (R (R Z4915 u76 76) u78 78) u106 106)⟩,⟨⟨Z998,Z5531,Z998,Z998⟩,⟨Z1838,(R (R (R Z7738 u30 30) u92 92) u94 94),Z1838,Z1838⟩,Z3388,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5126 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1179,(R Z5754 u100 100),Z1179,Z1179⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨(R u72 Z335 72),Z5248,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z6962 u30 30) u94 94),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R Z2782 u120 120),(R Z4357 u124 124)⟩,⟨⟨(R u16 Z789 16),(R Z5428 u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1584,Z7507,Z1584,Z1584⟩,(R u109 Z3143 109),(R Z4936 u76 76)⟩,⟨⟨Z1025,Z5570,Z1025,Z1025⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7778 u30 30) u94 94),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z3489,(R (R Z5027 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5150 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R (R Z5806 u100 100) u106 106),Z1198,Z1198⟩,(R u113 Z2549 113),Z3876⟩,⟨⟨(R u1 Z414 1),(R (R Z5279 u100 100) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R (R Z7128 u30 30) u92 92) u94 94),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u56 Z2843 56),Z4528⟩,⟨⟨Z926,(R Z5464 u100 100),Z926,Z926⟩,⟨Z1608,(R (R Z7597 u30 30) u94 94),Z1608,Z1608⟩,(R Z3232 u64 64),(R (R Z4957 u76 76) u100 100)⟩,⟨⟨Z1089,Z5610,Z1089,Z1089⟩,Z2021,Z3575,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5182 u78 78) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1238,(R (R Z6722 u30 30) u94 94),Z1238,Z1238⟩,Z2628,(R Z4082 u76 76)⟩,⟨⟨(R u43 Z522 43),(R Z5321 u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1430,(R (R Z7260 u30 30) u94 94),Z1430,Z1430⟩,(R (R Z2942 u105 105) u123 123),Z4668⟩,⟨⟨Z972,(R Z5498 u106 106),Z972,Z972⟩,⟨(R u16 Z1633 16),(R (R Z7655 u30 30) u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z3335,(R Z4979 u76 76)⟩,⟨⟨Z1122,(R Z5657 u106 106),Z1122,Z1122⟩,(R u43 Z2223 43),Z3654,(R (R Z5085 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5109 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1160,(R Z5711 u106 106),Z1160,Z1160⟩,(R u49 Z2490 49),Z3739⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5220,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1310,(R (R Z6853 u30 30) u94 94),Z1310,Z1310⟩,(R u113 Z2720 113),(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z724,(R (R Z5384 u100 100) u106 106),Z724,Z724⟩,⟨Z1572,(R (R (R Z7444 u30 30) u92 92) u94 94),Z1572,Z1572⟩,(R (R Z3075 u44 44) u64 64),(R Z4921 u76 76)⟩,⟨⟨Z1002,(R Z5542 u100 100),Z1002,Z1002⟩,⟨Z1847,(R (R Z7756 u92 92) u104 104),Z1847,Z1847⟩,Z3437,(R (R Z5006 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5132 u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R Z5760 u100 100),Z1183,Z1183⟩,(R u113 Z2518 113),Z3858⟩,⟨⟨Z346,Z5257,Z346,Z346⟩,⟨(R Z1358 u94 94),Z6978,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u56 Z2796 56),Z4426⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5440 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,(R Z7526 u92 92),Z1588,Z1588⟩,(R u109 Z3151 109),(R Z4942 u76 76)⟩,⟨⟨Z1034,(R Z5585 u124 124),Z1034,Z1034⟩,⟨(R u102 Z1979 102),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z3498,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5156 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R Z5842 u106 106),Z1206,Z1206⟩,(R u113 Z2553 113),Z3880⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5300 u106 106) u124 124),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1418,(R (R Z7142 u30 30) u94 94),Z1418,Z1418⟩,(R u56 Z2850 56),Z4552⟩,⟨⟨Z933,Z5471,Z933,Z933⟩,⟨Z1612,(R (R Z7601 u30 30) u94 94),Z1612,Z1612⟩,Z3237,(R Z4964 u76 76)⟩,⟨⟨Z1094,Z5616,Z1094,Z1094⟩,(R (R (R Z2047 u99 99) u104 104) u111 111),Z3591,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5193,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1249 u120 120),(R Z6758 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u56 Z2647 56),(R Z4096 u76 76)⟩,⟨⟨(R u16 Z576 16),(R Z5331 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1434,Z7269,Z1434,Z1434⟩,Z2962,(R Z4728 u124 124)⟩,⟨⟨Z985,Z5509,Z985,Z985⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z7662,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,Z3352,(R Z4984 u76 76)⟩,⟨⟨Z1128,(R Z5663 u100 100),Z1128,Z1128⟩,(R u45 Z2299 45),Z3680,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5115 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1166,(R (R Z5719 u100 100) u106 106),Z1166,Z1166⟩,(R u113 Z2506 113),Z3769⟩,⟨⟨(R Z323 u8 8),(R Z5229 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1317,(R (R Z6908 u30 30) u94 94),Z1317,Z1317⟩,(R u56 Z2749 56),Z4216⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R (R Z5405 u106 106) u124 124),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨Z1576,(R (R (R Z7455 u30 30) u94 94) u104 104),Z1576,Z1576⟩,Z3105,(R Z4925 u76 76)⟩,⟨⟨Z1006,Z5549,Z1006,Z1006⟩,⟨Z1856,(R (R Z7769 u30 30) u94 94),Z1856,Z1856⟩,Z3456,(R (R Z5012 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5138 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,Z5773,Z1188,Z1188⟩,(R u49 Z2523 49),Z3862⟩,⟨⟨(R u72 Z385 72),Z5266,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1365,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1365,Z1365⟩,Z2831,Z4466⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,(R (R Z7534 u30 30) u94 94),Z1592,Z1592⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4949 u76 76) u124 124)⟩,⟨⟨(R Z1040 u92 92),(R Z5592 u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R (R u102 Z1993 102) u104 104) u110 110),(R (R Z7791 u30 30) u94 94),(R (R (R u102 Z1993 102) u104 104) u110 110),(R (R (R u102 Z1993 102) u104 104) u110 110)⟩,Z3517,(R (R Z5046 u76 76) u106 106)⟩⟩,⟨⟨⟨Z161,(R (R Z5163 u78 78) u100 100),Z161,Z161⟩,⟨(R u56 Z1216 56),(R (R Z5861 u106 106) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u113 Z2557 113),Z3884⟩,⟨⟨Z475,(R Z5311 u124 124),Z475,Z475⟩,⟨Z1422,(R (R Z7218 u30 30) u94 94),Z1422,Z1422⟩,(R u56 Z2859 56),(R Z4568 u106 106)⟩,⟨⟨Z958,(R (R Z5478 u100 100) u124 124),Z958,Z958⟩,⟨Z1616,(R (R (R Z7643 u30 30) u92 92) u94 94),Z1616,Z1616⟩,(R (R Z3263 u111 111) u123 123),(R Z4968 u76 76)⟩,⟨⟨Z1099,(R Z5635 u124 124),Z1099,Z1099⟩,(R u45 (R u43 Z2114 43) 45),Z3615,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5202 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R (R Z6797 u30 30) u94 94),Z1278,Z1278⟩,(R (R Z2676 u120 120) u124 124),(R Z4116 u76 76)⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R Z1489 u30 30),Z7399,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z990,(R Z5518 u124 124),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7697 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3359,(R Z4990 u76 76)⟩,⟨⟨Z1140,Z5670,Z1140,Z1140⟩,(R u45 Z2311 45),Z3707,(R (R Z5093 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5120 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,(R Z5742 u106 106),Z1175,Z1175⟩,(R u113 Z2510 113),Z3826⟩,⟨⟨(R u72 Z331 72),(R Z5241 u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1327,Z6939,Z1327,Z1327⟩,(R u102 Z2777 102),Z4248⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5417,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨Z1580,(R (R Z7459 u30 30) u94 94),Z1580,Z1580⟩,(R u109 Z3134 109),(R Z4930 u76 76)⟩,⟨⟨Z1016,(R Z5557 u100 100),Z1016,Z1016⟩,⟨(R u45 Z1904 45),(R (R Z7773 u30 30) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3464,(R Z5019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5145 u78 78) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,(R Z5786 u124 124),Z1194,Z1194⟩,(R u49 Z2528 49),Z3868⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5271 u106 106),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z7007 u30 30) u94 94),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R Z2836 u120 120),Z4508⟩,⟨⟨Z907,(R Z5458 u106 106),Z907,Z907⟩,⟨Z1602,Z7574,Z1602,Z1602⟩,(R u128 Z3186 128),(R Z4953 u76 76)⟩,⟨⟨Z1065,Z5598,Z1065,Z1065⟩,⟨Z2009,Z7828,Z2009,Z2009⟩,Z3546,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5176 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1229,(R (R (R Z6533 u30 30) u92 92) u94 94),Z1229,Z1229⟩,(R u49 Z2588 49),(R Z4056 u76 76)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5316,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1426,(R Z7255 u92 92),Z1426,Z1426⟩,(R (R u56 Z2865 56) u64 64),(R Z4616 u100 100)⟩,⟨⟨Z967,Z5492,Z967,Z967⟩,⟨Z1622,(R Z7650 u92 92),Z1622,Z1622⟩,(R u128 (R u112 Z3306 112) 128),(R (R Z4973 u76 76) u106 106)⟩,⟨⟨Z1107,(R Z5650 u124 124),Z1107,Z1107⟩,(R Z2178 u44 44),Z3633,(R Z5077 u78 78)⟩⟩,⟨⟨⟨Z264,Z5208,Z264,Z264⟩,⟨Z1286,(R (R Z6830 u30 30) u94 94),Z1286,Z1286⟩,(R u49 Z2687 49),(R Z4146 u78 78)⟩,⟨⟨(R u109 Z657 109),Z5363,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z7411,Z1506,Z1506⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z994,Z5525,Z994,Z994⟩,⟨(R Z1756 u38 38),(R (R (R Z7734 u30 30) u92 92) u94 94),(R Z1756 u38 38),(R Z1756 u38 38)⟩,Z3380,(R Z4995 u76 76)⟩,⟨⟨(R Z1145 u94 94),(R (R Z5695 u106 106) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u109 Z2327 109),Z3713,(R Z5100 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5105 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,Z5707,Z1153,Z1153⟩,(R u45 (R u43 Z2393 43) 45),Z3733⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z5215,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1306,(R (R (R Z6850 u30 30) u94 94) u104 104),Z1306,Z1306⟩,(R u113 Z2714 113),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R Z665 u78 78),Z5375,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1515 u94 94),Z7429,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u43 Z3018 43),(R (R (R Z4918 u76 76) u78 78) u124 124)⟩,⟨⟨Z999,Z5532,Z999,Z999⟩,⟨Z1840,(R (R (R Z7739 u30 30) u92 92) u94 94),Z1840,Z1840⟩,Z3432,(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5127 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R (R Z5755 u100 100) u106 106),Z1180,Z1180⟩,(R u113 Z2515 113),Z3831⟩,⟨⟨(R u72 Z336 72),(R Z5252 u106 106),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R Z1355 u92 92) u94 94),Z6967,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2787,Z4370⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z5429,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1585,Z7508,Z1585,Z1585⟩,(R u109 Z3145 109),(R Z4937 u76 76)⟩,⟨⟨Z1027,(R (R Z5574 u106 106) u124 124),Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R (R Z7779 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3491,(R (R Z5028 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5151 u78 78) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R (R Z5814 u100 100) u124 124),Z1199,Z1199⟩,(R u113 Z2550 113),Z3877⟩,⟨⟨(R u65 Z437 65),(R (R Z5282 u100 100) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R (R Z7138 u30 30) u94 94),Z1414,Z1414⟩,(R u56 Z2844 56),(R Z4532 u106 106)⟩,⟨⟨Z930,Z5466,Z930,Z930⟩,⟨Z1609,(R (R Z7598 u30 30) u94 94),Z1609,Z1609⟩,(R Z3234 u64 64),(R Z4959 u76 76)⟩,⟨⟨Z1090,(R Z5611 u106 106),Z1090,Z1090⟩,(R (R (R Z2043 u99 99) u104 104) u111 111),Z3579,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5190 u78 78) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u72 Z1239 72),Z6724,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u56 Z2640 56),(R Z4083 u76 76)⟩,⟨⟨(R u43 Z531 43),(R Z5324 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1431,(R (R Z7261 u30 30) u94 94),Z1431,Z1431⟩,Z2946,(R (R Z4684 u106 106) u124 124)⟩,⟨⟨Z980,(R Z5506 u124 124),Z980,Z980⟩,⟨(R u16 Z1642 16),(R (R Z7656 u30 30) u94 94),(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z3337,(R Z4980 u76 76)⟩,⟨⟨Z1124,(R Z5660 u124 124),Z1124,Z1124⟩,(R u43 Z2224 43),Z3656,(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5112 u78 78) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R Z5714 u124 124),Z1161,Z1161⟩,(R u49 Z2495 49),Z3756⟩,⟨⟨Z300,Z5221,Z300,Z300⟩,⟨Z1311,(R (R Z6854 u30 30) u94 94),Z1311,Z1311⟩,(R u113 Z2725 113),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u16 Z732 16),(R (R Z5387 u100 100) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1573,(R Z7448 u92 92),Z1573,Z1573⟩,(R Z3076 u44 44),(R Z4922 u76 76)⟩,⟨⟨Z1003,Z5544,Z1003,Z1003⟩,⟨Z1849,(R (R Z7757 u92 92) u104 104),Z1849,Z1849⟩,Z3439,(R (R Z5009 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5135 u78 78) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z5768 u106 106),Z1184,Z1184⟩,(R u113 Z2519 113),Z3859⟩,⟨⟨Z352,Z5258,Z352,Z352⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z6992 u30 30) u92 92) u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u56 Z2797 56),Z4430⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5444,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,(R Z7528 u92 92),Z1589,Z1589⟩,Z3158,(R (R Z4943 u76 76) u100 100)⟩,⟨⟨(R Z1036 u92 92),Z5586,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1988 102),(R (R Z7787 u30 30) u94 94),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z3500,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5158 u78 78) u100 100),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R u56 Z1208 56),(R Z5850 u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨Z459,(R Z5301 u106 106),Z459,Z459⟩,⟨Z1419,(R (R Z7193 u30 30) u94 94),Z1419,Z1419⟩,(R u56 Z2852 56),(R Z4556 u100 100)⟩,⟨⟨Z934,Z5472,Z934,Z934⟩,⟨Z1613,(R (R Z7602 u30 30) u94 94),Z1613,Z1613⟩,(R u128 Z3239 128),(R Z4965 u76 76)⟩,⟨⟨Z1095,(R (R Z5619 u100 100) u106 106),Z1095,Z1095⟩,(R (R Z2048 u99 99) u111 111),Z3596,(R (R Z5067 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5197,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z6784 u30 30) u94 94),Z1254,Z1254⟩,Z2648,(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R u16 Z577 16),(R Z5337 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1437,(R Z7278 u104 104),Z1437,Z1437⟩,Z2963,Z4732⟩,⟨⟨Z986,Z5510,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7675 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z3353,(R (R Z4985 u76 76) u106 106)⟩,⟨⟨Z1131,Z5665,Z1131,Z1131⟩,(R u45 Z2300 45),Z3683,(R Z5090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5116 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R Z5732 u106 106),Z1167,Z1167⟩,(R u113 Z2507 113),Z3794⟩,⟨⟨(R u72 Z328 72),(R Z5232 u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1321,Z6933,Z1321,Z1321⟩,(R u102 Z2768 102),Z4228⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R Z5407 u106 106),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1577,(R (R Z7456 u30 30) u94 94),Z1577,Z1577⟩,(R u45 Z3108 45),(R Z4926 u76 76)⟩,⟨⟨Z1007,Z5550,Z1007,Z1007⟩,⟨(R Z1858 u44 44),(R (R (R Z7770 u30 30) u94 94) u104 104),(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z3458,(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5139 u78 78) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1189,(R (R Z5776 u106 106) u124 124),Z1189,Z1189⟩,(R u49 Z2524 49),Z3863⟩,⟨⟨(R u72 Z391 72),Z5267,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1383,(R (R Z7004 u30 30) u94 94),Z1383,Z1383⟩,Z2833,Z4476⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5453,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,(R (R Z7535 u30 30) u94 94),Z1599,Z1599⟩,(R (R Z3182 u30 30) u64 64),(R Z4950 u76 76)⟩,⟨⟨(R Z1041 u92 92),(R Z5595 u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R (R u102 Z1995 102) u104 104) u110 110),(R (R Z7792 u30 30) u94 94),(R (R (R u102 Z1995 102) u104 104) u110 110),(R (R (R u102 Z1995 102) u104 104) u110 110)⟩,Z3519,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5164 u78 78) u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1219 56),(R Z5862 u106 106),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u113 Z2558 113),Z3885⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨Z1423,(R (R Z7229 u30 30) u94 94),Z1423,Z1423⟩,(R (R u56 Z2861 56) u64 64),(R Z4580 u124 124)⟩,⟨⟨Z959,(R Z5479 u100 100),Z959,Z959⟩,⟨Z1617,(R Z7647 u92 92),Z1617,Z1617⟩,(R u128 (R u112 Z3293 112) 128),(R Z4969 u76 76)⟩,⟨⟨Z1101,Z5636,Z1101,Z1101⟩,Z2175,Z3616,(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5205 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1281,Z6801,Z1281,Z1281⟩,(R (R Z2677 u100 100) u120 120),(R Z4120 u76 76)⟩,⟨⟨(R u45 Z622 45),(R Z5357 u106 106),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1490 u30 30),(R Z7401 u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2994 u124 124),(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z991,Z5519,Z991,Z991⟩,⟨Z1731,(R (R Z7701 u30 30) u94 94),Z1731,Z1731⟩,Z3372,(R Z4991 u76 76)⟩,⟨⟨(R Z1142 u94 94),Z5671,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 Z2312 45),Z3708,(R Z5095 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5121 u78 78) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1176,(R Z5750 u124 124),Z1176,Z1176⟩,(R u113 Z2511 113),Z3827⟩,⟨⟨(R u72 Z332 72),(R Z5244 u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1341,Z6942,Z1341,Z1341⟩,Z2778,Z4252⟩,⟨⟨(R u16 Z778 16),Z5421,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1581,(R (R Z7492 u30 30) u94 94),Z1581,Z1581⟩,(R u109 Z3137 109),(R (R Z4931 u76 76) u106 106)⟩,⟨⟨Z1019,(R Z5558 u100 100),Z1019,Z1019⟩,⟨(R Z1913 u38 38),(R (R Z7774 u30 30) u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,Z3465,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5146 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R Z5787 u124 124),Z1195,Z1195⟩,(R u49 Z2530 49),Z3873⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z5274 u124 124),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R Z7073 u30 30) u94 94),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R Z2837 u120 120),Z4512⟩,⟨⟨Z920,(R Z5461 u124 124),Z920,Z920⟩,⟨Z1603,Z7575,Z1603,Z1603⟩,(R u128 Z3195 128),(R Z4954 u76 76)⟩,⟨⟨Z1070,Z5606,Z1070,Z1070⟩,⟨Z2012,(R Z7834 u104 104),Z2012,Z2012⟩,Z3553,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5177 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1230 72),(R Z6549 u92 92),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u113 Z2602 113),(R Z4076 u76 76)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5317,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1427,(R (R Z7257 u30 30) u94 94),Z1427,Z1427⟩,(R (R u56 Z2866 56) u64 64),(R Z4620 u100 100)⟩,⟨⟨Z968,Z5493,Z968,Z968⟩,⟨Z1624,(R (R Z7652 u30 30) u94 94),Z1624,Z1624⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z4976 u76 76) u124 124)⟩,⟨⟨Z1108,(R Z5651 u124 124),Z1108,Z1108⟩,(R Z2179 u44 44),Z3635,(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5210,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1290,(R (R (R Z6839 u30 30) u92 92) u94 94),Z1290,Z1290⟩,(R u49 Z2700 49),(R Z4148 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z5370 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,(R (R Z7414 u30 30) u94 94),Z1507,Z1507⟩,(R u43 Z3002 43),(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z995,(R Z5526 u106 106),Z995,Z995⟩,⟨(R (R Z1781 u100 100) u106 106),(R (R (R (R Z7735 u30 30) u92 92) u94 94) u104 104),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z3382,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨(R Z1146 u94 94),(R Z5696 u106 106),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),Z3715,(R Z5101 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20057 ok20057)
