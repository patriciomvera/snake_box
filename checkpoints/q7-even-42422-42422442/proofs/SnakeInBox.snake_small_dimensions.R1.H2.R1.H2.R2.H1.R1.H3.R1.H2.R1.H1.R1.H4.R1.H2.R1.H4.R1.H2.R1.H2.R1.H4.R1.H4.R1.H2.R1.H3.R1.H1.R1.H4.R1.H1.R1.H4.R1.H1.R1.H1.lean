import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s21191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424531) (lf 57349) (lf 57349)) (node (lf 10847144912192706764834) (lf 1008918476381487180) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747322053) (lf 1153035862943596552) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549)) (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 7084369466302363254814) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 8707800048277673082928) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873101)) (node (node (lf 114910844690577) (lf 11544060048) (lf 114910844690577) (lf 114910844690577)) (node (lf 1089973376620322978) (lf 131953610063926) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 9003002018649834406036) (lf 9445818464107210014896)) (node (node (lf 1269899) (lf 900806796556959774) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 950360687853895722) (lf 1564735) (lf 1564735)) (lf 6510321741) (lf 16980598971))) (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 86871619387416) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1062950677867495480) (lf 13893165191) (lf 13893165191)) (lf 7986798631)) (node (node (lf 1400971) (lf 3359067) (lf 1400971) (lf 1400971)) (node (lf 12819243151) (lf 109962437656616) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 1062963868517138492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826572574823)) (node (node (lf 10268876947) (lf 1409059) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 116561923440716) (lf 105015777091763) (lf 105015777091763)) (lf 1728663) (lf 16980549875)) (node (node (lf 86441664369572064459407374) (lf 100067102031926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 950363987328352312) (lf 106115691372703) (lf 106115691372703)) (lf 778319) (lf 1139548161054703836))) (node (node (node (lf 1351813) (lf 3326251) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1153018272636338212) (lf 128107668906181) (lf 128107668906181)) (lf 13282160193960348811304)) (node (node (lf 43432789794827) (lf 3211625) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731369614) (lf 15033794656) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 123709085573321) (lf 17114718415)) (node (node (lf 10671546503) (lf 13423108168) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 9298167919530025418806) (lf 35737953558569) (lf 35737953558569)) (lf 1777877) (lf 2023607)) (node (node (lf 106113677910161) (lf 16912613500) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356260921) (lf 140748226887688) (lf 35738356260921) (lf 35738356260921)) (lf 8302034753247350751392) (lf 9408965512754617893054))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 7084306415907579953182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772278987) (lf 1062940778772791334) (lf 15772278987) (lf 15772278987)) (lf 16040960235)) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 16174686353) (lf 1080973873275338824) (lf 16174686353) (lf 16174686353)) (lf 8855446076609906966672) (lf 13577312604388730732592)) (node (node (lf 101715631349897) (lf 10201727000) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638710399027) (lf 950352989393338382) (lf 34638710399027) (lf 34638710399027)) (lf 104576584825608356753915930) (lf 15638143161)) (node (node (lf 1368227) (lf 1080966174814896186) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 1153018270757289992) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1990887) (lf 9482770506746634698944)))) (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 12282306727) (lf 1008919575893114958) (lf 12282306727) (lf 12282306727)) (node (lf 8412670172896167502018) (lf 1062930883168141332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241445)) (node (node (lf 92919001391241) (lf 3539273) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1062947375842558002) (lf 1695823) (lf 1695823)) (lf 132507057823949)) (node (node (lf 82814444134824463330082835) (lf 1179715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (lf 729111) (lf 9445818463007429755056)) (node (node (lf 12550627475) (lf 1144001176435408926) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 950373881993625642) (lf 35738356211743) (lf 35738356211743)) (lf 8389369933) (lf 16846315707))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 17181179964) (lf 57729796874309) (lf 57729796874309)) (lf 15638257863)) (node (node (lf 11611021451) (lf 3375457) (lf 11611021451) (lf 11611021451)) (node (lf 11476983951) (lf 131952670539816) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 1071984262045827132) (lf 1712209) (lf 1712209)) (lf 13503521126143666995278)) (node (node (lf 14295408773) (lf 102266125443130) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 138552693194836) (lf 105015777091751) (lf 105015777091751)) (lf 1630359) (lf 16443547861)) (node (node (lf 8191075032088930599054) (lf 113261241565262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 129756532932668) (lf 12819325111) (lf 12819325111)) (lf 1827023) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3162419) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 123155503644696) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 1062939679261163556) (lf 128107668906121) (lf 128107668906121)) (lf 15638257833)) (node (node (lf 87420906365067) (lf 3195245) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446953) (lf 837769597792239670) (lf 62126769446953) (lf 62126769446953)) (lf 123709085573265) (lf 62129856946257)) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445192728) (lf 8855301948771138011194) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 15101272217) (lf 17114783927)) (node (node (lf 15100813465) (lf 918834389206007862) (lf 15100813465) (lf 15100813465)) (node (lf 11806208975238779568176) (lf 7674584199774221926408) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 843877) (lf 141304359002305))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 837764099294576670) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710789) (lf 6789194546121779052586) (lf 59928551710789) (lf 59928551710789)) (lf 16846282987)) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 132504104607913) (lf 1080976072298594380) (lf 132504104607913) (lf 132504104607913)) (lf 1745107) (lf 132507192074449)) (node (node (lf 6789122479188201341064) (lf 918817896531591192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 122607895838776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810587) (lf 1108019664322756792)) (node (node (lf 1315106069458231330) (lf 954868683783176256) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1153027619828400288) (lf 1153022668803866632) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1990851) (lf 3227907)))) (node (node (node (node (lf 548883) (lf 3473689) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1080980468466057300) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 828759099197292592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845)) (node (node (lf 6198790635083801870468) (lf 3490125) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062946280693907620) (lf 9298167906335885885470) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028197523471) (lf 1153025970560024632) (lf 61028197523471) (lf 61028197523471)) (lf 139104127590573)) (node (node (lf 12013756563) (lf 112163273441356) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (lf 974871) (lf 16577880243)) (node (node (lf 1319061) (lf 864783497096069160) (lf 1319061) (lf 1319061)) (node (lf 69823216705591) (lf 1098994318964588586) (lf 69823216705591) (lf 69823216705591)) (lf 1843421) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3260711) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 837764098891923480) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1044949473497514064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927)) (node (node (lf 11611021445) (lf 3490145) (lf 11611021445) (lf 11611021445)) (node (lf 16040419471) (lf 7379535391378320605224) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 140753326932028) (lf 53331750412361) (lf 53331750412361)) (lf 16175194343)) (node (node (lf 2080563219) (lf 131952939393136) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 138554572243056) (lf 135801968418983) (lf 135801968418983)) (lf 6510288981) (lf 8523800691)) (node (node (lf 8191210140077751713934) (lf 12483428410) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 140752455188542) (lf 17114325179) (lf 17114325179)) (lf 12986944728738600517712) (lf 141304358985975))) (node (node (node (lf 2617368583) (lf 3309875) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 9297978751853001097240) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 1153025969217847332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175145129)) (node (node (lf 10671497359) (lf 3285391) (lf 10671497359) (lf 10671497359)) (node (lf 11879686313) (lf 1144014372453990454) (lf 11879686313) (lf 11879686313)) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 10330573028832560988168) (lf 16107462768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107875993) (lf 9371873836529263165504) (lf 101717107875993) (lf 101717107875993)) (lf 761931) (lf 17249001657)) (node (node (lf 106113677861009) (lf 1080963975791640630) (lf 106113677861009) (lf 106113677861009)) (node (lf 1441187618913452080) (lf 747672308961034248) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 942183) (lf 141304358904033))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130965958639626) (lf 100066161770526) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124504285802504266) (lf 1153035865225297962) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 9224444023324234301610)) (node (node (lf 114910844559503) (lf 3416479) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289668611578869858322) (lf 1144027566593523790) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1744981) (lf 132507191877809)) (node (node (lf 7969822190145161576584) (lf 1134990678645768216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998078618) (lf 122608298491966) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056403) (lf 8523849851)) (node (node (lf 125905692598437) (lf 918844284810657864) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7674701293364533772296) (lf 1630403) (lf 1630403)) (lf 7852597349) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1144046256412147824) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 140749300826160) (lf 13893181639) (lf 13893181639)) (lf 1892455)) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468651) (lf 1135001675372658728) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929432590) (lf 1071961172301299772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8855504637150434525356)) (node (node (lf 46730922074117) (lf 94568939978776) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 113263120072776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2023641) (lf 1675407238955417700)) (node (node (lf 1302559) (lf 1080956279210246184) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 950363986791481392) (lf 12953575611) (lf 12953575611)) (lf 16980353229) (lf 9445872513900345131228))) (node (node (node (lf 10000343173) (lf 3195179) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 954857689203769368) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 8560036937906308562980) (lf 114912455614601) (lf 114912455614601)) (lf 62129453998121)) (node (node (lf 1679493) (lf 3195235) (lf 1679493) (lf 1679493)) (node (lf 16040583311) (lf 13423181896) (lf 16040583311) (lf 16040583311)) (lf 62128917192781) (lf 17114718443)) (node (node (lf 10268893319) (lf 12215148598) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 9297996782744185028662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510288921) (lf 7986798647)) (node (node (lf 15100813471) (lf 13825605710) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833759) (lf 7674485120582419595272) (lf 140200551833759) (lf 140200551833759)) (lf 1585320401457315920) (lf 9445881521099734106334))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 9371900836136794882072) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 1153018272770555942) (lf 5302231115) (lf 5302231115)) (lf 1925227)) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879653521) (lf 1144016571477246010) (lf 11879653521) (lf 11879653521)) (lf 123709085524113) (lf 62129454063665)) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 950373879711924232) (lf 12953526425) (lf 12953526425)) (lf 679963) (lf 16443580601)) (node (node (lf 319523) (lf 900822189719748666) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 1153012773199069192) (lf 141300197695665) (lf 141300197695665)) (lf 1990885) (lf 141304224686273))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 15906480331) (lf 1153022671488221232) (lf 15906480331) (lf 15906480331)) (lf 68726792429645)) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (lf 102762974726248130400632852) (lf 141303419314353)) (node (node (lf 2080595979) (lf 10604380190) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311931) (lf 950352991003951142) (lf 68723839311931) (lf 68723839311931)) (lf 2056347) (lf 8523833403)) (node (node (lf 1026913085091496068) (lf 1080973871396290632) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734412128261) (lf 8560226073697495678984) (lf 46734412128261) (lf 46734412128261)) (lf 7315693637) (lf 3293449))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1080976070419546188) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 1153049057083326472) (lf 125908377215173) (lf 125908377215173)) (lf 15906709733)) (node (node (lf 84122371432581) (lf 3408201) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234469) (lf 9297978755151535980574) (lf 11611234469) (lf 11611234469)) (node (lf 15906480325) (lf 1153035865627951152) (lf 15906480325) (lf 15906480325)) (lf 139104127639757)) (node (node (lf 7674638256168252850312) (lf 13087637648) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089971177395601554) (lf 138550679928886) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 9003002017000365523092) (lf 8892402629997261095088)) (node (node (lf 1532059) (lf 918821195066474526) (lf 1532059) (lf 1532059)) (node (lf 35738356244535) (lf 116009885728810) (lf 35738356244535) (lf 35738356244535)) (lf 8389402717) (lf 17114816755))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 9297870665461944008728) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1098979474886524984) (lf 15503777927) (lf 15503777927)) (lf 6912794663)) (node (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 16040583345) (lf 113260972589096) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 1071971067906097212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574799)) (node (node (lf 14295408787) (lf 1409187) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (lf 2023647) (lf 139104664576213)) (node (node (lf 88521357582479) (lf 102266125287482) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 1004407182856798264) (lf 12953575583) (lf 12953575583)) (lf 1040479) (lf 1153060609204256988))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 101716705222823) (lf 105563317338136) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 828752495416639524) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960214593576)) (node (node (lf 43432789794823) (lf 3309929) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176731336846) (lf 16107536496) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 132505178595529) (lf 9372026984762366017742)) (node (node (lf 12282224791) (lf 13691543628) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 9372080996614564446262) (lf 35737953558553) (lf 35737953558553)) (lf 14564368537) (lf 17114783987)) (node (node (lf 123705863954577) (lf 17046831230) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 6125057697579801018376) (lf 35738356260913) (lf 35738356260913)) (lf 9445746397716005191840) (lf 17249067261))) (node (node (node (lf 11208417415) (lf 3178813) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 9371702681051725103134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 8560145025396877279270) (lf 13893197963) (lf 13893197963)) (lf 16846266603)) (node (node (lf 13892837519) (lf 3342709) (lf 13892837519) (lf 13892837519)) (node (lf 106114751766673) (lf 927853684967718988) (lf 106114751766673) (lf 106114751766673)) (lf 8855446076609772716176) (lf 132507192107241)) (node (node (lf 119307817394313) (lf 819738704729260056) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638710399019) (lf 950352989795991572) (lf 34638710399019) (lf 34638710399019)) (lf 1810643) (lf 1153056760913527000)) (node (node (lf 1400995) (lf 1144016569598197818) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119008) (lf 7674647250169005228040) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1892515) (lf 3162371)))) (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 12282290311) (lf 1080977169931173966) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 855774099891798052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413)) (node (node (lf 110511187435657) (lf 3375437) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 7600923336363444011038) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 8707718984583891894322) (lf 44535523106831) (lf 44535523106831)) (lf 139104396091597)) (node (node (lf 10134659219) (lf 1597584) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 138550948364346) (lf 34638441930803) (lf 34638441930803)) (lf 679959) (lf 1990771)) (node (node (lf 12550627467) (lf 11275468840) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 1044951123436044330) (lf 69823350956087) (lf 69823350956087)) (lf 15101305045) (lf 16846250171))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 9371702677753190219800) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 1044939577892864062) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831)) (node (node (lf 1417355) (lf 3408225) (lf 1417355) (lf 1417355)) (node (lf 16040419495) (lf 138549740404776) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 140753058463804) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735787)) (node (node (lf 954846693886673028) (lf 107214867365946) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 139652204838996) (lf 101717107859607) (lf 101717107859607)) (lf 2023575) (lf 139104664461525)) (node (node (lf 8191210140627843104918) (lf 131952939237488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 129757338239036) (lf 105015911309471) (lf 105015911309471)) (lf 2089183) (lf 14093884496544365527102))) (node (node (node (lf 1105927) (lf 3195187) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 138548666662936) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 140748494700580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175145189)) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 167130062790696) (lf 918834391085056054) (lf 167130062790696) (lf 167130062790696)) (lf 132505178595473) (lf 62129856946225)) (node (node (lf 48932092846101) (lf 14228676692) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719529) (lf 9371810782835944980538) (lf 106115288719529) (lf 106115288719529)) (lf 1777865) (lf 16577781943)) (node (node (lf 12953329809) (lf 927841588460765238) (lf 12953329809) (lf 12953329809)) (node (lf 1441187619047702584) (lf 8560027915313891016712) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 876645) (lf 17249067249))) (node (node (node (lf 40133852209159) (lf 3350935) (lf 40133852209159) (lf 40133852209159)) (node (lf 58827831861259) (lf 918828892587393054) (lf 58827831861259) (lf 58827831861259)) (node (lf 100344827939109294114947140) (lf 8707664936990316838954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943819)) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 132504104607889) (lf 1144026467081896012) (lf 132504104607889) (lf 132504104607889)) (lf 1728707) (lf 132507192074417)) (node (node (lf 7969714099905612644488) (lf 927825095786348568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276715) (lf 10738098236) (lf 105015911276715) (lf 105015911276715)) (lf 2056415) (lf 1153056760108089528)) (node (node (lf 10773348921001831055364) (lf 1080969473349779520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 936823494652952584) (lf 565315) (lf 565315)) (lf 8929278100447367282850) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1080987065535823968) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 96767761154096) (lf 1630279) (lf 1630279)) (lf 16443547813)) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669927) (lf 11544100904) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 936853181466918972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 113260637585486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 138551351017536) (lf 34638307680295) (lf 34638307680295)) (lf 103367511432038938879508502) (lf 16846315699)) (node (node (lf 1810593) (lf 918826692624613416) (lf 1810593) (lf 1810593)) (node (lf 69823216705567) (lf 140751649718314) (lf 69823216705567) (lf 69823216705567)) (lf 14832804045) (lf 14020088513050675216444))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 900814493675225112) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877768) (lf 6494001601647080685604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959)) (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 12819161231) (lf 12215222326) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 8560226103384309628990) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735759)) (node (node (lf 3691241495) (lf 131954482970736) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 139654083887216) (lf 135802505322663) (lf 135802505322663)) (lf 5973385289) (lf 7986896951)) (node (node (lf 10805829785) (lf 12886081600) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 140751650029648) (lf 140200551866527) (lf 140200551866527)) (lf 12986944728738600517712) (lf 141304358985967))) (node (node (node (lf 4765048839) (lf 3326259) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 9298077831044803428376) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 1153049058962374692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789159081)) (node (node (lf 113810124972175) (lf 3342703) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 900822191598796858) (lf 12953460909) (lf 12953460909)) (lf 123709085556881) (lf 62129722695761)) (node (node (lf 101715094462613) (lf 16107724912) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639145) (lf 9372081019704308629600) (lf 12416639145) (lf 12416639145)) (lf 1007709) (lf 16577798329)) (node (node (lf 123705863905425) (lf 1135007171320184886) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744825) (lf 7010510420318724866056) (lf 141300197744825) (lf 141300197744825)) (lf 942187) (lf 17249050865))) (node (node (node (lf 9740205152082650513412) (lf 3473729) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994736881380117200906) (lf 102265185058846) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285802504260) (lf 6789203556619568693296) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1941613)) (node (node (lf 10805715081) (lf 3506557) (lf 10805715081) (lf 10805715081)) (node (lf 11289920815357227327522) (lf 1008922876307046484) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 64327135043605) (lf 141303419347177)) (node (node (lf 7969822190145161560200) (lf 1143997877900525592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372998013082) (lf 122609506451536) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1728667) (lf 8389615675)) (node (node (lf 774711505958748292) (lf 927851484065415240) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663171) (lf 8560145008904202862600) (lf 1663171) (lf 1663171)) (lf 7047258181) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 1144052853481914492) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 101165807665208) (lf 15503794375) (lf 15503794375)) (lf 7449944167)) (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (node (lf 12819243175) (lf 100066832859176) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967755) (lf 140750239547452) (lf 131405666967755) (lf 131405666967755)) (lf 9298240007368015970476)) (node (node (lf 1243006692703223812) (lf 107213927677976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104703966975552176150) (lf 131954818023496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1777815) (lf 1675403390463279188)) (node (node (lf 10551960982613777399830) (lf 1134999474738790440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 1004407182319927344) (lf 106115691405471) (lf 106115691405471)) (lf 1810637) (lf 1153060609606975724))) (node (node (node (lf 11074084997) (lf 3244331) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 1008900884732313624) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 1153012775078117412) (lf 128106595147913) (lf 128106595147913)) (lf 13282160193960349040680)) (node (node (lf 1679533) (lf 3228003) (lf 1679533) (lf 1679533)) (node (lf 855780697633505422) (lf 13691617356) (lf 855780697633505422) (lf 855780697633505422)) (lf 62128917192777) (lf 16040943823)) (node (node (lf 12282175639) (lf 13087719478) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 9371783759039157452854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5973286937) (lf 2023667)) (node (node (lf 88521357598865) (lf 14228258900) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 7674512142180183867400) (lf 17114325151) (lf 17114325151)) (lf 123709622460577) (lf 9445881521099733975230))) (node (node (node (lf 13355786375) (lf 3178809) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 9371954879332323426328) (lf 128105521225897) (lf 128105521225897)) (node (lf 5167996939) (lf 828753594928267302) (lf 5167996939) (lf 5167996939)) (lf 7449976939)) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 918844286689706056) (lf 16174686377) (lf 16174686377)) (lf 132505178546321) (lf 13577312605488510992464)) (node (node (lf 101715631349909) (lf 17047249022) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416524441) (lf 936823495659749384) (lf 12416524441) (lf 12416524441)) (lf 1007691) (lf 17248887001)) (node (node (lf 352291) (lf 918836588229263418) (lf 352291) (lf 352291)) (node (lf 141300197695649) (lf 7674611221371986198536) (lf 141300197695649) (lf 141300197695649)) (lf 1876163) (lf 17248952545))) (node (node (node (lf 84122371432583) (lf 3178821) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 138549069316126) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323589) (lf 1062946276330930224) (lf 130306155323589) (lf 130306155323589)) (lf 13429788193594314408036)) (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213631667) (lf 105565330604086) (lf 133603213631667) (lf 133603213631667)) (lf 134704470204565) (lf 132506789224625)) (node (node (lf 3959676955) (lf 819742003264143390) (lf 3959676955) (lf 3959676955)) (node (lf 173727132655674) (lf 950363986120392742) (lf 173727132655674) (lf 173727132655674)) (lf 9224371956932425629850) (lf 17114833147)) (node (node (lf 1026915284114751620) (lf 1135017066924834888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 8707800026287440527368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693605) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1144026465202847820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 6789194530728616263694) (lf 117111478853765) (lf 117111478853765)) (lf 16443580645)) (node (node (lf 92919001325701) (lf 3424585) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125925) (lf 9371765731446508404766) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906611405) (lf 1153049059767681072) (lf 15906611405) (lf 15906611405)) (lf 139104127639725)) (node (node (lf 1204243) (lf 1179683) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 109963645616186) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 729159) (lf 9445818464107209818288)) (node (node (lf 10671579275) (lf 1008893187614048286) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 950363986388828202) (lf 35738356244511) (lf 35738356244511)) (lf 6241820749) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 104464342564924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040927463)) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 16040468623) (lf 116559507521576) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 140751447654460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69826438324303)) (node (node (lf 10268876933) (lf 1409091) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 138552290541646) (lf 101717107957911) (lf 101717107957911)) (lf 1826967) (lf 16980549861)) (node (node (lf 105014166282383) (lf 109962706681928) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 116011227922492) (lf 17114341567) (lf 17114341567)) (lf 778271) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 109961363914776) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311039013001) (lf 8560118002699601379364) (lf 119311039013001) (lf 119311039013001)) (lf 16175145191)) (node (node (lf 1215988393071165446) (lf 3342697) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1071961176328683662) (lf 16912842876) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 114912858284177) (lf 1974385)) (node (node (lf 12282159239) (lf 13825761358) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 7379562422871689527354) (lf 35737953443865) (lf 35737953443865)) (lf 15101272265) (lf 16577880247)) (node (node (lf 10805780625) (lf 837769595913191478) (lf 10805780625) (lf 10805780625)) (node (lf 35738356228145) (lf 6493992579054663139336) (lf 35738356228145) (lf 35738356228145)) (lf 9445746397716005126304) (lf 141304359002353))) (node (node (node (lf 13356032135) (lf 3195197) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 11544018974) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634004080183119200394) (lf 1153035864956862502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726091)) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607917) (lf 954875282731991116) (lf 132504104607917) (lf 132504104607917)) (lf 696403) (lf 141303419363565)) (node (node (lf 119309428072601) (lf 837753103238774808) (lf 119309428072601) (lf 119309428072601)) (node (lf 33539064487979) (lf 116009886548010) (lf 33539064487979) (lf 33539064487979)) (lf 1810635) (lf 1153056760913526968)) (node (node (lf 1466531) (lf 900825488254632000) (lf 1466531) (lf 1466531)) (node (lf 1153027620231053472) (lf 828737102253850632) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1990891) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 3375385) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 1135020365459718222) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 140748495519780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933)) (node (node (lf 110512261177481) (lf 3391821) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 8855301933377975222302) (lf 15906250925) (lf 15906250925)) (node (lf 61028331806735) (lf 1153035865762168882) (lf 61028331806735) (lf 61028331806735)) (lf 139104396091565)) (node (node (lf 12013707411) (lf 100066498052150) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (lf 778263) (lf 7852679219)) (node (node (lf 1319067) (lf 819747500822282280) (lf 1319067) (lf 1319067)) (node (lf 69823350956063) (lf 1062965521945559082) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 11543969816) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 140750240350270) (lf 57729796874249) (lf 57729796874249)) (lf 16040911047)) (node (node (lf 1679499) (lf 3440993) (lf 1679499) (lf 1679499)) (node (lf 12819193999) (lf 139649252048936) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 1071986461069115452) (lf 53331750412365) (lf 53331750412365)) (lf 132507192090831)) (node (node (lf 2080579607) (lf 112161730093132) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669479) (lf 138553498501216) (lf 135802102669479) (lf 135802102669479)) (lf 9076798002143725928598) (lf 1135041812513980628)) (node (node (lf 8191210140627843104910) (lf 139649520631934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866551) (lf 1062965523287736382) (lf 140200551866551) (lf 140200551866551)) (lf 1826975) (lf 14093884494345342271550))) (node (node (node (lf 1006706695) (lf 3227955) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 139648178307096) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 7674701308757696561188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241449)) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369155863667154984) (lf 927841590339813430) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 123709085556937) (lf 62129856913489)) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 9371873833230728282170) (lf 106115288719513) (lf 106115288719513)) (lf 14564270233) (lf 17249001717)) (node (node (lf 15100813457) (lf 954863186225037366) (lf 15100813457) (lf 15100813457)) (node (lf 1441187619047702576) (lf 1153011673687425032) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 942181) (lf 17249067233))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 40133852209157) (lf 40133852209157)) (node (lf 1342104577679573002) (lf 927836091842150430) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 12249052440094493458500) (lf 1062942977796046890) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16040943787)) (node (node (lf 97316511015049) (lf 3375485) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855301943827363070096) (lf 1008919577772163150) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1990867) (lf 141303419363537)) (node (node (lf 7969822190145161576596) (lf 1008889889079164952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855786745484361882) (lf 14966587452) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826971) (lf 1153055660596461752)) (node (node (lf 10773348921001831055364) (lf 1135012668878323776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 1062924286098374664) (lf 581699) (lf 581699)) (lf 1876069) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1144037460319125600) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 855780696961564720) (lf 5302198343) (lf 5302198343)) (lf 15369543845)) (node (node (lf 7379454313395251101828) (lf 3457359) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243179) (lf 864785697729937448) (lf 12819243179) (lf 12819243179)) (node (lf 100948774286038799349235726) (lf 1044939574134423612) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 138549405024380) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 139650862661696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1777875) (lf 9224480056519836713138)) (node (node (lf 1810581) (lf 927833891879370792) (lf 1810581) (lf 1810581)) (node (lf 69823216672799) (lf 1004403883784994864) (lf 69823216672799) (lf 69823216672799)) (lf 16980353237) (lf 14020088513050138345532))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 918828892184739864) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 6789149506826970382372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266164902)) (node (node (lf 1679505) (lf 3539297) (lf 1679505) (lf 1679505)) (node (lf 16040583335) (lf 12483657786) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 8707908142365311565886) (lf 53331750395977) (lf 53331750395977)) (lf 17114734831)) (node (node (lf 10268893331) (lf 139649520787582) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5973385241) (lf 8523800679)) (node (node (lf 10805829777) (lf 13422952520) (lf 10805829777) (lf 10805829777)) (node (lf 12819292319) (lf 140752455336016) (lf 12819292319) (lf 12819292319)) (lf 1585320401457348696) (lf 141304358887615))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 7822347312344609701912) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 6789194543922755797030) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638012073)) (node (node (lf 13892722831) (lf 3375473) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 927843789363068986) (lf 11879686289) (lf 11879686289)) (lf 132505178579089) (lf 62129722695729)) (node (node (lf 88520954929289) (lf 16912769148) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 950352988990685192) (lf 12416639129) (lf 12416639129)) (lf 761883) (lf 17248985321)) (node (node (lf 8265006124671624741008) (lf 1144014370574942262) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744801) (lf 7674593206973476683784) (lf 141300197744801) (lf 141300197744801)) (lf 106994141370981130044981282) (lf 17249050849))) (node (node (node (lf 79791760605869319544422404) (lf 3506497) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 109961766567966) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871749) (lf 828759092486406192) (lf 130305886871749) (lf 130305886871749)) (lf 68726792478797)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 11289920813158002606098) (lf 1144030865128407124) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 102762974726248130400632900) (lf 132507057856689)) (node (node (lf 1269787) (lf 756691608480841758) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 950352990869733412) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2056395) (lf 8523833459)) (node (node (lf 1026915284316102818) (lf 954873081829687368) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 1153025967338799112) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 6198817661073102192664) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 855785095008075832) (lf 13490512007) (lf 13490512007)) (lf 7047274535)) (node (node (lf 1171595) (lf 3424599) (lf 1171595) (lf 1171595)) (node (lf 11879637135) (lf 102265856147496) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967695) (lf 1062957271447273532) (lf 131405666967695) (lf 131405666967695)) (lf 9298240007367613317292)) (node (node (lf 1243039678052057092) (lf 10939990040) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 138551887888456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1728711) (lf 13724936101522781798484)) (node (node (lf 10551960982613777399822) (lf 1144006673993547816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 950363986925699122) (lf 140200686117051) (lf 140200686117051)) (lf 2072797) (lf 1153060609606975708))) (node (node (node (lf 13221568645) (lf 3260715) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 1080958478770372632) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 6789194542823244169252) (lf 128107132035269) (lf 128107132035269)) (lf 108807456308923179341512744)) (node (node (lf 918828891648376964) (lf 3309923) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1071961176731369638) (lf 13825835086) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 114912858317001) (lf 17114718439)) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101272277) (lf 2089207)) (node (node (lf 106113677910169) (lf 15033565280) (lf 106113677910169) (lf 106113677910169)) (node (lf 9371810785588751548574) (lf 855771899257929736) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 141302345375905) (lf 9445881521099197104318))) (node (node (node (lf 10134610055) (lf 3211577) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 9372080980121890029592) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214411) (lf 8560118003799113007142) (lf 13893214411) (lf 13893214411)) (lf 7315742763)) (node (node (lf 10671480967) (lf 3195253) (lf 10671480967) (lf 10671480967)) (node (lf 12953460881) (lf 927851485944463432) (lf 12953460881) (lf 12953460881)) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 101715094446217) (lf 711652313672171544) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495894168) (lf 1004417075240370184) (lf 864792845495894168) (lf 864792845495894168)) (lf 614427) (lf 17248886969)) (node (node (lf 417827) (lf 927843787484020794) (lf 417827) (lf 417827)) (node (lf 141300197630113) (lf 7674638242969750470664) (lf 141300197630113) (lf 141300197630113)) (lf 1876131) (lf 17248952513))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 139648580960286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432133) (lf 7674701315354766327856) (lf 14027432133) (lf 14027432133)) (lf 13429788191944845590604)) (node (node (lf 114909770817673) (lf 3473791) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 109963377180726) (lf 133603213598867) (lf 133603213598867)) (lf 9003002018649834406084) (lf 141303419117745)) (node (node (lf 1302683) (lf 837756401773658142) (lf 1302683) (lf 1302683)) (node (lf 1423205656265465914) (lf 950356289807319082) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1810525) (lf 16980599027)) (node (node (lf 1368103) (lf 1144024266179592264) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8781587002582412951560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564549) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 954876380364570702) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 1062927584633257998) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477)) (node (node (lf 110511187370117) (lf 3457353) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 7084387480700872769566) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898132676) (lf 1153051258790969392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091621)) (node (node (lf 3422724115) (lf 1335440) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 123157785346106) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 974937) (lf 9445818464106941382832)) (node (node (lf 12550660251) (lf 1134993977180651550) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 950367284923760682) (lf 69823350956091) (lf 69823350956091)) (lf 8389369941) (lf 17114816699))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 6715371531134182948888) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 129753110380604) (lf 1646665) (lf 1646665)) (lf 16577798375)) (node (node (lf 1187979) (lf 3318163) (lf 1187979) (lf 1187979)) (node (lf 12819194023) (lf 123156577386536) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1062977062656868412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69826438291535)) (node (node (lf 14295441557) (lf 1597612) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669491) (lf 139651802185806) (lf 135802102669491) (lf 135802102669491)) (lf 2023623) (lf 16980549845)) (node (node (lf 105014031999119) (lf 112161729937484) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 122608297689148) (lf 140200686117023) (lf 140200686117023)) (lf 1843423) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 113259898847256) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 1153022670682914852) (lf 128107132035209) (lf 128107132035209)) (lf 15638257865)) (node (node (lf 1216014781350232070) (lf 3178861) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1450033) (lf 17047060606) (lf 1450033) (lf 1450033)) (lf 132506252353743) (lf 62129856946281)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (node (lf 1405158271937331240) (lf 7600923351756606799930) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1843417) (lf 17114783975)) (node (node (lf 12953329817) (lf 864791193677463606) (lf 12953329817) (lf 12953329817)) (node (lf 35738222010417) (lf 738665109706276872) (lf 35738222010417) (lf 35738222010417)) (lf 9445746397715736690848) (lf 141304359002337))) (node (node (node (lf 7305658333200028598407) (lf 3244349) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 819749700785061918) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 1153049059096592422) (lf 1679437) (lf 1679437)) (lf 15906726059)) (node (node (lf 9731956873) (lf 3449251) (lf 9731956873) (lf 9731956873)) (node (lf 106114751733905) (lf 1008918478260535372) (lf 106114751733905) (lf 106114751733905)) (lf 679955) (lf 141303419363561)) (node (node (lf 119309428007049) (lf 900803498022076440) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 122607358967856) (lf 34638576115755) (lf 34638576115755)) (lf 2056413) (lf 1153056760913395896)) (node (node (lf 1315073083908046852) (lf 918839886764146752) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 9445602264933327044768) (lf 7674674271766769500168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925283) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 3424537) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 1144027564714475598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 140748629737510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901)) (node (node (lf 110512261243017) (lf 3457357) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 9371810767442782191646) (lf 15906218149) (lf 15906218149)) (node (lf 61028197556239) (lf 1062950674377441336) (lf 61028197556239) (lf 61028197556239)) (lf 139104127590605)) (node (node (lf 12013723795) (lf 107215269789760) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 116561118134336) (lf 34638441930791) (lf 34638441930791)) (lf 974919) (lf 16443662515)) (node (node (lf 1269909) (lf 837761899331797032) (lf 1269909) (lf 1269909)) (node (lf 34638576148511) (lf 1071972721200316458) (lf 34638576148511) (lf 34638576148511)) (lf 16980386013) (lf 68727329366077))) (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 819749700382408728) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 936856485370658884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911015)) (node (node (lf 1187973) (lf 3473761) (lf 1187973) (lf 1187973)) (node (lf 16040583339) (lf 7084387486198430908456) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 1099008059235991612) (lf 62127843434573) (lf 62127843434573)) (lf 16175194347)) (node (node (lf 3691192343) (lf 112163273670732) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 139653010145376) (lf 105015642841255) (lf 105015642841255)) (lf 1777753) (lf 2023543)) (node (node (lf 8191210140627843072142) (lf 12214992950) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 140751649882174) (lf 12819325087) (lf 12819325087)) (lf 1843297) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 8264961083723387158552) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 8560145024297365651492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175145161)) (node (node (lf 9731956871) (lf 3211631) (lf 9731956871) (lf 9731956871)) (node (lf 167133284016168) (lf 954863188104085558) (lf 167133284016168) (lf 167133284016168)) (lf 132505178579145) (lf 62129856913457)) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 9298167921729048674362) (lf 12953526455) (lf 12953526455)) (lf 1777817) (lf 17249001705)) (node (node (lf 15101075617) (lf 1008906381753581622) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047669808) (lf 6494001586253917896712) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 876647) (lf 17249067201))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966965346338) (lf 1080958479173025822) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 12249124497688531386436) (lf 8707718980185845383210) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 15772246187)) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 1080977171810222158) (lf 1466419) (lf 1466419)) (lf 1728659) (lf 141303419363505)) (node (node (lf 7969822186296669536392) (lf 1080947483117223960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078634) (lf 116011228725310) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1728715) (lf 2056315)) (node (node (lf 1315106069256880132) (lf 1144019868133081152) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1614019) (lf 140746615652360) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1135039057157390448) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912860231) (lf 1062946279820984368) (lf 6912860231) (lf 6912860231)) (lf 9003074085041038983332)) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879669903) (lf 1080958479844114472) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 1062953972912341052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007368016167084)) (node (node (lf 46730922074131) (lf 139648916652158) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 112163608428616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1777863) (lf 2007157)) (node (node (lf 120957017735316) (lf 1008898685172187176) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405495) (lf 122607358148656) (lf 106115691405495) (lf 106115691405495)) (lf 1810645) (lf 141304224768245))) (node (node (node (lf 1122437) (lf 3162411) (lf 1122437) (lf 1122437)) (node (lf 57727649128457) (lf 927836091439497240) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 747687702123823140) (lf 128106595147973) (lf 128106595147973)) (lf 1908841)) (node (node (lf 1417349) (lf 3162467) (lf 1417349) (lf 1417349)) (node (lf 16040386703) (lf 12886310976) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 9003056047545201262654) (lf 62127843418185) (lf 62127843418185)) (lf 16175194319)) (node (node (lf 10671562903) (lf 139651064365182) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 7084387493895012302902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510288969) (lf 8523800631)) (node (node (lf 12953329823) (lf 13691387980) (lf 12953329823) (lf 12953329823)) (node (lf 17114325175) (lf 140753327874156) (lf 17114325175) (lf 17114325175)) (lf 1585320401457348688) (lf 140204310388927))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 8855392002071987912728) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 8560081975002093977638) (lf 1663051) (lf 1663051)) (lf 8855486620552901755048)) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 1080966176693944378) (lf 16174686381) (lf 16174686381)) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 101715631349911) (lf 16913031292) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526441) (lf 936823494854443016) (lf 12953526441) (lf 12953526441)) (lf 1007699) (lf 17248985273)) (node (node (lf 303139) (lf 864793392700719162) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 8560036922513145774088) (lf 106115288670369) (lf 106115288670369)) (lf 1925349) (lf 17249050817))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12550774955) (lf 113260301500446) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 8560118009296671146032) (lf 13758980293) (lf 13758980293)) (lf 68727060930637)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 11289920815357025861650) (lf 1144046258291196016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 102762089264516544363790356) (lf 141303419347121)) (node (node (lf 2080595987) (lf 94568604368926) (lf 2080595987) (lf 2080595987)) (node (lf 9224227823600260169882) (lf 950363985986175012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1663131) (lf 8523833451)) (node (node (lf 8412490009117514285188) (lf 1008916277358231624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 7674728314962298044424) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 774706007527112728) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 936849888300892216) (lf 15503843527) (lf 15503843527)) (lf 7449927719)) (node (node (lf 1269899) (lf 3490135) (lf 1269899) (lf 1269899)) (node (lf 16040468647) (lf 105564391079976) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 1044949469739221052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1957999)) (node (node (lf 1243039678253408260) (lf 13087473688) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730988573316399126) (lf 139651399532616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2023635) (lf 1675407238955302996)) (node (node (lf 10551960982613777367054) (lf 1409168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 122607895019576) (lf 12953575607) (lf 12953575607)) (lf 794719) (lf 1153060609606910172))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 1144008873553674264) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 8560081973902582349860) (lf 114912455598217) (lf 114912455598217)) (lf 13282128667113555558440)) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 1071953479747289230) (lf 14228488276) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 123709085573325) (lf 16040911055)) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (lf 14564368585) (lf 2023655)) (node (node (lf 123705863954585) (lf 16107307120) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 936836692550746120) (lf 1581121) (lf 1581121)) (lf 9445746397716005191888) (lf 9445881518900173848766))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 92369580261406) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 1153022670817132582) (lf 15772262603) (lf 15772262603)) (lf 7449960491)) (node (node (lf 113810124955783) (lf 3228021) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174817457) (lf 1008916279237279816) (lf 16174817457) (lf 16174817457)) (lf 8855378520966094717072) (lf 13577312605488242360368)) (node (node (lf 119309428007061) (lf 94568201715736) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 140751649439752) (lf 1531963) (lf 1531963)) (lf 1007643) (lf 17248755897)) (node (node (lf 1351843) (lf 1008908580776837178) (lf 1351843) (lf 1351843)) (node (lf 869299194036617376) (lf 8560081958509419560968) (lf 869299194036617376) (lf 869299194036617376)) (lf 1925351) (lf 17248821441))) (node (node (node (lf 92919001325703) (lf 3260741) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686315) (lf 6863008537417445982238) (lf 11879686315) (lf 11879686315)) (node (lf 15906513101) (lf 1153025970023153712) (lf 15906513101) (lf 15906513101)) (lf 139104396091627)) (node (node (lf 114910844559497) (lf 3506559) (lf 114910844559497) (lf 114910844559497)) (node (lf 837769598262853778) (lf 123157516910646) (lf 837769598262853778) (lf 837769598262853778)) (lf 8117540287063797563540) (lf 9445818464107210014928)) (node (node (lf 1269907) (lf 864777999537930270) (lf 1269907) (lf 1269907)) (node (lf 173731159187514) (lf 950357389318963242) (lf 173731159187514) (lf 173731159187514)) (lf 6510321749) (lf 16980599019)) (node (node (lf 10846928731713944436742) (lf 927853683088670796) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 9002947931467330224136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564517) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p21191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c15382ab17e22ff41e286cf156e2b0c3ee8706850b1b940288bf10de6080a00bc283002e19b4142835f03be028413e401783e609545fc83ff17ba2ff4367828506be077c1418ac30e06183c33381fb002e09f2142c1f30fd609545fc83ff17ba2ff43678813050a09dc3818b08902707cc12a8bf907fe2f743f58bfd0d9e077c56187030feb183c2c947eb83e609545fc823d17aa18740ec821107fe2f7433682b117720144101882b0fca210c43182af17e20a0c5f583c3059a0df436286d50f1a2fec30786968e3f2fec36a85ef0c751c760ec820104060c4c0288bf1055a2ee2379c61f15511b960ec830f040207fc30f805117fa0ac45dc469d8f1a1a5c60086c50dca1bcc5fe869d17f119ee1f784818906104223ac48108ea15ea0f9c04103e507e6474884883ef05443fa881283e734e45ff8beb1a8a2fec3c785f703ee2eec1ff8bdd03be07cc2e98d2f03f22fdc30484f317f21b5433d88cb0fd6237c38f41f39a722ffc5f58d4517f61e3c2fb81f717760ffc5ee81df1a5e07cc0fc8bf70c1213cc5fc871d0daa237c3f582831196332c5ed4aa9855e2ff2463c71d08ce34fa3d1c65b0c361e8a384c1df0e111e8e33d85d5118e23a445b47098c1207e20fbcbeb1a722ffc1ff8bdd03be07e4304860f17f22fec3c781f70e121c0c3e98aab043e2f543ee8b1307862a5a0fbcd3917fe2fac5fd878f07fe2f7436a8b311552087c5ea81f70fae1e6e3cd85670f4507de0fb8be717d60ffc5ee8b1107862fc45df832902b60d726a2c60f1a87077c0fc4d418c56083c03180650eb61d3c2964d3f89e213cc2088bf6953f01842964a9987de104254ac8d111c107de1ff8bdd17d60f1c69c8bff03be01040fb828f17f61e3c54a81f8952f0ad45f848c98cf60b3469e88c8952b2fec1ff8bdd0c122fe436a823515522a7c69f8aaa83ef0ffc5ee8beb078e34e45ff81df03ee18243078bf917f61b5411a878f152e2a5454c8d3f8fb21c2269ec8eb108934ee30981f583be07d269cc6131a6f077c02081f89a03077c6804d3597fa34ce15c8bb89a6323a44154d2f83be012430a81f89a5b2fe43aa8c009a571fac4174d298cba09ba693c6950cc619942bd4d25905623a44214d2183be184c38781fb00320c0a68fc757180134761378d198cba33a61478bfa91bb20b443fc8eb10710ffe1ff823b0512077c02081f28fdb1fb4427480583060dc237bc1df03f50ffe1ff8bff0512077c3098593808207ea281c6f71801115642488e910b50ffe5ea828903be11541ff8bf904a234621ffc2891a122f9c1878bf117d6076430e822307fe1e343c78bfb1802183c37b86970cb2199c5ed82a11772026c67f882d0fce20e413843ff851234245f385f11a222eec111861d100a18fc21388dd0e3e23843f6887f0e2e2d641ff85930a062afa2c9c3ef0092185420643ff9a222eec233859317ee0fac01983fe8b2734445ac83ef009218542c9840e91bb13c42798bf710f70fbc0248615081d201614485f11a222eec0ef88c10fce237438f84f317ee0124674445597aa07646888bbb1a3a08441288bf90be2187422a84f109e62fdc1f780490c2a103c213863f1a3e22fa22acbd51a3a09445fc861d0be2084438b8d1117762d6443d8bf707de012430a84550c7e109c207840d0b27164c2a0850088ab076445f88c10fca1f9c415880508aa0004690487b9a3a09445fc861d0be208440ec8d11177600cc43d86c50c7622fc46087e50fce20ac40284551a43002c08e487b9a222eec0198d1d04a22fe430e82890422076468f83eb0be221ec45f88db07fe18ec38f84670cee1e346934d1d9a222eec1448d0917ce34145fb83eb0bfa00cc2798d1d17f218741118d210e3e1e34692882b0fca21ec45f83ff0c76119c36286771a4f175c5fd4d2597ce088c30e8d2383b20802690c2230c3a076446d8d1f8fca20ac1004d1d8512346e0ef8d198c1207d2281c5970a05345e46d8d1591d220da689c82d11d6212a688c191177d343e29f8d0d8b2e1402685c70f06093426020824d1a0f077c0f94d0583be012430a81f69a072394411466f8bf600c40f740a58cde029413e4d0185fe0c0400c85d903f51a7630d863a8d37162c29e85c08baf1a6c2eb869c99ff076c028820299fb23dc40a4cfb809e1874101488791b2221a26cc5a70a8a13642e04cf9819a335267bc5a709d214f42964bcb843e084c5e54cf58b4e151c3ed85c299ab05f40d444418b52335221bc441086e14b2679cce70d8533c63c587890bd533be0c2802688ab1874102444f88aa145c2274ced87de13ec308841099d7077c674c61503f5339e33586690af53396230857b0cd2129a671c54d02dd33860bf8181004d225e455864391e2225a320c6430b92190266fc8f11155337622c846c8a1b144428687a899b716a420c845d097a128266cc78119af09dc1b94cd588321292669c7810f4133462d587490f0e1f041588372999f205447b880c999b0d542a7817086df1ea40b9c81b116623fa0b4c1730a3605a21b6c36f0af20db2665c65d0cf51a3e30d865f0d511a0e341868f0bd5332634286910bd5331e0c381aa998b0e243654cc38d9a1b246534cc18b3e14c42bf85b4997f05f40d546cb8266066a051cbfd17f61b2c5ee409f813e028c2bd4cbd83b60d8c1374cbb821a0c0a65cc1d703d5) (ReplayFast.packedGroup 6 0x2a5e19181e5003e0c0a465c00d179217fc0eb809b04da20ec472882303d11a76010832303ca2a5c34e88ca952f008419181e50bc20c02463c09b118d232e5ee8021064607940068bc903ae2d74107824917f217d44658bdb06020bfc3858111021e04345dd803103ce207c41088e911d620dc45b8845001e2ff415a82b717e206c45dc809b0e3e0b2c1c2838314e1003e32f861b001d238e5fe8bf111c3197c65e48cb97f22f7401082ab054e2ff45f886cf17d6232627d83c3104234f416648c7801a2f240eb82710e3e197c1b18a9717f90086010885b91d2207c27d47f5801a2f242ff8bff001a2f242fa87e78eb22fe227dc00d1792075c0f6c1ed17fe13ec5fd85fb03d113ee0068bc903ae079c240c60b001a2f24014803500622fdc5dd83ef09f612020f6c1d70bfe07a2010cbd517ba07b401047b597fa1bce30f865f0f6907b641b882b001a2f240eb83090de607fc2e7861f001201445fe8bb904e20ac45ed402197aa2f740f2802105fe0c0c2ec85e50e1e2ffc0068bc90bfe0d7c41b81d70cfa2f6c1b58bf117d60f0c0f48821104623ac472884510ce0b340f6837d0d8a2fec3c6869784ee1a5a33ec837105609bc13685cf0012080a0f6c35f001a2f240eb8d2917b60dac5f88beb07861e3c1be4021906e2f740f2800d1792075c00c8025020a04440868bbb006200843f383010bb21c2c389870f17fe17fc0f68823104a239446888cb101223845f5800d179217fc3fa8bfb0f1e231c33e47f5801a2f240188b5916ba047427884f30fe72fdc23ac47508211fc61ff8bf88fcf0d7c0068bc9177600c40eb826f17b60dac5f88beb07861f940f34021801a2f240868bbb006220dc4158bd517ba075c2e585cf040600240288bb900420d7c38f8bdb06d62fc45f583c303da1f96411876d91ca219c1bd471f83ae09b2010c02103ca1c7c5fd800d1792075c32c876517b6197c5fe826d05722fc41b18bea8ecb0a1c13e471f8cba196c5ed82b117f91bce0068bc903ae0c241918bd50426080234ec01f05fd0ffe3ae8c00862314fc29641f38eb22f9a0a5c1d70bea07ba00bc065041d00361ff8bdd03e6084400b8bdb03b6003411e824117ce2fe40a58beb078e0c445f883631a3a20dc3f28843059a1b546744593856e2ee2188c3ff17ba07cc006823d17ce2fac1e3814b04822fe400b8bdb03b608440ef828f17f6197436a85ef11920b343c7884317fe1f9441b83111a3a2f8c1af832f0e1e0c020a5c01717b6077c3fa814a86971fc4471418b8eca14643b6414b82962faa007c271001e17520c4c18b0312009a0a5c3ff17ba07cc006823d17ce0f1c00b8bdb156e052c5f18365156a09ae1cc836c82970ffc5ee81f3001a08f45f383c704822fe400b8bdb03b608441358bf106c609bc10488371a421f945ff884310c622fc2f882cd06fa1b3c36a8bfd17f6183c330869c801b005c5ed81db03e608441ff8bdd16b62f540a5833f04aa2fe430e800d05de164c5f5834b07862fc419086f3156634041af83af076209bc5328ac7107204cc39b87e7063220b442b8cff0fe620640cf46f383e6084400b8bdb17aa0ffc0a5825517f218742c987b50fca22fc5ee828f0e3d0d2e0f98211002e2f6c5ea83ff029609545fc861d0b261ed43f2884317ba0b3436a8bfb051e07cc0a5825517f20ffc5ee8211002e2f6c5ea861d0b261ed43f28843059a1b3c5fe86d517f6198430786c510c6003455b869706961bcc6804593802e2f6c0ef865d17f6183c2c980171a322f6a006cbe317aa07cc108801717b6076c1ff814b04aa2fe430e800d10721f9c416820106262fc467f8bb9106e1f944218bdd05722ff436782ce801b2f540f9814b04aa2fe430e801717b608440fd800c8feb19743fa8bfa801b076c137826d0ba6002400682031a260bda188c01717b6076c68e81fb86ca2faa0a5c1f304222f9c5ea81fb17e20c3c1ff8bdd078a005c5ed81db02960804588882a84d70c4455b41fb84d607ea3dac1db105620dc1018621801209c2188c39f07323402135c14b17ce005c1ff8bd517b6076c0f9821117ba09ac5fe865f0622080c0048271106e1f94421862103e60ffc1088bdd059a0a3c051431183e608441ff8bdd10561f94421828f17d6028c1e382cc84d7005c5ed81db0f6a347442d826b0621216e00b8bdb03b61ed468c82708f6b07cc0a5801717aa2f6c10888390fce20b467f8d3282970ffc5f38bdd029618861e38bea8623005c5ed81db1611052e5f38bd510b60c3c5f8830d17c60c4418481fb0c3e2ff431086230b9e005c5ed81db03be2d6c5ab82b91772026c1388bbf106e0a3c3f28beb17f6218c60087b507aa2c543d688fb0fe62274289814b05fe0c0c1af870f06fa1e3c5ff414b8a5e2f9c086810f177605bc0a58a4290b707cc0fd8bd50c3e2ff400b8bdb03b6084442d8009013607fc5dc882d0fce2fac41c8d1d06c60ae45f8485b83e62f5430f8bfd0b9e005c5ed81db042209c441c87e7105a07fc0288bb905722fc400b83ff17b6076c0f982110b9e09c441b87e510b62f9c5548bdc83f701040fd4b118fca216c1a34b0984e2026c69941fb87fe07cc0ef82670c1207ea554c3c5068d204e32f8bfc8fc71f8c00947eb8dca2f5200bc28303be005c30485928de71e341af837d17d5005e141801717ce07cc1ff8bdd17f2)) (q (ReplayFast.packedGroup 6 0x20ac0518bd503da2fc41008bdb055a0a145dc420183da2fc40518bd506d6207c474800317ce00345e4819517ba089c37981e91a6907b60518bd506d6207c47488371056000c5f3800d179206545ee822703ae0c3c372820103fe2f6c2e786208147028c5f8836b103e23a441b800d1792075c15382b5056610dc5ed40a3832a2f740018be7078a00345e4822706d6207c41088e911d620dc42282cd01462f6c0f68bb9056e2ff44708bea83db0dac40f88e9106e231c5f540a383da06540f282ab01460df633380a10ec907b60068bc9032a2f741ff8bdb06d6207c474882b00062f9c0f68bf1044e1fac1ff8bdb055600345e4819517ba0ffc5ed8beb06d62084475884500062f9c0f68bf1078a089c16686c506be208c472886706fa1e345fe80a30d9e199c5fc86030d2d003e187861f001d0ffe0018be7032a2f741af800d1792089c0eb83ff06d6207c47488370cfa09b45ea809b0b250ffe0068bc906be075c5fe865f04de20ec472882306d7000c5f3800d179206545ee822709f507b61af800317ce00345e4819517ba089c0eb836b17b613ec40f88e9106e0ffc0018be7001a2f240ca8bdd044e2f6c27d881f11d2075c15a867d17a906560ca829517b619740068bc905360a840f68bd488eb0a8c409800d1792075c15084748cbb06540018be7001a2f2410a829b17a917a6149802917b506562f48bf1032a000c5f38ab707822faa2f4cbbf07ba300223ac14b177106560ca827f17b506560018be7001a2f2423a819517a911d60018be7001a2f245f581d708ea08bc5fc829d05362ee45f8809b07820d8c136883711d2218c1be828d17f61e3c600875517fd11d627d881f11d220dc14d829f11c510de5fe8bb90823197c0a54195842a065415081ed977207a602881d703da080c2e485cf03d217a40a541ed83ae20ac41688e911d6207c41c81e90b96052a0cac00d179208540eb8bf1061e2fac0ca88e9103e07b217ec8d110d1052e04d827082231d042a586550ed1003e0eb82150401000e001832317aa0c845f88309001e34440a58bdb001a2f240eb8111103e23a44158299119104460068bc9177600c4088414b801a2f245dd803117d6075c0ca88e9103e1fd2088c111029617fc5fc82738eb22ffa0cac82b106e1c7a088c00d02362f22014c00d1792075c21b40198b9e081a001c11117f600345e480190cde2ffc2ff819506be003c0eb802904fe2f6c17e811117f6003c014827f17b6197400c866f17fe2fac3c7800d179217fc0ca835f03ca075c001803104e62eec41d8cbb11ca1c2c46f8718805304445fd80190cde2ffc0f2800d179211d4014803500622fdc5dd83ef197617643898beb0f1e2b143d085990b2a104223ac11117f600345e480190cde2ffc2ff819506be075c0f7882311ca219c23a8bea85fb197417e81ee8bd3345440f4111832a17a40c18110886f238421b826c8cdf079438783028bd30064281c1e50e260c0a088cb5916ba04140884485914e2202088c00f051a044223bcd31103d0ffe409826e85fb207c474883704dd052e006814b1791046e0eb81ee8223006400781e5060617642f285030d31041623c84850af500660068bc9021a2eec018819505fa0444082802500320d7c00781e503ae2d645ae8beb08ee2fec08d8bff0c160ffc3c6878106fe219c4728823100e07bc08e860109e21fca1ffc00d179200c40eb872d0eb213c45fc811d0bea202c0f788a7104d046e0068bc90062075c2ff81ef1046209447288d110ce202408e811b06f613c427983ff028e0efc5fb866306ba183420785eb0a96096c20d845288ef04340068beb177606541af8bc903ae19bc41188e510ce347c5ff84758f1e0dfa21bc09b17fa0a945dc43ff96b22d7427884f317ee183423a43d98486083a0cac00f032a0f64600419591960c8c5ea8327064a0c240f2800d1792075c5ac8b5d16120c1468585d90bd21c4c5ff85ff07fe07bc0f48029006a00c410c8bf717762fe421b8195031e103423b857a87ff00345e481d7103e23a441583ff152d2c26465832317aa0c9c192830900320094082810d17762c2468f8bfe8feb1fd40f74b09801a2f2401881d70bfe07bc40f882511d223444158809023a13c42798bf71612181c54b4b09801a2f240eb8b5916ba103c21b8a9797f2187410c82009197003c0f2800d1792075c18082ff0bb217a43878019020a04345ff8bbb0bfe00c40f78821104a23ac46888c11012047408d84f109e6051c5fb835d081e084412d8243084e2fe45ea861d0c7d232614b8bfd1772187c3d1c051040d1c7e1b1826f04da173c00482068d3b1b1c3d14249883a009a02fc3eb09e60ff2007cbdd001a2f24007821317aa084419181e504562fe4315820f00c6019400f8b5916ba0c0c38880218ec214b2007c1e5001a2f240eb802106461a741af88c917b6017c465820f04921fd45fc8a970e162c2440f88e9106e22dc38f800f0136164c5fe4b09801a2f24554c1d703d12a5e0068bc903ca075c65d8aa917762ff401882b703d62ee440f809b11d220dc13648cb801a2f242f0862f0c562ff45fc85f51551017e1af805f152e2ee438788cb17fd23265ee8021064607945ac8b5d05560a9c5fe8bf117d623243678bf9180209246a04aa983ca00345e481d70cbe09bc41d88e5104607ac0188cbb1775) (q (ReplayFast.packedGroup 6 0x20e62c887f4850b23dc142483782e613ea417c59d10571e043ce482390da21d447b88b3102a22c40cd85550b6911d61c584750bd106560ca88f4903716ac1d381ab0af21eea409c5ab074e32fa372c6e51029202e29c859f02f61db40cd48078f0a1e0c2f5467d903619f41e643b38b561e1c1d987c08feb13a428047f3880213f23f8c13306d51b5e2c1859f10da22a447683cd0b6e1b5c3ca47eb983a0f1c60a47e782861c7a3f2c115029d1ed627484fc8dc722cc4584599839a170a010c5990cc21b8c01047a3821a0bfa3b6cccf029d1d96096836a8e3f06d465f40998b560eec35a87be812f025c00a80988c97163c3ce41fb8c9607ea38ec5090b691c2e35a87b88de7153c0b646ab8b461aaa372c8f711510a162d18284874316b41d0814303551aae2da88a911ee0a1640a88f5050907ce2a781f28147168c051469b828233e234bc1c90b22065a33ec8b310e907ae2d381c903d5199e2a5864f0ed50d1e2d38547068d19763b88cc109f618ce454863191ee23d2310c5990d161e7a2f4c5a30e6e0e2c3d445d3915233022e6c3e50eae0f7a2c9c127032d13ee2d18737072a1ea21d5c3ab0286331a1a3c1cf068d120e29c85b489031ea423ac8f505e323dc43683ca8147160c05182f111de141c47888ab0b6910de0928121004d0ffe2d381ea87b31064229439d91e223ba1b5c5a5070a05ec0cd43478b221f7c2e1431391e2220a179c4e50a6213e444b8cc085e3168c3b880a30f5223bc47888f8850b066c28887a884eb0ec43dd42738f0e1cf42d587cf073a1eea0f5c54703d509be09b816c8403337c47741fb8e7a16ac32285eb0f0a1aac3dc41f3827605b20f7c7210e4a17aa0f6c8b3103507ae2c787d50b8507a640a819591ee21b2051c7710f2500a62d3869a803300d40f540178a7e165c27f4011905623a43fb400d8c6618c429640078f0e1d243dd400583c218cc00b4003803200445ee800317c600345e481d7000a2fe411584fb103e23a4424800705ee041c6888bba800f00445ee800d179200145fc822b09f620844758845103e23a441b802917aa00640038bf103ae174c1378bdb05562ff436782cd07862faa002c19501462f9c00c81ed00062f8c0068bc903ae07bc17b800503d107be0018be30e1a09ca0f6c01117ba001c5f88beb078600643b6884c83d307bc2ff8272832b001c5f8801117ba2fac1e180190fc9028e0038bf100222f745f583c300062f8c0068bc90616089c27d882111d621741a3402980222f740068bc90426000c5f1800717e20c4c00c81d709f6207c474882b109207fc00582f08043180c34c4019800e2fc4001828517c500460038bf100062f8c0068bc903ae00a45ff85ff0e1a00441b38bdb052e0a4c14c8bb917aa2ff402883130c3e081c415882d11d223ac40f884b03f60bd2008c00317c600a45ff870d001a2f242ff800717e2075c5ac8b5d032a2f6c00c8bd503c20a7c14e81e917fa2ee404d82751076239442688bb05e60bdc184830b00222f9c2ea86190c360f645fc806500c61d4c0104019832a2f6c0018be300522ffc386800d1792001c5f881d706260bcc42788d1106220f400c8bb9054a2ff432f861f0145006604d8051003209d20cac00317c600a45ff870d001a2f240038bf103ae0a5c149829917722f545fe831300a2187c1798d13040d00a60068bc9005206542fa8d2c8053001c5f8800317c600345e481d70b9e07a45ea831303da2ff414c82a517b62ee41b38051040e20b4475883900522faa0f6c00317c6001c5f88285001a2f240eb81e917aa173c0018be3000e2fc4189865f17b60a5c5dc8051040e20b4475884b0ba60bca0f4c293053e204c5ed4195800e2fc40018be3032a07a4189830b17aa2f9c14f8bfd0c361f9a0f4c00717e2000c5f1800d1792075c0f48bfd05320a7c1528bdb17aa2ee41b3861d00a2026c5fc82751076239441781ff042a07ca0f4c5d1000e2fc40018be3001a2f240eb861f17aa0a4c14e8bdb17720d9c04d82751076239442682f2832b06545fd81ed03d22ff20f6c00717e2000c5f1800d1792075c14c829f054a2f6c5ea8bb903da0c4c028883b1a56081a0f4c19517f6001c5f8800317c600345e481e911d6208441c884b03da2f6c100828586c22faa100c00317c6001c5f8829317aa0c4c0068bc903ae0bc40fdc00503dd07b60eb83671a5107a660081e90eaa2fe20f4c8c1032a2fec363800d17921d5c31d822f17cd06562408beb00062f8c0068bc9000e2fc41b081d703de207c474882b106e09bc2f48bdb17aa0a5c18987a31771028e103800904e9001e051800717b5028e051800d17920a541538bdd04262f52003c0a3001a2f240eb800711ca20ec23a8bdd04262f5415a82b3086d001e051800317c600345e48823117606540f4829b05462f545fe82150432197c30f8be717f209cc0eb870d000e07ba0f4c0a3001a2f245ee822704561fc45f34195909a000c5f1800d1792075c2e681951776041c0fd82f6832b00345e485ff17fe17ec5fd860117ee011c2418cec814700345e481d701462f5415382b505662f6c5fe8bb9082220ec472882309f5028e0518bdb001a2f2427d81e9103e2ee447482b90f69001e00385d48147000c5f182af17fa187c38e885b1055000e0068bc903ae000c5f3819517ba089c1b5881f11d2) (ReplayFast.packedGroup 6 0x11aa6a4c13d004d351e3b887a89a8314e417b4d3f8a36335269ec51311f61eba688c611081933ee2c885c099d71de41c7836e99cb17d465c4cd18306065a5e5c7ef114123de303840c91e3082419e48ef8cee1b6a475c66d04f923a622c849291cf011c20648e584120cd2204c6070811236601c803d09fd234e02d852c91a3162c2df48cd827e009a464c4af0cee11ac2498893111510d63c68434918b0d54464416d8a9e05b227ec4e909f906ee0dd88ee917b06d468848238b3e208a38ec59f0e3907ee3e581fa85e715fc17948b98b52339245bc04119d522ce1d48cd0910316a444040198c0200622ccc5a70b31052e0ec814a914f08745e545b9844a33ea0cec5a5033907fe0ec81fe85ef167c2dc42f583ba0bd2138c1dd05ed080e0ec8202840f076410341db83b609c2136c1db04d90fee1f583fa87fb0fac1fe44958b42125227cc4e509f113d627284f48b6f167c2db47a98b461ea20d0c5a50341067e2d2819e8f57168c3d547a78b461e9a3d7c5a30f5d12662d084988927168424944978b42125a0f3c1d703cd1fa645987e880272394009489f91d6227a43ec8eb10f921964758864904323ac410488f91b2223a289c8e70a2504264738108900323c4400488d91e2223244ec8f71139217e47b885e90d721ac46948a590d623123ffc8a70ffd1fe645387f89013234440445d591d217523f1c8e90fc5228e47488cc8bab22dc2ea48a1917a175244fc8b90ba915864528560913b22842b0480191461582289c89d0a251fa644f85128213200408440138fd2004a69ac61d040b076410245b18b3e16c2699c133033716940cd4d2d8a7216ce2cf85b29a5305f40d9813703551eb62d187ac998b169466248578b4e215a3f9c54f0fe5204e0db881283e70d540f947a383ca1e8a00bc4e9002d10460ed841082230d4c088469b8b5a1a6a66ac5ad19a9342e0f28d0a88130fbc204440f87de103a38ac4ed0e29044e2778112841f078410745c38b4e170a2e0c5a70b8116fe2d385be89ff13a427f446587e61192205c3ef081510361f7840c894316a425045c78b4e171a212c3f1084909f60f1827c894716a4251449f8b52127a252c5a90949129e2d484a68f8316ac3e047b98b561ee23dec5ab0f790c160f28304860f0794183430383ca0c0a17fc1e505fd0c060f283009977079465d4ccd827633320d7c5ad035d32fe2d68cbe835316b40d441ab8b5a06aa0d6c5ad03591eee2d587ba8f7f16ac3df44cd8a8a13321d0c1b707412d763bd8b5c86fb078c1be40a583c6029268fc1c5015e029c68ec027086e04d40b545c58b22169c0e685c49a33050c1da81b18b5a06c238fc5ad0e3d344e20d852c9a2316b434d80a701ce009c09e8cd49a1f007c0954d0d8a723404660468b983a1a2c2064d0183ee22d2405c12d101533fe2a587d30c9e1d8a3f3c5ab07721f9a67cc037012133b607e80968e87165c0cb8129024633a233fc67f0e8533a6053802699bf16a420c852c886b1e943b887e10f26193c38b876882db05b40b4852b00d21da431b8434819b16ac39e80cc8b1b10ec29644cd8b4e163426685c0912322cc44844d18b4e1342189c3131119333e39e87cb04eb16ac066c78704e9032606480cd004d16d62cf85b499971694096819a998f06541e74cbd90da0f3260ec77f0efa17aa442c8e7110930562f581ef0e761d8a5ffc53b02a1203e40788e710e20f2a4d2c06f13492ff63e2877b0e152b9e2558ae691eb23dc2d188f50f511c2e2d5870a97f71f4c3bd85ab0e7a1c2a5fcc0050a592fde3bc85a307221cdc3d446ab8d562fc6284850706dd1fce3a083550ed513de27284f689fb13f43f984030d312c462d28b1097d710542194be7822a14062a08500804300843cd4be386820b241e74bdd8e4e2afa5edc73d0ecd2f561fb842e8fdf004c45387ee91af1e0446b44838b4a120a5e4c12d029d2efe17084db0205235e1d888d68d9716941ca86ca800f16ac0034bbb868a28b2449c8f71125235e2d588d68a0313a428047f389d21fca46bc7c50d6a1ef23ccc8d911ad1a2e345879897731cfc322876296bb16ac3e1873d0f751406393850096b721b41e74b598fa618820f4c385025a0f2c0f4836a86df168c1b744818b461202465c45d0af50cde2cf85830ee2232a19ac3350a560cda1b7c36f03350eae2d683aa96af0de41e54007875a001a588c19b03d20f3a584c08300f6009a54bc7d905d60fa2477c5ad02fa06a434d80c901de10dc0b548e389d2343a430c8f110c1215647b88548b27165c2c9489b91ee226c28947438e861d1c2f547f18cc2182c34c42f187120bc43f848e189d2343243cc55f09f520562d384d70a8a16fa178c81506f20bc243bc87910ed237e47e889591b2225241bc5a5072a20da465c7a90c6616d22e2c4dd0b8923263a0813b199a07cc2968447024a016c04a48b18b4e06e445848c7872e0f7a1d0c17d074116c629b84bb0b6122ee04f80269163050c1da8cbe9107035c013488189961292434c77109f513462c684d10b7d219e2d68866906f1dc441b86ca90cf0e6c66345018b2a140242ec0d519b5207634f82c08e3b21b443a88f711662054458871d0335120e241812d116a066c43c881c90b70ea419c48578b1a134c2e0484f863221364738856909722b4424c8e7101d20f639f873b0bd5)))) (q (q (ReplayFast.packedGroup 6 0xdd273dc17b199539c61258e709cf31fe441346fb84ba1bec176456d8ada15ac66b4e77888e025273ac05900aa0afa4c4c989070a278a731ce63151d39ce1c98b369ce318ac737c059041d1a3e246868e9cdb00e404a4e6b809a01ca675c0fd0e0d2e7e39b8cea972f11dc72d4b95973e2e5c1e08b9496d30f045b44e698bfe1c3438c4a7f871a0e2c1c38a7e96cf2db45b383c716d1399e2bf8dac950f0e541c88a869ccb013c7284e63871e2d2a730c30f1a452e7e1e183c5173d397e32f81da9cbb1b3c30d863c9cb701447284e5980b2009a72bc4ad11e9395602881fe9ca701441014e518c3e080a6ebc09b1bad393e04e80e49b7f14c46df4e4d8c7a229441a4e4b80aa03924cac995095a264a724c5490b850c7e09983951b5e0c7a18bc54f0ed50c5618b85110629391e0168cb89baf197c1678dd703b53916028861d059e34941014e438746390a42bc54903a6215a24ac41509621252721c1c11c01198633086949c8315042ca87270f6938fe2218607007a103a6bcc6030c161d8a34ec5ef0d39141625986a30a0a1e9c283850f0b6635e4249450591fa23fc44a86e3092614142d94e3d824e165c2a184ff0fea184405780b5014e103404586bd02d538ee29b84bb11e9193632687689c1f00f4303844308192f3e09384fe978b0bac7074bc38c1a18443cd4225844a08ac10f823717850896112823104322f3a112c225178938e623f84e0844b0894619424f849e341a0fac60f03e925be2c5853d0b85201e4b784b912d11ef61d181b707c91d1e3de87bf0e8e201a261c653098538de2c085b29c6b160425c85b284cb0aa41324e33808a012427f4e318b2e1ed26e4cdc90b6938be2c185811645369e60b8da71589379e6f388aa9c4f06bc2bb8529094d224622c86a308e222443d3471199921e7a180c3010e261c443dd48839c26389c65f817d035a04a40a088829c5b159c2b483729c57118c01346658cca1192714c03f008613fa064ce13019135ae1b98d6b06d91d0e670874281930324677ce13035e06b40a08cee8197032c06780269c4f165c65f8e1302fa146c0a081ad09fe02740218026851f010414747938ee61e4a712c5390b6922f60698103015e22f2711c63d114a20a2710c17d0b36065a6fec1c11bf9387e3bc88f49a67061c0d646e58dca34ca227c08d089d18863ec86209c3b1cdc19b4ce9815e33a270dc737063138660db8e149c2f04f44334e158b3a3842709c13d197d38460be81969c1f072c1f24e0d83963342461c7f91185382e24e84e09c13116424b4e078d1a1e7a702c27706d9380e2ba87bc9a9305046a44e0181a206b26ffc39907c937f61d180d1035d206e28c851b103506ae2b48567074e06ac6fdc3a70f7537e633b87730f2937de07181ac9beb05fc0cb476d82661db4699444f8ca6136c2274d0f802a343a6f9c0451be3184c37b4def825a1db46654d3d882a34f26f6c5530b6918a631486270a5937ae36182be9bd315fc27c4de7911a11c26e7c6051b9d379639b88f591ea16ca147c60f051e1bda6f1c12f029d37861fb84f69bbf1c3c65d426d813609b22ccc5910b3137761cc8cd69bb709dc1ba4dd9807e04aa427c737109e23ea6ebc87f1089130e20c84c308a536ae1c4813310460f2a202c1831b55005e2028129002d23d647a88a8934b26945494dd58a96193c2254dd3873a205a17dc2fb0e59223e299888e9ba30e5c1f04dcf8c061e6a6e6c06f1525372e6608dc990f222a26e3c03d1531371635a87be9b8736b45644dc18fba199a6dfc57f0b6536f6359849e8dcb1b946604dbb874a2d726dcc625100d36de29581b09b6b0be401347858ed61e143c186250c0a17aa6d9c8070f7136c61398ac69b5f216442681ed0d9723ec3654dad82f60e4c3bc86aa9143082413147c98f921dec2ce879c87f7228424283fa9b571e1c1b8427b84f60dca6d4cda5156d35be0bd8d6e95e70e7c1f04a3b845231e251cca3b147214e45794a3b8a6a14c451d4da78cee2aea6d2c1cb133d368e306840c9b4310942964ceb826633aa448c89111fd367e09988690e6e144c47d4bdb8f9a2f6a6cec6e30b69366e3c387c09b33106424f4d7d8ab611c2343c07f027235f233fc6870cfd227622c889c9b2f010c2054d958a9e19441ad876a9b2706c46c8c0d701ba009a6c7c7cb0e7a1daa440c6b7110136361ad8d8b811205a26c4c7c30ef6361e39e87b89b0b16746684d83811205c238ac2fb0e29360639b8d469aff19342f54d7d8a9e0d6c0b746158c2a2a626bdc52b02e135e644a88ae9aef0e3c0bd8d328d7b04e468e41bb826e06ea35cc6bd0d7207ba6bac05904c535ce29384a69ae315d43d04d6f8726332a6b6c043081935ae3898cba81bf037c66a41ab8a5606aa6b4c17d1acf050c1da81aa9acb050c66a44038a7e1ca420187b487731d241dc87c099d705ec6754d6380aa024a6b0c8fb025e144a6afc7710f4d23c61da88f09abb156c3d34d5b8abe1ea2468c27906e521e667e86310d9721e436546ad8a7a2342230c5eb08c21ab424f4d51872a354427d4d59883212826abc0ad004d355631d889f1181354e01e840a8b8f151c3ed85c6919b05144664d5191fe07b40cf4d4f8a8e1f6c2df4d4d8a8e1f542df4d4b81aa128a44cc0d50205225e44b84f4911f0fdc27b846b111e2262189c42f0626) (q (ReplayFast.packedGroup 6 0x12f46cc4d7b899636f245dc521027222ea688c1fd0d3e0afa468c1730341146628c8d7a831306244688026981f0b641048260981b060c73c4b3b981a084c60745e5821a17921e6c71d07991fd66f78bc90aaa2cea27fc4ff1a221fd275bc3a91d6d3c0e6ce8874808b01146834f018d061e8266bc0bf098930960998389033d2a161c68a849827087473248e387820f14609414599ae238a067c7eb184901f603e8145019d3bfe0f281e306d93bf60228eba910303544404efb8ace1eea77cc415095610c2306c60d0c161ed277bc38f0907160c2414c878b06321a77ac055004d3bce23e8d969de3175446d4eef8bb6009a768c7871da13bb6300811a9d93027c232467d88d63b243c8419b8cfa066a775c2090e920edc19e44018802229a774c51d0af53b9e20a89b89dcb15546624ee38b0616d2768c6b51da13b861c683369dbf30645e08229181930b61d48c2c87a30b241e84edd914e1af4093803d02d139ce1ca8e729db70de44d84ed98752082416d82c28987023c2614ebd85063af26cdc749075a366a76bc8a707de3542671c3a90bcd0d4609d808f06a2338a76ac45710013b4e3398470907313046cc43f18a7a20e2124c3f1049138a61fa846e8d6314f471486b09da31d241db87c09b8b1d241db8dc49d9f19d45e54c3181562332204cc2f081230c2766c801102d3b2e3e888149d930fd438b848697fb1f442e247c5814e02bc466467f8ef61f1433f8bfc97af1fbc41944c5898a110247bc00d041d0d9e0f083668c2b04ec19e4049809218522b0c5130ac111a623484f491b336bc1ca83188d6314f441c8d111c91103621f88d908190f4e3c0837506e21ac41e9879e88e70b740e58bd688df11bc2a88472887b10f447b4ec783061e1c1b94eaf85a63aba5dbcbb707260e544e24ec580aa024209fc335067a04fc1824ec384160cf2760c6c109c13afe2568e368c1f183c37b476d872a1db275ec0a101793aee3098d429d730e7c3ec8bc48d9720643654eb784ee0b026a5c4cb0d6e352a188c5a908320c4275ac2770579038607080269aeb35d41344eb3896a26d254bc1cb152d35d66ba80929d630e946e24eaf873e0f7a756c2df07c919fe33f879e821705f465f81ad013a042a755c77111e93aa61228ea780b2025244bc4b507ee225c2d94ea586da0c8c15e4ea18af6339c7504ea385a60f82750c6c108c927e625a89f89d03150c740444d873e3a7a20ec41d08993a7e0e58e9089fb14fc27e4c939c721ea234cc5811c49179665d866f0bb2179434c87a0990f2f2459dc84b1c492a2628c851b1afd2a161c48385167529fe53f8a85151107a61bc81e88b7b30942de8c92982f305c6434deb85922a4a6edc1830f02376a3b6c12f029e1db4406855f0c6213ea640c17b070a2c4260bcc170b7a32026eccc89184d35f62a98d7c99af048c09480269917060c1d48cd8991332c42de8ca098df37640cb4c6b87621e1c2f3c18319ad0d9e2f181e30bce37aa1b1c36318de322c1b28c9686c70d8c636836118d50d8e1b38363191102c61f884eb0a5902a605480b1004d382614f829b0f811af645385431a223a0214ac51b0d79033e067820b1c110a4e14a82930679044e09a811291330b84265889896332c6c3518b189d3b07940f0833a9d37147c27683050675382620e8066994b0e341c38a72950b0e14542444d88a611343038a98991b0154638c037012928266388c8d06ca329203cc4b9095e282203bc077000201e246fc6a30f5a237c7044e99827602241a881709d2f04e4040816a9d2b09e413b80bc9d03049c4704e45875e34ca71ec0d51ab313146ac45458a8a13042e0481d817e20722bbc4c90b82145c28d84a10aee06a26f0c5851bc1042e0a0810b004d2a161c18387150935460e28e3c950f087c72246fb8266354207fc0ff0df5139e1c58a868213139c0844bdb8ee217a2127c03b049d075e2a38bda8033075c00c41bd826e06f226cc59109b1392629e8e809c5707247244d4d8b1e353234dc1b50d351aae3b8838d0d5537e625284a3084238aa433c17d0366065a0dec1bd10cd0c46274831089b3073426c426f836609ba464c4590b122322608c3791bf11fae3f583c107863042700c1b502fa3802749c17d1c853a4616e83de97bf1f741f44bd787320f7a5e7c0b3124d244622c8504912312bc44848a78b2e2f3a243c53d0b161ed21f9c3ef07e612a425c8487122108961128bdf114e30e41148bd69d1f0e4c746c7a90a2314440cd42e985d20fa2745c59d07e613ac0c187810af52f3e2a18bce9d131dec2d583f309d616740be857a9d0f160425684591bce36fa742c3ef07e2022c2a6844c97bf08945ef8c3f042e315a6eac3ef07e23752741c54109fd1ee62a784eb07e21d0409d852c8d2b1ac41ba46638f96361a330c6610d2a198c3dc4e818b1613fa6bfc20907520cf2334c6491afd189631286690bd51e162a387cd0e7a2f6c3df87850f7539262c88e489cff18cc5fb4e398aa6157c24146b187320df233dc0430c1a19ea357c6b10d5e17aa5dbc9e3071e27525dac5a90b4e38e25b6c5a90b4e2ed471c8bb696d32da45b64e7983ca078c1ba431f8e6e0c7a338c6710bd516e60ec85b8974f01640484b9b90460f3a5b8c5811b592da65b48b70972b2e545cd4ba39cf232e25cdcba717360f1c5d14e7d855a) (ReplayFast.packedGroup 6 0x1cf43e682749bc71dc423a4cd9875e33626f0c5470faa170a6eac7db0b8716440dc85c29b6f07ec3c1866293eb160c29c8f0313e91e161db87849b6b35dc3b9837919fa1b5a5aec3b716b936863e68e2a9b3f0eec6944cfb8a9233ea6adc86d1d7a1c7431885071ab535fe0a18a068a870ed42a146278f3a062c3b386271839306e1d18d2888eb0d0c23a490f832a2fda471c90f015a22a23f5cdb70f811a2634485ea8c07180c0c543fb87d60fea067c0cf0fd6238c60d4d7380b2111c04b8e6d0de604ec73847bf8e7a1efa338c4eb09da15bc2b886709a6f181c207420f8c1234da031c005041e018c2964b97972e32e26b6cec500aa34a4072444982ce112404b4d5d8e1a0bd26a1c09b0822031c3ff883e906b085465c41db906a2104004c2030012076a4fac34313e9343e1a18de299b70e8c6fb4c8d869a1132645c1b519a9150e0a180e302fa06c20e1c4c90385103674088a70c22049c2cb8543039205a4206802891b31cdc46c48df895e237a622c6111ad930f62a5854709c5283e1cc8a0e9823162422c84ad0cee379c2db493b927624e46c84bf183be3bbc6a1438f82f604cc1c781a0972b06440854b5984b205840484b578436398234ac1830d292d463a083531afd159644986310ac92d361c687710f5605cc66545bf8a8e16442df4b4b8a9e1d9a396ce830e592d2601d8708962b30f4622821f18692c3e0be81ac801b00346d04af38ef6163c3e3879c950b1cdc18e4a7f8b3a28463c0879e8d5f0b5c3578700941f0b4c1ef457789d213b4396456982fa0e6c70b8cd118de04a408545658932125c2878d5c8387034c2bb81c30aca15a425085290351281e0dc8cbe82bf0174030852d02be150468742e986ae0ba24fac38316ad171e26e85c693d3151c3e685c293a31cf43e58d94939b074474c40b9871a02e24e5c13b138f1d041aa8e9c921f05ec3bc8bf105ed02e63188cfd0171232e4658393070a2d42465cb47071a2d32462cb4b0d462d2242dc5830b6d1d165428a7e8aef070c2bb47438a6237a238ac7450e291afe2998de08d77039c64646ab8a9a3a5a341c54f1189191e2c186aa8b3702bc3a145058b46367a251c5891821117e39e87cf1d61101e6b987be820b191c3b140e1869e2bca056c17b0c6233f43bc8e8e810f021c35f8087020a117c0c1859b015a16a474584a30f02038427685a91cf2101c35d8dee815b021c08281c5038e117c3c08b5910b602b42824523871a1a8c2884505820a07140e3808710b60a143c08b590a0a148c5078a071b96272a291c5231196270a291c9d5139a0e343518ee48a0b28644e88dcb1421117e0c187811cf2166c28f85230e7e1cec2bd8e8b0d06117c282485b850a27bc48789e90a6215fc6e489c70e82128a35fc3b116b91aee35f86bb03de3c02282c1ef0f41133e0998db4815b0d5409d83a9191635fc05682ed172a3a2a251c3550159101e5d882fb9cfa0dc2056c1830f0239e40564285824e14020cec4b31371021e0438105038a31ac4cf4087820a07140e38087033a04140e289c2833b0a144e0854f0b5e1f840ce82fb071a101c251865d135d128e3b88583139a284450387370df638ec05f8cdb13e9101e2008b1485f72c3c2c18401094616dc454887915f5009643c8024850b16bc3f0854f050a101c0cec13b0e820d543f987670c0a0bec0ce440793da285c46589d2850b0a142d787e10fe60d542a787410ece181409d8f0d03390bee09d8406850b1dc42c18ee1050a1aac2ae850513a2197450842859dc22c3a0cec2fb10b5021e08281c5010e2702056c3a90159044e1c68284817306740cf855f0a19021e0828f09038a06441aa874102763a742a78183022605bc05c84cf1baa02040438d56817302e47854f0d86aa1d0409d854f080f229c0938401080e05bc785c3a91afe0cf410580949e1304140e281c71e123b8620089b313862c5605d8b151dc214dc55c4f09961e270c58a8ee10a6226ea58ac737135d2c3e58a8afb0cba2c3a783c341135d3c16328876a9dcb3304454851199fa18c43d587ad0abe1442387c70f0c261cb275ec38d10da21d441186310dc637b42864dd18e7e1daa012c8a90b6d006e012801b025536ae305872c8f2b1dc43ca4bb189de13b418148cb8e6e0e3435184b30f5a23fc37181ed1dca16da415c6b50cc51a9e3718ee28c4314e41a18daa86df20344248cfd115a0dba082c0b5020a16bc0cc827303a911e637181ed06df38942aa8cca820b02d408242938a7204b41ca87371b9238e42aa836e820b270c35381990b5e07543c086210306166c1cc83730fae20ac3cf8479069e1d046e882930a42149408244798f02060c1b8859b0f3e19bc2778479020a16a45d88395119536d639b836e8d4f02d435344358cce152c21a4c878a72321a353c5af0332075435383971dfe242c1a78741015b02b405c88cd067a0ce41058db480db01b408c814c8d4f25844e089c30d4e26ba6bec12d033d2ece29c8ee28d4f160c29c8dc8818303043538bca96db12e46be49eb80823af2251c4a313c911e6339847908fe2db45d9857a894712ec4f5411385f2044a22ec45d09453ba63b985831dc608043ca4def88ba3ba425348cb93a212cc4e540e18b52232a06dc0db01c136f64b98dad12c921f643e88c090cb21944164d998f2219dc4db44bd88ba))) (q (ReplayFast.packedGroup 6 0x2ad43bc8abb0b0212e45598bd1158a1cdc6f28e3b0a7228e4519891b12321c9c23181448c0f181c3bc8abb0b0224bc4888a36925f12e43bc8539125e38dc56688a9126f1a8c474493597a22b02069c0b5158e2ffc069860717a22b044978937126a037c51a493781be28da49ac58117ee23fc37184ad0b6d24be5fb88ff0dc614e455e8ebf1575181e7228ab481a72ffc722869b01a604f44978607125624a4674492f81a604f434d8935126e33a2303cbd1158a2b04069852b18aa16042bf8ae9125a24bc57287d30c0d31565fb88ff0dc6034c09b8e2514592ffe24c8ab297a32b141ff81cd133d2ee60dc8a6496b7085463b4189981a06224e3c74106a6271a58bc7410ca20d4c3b54ae7877638022e9c5110ba52b7e0998daf150928463e58dc481a7034c64549c78a8e1f6c78249a7815a32f21f3c34f07cd11361a7844c92b70d1c55b4959826e2842333c667157123c615282a3161d199e26c899e88ef11dc2dc44d782861d04478444b8a8e205426b864f0cce162c0c585270895255e1fb89a68c2338cc6f8444b889639843088dc688c3149c39d8460929f1cfc322876a929b072c1f447bb872e0f8a302c6050f75252e0e88d82929331741158c54928f1ba45e847bb8e7a1efc6dc87ba928b1cf46db8316928701bc5ff4941807204aa345c1d30b8d181e2ce85411c821c9c2808bb90ec6181c67f81290d1506be0d781ad0a5615e46fd493f85be37fa006c32b065a0032258c93f09622b9a49fcadf095a2b6a425c84b1a1d24f62a385c0887b11f421e463f884e18fa49dc52d065a23da35dc753195112f61848302817b00dc07a809d0d760a9449d84bd0179017e019805e82b3015c0ac809092770a846b64939887e1afc04948df8e760c0a449c63f118601d2105c1cd07fd0036105800c8b7b16f464d4511871a144235fc6bd081519ae0e48cfa8ab723e440b87790a1a0daa231c4631ab115461c6851116b513362838150898300dc04944bf8fb2381a24cc0d11ac9125e1c680ad06f232f224ac54f097d03760d9813719aa036406e8125024209bc4a7894d1b2109be6cf826f01ba048409281b3026e33544ad89591b2109be2608495092e12a413784cd09323a1448544cd836604dc66a80d1120d126633580dc892f03740938121024a06cc09b8cd5093203740908125036604dc66a8d291b7e22a431883811ad20ebc49d849717ee24fa24bc57f0a621e9424b8d910ef224f2260c0dd024204946cb81b3026e130466a449581ba04840928d97036604dc66a84950983251c4a28d90897f0d6c0b84495896203740938121024a06cc09b8cd5092a36fc24cc94b1292364224acd29036604dc66a80dd024a04846cf80bf1152224c24a85510ab612c429b83811ad2125c49d8de512b5125e6b48d91127637944ac440d8a9e1cf43e58db70ec509be2568b17016a26d20ddc57f0b062ca206ec0dd036604dc66a8d9f01a2270a06ec1370366365c66a80d1137206cc09b8cd501a234a41d780dd03e60e040be81bb1c4238bc2c989af136226ec4db87370ef214c472b41bb8366385206ec1370366153c0b580d901ba335206fc1370366034466a40dd81ce26f206cc0d91b42037459a81b307fd036606e81b319f612a47158591026e335405f8d2907021f6c1ff895512ae2cc41378b1d01b22c9435184150932225447e87ab0f5a1de439b8b0b07562c0a06cc1b319f615240dd813719aa037c06c84370de605ac1ad8c7084df13342a28b23164a116435188df092e1cdc44a8b0311fa0eac3d58779161503760d9859119ea368471580dd12b212fc4a48e810eae103206ec0dd036604dc66a854902e2015467d80ef04de0274485843681bb38ac2a481370b5a1d4405880dc897f06cc67d8549026e335405f8d29070225444e38939097e04540b580ef120d12fe25487371b0223e447e8643112a12fc4a288df0d46250c24c84cd082a250225fc4bf0982250c35f89409b2f06cc09b80e319a9103645381c919f611f420644079c06101a617cd97185d18a631486568d731ae46c44e8b81a2322a45ec1b5117919ae09b8a11024a04846c8410b9b0a00fc1d7810a88cb19ac2324e4581a2391273ec3811c0139e67408757081903762c881371422035c06e843710cd337e0bd84829613152c66f407b8a9e029c0578e6d00f62c2421b81350de539b614a81709cc3152c2294df78a5a10ec0b84d5d8e7a3bec4f4433583ca078419a40098c3e197c0044d1786ca1c341368d170e3128460d98cd48f831a343e98a108dff36dc37f45298776038c3e085750af2129c29481b099872ec465d87130af5037e09c80de986f29ec1bc8a728f6713b4182409f8b561ecc04f8c370af532a609c88d299473b242bd48bb826a22ea64fc5ab0f663a8261bcce70936119243ec87d1986327c3638ca090fb328c65486d319590dc61b88d848dd308b41108c3688ab1ba46db4349869211546ae43fd805617c421584f307fa21f431f40ed82ba00e412c80ed1d8923a6449863111d2143c3d34def8b2207342e04b95807e2e526f4c539066d231e1a681c7118d1a5625c85b686e3060c3eb878114fe20bc3908cbb0d2a0dc2353c6a711e533661d18eac87bf0e8c0db83de830f061c66c4d9d8a0e36726f3cef10e35361e1a98eea95e71dec6c386b915e5131e2638d4e84eb) (q (ReplayFast.packedGroup 6 0x102c5b1400b8782002c018829b171617d408d8827090a07e407d80a9170e017c2148b8901fa2d92054c1f9017a13ac277825b16f2078402c80a881f703ec005c03105362e2c2fa811b103e34c40fc81011702002c5c3811f16f2096c12c824284b70a6c5c5861d043207e401e8829114a207c69884e916fa394c5b0825b081e109c21f81070db22e2212dc5dd1665090e14d8b8b0c3a08641218e5316c1090e0fc803d0202090c5c0411f83f200f40808b81048e01641ea8090820f17d410c861d0c79002e018829b171617d408d8827090a2094404881f1a6207e40808b8109da13bc279805f084e047c108824716f2047400581071a6a12f45bf411f812e051c08f424387aa3b12104c6f50dd619c20fcc101170208245c58b55005a08c40fc88270ff2090c5be825b01ea2d5212dc073009a013c5b0829d16f1090e5aa824301ea096a121cb550486096e14d8b8a848708a401681f9104e1fe47358b611052229440f8d310bea39745c782b70b722de2104c75d172507e60808b81197217fc2fa8b910eb22e2a07dc2d5017903d627482fc817b04045c082cb01ea090c5bc825b171602f45aa83c10bfe00b42168477197103d65c9842d017a2d5401683d7078217fc1658101170232e440f8827105234c43fc88a501ea2de43ae8b8b053a0f745b0804d01f60bb4362820881f703e40fc807281eb16e43ae8b8a817b10b45c983d7078217fc16581011702096407a803705da02f43778b61171e03ec1878b9716f110b614d8b8b043208c45bc8b55006e03ee0808b8100b203ec165440b82ba250207dc0fb16c90f7630e861b16f20a7c5c743d7859604045c083d716c90f065c8810107822e021eac16116c90f063ab8b9285972df40808b810ae615c427684ef17062e4c14d8b8b0bea08ac5498357156e2aa44128a9506a61d5c1818b9116fe0dd4734837915690a6e5c981010eba2e02080cb8302022df41e382270536208442282ca860f0f545c9429b82022df411381e715520a6c2fd8b8c853713a401a867b170d082631e86fd03f310b45c4410182020f745b24101970607e45bc829b170a0f042b9857106e6148414e81b116c214742b7829f094e2e3c28f8e0909da13bc2058307041217440808a6115162a3c11786a317162e4c37c8a8c8203232c1c98b65091a2e2408089ee8ba32d1c46282e113ad102e5c283c1067e147c2908b7f06720d841858b3685fb109c215842d170e3bcc5c442f5867e147c28a876883f313a40fc86010bf62e1c33d8b8c83f307e417a82a10ba2102c1868b7f09da0c24277830717060d7c41282fd0c750bd62e8840b061a2dfc276830909de0c1c5c1835f104a0bf417a863b96fa0f1c1bd42f5842a174417a8b87006a2d845cb8b8f054607e2205c5d1103e34c40fc82151a4607fc30f8051171e0ae45b042f59052229441387f9042a13a4021840b171218ec5c58e3f1a6e2d54213802d009e01d417a440b808613a421e847d1716102c30e863e8c7713a433d8b8d0c3a1b4c31d45d1906a17420fcc1f9106b17fc2fa8b9117161d545c941f983f220b441085d1906a0c3e01882f596c606445b241f9970a0c3c10a84e905ea07e440f85d11a6a08145c585c9106a00d40168b871c7e2d522e8c21509d20004027883519ca2d543008b8b1c7e2e1a17acb85061e08546918b85061e08542e88b5916fe0bd400581fe96b3147c19f852103fa0cf45d843dd87ba2e4a599c03709d613bc04e8ef48fd7186c0168231085a1faa595c54d011e0f623dbc5270f6e127a0cac3cf032a1eaa593cb2907ee2c72378c6f11c152c561c68d5a91c70e14471444b8fb6112a0d7c3a7035d03ee07d8b5885d31f7417448978b02225a4a4c4ef1291141e39e85068d4b1f346ae444984be112202fc5fd00bd118e01d846281831a9406044359b8210d24b6c3a91d4901b629a806c8feb14e43fa48d9826623624a4c5211d35223e29c8bc88d63162c3584807871a39ca1e6c17b0b060de41e645c7841a0cf2233c58908ce171c599867719f6136425484c9163e2c9c22c84151cf22cac29983f7111e0c4c08a86391b1a2ab238ac7890e291fae71181e680eb052403a4223900e1fac58a821b044630fa403c8071292089c1178c56900f30d4619823518711fae109821916b51ec65f48217188d14a62568a0a880f201c4b642cd859a349469143bb87761b0407184070a521ec43f54c558a8e37525ffc58100490b5e16b8eb6979f1f7466c4b4987460f9229fc53f1c611d8e1c18762912f14c444b4ae58d46326251cc3a51d4527365e7890a8f7f1f3c3df494b8a9e273458087dd06b2153c6ca852b129528ce3518498926b1f342cc43c986820b241e4492f8a66144a488c7db1c5523ae1c388c889a3151c3ed84d089af0d4c26b48c98ef21a8c3d5476382f61b9204cc73d0f9602621e8c34507a102c63a080b08c5f06d40cb460783060ef22efc38b1c3902c62d38547016115ae12b8b488a3715c42b5852c8a0f151c3e68762893310541fb88c888c7094c75d427d88fa1afa0e0c7371d55061677185071a8d05162ce8c6e80c70e8c18481c10b5a03447228e431bfa0b740a28573030a146c29580630bbe18bc13e82c0828b07040688e451c860b7415d82c3030a23aa06fc22718b1034e5638e7d01a61a6c72280b5126a037c24c80d10c0e) (ReplayFast.packedGroup 6 0x28e20dfc17b0ef20e4c0df4321873e3a42051c38706f2028a18fc3550e822d2a189c2d30fae038206fc0df04450c3e340868886171a7c75a43078966159217ac38b0a720f2c17a847485fb0e8c5ca42f58aa63c0a176c6fb063e02fc0fe82ba85ab151c49a40a38ee2160c29c80a31dc60cdc45488ab0e621cd4318839d0f561e542fb865b1bcd0b362f48343198d0b2e0a1871e856f1a8c3b885890cee1164474888b11da19f2135c393119109a62b4839b1dfd098e0f181e504d509865f78c4b046232aa121c0af0116153468f8ed7083903ce05987d901e601043078df10f3503ce3ec824304c20bac549826304d2321410c823118b203cc5f0426985d608ac1148213180603cc633426385d6314c6208237043e2f3461d80f381e603dc1f282b50e0d09863ec824306ae0bac1f483e104c609a415a8cea84a71e041ba42438fb20bac12181cb04a60fa206fc2b704c239c406f8c790426317a06fc21501bd0ade6238c410466086c5e68e711875090e1218a96853709846238c4104662f32130c26117d2089c5f04261845a28ea12dc5c90b961aa2121c7d91d720bac1df8357152636a41218e711dbd094e12a8d1a84a316543be87230f3909362588aed15c612d456e42439676306211dc2df073e0f9a041cd9119dd01166838045010508e641e8766841318443da42058c8a07ba100c35704d107e60c1837283e326644c98677133507861b6850306e5075e13688dd1ca907464cc84b91325070625c81c081070744041816883a70e4470e41bf893e128434f80bf11a21eba0d4c4b911dd06163bd87c30f3d05be3c3837682db18c43718184827f05ec1c2871d079504de2ce8cd28257050c1da8d92823f121c47383f0802301c40088e64823717d41188cb88203163c2a240bd9dfa02f207ec06f1a1903ee0bd8ef681eb08043c840d78bd6083409f40bd9a5e184c39640b189de1eca042cda1016203d4042899f0d16074c333885717a219ac71584a909921d543ab8ab301ae36346f980bc81eb267c0e98bd110ae2bac2338e2a816302c44cf40bd81120b641344085933e19ac2548e81122236840428a930cce2f4442b84c9017a2bac57b8af115ea19dc2c48639082a116429983f7062502f633584c91222215c25480bd010a199c5e880d78716360447e87991526035c6f58ac281af2b0c31c86df0dc21a8c33b8ae2817b02142d3854f017a072433581250cce109c559813b0e820d54666876901623c2c3418d73129102c61aa81c9027602c44e5807a817b0fc45e881c91b42244433581f30cce2b445808acf1342215c2648acb14662b32042c35b01ae03d404289a1039207ca042c35b01ae03d405e897707120d6c07a868707e2075c5e88901135a240c4dd8d81039219ac47d86f30cce05a42548885026a14cc042816d1aae255a07ac1d31b15035e0e4899f06b6153c4e680890a321934044817102720b6409286f704c2078468f40bd86b604dc0df849500fe04dc379813702fa06a449189cd01ae10da054c779070e0f2c2408d9d10e901d621f8d5280bf147c29082ab055e0cf2005cb830ae615c427684ef00be0dcc1ba830306120cbc190839716f201d45be8b81078e086c0058b75051e2e34054856b17161b5430e82cc8153002c5ba804100ea2df45c083c709d213bc5aa80a902562d8c0a48a428153148428a816f032205c202fcb8300ea2df427684ef0a3e14841828b7f01522e141e1836100be02f45c0833906162be205ecb5500162dd4020807516fa046c5c580fb046e03d45588357168902a627684ef060a02a45bf8b8300162dd428f85210082017c5aa810117020cec05e82410e1102f603a8b7d078e002c5ba804101fa02f2080c00b16ea0a3c5c68041061201d45be811b06522e2c5bc82370daa17bc07a804f0c3a393469a40a989da13bc1828b7f00be2d540058b75051e2e340208b8300ea2df40808b8102362e2c07d82370daa03d458d8b05015203f41bc8b930fa62c7208dc2550e11040602f8b5500162dd4020807516fa08cc0808709015104065c1807516fa0f1c02f800b16ea03f41208b79061a2bec1838b6481fb2d5403a8b7d00162dd41478b8d0ae2158c5c586d501ea03ec5868b1b157212fc0f88577163a1e3c5c840fb89d2147428a845108a611f4024405f80ea2df45c1800b16ea0a3c5c680410ad62e2c36a805f17020f1c11a80bd047e2de430e830d059902f60058b751d760bd202fcb8d1706002c5ba857109d2158c129846300be34bc5c887a116c62e1c3c784f3165102a65c5806900162dd428e85151a5e2e1c228842b154101d60058b750512002c5ba80bd1a7602a45aa800b16ea02f46f98b630056084411d824d04a22de45c08b8b009e187407d8b87085601d43fb8d31040a0c241868d2116fd03ee00588b716e902f60058b750a3e14545c880bd01f60934128876881f7002c0228b74817b002c5ba80bd1a122e0205ec0a916aa2d8c015800b16ea13a42908515067e05240b780bd042208ec1288b791716013c30e85f107fa2e1c43d8427112502f60548b550292002c5ba81df0ae215bc274851d0a3e34145c384f31452088411c8b791716182414e862b053e38241048b8f094e296452b86a314a902a60058b75049e002c1448b7480bf00ec27484ef02ba04aa005c4e909de04045c081f90016))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c470811505fe258c57f8c8714e10bfe4b0832505fd0c9e53c8b9f165d0c966438978863714a41318a4115fe0c6629c89c50b6a22a467e8a7102f62edc665426392c2098c17fcb2f160e2e7c53c42639376098c15dc0fb12f1098e4be865d13c507f63558ce0833f1e8c6fa82fe821f115c71e40038ac6000a030c41b083e137a001c39904ee0db471682d304c6000c1ab81cf030602cc0cb80bb0bce043405b85711ad635fc1a68325064e0c8c0878c6f0576018467b40e59762039402e801f11bd000e001839b036e3bfc70b8d33016e09ea001c34f073209dc716836d05de179c3c4876f18d60b4c001833f197633440e38a7904ee07f40968aff165e0e5439b831910b221340f688fb0636067a0feca4f11b2296a001c39904ee179c1b68e2d0f12000c1d081b719763342001c34f0005043e13b82bb013a38b42b68027093a2fc42ed8d270521000e1cc827701660db417785e70ede31ac1698003021e286c4e981e18526261a087c33f0a723b8c45488550c62270c0fe89ae80070e6413b8e2d0bce1e241b68cbb19a2071c1778c6b067e000c5118a5111b22972001c39904ee38b42f3878906da32ec0558cd107b6071c0c180bb01660bbc3b7857118d60b4c2b68357067e078400f810f19f2000c50e8a270b1a28aa24ec2771d6a0aec35b80e48007000c47b852f1dc622a431885a0800709dc75a82bb01ca1adc24e84071906000c10e8c648b4325744b184fb12e507f6097873703f90c6e40e87ae83fb0c6c0fe87a68b1b04cc1ca884f10d1158e0c185628b0f14e40968d011c49158e3c08ddc8ac302b443c8af88aa70e6475145338972387a28cc74f0b19020e1d1808283171cfc68940218ef61f0c6c4879d0042062a284c4af126d13b627685ea891f091c2b1400184320002225c03d1271090e05a8242885708dc2154435847e1682073c0e70a310fc62258434878705ec1f842e7870e0f0a121ce8504850b8e334876884f727346c840d58f1609ea052c2e305ce018a044c38d0a11001644c8d4b1102035435b8089014a001415f429b8a660e4c3b8858702661cdc27285a3091e34f206fc0df1cde0a6a187c2e109aa1c143838645061d05b6476816d11e508ee3ee823a891f04cc272817b0a66105428985611032123c1c7450990da2c5467e86310aaa154c746434981aa1312098c3690a1204c41a485830d4e1e4a0fbc34500de14ec0fb8ef88c0b0e344bc44e78e8a139a294c5870a510cee74e8e590675134e2c884d31279175635085d486cf03e41b344e789ce398c59e460393de17ae2f5897e89cf201c27340839c26020a0b9c1731add17ee272892e89cf139c54044ed871a13b22fbc67709d517be0e48ccc82df0ec40b7419b825a066a2f5c39313ad17062d187371ac22f6a294c58916410cb62c881b91a7e1702195c32b0659149e2948a12898702d426145178a2e149c6bc423983de08e22eec17d0c0d127e24f87b7083e36ca2ebc60b0c0517462238cec8b970904223803b1d4d0a861508c9680af015c46945958ea61d840ac858d0b2917262e4894718b517262e482170dd2310a2e4cbc7042a2f920b1c1c706b20fa20aac16302aa14b22e3cd4919a906c66a481b08b7325bc0c886b08b5734e43cd45a180762e9a19dc8cd0675166602080bb1a0d0176072805d153d165604a80970a9e32a202ec05d01c915ee68a80088ac7016401b80f70ac515960b08c26885710ac2b243e383260f8a2bbc0191939112622484470ab61aec04b40ef80aa03ba2b5c0590496156a101c21d0405041e2e48202800317d430e8107117e230469888210406000465c45698d6627f2039c04d174601ca2b2c02f0be639ac4618e5c865b0cb4296456382b2025421c84451275156e01b80f71ced14a62948a0283b7187431e88a503b503be07780948a8b151425c89f88a8b280c25d89f08a3f210c167447794920d0c57f442588ee109228cc0371d89145616983e48a1712dc50043bb82fa0eea281c34303d1118e10589071216118a1f1c18d0af5066e0bd819a873f0e7c1a783e28947128c6e9876489df151c2cc44ed870e25f2275c5890f29133e0bd8ecc898702cc2eb44bf8e96171a25ec395099d0c2e5cf8b0a856f12bc15b41fd83fa0c2a258c3a319b6038c71344ab85ca1f741f0449585ca2f7a242c8cd06210f363468cd2860f1a8c183427d870a0f32021c04304f911461ca8ade84d31f2c22841bd837a09a223bc9cd1bf103c607886f088eb1b34347411b805a046a225c4d1089510f6021843c818712ac66e40c181860302233c54d1bed118e3e38af288c31cfc23044538f962512228c9cd0dfd01ee0e2807a885b149445d4269836e09a2135c3930ab505ce0b9826a87e333f41f8850b06d5066e1c2819a883b09d44d8440f973e2c1a18fc7cb063d0b361c582cc87a321dc1e8440b8d66198a1fec4e90c1a349a1b9c67706e5032e4e680ca87e3168444e43e7855a325a1eec54d09850f5e1c689a687ab12d45ea434186822bfa03bc641118601da1e4c9af173e25e217ac34305e90f0e48783c8878339fc66043618a6a0d821dcc77b07710c361868a9a86ef083c148434186822a9a18fc5ab0fe6272c3dc83b70c0a0c7a1b9c4b90db90d861a1880f1a1d07de0fb8888867b04e40b843398e7a35e43304337869e1f5c3dd432f8f9e) (ReplayFast.packedGroup 6 0x3304042404582120114559808b15861cdc00280850a6215fc27884e50b3e2ad45fb839111fe387c11d8a6500c6023455c408b800a0214298857f011616cc454863117ee2b5c56982eb09b60ada045c005010a15fc272859f0952022c498893315c22b5c5778bf7083223e406f8a6f014a22f206fc7790e6e070a045c4a9000a03cc1758ac5056e022c06f408d85d6113c329808d040202d4024408b97ee23fc0f688f90ee212a439b80850a6215fc27285af0b3e04cc149817b0a0a0e3c4008413017e115c05a8103037e09340458a36856f0214495892915a62b5445e8a690526090c518410993460424559423b83da04cc0bd81a109161fa20e1c13302f63b540df410987820212022c109134204240228e9314cd0116042857f00890426042810903862b144d18e930cba29a20e1c109125224ac0428dcb14d20bf470c41098e6e001404285310afe0e4470f84b90966267c55d8abd10ba2ae2002c99f000a03461a78320800b034456280850afe00142d888a90c623a4c559886914c90346042857f000a16c43d2878d01a60b7445487d702120fa41a7856114c900162138ac3000a03443ee82e9012e257c4d28bc081a3034406fce9314c9034656180f3158a02142bf87dd047624fc32e80459b860212002c3591586267c0798ac50ee20bac0688427010a14c42bf85af08e6011418483950e6e001447a80b50499011617587dd0a9e252c11d894f008a037c54940d198362992042cac112b60c2c068838d15822f443b885470386267c0e684d31bde273433384a90992021415b831315d22bbc2c4845905fe2b5c1bc8b6b03a50bfe0e181cd09a6151c6f784a90992199c04282b7062624c429d838d0b22060c0cb80f7022a0c6417f8b0086330ea43e28bbd16a23732189c66717a22af413ac38d0ee209d215bca3d146e0adc51a42758d4610543d58b4d11fa157444a849283871f6c277899e81a32b045dc8a65133e2b042c8817d032e00fc13a81c301a2029c4e6832d0b8e13741b3430b84ea2b1a180c0dd14c909d65608da1145a0c0455b8ac1061606e413a8bd1062629940f48ab486270cfc1a18923124e1e14559430b8b2227a2180c347158106f62ce81bc80a71dc429a84e5068611442e0876d106e1bec0298623022e04640bc8bd71ca50ade5e882b70d46126455f42ff86861db2176c6d116990b964118be2827f160c1bc813e85a714e470e812f06860bd45428bf7079e05441bf886518250aee34d859a805300a423e8e4884130d6403d4189873206220fec8b70411000e059800283c312bc28486a311aa1b6a0a2c54513ee142c509404b851616aa001c04b0fae000c16983e1074605141898dbb038d073e54d8a5f173e2a720e3c1e11361070660e871082130cdc1b8404b8006012c08481cf1d5d05d62a48175086d012e084804b074225e206bc0b71861005e00b848481070cd406b404b937a270404185830096270c6d689b08097160c0e38e2511560e7444688ad025a042400183bf06be0e5c05d84ab066a3abc70285e705de0be43b789c3137e26dc484890b120a12e433b85f70f220dec4318191009607044dd404b816e012a0e3c5830212000c0fe8eaf038e36f20fec10905a6231c4b04109868e04220e0c5970381042608489ae838338a474140138232045c009410982122cb40fe8109038229e41698771081e0e6413b8e0505de0bb20e0c10901062cba0d5c1ab0b2504260e0800305a60f7c4bc404b815611bc238802707f213cc2ae845b009604243f141c18382020c14989c28383070417280830575070600181c1092a071c4b041c185ca020c0018961176e071c05d81c10a6226ec45385931dba0fbc48381aa85cb020c00180bb141e05140e387dd080e0b9452e8bff14a50b962c1802514990aee1858b34838326fc2c189c3038226da131cc5f17b208b461d41fd80060b4c1ef40f58cee03d471a41d38b4a133c73d418b8c9237420bac07f06790516001855281e3152c0c5408380060cba011c2151799006e28c8628800702cc07880030fae02dc0ba835902fa38640db8727028a006c011808282eb1e6c14687bc80070d1c1a7817506b2000c0e941058d0a332441e810483a726f40e981e18792270a0e9c96504c627120d7c4b9136d05d66dd80f181e20b940ba81b70fba2d220d5c127002e07f2078c1751d2603c44e041418f9e06aa078c0f1068e26f2078c34f135e05d405d834f000607840a0853901e206bc0e98a18835f05f40db83a70f9e06ac0cb895312a22e52078c5390b0603c44e189b70e6e0e4429940f182fa06dc1a383a70f9e206c0d580f10672065c1f98907172905061ac83a3036e32fc0a08b0f1c26027448f891d016e009a078c3a70f9e06bc18087bf07ca0ac40788a0883c3000c4d8417582ea072c4e081cb068e0d3c00181e1135e26c415d89bc84c725f414989e283c30d644b0417581660d641a3834f000605d413183a503c1098e1a38359069e000c13181e192e202ec0f08b3f16822ce45a18b71150507860f08a91169e2e7c5a941e183c2286a131c7cf0a2905d61a38359069e000c17f831b12c205d44e78583063105d60018359068e0e044b0833f04c605d419389de82eb165c1928115032e05d4241897884c7000c131431b874a0bfe00180bb05a60d1c1ac834f067e17341f287cf0ebe)) (q (ReplayFast.packedGroup 6 0x202c1b5811519fa22a4660806280d701ac1c28ab480d70e04019899f05962992019c99f156600cc55b80850a72167c097834300d6330468688a9115a22d467e8855109221dc687807d13ea022c1c48cc5184a0f3c0bc80af124a004a057c1d903ba0c52009c04d022e00ac272812f00261fbc3fe8833009a215406380af11360c7420b8202815f214441987330e7209c41018314814b07940f1816f1251022e0228ae714c901f60428033156e01ac29c8cc1115a21246878115158a16740458a65010a14e455b8cc1115a21246878117068604bc686802b115233f43108763198a30941bf8179009a01f4431408b82fa18ba035c033156e0d0c0978045010a14e455f8597016a01ac0be81b5032e04540a78849115a3b8c2da8ac50b023a2449682ba80d7299455f8033156e0d0c09780850a720e241b787f502a200ac0358ac51dc6120c454817902ee33f408e8c251006013403ec921124a1f8a035c08500662adc1a1838917ce1fd2019c0331b4a0114035892314ca249c1d3888280d701140198da5028e29940be8813028204f46374033800a2b1c0198da5156601f455f8033010a01ac55a407d810a33044548cfd1aee001456c87cf074a0f9416e899e80d703ec56287270f9101160028ac6806700146d8401781120e341e54005933e00cc5328085000a2b142c18dad002e2ad2002c045000a018e2808abe802f01140028abf0b2e060c00b8a2d038a065a00bc045000a2afc2808ac5008a001455f85971c1a2adc1c6808508f223fc29c8ee3139a22ac44686470aba160c649872f0526060c2a08e8312462acc1fa8197010e029c0578abb09fe11b400b84ad157901160028abf024e28b402281cb156e018c1c68005157e049c08a8597010a14e409682930fea0dbc0a6833f177601a45598a930a8207f46074045800a2afc0938a2d00c601140028abf024e04542cb80850a720a4c09687f506de053419f8069156615040fe806b156e2eec6078a9280d7021414983211565018e0198a64808b00cc532838d07260e5455b804501a22b22022c005157e049c02280850a7202d40c18005157e048c09481150b2e11cc19f8c87111e2b1442480f30f0227341e988ad0bca062434c82f700fa2b6c25d8ae8808b11345174033933e3a2c042899f036a1e9406980330a7205f40a18045035a0e0470e8ab2808b06d40cc81a7008900ce4cf81b5033200ca022ca65124e248c05780c88067001455f83011236246450f82bb12bd0016035804500660eac0318005156e0214298857f0b6a22a4318808b123624645178bdb02162b12045c06b008a00cc1d5808a80c70374019c03314c90116022803314ca0214298857f0b6a22a43188bf702fa01ac6b38ab2808b0214019806b000a2adc534817d008a28c40368d671591011601980dd14d100ce042857f1b5a2ad404285310afe001455b85b51156190c2e9806b00661dc43bb8775158a361408a82f309ee1c5c1f585fd105e1f4c49087191586175446d4033810a14c42bf8dc915660214298857f000a2adc2da88a90c620e3428680330e2e011449187a90e5e060c2e9869f017202fc4e6808900d6018c1e783a9014a033c06a824f011a33345dd8a92814b060c4e68ab707522da406780d516de302c0468a93177608bc09d854f03e633340928121185614b425f80ff1952119c212408d8e2a2a241714063800a2adc03582c70752033a022c005156e0214298857f0b6a22a405c80bf01120e34035833f06aa0d4c1e78a2d152637ac2c38063133e2b0c0348bbf157100ce0028ab7071a0214298857f0b6a22a431887a90e621cd4287811302ee05e4456888511560e7432180b90ba601ac3a184f5022a00cc6c28ac50f22248432d85f907d614c45e580c1113e013446786a90d921b1c022843307f501ae03581c5133d01ae516806b011702140028ab7156601b6298857f0b6a22d443b88ad109222a4318885507161cdc16987ac80d702142bf806d00d636b4532406b956a01ac036c1b5133d01ae04285310afe16d44548005156e16bc0ea806d00d629941c685d3010e02e434f80bf011a28dc291848d011628f2046c0850a6215fc2da88a9000a2adc05c80bf0ba61a7c1c68e3915762af428484ad1586022e1d484db05c2193c76c870318fa32cc54981f504563132035ca6500d60212036c0850b5e00140ea808b14ca01ae0438a2d010a001455b85d3071a14c42bf85b5115a212444288ab111a22a43188cfd025a324c6658ab9124a248455d806d0a1e1cd4398855d02f205dc25a83f7112e10bc218846b0be201ac767869c81170214298857f0b6a22a40028ab714ca174c05c869f19ad018e1a280fc800b0efc6d48004808b14c42bf80f4800b00141a780050642267a002cab30e6e018c4548631000a022c02288691b02357c1c0869f0692023435180a50fba2f12052ce9314dd02367498a6c808b011404580b5000a018c4558643111a22a45598737010a14c42bf87a5158a034c0798d85022a13e438b81370ce602345358a6f09722db44488471021e29b2046c63119fa1cdc042853109ca167c099839509f6226c3d6855f0d3e068405f8491098a2b8c5b68aee81172acc04285310afe3724532804501162b144e681bc81172acc39b8063115218c46af869f096226a45e786a3135500160028ab880c7) (q (ReplayFast.packedGroup 6 0x3b9c140c5a30e6e144c36542098b2220542e28c551c56168c268897112ce257402285470186074c4b589631376105439b81330bf61b2a006c7db0b8a38ac4b087db001a171462a8978801b011414087db1c56164440a85c5012e262c096838d03ee1f6c2c888150b8a13441a282871afa1d9466585550aba157c00683cf032a21bc438848d111a21244a189fb13e227647698a7e801b1f6c2e28591102a07dc1c682870eca35f41a2812d0b4e0b1c104853b00de250c5e08b5f17d22034408851110f2221c34f848d18022fac2dd8637043e1c045ec80bb001a274a104c9fb04122762143c345025a2064424894313690a063ed85c5137107de3ed85c518aa25e43ed85c51c56258414085910fb6171440a89b50a8e0114268812d050e2c5c4dc85b913760fdc0fb898a850f26e429d8415050626ba140c5910fb6171440a89b50a8e011462a8e2b09a2260c4b489ff071a14ec20a828113920a0e41b85590b810a064b48b17012e264c1a2806f03d22fd41d489da84ff0de42de4029839200a2127c21917a507061d483350382093c1b6427b89361192112c9bb13ca0fdc4f342238422088c112815d06b904a609280df195204a2058c27b0581006e058854f1a160c1400d8b4a84f70ca415f40c38fa62c5a00dc0c30bb2006a13bc003136504f635a813c84e727044b089f5135d098e06e896084a3270c30289b283f31e040fc424f85f2009a126c8d905de08120e5c1cb010d070e47d884d0385035e6ef8204808f1f54023400581ae0012025c04b0009090e702800484770f34002423985ae0012110c377000908263e080048213042400242059bb60012101c68500090806145800483fb0a0c00241fb851200120fac28d000907be1438004816f02dc00241ed850200120f2c27f000907663488004820b1a4c00240478d5a162c29e85010e4e390412881d90c961e6c023877f08f6368c08284fc837706ec00241d997861cac24341d38e4e39045e1811e82a31de40e94053825a1dc429a834310f211441668053101a05420e5c3af01fd054610e8150830b09ec0c241c599c600120c3c1870009070e1c58e1a83830ea476141bf8cde0c0c2ec85e10e76195c0614127824a048413d40299d02229c09381ab005231120decd310af505d64e68174835727340d540d7939a035a0ddc9cd0381020e4e68082820b273408240db939a036a0dac9cd061d06c64e6833a8353273424f41a7939a30520d0c9cd047106264e68746830b27342e3416f939a06c20a7c9cd040905364e6883c825727340954141939a118209ec9cd08a504a64e68e6c824727346a4411d939a103208bc9cd0859044e4e68db6821f273422a410b939a189a084c9cd0d5d040e4e6867e81ff27345ca40fd939a0a5207dc9cd119903e64e6862481eb273435c40f3939a3472078c9cd1839037e4e6843681ab27340fd40d3939a3382068c9cd19e1009e4e68026819309dc00240c38a9e1da2011c2630f62088401140798a4e01e406184b31401030e03c89fe8183273407881ee81771a3400240b585a20012059c291000902ae00280b3120d029e3c08c0c814b02ac002408d82721d343ab8ca902e1022e2f38004810f16440dc8e108027004c6124085800a02cc4df407d8176001203dc9cd00f501ae059800480cf27344aa807b010a2ca40338b1301ba29ec0358b3106b60d545558b03010e2cb442b84d900f9021e09983890a620b9203ecb23038a01ac598835b1556021403e8b1d164e18e425b80f9081102164e689551aa101f60338b13038a01ac598807d06b62aac16480b3016a130c6d3407d939a255403d406b92aa3b5c3458b2d12aa01ac12181c50d162cb403580b5163a2c8c59384b5185d01ae0dd8b290952136c26a84cb1b7e2c745918b2511560fdc44680c280cf0d646468b0312aa3b5c06e8a7b05ba3a7c4a6847307020e945858b3500ce1f7c596406797ee23fc47d88f90e6e1de40998b2909ca16940dd853111ea144c254823b0826037c5924063939a1e6c2eb858f0a8e189a02fc539025a0e241a1836f02a1000e0018004808b164426340338a860752010cc6b000b00140108045158a16740198063147e257c46b80b500bd018e0028ac7008a2b1401980630b3a1e046c281830b262afc042811505e61c5c3e1879c80c716740028085036607144bb89ad010e235c02fc7c31b1206143f8882e8067267c0028ac7010a00cc0228ac500be2afc66088a919fa022c55a8d7716ba2aca022c045157e00cc4cf805f92463b5a022c021145a267c4e68923010a330445a8877008a082403d8ab7010a09bc5328085067e0d541ad813f15662a4c1c48ab517c6333c5614033945a00864cf8005158e00cc010818306be021429c83ad1b3602942028ec70cda01f405a805f0afa165c2ce85b5115e1e640318273156d018e5628d9b0d3e1d24042892715763b44561837303520b1c6f5863706a62284387808c80bf029c0108183139a021405a812d0066366c1d68ec70562101417c835f014a001c64f82ab0a421474274805f157e0cfc686806900ce33a2010c03300422adc0228da90f9e0e7a010cab500d600cc0428021158a337c03e804480432ad40028063158e0cfc019808500fa04b41b58cfd115233045ee802080c72ad40358033008a018c03eca650fce267a031c085025a) (ReplayFast.packedGroup 6 0x37c02b85711762201202dc01b002a1a5c0a981c91c561d441aa859119ea15246d085a709ce00a45b780578a5a1084032842319e60b140f282c280531a5c090812502b9005600d80ab1c561d4408787570eba0d541ad8da10b22072467a81eb010a060c2738015003b02dc069401582fe06040c18573015600a42a48da10b4e005409c852d08420194124801d00ae29f452f8a7314e230dc173405780ae047431c8c4f192a32dc6a2878f1969015e5568a9b154a2a7414d8aa2803b2a845828b1f15fa0de4173401b815601ec4d981c900ae033c04c8155024202ac0b1801d030a1524094817100aa0164040805b00fe063c03d8da10b2233d40f580851c5619ac25485a700fa006c0df83bd1d2a0dd43c585710a360534046874f0bda05a4147816d02ea066c78381f08337308c6028c6918e631d43c78d1682eb0b240f8416d984e30841e38c1682d3088c4c540578cd602ac03d8163003a07242a4812902e20204021809902aa04840c2805500b2016c03f818f0b2233d47158da10b4e07d40f281fb00fa006c26f81bf02d2015c04688b90e9e185c0a641698ade15c425383750546139c5ce8b7b16ee074c5d04163839202640aa812102bb02ac05d4129839202640aa80ab0a92169c290852b014a04a20aac0ab039216440cb86f30272034a087c1c90a9216442d3815d006e043c0cb401f803e108412484de803707240f9812106aa1d042f7813b02aa02ac2c88cf50b4e02940e08175003606c20aac13b06aa049437940919cea02420a7c3b11d8d050627689890c0504f64ce806f12c104ae3a085470ed5047608e8c63042e2fca08ec231049d03fe1c5838914c5001e1a3800681c725841a283431319001e23182d5000e26cc2a387cd0b8638ac16a89c101fe1072003c7cd1c560b5400383b71366038c4d8411380c218d2084c961025e04b44bd40ff92c225e428189ae81c7038c07f87cd13820de464d838512f103fe4e080e312f203fc4b0877306f205ec1c28765102e21841b482ef193616f40f4819b0fb60cfc1a2808511ca1b445a6899c81ff2584071835f01fe1d140848379022627544bd800d02f60f5c04282ed0b79044e28189788213274c4c38b9f143503fe07187cd0b7e12a44e087cd06f2082464d838512f5038e07181b90d49038e45885a70b2205f462a81b9010e281c0d6808501fe148407185e3122a243448b891319e60de41c18ae4819b01540134025821225840898583019a26bc4bc808500fa06bc01241138b061dc43c683bf0b5e1e94302816d0e820d5403380850fc22d2c03e87171b31043e2b9805701a50426137896081c30d9458540c38d8a07c44f682c9142d02ee0528026817307444cb40a980ae0242051c0ff010d026601b803f02d1019e035809912f2019c4d981b7179d026603389b30fba019c4d98347137a0b7c070845f135e270c149816312c1019e03e80b900d602ec4e0858300ce270c4828909019a1b144db809913620e1c6d6837902da25e427580a901ba19e433a833f0e8225841f88bb31bd20d1405189b5115a143c39887351aaa22140ed409980d626dc05d89c1017203343a0809919821a6442d89bb12c23acc256813b062226e204cc06b00ce270c0618979019a026445440c381860332081c07d136d03561c583cf10da21d431886e31bda17a2066c06b0172019c05d80cd01a903d629c884b176503362a084e901ea02e403380bb00d602ac4e189af138203345ed85830a6e14e447f89b512c21b8c3278401035616dc4db84a9095a26e42d48141083205541ec40f5817602e40358067019a035429b85390b2e100c3948e8112cd03564dd8531019b270c4d785df138102ee05580ba817301ac05c89bc817716743e980bb0f361e7c39287210efe053c08440c3876a05f4055824305f202dc09540b980d6019c00689c28133144405c869f017e08e2033c067015602640618b2d17fa270204cc0670156026419f80cd01aa19445538341068a0c7c52440d5813202ac19f80cd0f961cf40338317142211da066c7cb0e7a16442a38d4f021e1daa04cca1100ce026406e8da114f22bfc1788ccf160d02663c687cb00ce0efc05580990d6a033441581130ace1e0c06a84d10a8e3b2c2838d8f06ba0b6c38085b91b5503565248a7903d22c1a033c09900cd02f62ce877b0f8603d43ce406797f6019c05e8a11199e2fec055873d0f961c2c3c180d500d626c4139813f067e0c5a05ecbfb00ce1f2c5fd80ab0d6a20ac6678a110226159c3c18a73186e29c461489f5144204f44e8811d02c2297c05e826081871674081406794f6019c59280ab1382102c2ba87cb0d66132c6bd82690a2e030a033c06716461ad4055882b0f961e0c0da89c080cf160425689c100ce292c4158ccf1a5a1dbc58583c31151070606481c084130e0c13f41f78b021a520eec12d071a0f3c588886d10e2157c3188849099a1ea20edc53707a9074e10a830c80c71f5403141a9806a3bb207bc0f70891062610f81da81e3097c2ca40c383520622029c53505060d0c2c683ed03ba014a022c0f10f3d003600681f70fb6164440a85c518aa0824061898713f604b429d8045138e28344e98415050215642ab84bc81871f6c2c888150b8a26d43ed81f7001a08242c888150b8a315426880450a8e030c0e989bb12f2139429d812d135e)))) (q (q (ReplayFast.packedGroup 6 0x1be0138c8f189234c400482a918c2003e00783e680133454698802718da02cc14e800918c101a665086cd00ad00d60f38c48805b009c6248069005a00d463d807f053a01bc6308c8f0b92079c6248027103e34c400782a080ff328434f8ca710fa17d43f5406f806a31ec0138c49053a3184037829718d901be10b81bd103e391c2ff8759195d00d60348ca1004e312434f806b058e1b4411480b3006a1c0c1328998806b009c16380b3005231240168011010601ba013cc49180e00d463d802717da08a403f8ca1091a1b4416788471086340c451825b1c8d018e410806280ff301c01a802717da01fc6244083829230240c88c2680ff12a463d8229005a01ac031882710421fe44228e6b059e109c3628dd900fa138a031c11b0032329c21e8c9c804f019c0134043891e323a013c037006a31ec603869f00d6009c650848d0da2282c22084a508ba0514210866b0125009e01a8c7b189201ac25480270422018c1258059194e17d403e844b193a006441488a51cba109c0214063804e08446038c4918c20144728882d104212a40358019193a11f421f80439bb2138a013c03518f6301c624806b004e318402882131ca220b44108019193a10fc0218096804f00dc01a80b3014200540358ba9175601647538cf9004e111421c813511ee1d042964035980e31240358ba9175601fc5f6803703ca31b4208883b1a0634ac0418ca100c60234630856b1d52123c653843f191e17d464e822f006a32e2031c211048a018a046cba91756396c10a8219191e03dc653408380fe2fb40f28c6d180e1044420886b08ea329c41d8d2b1a0600dc624806b196202347548443010502366038c611cb6085402540838352327203fcc07009a32c403f806b03ca01f46368d430912123465086fd09c101fe02681e518da350c2468dd880df323c3ae8cb080c7396c630406189121b0a027c1911811012e3ae8c8e802308740278010808f091c6304045812e04f45f6402985523182011c05501d6130200fc037013a033200ec3bf00ce015c005801d0046292c00f8677008e0efc0058961004701ac01180071385008e011801d0a8e22c402b8067005219dc02284d91bde12a4264804714be2a8413a8aa2808f151c6f784a9039a0d4c16c84c302d901164588979008a262c055800516a1011602b8029094626c2014c01d0a8e2aac1a989c1116229ec02b81cd1bde0b6426480cf164a0ea40b98b0a80470074458805705920d140118a7b1382077426c806f1639008e1a280570592001c2a388b1077e1dc4011825112f2125c0ca81dd13621a7c351806f038a26e44da85751071008e1a280570592019c26c8def0992008c53a8b190aa1008e1a28057059218e4037802903ba29da00fc01d000e151c1df800b00ae28945268a4b12c213646f78a45099218e40148a46803b001c45883bf0016007410583a912c202ac00f820b000e00741c08067008e1d0402b898b138626ec4bc89b10592008a00fc7d5003d008e29a858509ca04b46a684a90faa151c13580ad1902054432188d5067e1dac03186370e2e11a4370401f86a601fc6e7801e803b16441df800b00ae019c05585470faa353410583ff1bc2026400e80c3058e02340228673040207641018105029a02d4025810b0ed60684390862b0ba2020c01181ce809702ac0a684a9077e0cfc1ae83cf10e61e6437086dd0c6e1a7c0d3820d022501161df85910faa082c0558de11a9a151c3cd879f0e4a1dfc022814d016a02345d7800b0b4e019c055804b18a201f403080a5016e14b405480fb17ea0d740e7822d1921007600e8ca48187353425487d51bc2082c1df80570b7a31fc00d83c7131632441a9801d038d026610589c2811b29fc0f681f88103015c0ce89bc80ff0d4c095407b868e002a022c58f0089019663d8ca70d9e32b202ec6d30db231ea02dc10d18dd015e033808480531dc433b81e0803f163c2a3818b00c61c840dd401d8f02022a00dc2c9136500560ef81e30165002e055800b02720074014400b83d638ac00d801500ae16441aa81c9033e03646d084e7077a016c00580ab0ea2043c67a866b0a92169c0b5852d024a0294035807d003e03ca005cba5173a0384005405b80360d5406c8da100ae0ef42738015015638ac3a8810f06b616440e48cf503d6021433585490b4e0df4050806b016e01f40f280fd01e6007c2968bad01862e6202bc0c90036060c34b8153024a015c2c881c91c561d441aa80ab19ea19ac2a485a7014a01ac03e80df00ba019202bcda10a9219ac00d83551c561d4406c81830d2e04842c881c9024a016c0a980ab19ea169c02b401580d603644d9806b003636841aa80150bba1a5c0a9812503920ef471587510b2233d4055866b0a92169c02e80a501be01f40648065803e0dd45d8852c80bb006c6d083550bba1a5c0a981c91c561d5c3a8875d06b6164467a866b0a92146c0528121024a02ac06f82490846007c02180d10b3211fc30b405b8156169c074809d01b6039402e857105f5005600d80ab1c561d4408785910392152400a819702d615e405b8116802b0054715801b0ea202ac2d381250242036c065805b02be393a02dc01500360d540e48da10ae215cc5d882fb09ce2dba00ace2b00361d441aa80ab0b22072467a85491b42169c00a869702a6016c02bcd6b04f2) (q (ReplayFast.packedGroup 6 0x26cc006800b0b22309c0078815008a27f2008c003184e0004656806b003206640088c7b05460a9414f8299192e301c6308c6d00a2026c06287fd0ff634ac43f814b04da173c10383831365004600c81b300220844658807d003e329c3aa802317da08cc0254023995e01ac04b8e0f193a14fc4dd84f3009d007e035822b046e087c00f400f800232b403586ef0dce31ec6538237043e08ac007801f97da318421a8c48803300446588001195a01ac0ea80190dde1b9c63d800f194d0066035801119620004656801913661f8404282c918f60a8c14c8c9703f2050200cc07d000232b4035801919421b0403c4019800232b403e806b1d81004603e8cb1000232b403580110032328437684e1003e26444cb8975132626640fb88a90a221b044ce401f80d600046568cb100fa006465086ed09c2126c00881d509c62ea45d5818d0326064404f83e306a21f843c081c6803301ac00881d500fa12a400c8145017201e432a8b2a803301ac00881d500fa32c40008cad0dce329c00c80b70d7e1af464e89bb044a10a44c089f113ee3a1c2e9856913e500660008cad19621b9c65386c500d607540a384270032008c00f89968047109c0a3806b132a007e047807717d900660ea81470d660f744d98997133a00943e9899a802306cc03e8cb1000232b40358ba91756258405b8193032202946048011180e007c00c8ca10dda138c13d87e1084e0f8c2808797137632bc08c84f3193a01d40248a9917da31242f68072803f05f40008cad1752327a00ccc07000232b45d48bab02fa339c05280b700d632c400c801518f6048c0b7801f0d8a1b9c6538a87056a318200fc4a90fc2051403c80c1083235c425040198dde02d405c4011800232b400882a518f500465d4806b196201f40d18001195a004465081a5192e26cc1e28c8f002e020400086b71959005e0a280790ea22c22008c6ed1c15003e11b8235001e2fb2004c1b9184d000600081fb18f6002403f8ca08013309c001801f17da006463d800900d6005c647802313220f1464b8191181200ac0a4801118c20acc603804d00e21fdc1538d15082231b2011c00300d626cc00c80010d3e008c01380648047000401180278482318400b8c8f184e007c5f6801918f610f40c88c9d181200bc0a480108047006463d8017191e0f1464b801f17da0024000806b194e099c1598c070856327423e89eb1bae31b200bc01f17da006463d800900021a7c00b8255047a01946308c131a62147a00bcc2709523224004806b0006264419f8c27003212a434f8cb1132e005c0ea896102fa14e417b88b510ee0f2c1c080231a32009c15e80290192263a014cee9070e266c1dc899c804f0c8c154896d06c6263a011c991131a0e2c1c18751133a0ecc4c74017801201ac0018991067e309c00f8bed003231ec5d48bab028e055c0ad8165036630244ba802b002e00444ce8c610e7a0d545fc401f8006000400c869f003e095c0328056803f007c630802700aa006463d802318da197c000803b0d3e03bc2ad8427087e329c0328c9d0be6062200fc00103be00640118027003e015401d8c7b001201ac5d48bab047e10d4753848f0a9a04d421c8c8f11ee14b41598331192e0db41b183c5155d009e00c802318da000401d8c7b001201ac603809b1a22318411f8ea70b96109c21f8ca7193a17cc72e88bf1a2a397a011c1fd000100660fd8000801300040fd8211000231ec0048bed046e329c0fe82208013000402082110d3e01ac00481fd0121002600081fd0032323c0b3821100d60004020815918f6002434f8ba91756008c653821f18c2016405888f680470064647806b000201045d48bab01e10066000804118f60024108869f00d62ea45d582350466086c6538bed18c207f421a8e711d4e0b042a6813b08760ccc2964009800200245f6801903f631ea00cc211046e083c6534009800208440fd8c7b013a077c00f80190012329a00cc06b042200ec762813500aa02542a68ba9175608d410f8c8f18c20acc0b088f71c260cac20c8e4a8013083c000cc49004e0004004801917da01541088ba91756156c6538219045e010c63040198452085c01a400f82c2323a004c06b004e000400480b3184e003c5f68055055a325c0148c610c3e31ec624807d089632743008019103e20a469888a516ae323c0b08023084e111c72e8ca6801f00a40078c608053009c00482a90165003e0048c7b000231240078c12801331240048bed0002009c14e8c611cca003e031882c8013009c02a80010012329c12e855a801331242fa80271552207c14e829718c206f46364001804e312434f806b194200b45f680550012003c00080ed04b200e46048ca710fa00c42fa861b19ca20a4452863d084e10a404a803d19390006013802d17da00240148047004e32840168bed001231ec36880691892329c01b806b0aca358c213800080d3097c014c56501cd003e624800f18f602cc1098028801f312401c8ca70432003a01cc06b17522eac01b80f08013009c6248c8f0012089c10a803598f6003e14e8c608013323c6248039181200c40048035004e0aa46308c49103e34c40074009989200e460480310012207c01a4039804e00b45f68055189201ac01c8069194e01bc40f80830166097404a84430aed020e0138ca1052e31ec03fc6d100ad) (ReplayFast.packedGroup 5 0x213454288f9073a1dc4166873709020de400c80530df620dc028855502ee015c16480210f2219dc08140218e1a09c442987ed069620c4083871a802709dc4e08961002600c40158960802700044bc8021005609dc4e08057004626c2006c343071214d42d286e51982003423c80f500be05e4454885919fa02bc009400384ee00744de8001000600b40a38277138200944e1827713820004001802d06aa1d041db8615006626c44bc802300ad000e0018277137a007603e801d136d00ae03d89bc800709dc2d78003005e00a46148067005500c601289c2805f000c2d7800100ce00bc0158c2c804f00044bc400384ee270400080570006008c4bc4003804226c2000c2770002001c4de80010042009c4b08003138227d4000806713c20eec4ee8c1100fa276a013cd9f0003098c00089c31382000c1c587371bd202ac4de81cb0051000600189c11bc6009c0018917142a028c0438001070204541b089ba804f000c4e08027138500062cb817d0b5a2704033853d143201f40004003935e00d40be8d19017e35a40dc81b3000625844de8057138600c44dc403584ee35a40dc817d1a3222cc0d981431b0e25844e08029137a2ecc45a805707a2262a019cd9b0556053a000c78d07fa0004502402785ea0092011c027004500c6259830711523502001c003006500be0018250805b000c0ea402b80061f82014cedb1381009e1c48db4800319dc000402384fa0e140bd83790ee604fc1648cdf0dae33f442f813106d5007e25988eb0c66350200dc06b1369002e00181cd0016258200ccbdb068604bc0e14015816e02ea008c959024e219a007c34301a90036099853906862e6a004c38d01120f3a002c0ab0179000600880010fb632c2000c06b001200440038347000a325c0a08eff06be26cc042800d000232b40648243011631b43898dd9001e0a9414f80b5180e318407f81d6801f000465680b300ba329c30480f8800b00240088347000e151c0068001195a2ea45d5800f077a0c243a082a305720ad41578015180e31846368051013600140ff852d105a20cc316887f0ffe052c063865900c1003e00880070b2200340008cad17522eac1af818319ce0ae415a82af180e3184636826d00a2026c41d883f1a561ffc72980c70c320182004c009002100360088001195a01ac001800d000e021400d8c7b0546325c0078141037223c2007c001195a0044006808500d6000c00d8c7b054a301c14f8c6100a20a64636809b0546325c0058961001e0d14647835f04da20ec41f8cb11a561ffc3ae80c5194e0e2430e8206801f01ac13b400d802200343e88cb0801b000c108801100d6))) (q (ReplayFast.packedGroup 4 0xc00087810389001e13b80070b5e0004001800b13760a14004400b8002000c3c081c5135e002c0008003014e02f44e1400b800e3304454806d10f225840d98978800f26f400389c3000600043c081c5001606e4006c003000226bc4bc8343049900260c3802c800b000c0c380008007000c0028000800726c44e1800304ee00043bc8009001a25844de89af0a7217a4036812f068623ec4dd88490fca1402006c0090156270c00180010b3a0a1400889bb0026003a004c057138609dc1c380090002003400c801b02221c9c4dd8cc11cce22a431888c91372150c4bc4019938609dc00684bb11c6002426b8978801b000c4de4009801200340e34013973e0f044c2400f9386000c4bd89c51cce273a006c0091386000c13b80010b3a02ac0088961135e26f402b898b0a720b2400740099386000c13b89bd00ae26c44c582c9001225e406e8961003e150c4dc400980020024733834513760a144b0400384ee00740018199038d000e00181b912f1000e1ff8001800626bc00080270032004c13b83431382001c0f489df00521882000c2770032004c00081471382060c003802d001a26ec2cb8197022a03d44de400d9382004c00c8277004e001c1af8909001a26f200cc00112f2004c13b83430002000c0a3810913860e2c4e08bdb11f6) (q (ReplayFast.packedGroup 3 0x94a006c1830b3a035c0cb400b800a000400180070012169c052807d030616740cb81010016035c669400b83de19946618252800b000c0008781038a000c000859d000e002c09b81f5047620bc03e8277001e00340028525176a2d9c00b8b72801b09dc00180010b3a001c0058137051e07d411d882f00fa060c0cb803f0a96153c3af875b187a05146ba80e3183d001600180010b3a001c0538183032e002c09b81ef04a6043400a8781040601f40078ca30842001441787c303b2053413b852d0272258400689c2801f0004001800b026e060c0f78bb104a5002e0008003040a000c0c180010b3a001c0cb8ddf0013) (ReplayFast.packedGroup 1 0x6b000a0004001800700f6060c2ce81970012002c03e800d026e07640f7811f00b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21191 : (runProg 6 (evenMask 217) (s21191,get4 s21191 0) p21191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h87 h90 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3405,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u23 23),(R Z4878 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1768,(R Z6873 u64 64),Z1768,Z1768⟩,(R u49 Z2532 49)⟩,⟨⟨Z176,Z3639,Z176,Z176⟩,⟨Z1125,Z5248,Z1125,Z1125⟩,⟨Z1986,Z7674,Z1986,Z1986⟩,Z2763⟩,⟨⟨Z399,(R (R Z3990 u8 8) u22 22),Z399,Z399⟩,⟨(R Z1302 u90 90),(R (R Z5594 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,Z2204,Z2888⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4775 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,Z6410,Z1572,Z1572⟩,(R u45 Z2331 45),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z4924 u26 26) u90 90),Z997,Z997⟩,⟨(R u107 Z1828 107),(R Z7358 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1182 87),(R (R Z5343 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,(R Z7783 u94 94),Z2044,Z2044⟩,Z2792⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1387,(R (R Z5626 u26 26) u90 90),Z1387,Z1387⟩,(R u107 Z2234 107),(R u124 Z2973 124)⟩,⟨⟨Z750,(R (R Z4801 u8 8) u22 22),Z750,Z750⟩,⟨Z1604,Z6538,Z1604,Z1604⟩,(R u45 (R u43 Z2393 43) 45),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3525,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R (R Z4979 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1877,(R Z7433 u64 64),Z1877,Z1877⟩,(R Z2653 u60 60)⟩,⟨⟨Z315,Z3794,Z315,Z315⟩,⟨(R u87 Z1198 87),(R (R (R Z5438 u22 22) u26 26) u90 90),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2080,(R u87 Z2833 87)⟩,⟨⟨(R u107 Z556 107),(R (R Z4434 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,Z5700,Z1418,Z1418⟩,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z811,(R (R (R Z4836 u8 8) u26 26) u90 90),Z811,Z811⟩,⟨Z1626,(R (R Z6778 u16 16) u64 64),Z1626,Z1626⟩,Z2483,Z3263⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,Z5198,Z1036,Z1036⟩,⟨(R u109 Z1930 109),(R Z7535 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u87 Z345 87),Z3847,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1237 87),(R Z5477 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,Z2099,(R Z2866 u64 64)⟩,⟨⟨Z608,(R (R (R Z4738 u8 8) u26 26) u90 90),Z608,Z608⟩,⟨Z1467,Z6118,Z1467,Z1467⟩,(R u45 Z2312 45),(R u124 Z3098 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4855 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1673 u94 94),(R Z6828 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2512 113),Z3314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z967 87),(R Z4884 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1778,(R Z7261 u94 94),Z1778,Z1778⟩,(R u113 Z2552 113)⟩,⟨⟨Z184,Z3660,Z184,Z184⟩,⟨(R u70 Z1133 70),Z5267,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1996,(R Z7701 u94 94),Z1996,Z1996⟩,Z2772⟩,⟨⟨Z429,(R (R (R Z3999 u8 8) u26 26) u90 90),Z429,Z429⟩,⟨Z1360,(R (R Z5604 u26 26) u90 90),Z1360,Z1360⟩,(R u43 Z2214 43),Z2892⟩,⟨⟨(R u109 Z663 109),(R Z4783 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z6426,Z1578,Z1578⟩,(R u45 Z2337 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1849,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1849,Z1849⟩,(R u113 Z2604 113)⟩,⟨⟨(R u70 Z276 70),Z3758,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1186 87),(R (R Z5348 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R Z7788 u94 94),Z2049,Z2049⟩,(R Z2810 u23 23)⟩,⟨⟨(R u78 Z503 78),(R Z4326 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1391,(R (R Z5641 u26 26) u90 90),Z1391,Z1391⟩,(R u107 Z2239 107),(R u124 Z2986 124)⟩,⟨⟨Z772,(R (R Z4806 u8 8) u22 22),Z772,Z772⟩,⟨(R u87 Z1609 87),(R Z6586 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u109 (R u107 Z2419 107) 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R (R Z4986 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1883,(R Z7457 u94 94),Z1883,Z1883⟩,(R u124 Z2663 124)⟩,⟨⟨Z328,Z3811,Z328,Z328⟩,⟨Z1219,(R Z5443 u22 22),Z1219,Z1219⟩,Z2084,Z2843⟩,⟨⟨Z579,(R (R Z4446 u26 26) u90 90),Z579,Z579⟩,⟨(R (R Z1437 u26 26) u60 60),Z5713,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u107 Z2275 107),(R u107 Z3044 107)⟩,⟨⟨(R u78 Z816 78),(R Z4841 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1647 u64 64),Z6787,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2490 49),Z3294⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨Z1041,(R Z5211 u22 22),Z1041,Z1041⟩,⟨Z1949,Z7568,Z1949,Z1949⟩,(R u113 Z2718 113)⟩,⟨⟨(R u70 Z383 70),Z3866,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1245,(R Z5484 u22 22),Z1245,Z1245⟩,(R u109 (R u107 Z2129 107) 109),Z2872⟩,⟨⟨Z612,(R Z4743 u8 8),Z612,Z612⟩,⟨Z1489,(R Z6256 u16 16),Z1489,Z1489⟩,(R u109 Z2317 109),(R u124 Z3102 124)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4862 u8 8),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1677 u94 94),(R Z6847 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2518 113),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3436,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R Z4890 u8 8),Z989,Z989⟩,⟨Z1782,(R Z7333 u16 16),Z1782,Z1782⟩,(R u113 Z2556 113)⟩,⟨⟨Z188,Z3677,Z188,Z188⟩,⟨(R Z1143 u94 94),Z5305,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2015,(R Z7747 u64 64),Z2015,Z2015⟩,Z2778⟩,⟨⟨(R u65 Z449 65),(R Z4020 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1368,(R (R Z5613 u26 26) u90 90),Z1368,Z1368⟩,(R u43 Z2224 43),(R u113 Z2934 113)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4789 u8 8),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1585,Z6442,Z1585,Z1585⟩,(R u109 (R u78 Z2359 78) 109),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z4955 u22 22),Z1005,Z1005⟩,⟨Z1859,(R Z7383 u16 16),Z1859,Z1859⟩,(R u113 Z2616 113)⟩,⟨⟨(R u70 Z285 70),Z3762,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1190 87),Z5364,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(R (R Z7793 u64 64) u94 94),Z2054,Z2054⟩,(R u87 Z2820 87)⟩,⟨⟨(R u43 Z525 43),(R Z4354 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1401,(R (R Z5648 u26 26) u90 90),Z1401,Z1401⟩,(R u43 Z2243 43),(R u43 Z3011 43)⟩,⟨⟨Z776,(R (R (R Z4827 u8 8) u26 26) u90 90),Z776,Z776⟩,⟨(R u87 Z1613 87),(R Z6628 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R Z2456 u64 64),Z3238⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,Z5000,Z1028,Z1028⟩,⟨Z1887,(R Z7467 u64 64),Z1887,Z1887⟩,(R u124 Z2672 124)⟩,⟨⟨(R u87 Z334 87),Z3823,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1228 87),(R Z5453 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2089,Z2850⟩,⟨⟨(R Z590 u16 16),(R (R Z4454 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1447,Z5773,Z1447,Z1447⟩,(R u45 Z2299 45),(R u124 Z3085 124)⟩,⟨⟨Z820,(R Z4845 u8 8),Z820,Z820⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6797 u94 94),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2496 49),Z3298⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3616,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5235 u26 26) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z1967 u6 6),(R Z7622 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2731⟩,⟨⟨Z389,Z3875,Z389,Z389⟩,⟨(R Z1275 u26 26),(R Z5493 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,Z2155,Z2876⟩,⟨⟨Z616,(R Z4749 u8 8),Z616,Z616⟩,⟨(R Z1515 u94 94),(R Z6264 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2323 109),(R u45 Z3108 45)⟩,⟨⟨Z922,(R Z4868 u8 8),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6857,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2524 49),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4900 u8 8),Z993,Z993⟩,⟨(R u107 Z1815 107),(R (R Z7342 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575⟩,⟨⟨Z193,Z3712,Z193,Z193⟩,⟨(R u87 Z1178 87),(R Z5325 u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,(R Z7773 u94 94),Z2021,Z2021⟩,Z2783⟩,⟨⟨Z474,(R Z4062 u22 22),Z474,Z474⟩,⟨Z1383,(R (R Z5618 u26 26) u90 90),Z1383,Z1383⟩,(R u107 Z2229 107),(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z724,(R Z4795 u8 8),Z724,Z724⟩,⟨(R u87 Z1600 87),Z6462,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 Z2363 109),Z3205⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z4960 u22 22),Z1009,Z1009⟩,⟨Z1870,Z7406,Z1870,Z1870⟩,Z2647⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3767,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1194 87),(R (R (R Z5434 u22 22) u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2063,(R u87 Z2828 87)⟩,⟨⟨(R u107 Z547 107),(R (R Z4422 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,(R u43 Z2249 43),(R u43 Z3019 43)⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4831 u8 8) u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1617,Z6742,Z1617,Z1617⟩,(R (R Z2460 u16 16) u64 64),Z3258⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5046,Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z7511 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2681⟩,⟨⟨Z341,Z3830,Z341,Z341⟩,⟨(R u87 Z1233 87),(R Z5463 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,Z2093,Z2859⟩,⟨⟨Z599,(R (R Z4466 u26 26) u90 90),Z599,Z599⟩,⟨(R u124 Z1458 124),Z6006,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2308 45),(R u124 Z3093 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4850 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1669,(R Z6805 u64 64),Z1669,Z1669⟩,(R u113 Z2508 113),Z3305⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1082 87),(R (R Z5242 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u70 Z1979 70),(R Z7651 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2751⟩,⟨⟨(R u70 Z395 70),Z3882,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1292,(R (R Z5587 u26 26) u90 90),Z1292,Z1292⟩,Z2178,Z2884⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1523,Z6350,Z1523,Z1523⟩,(R u109 Z2327 109),(R u45 Z3121 45)⟩,⟨⟨(R Z933 u90 90),(R Z4872 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1749,Z6869,Z1749,Z1749⟩,(R u49 Z2528 49),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R Z4879 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1771,(R Z6877 u64 64),Z1771,Z1771⟩,(R u113 Z2549 113)⟩,⟨⟨Z178,Z3653,Z178,Z178⟩,⟨(R u70 Z1127 70),Z5256,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1988 70),(R Z7677 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2768⟩,⟨⟨Z404,(R (R Z3992 u8 8) u22 22),Z404,Z404⟩,⟨(R Z1304 u90 90),(R (R Z5596 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2206,Z2889⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4776 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1573,(R Z6414 u94 94),Z1573,Z1573⟩,(R u45 Z2332 45),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4935,Z998,Z998⟩,⟨(R u107 Z1830 107),(R Z7360 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1183 87),(R (R Z5345 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,(R Z7784 u94 94),Z2046,Z2046⟩,Z2795⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R (R Z5630 u26 26) u90 90),Z1388,Z1388⟩,(R u107 Z2236 107),Z2978⟩,⟨⟨Z755,(R (R Z4802 u8 8) u22 22),Z755,Z755⟩,⟨(R u87 Z1606 87),Z6540,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u45 (R u43 Z2394 43) 45),(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1020,(R (R Z4981 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1879,(R Z7444 u94 94),Z1879,Z1879⟩,(R Z2654 u60 60)⟩,⟨⟨Z318,Z3799,Z318,Z318⟩,⟨(R u87 Z1199 87),(R (R (R Z5439 u22 22) u26 26) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2081,Z2834⟩,⟨⟨(R u107 Z557 107),(R (R Z4438 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,Z5707,Z1419,Z1419⟩,(R u107 Z2272 107),(R u107 Z3037 107)⟩,⟨⟨Z812,(R (R (R Z4837 u8 8) u26 26) u90 90),Z812,Z812⟩,⟨Z1627,Z6779,Z1627,Z1627⟩,Z2484,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,Z5207,Z1037,Z1037⟩,⟨(R u109 Z1931 109),Z7541,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u87 Z346 87),Z3849,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1241,(R Z5481 u22 22),Z1241,Z1241⟩,Z2101,Z2867⟩,⟨⟨Z609,(R Z4739 u8 8),Z609,Z609⟩,⟨Z1468,Z6182,Z1468,Z1468⟩,(R u109 Z2314 109),(R u124 Z3099 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4858 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1674 u94 94),Z6833,(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2514 113),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z979 87),(R Z4885 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,(R Z7299 u16 16),Z1779,Z1779⟩,(R u113 Z2553 113)⟩,⟨⟨Z185,Z3671,Z185,Z185⟩,⟨Z1134,Z5270,Z1134,Z1134⟩,⟨Z2003,Z7708,Z2003,Z2003⟩,Z2774⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5606 u26 26) u90 90),Z1361,Z1361⟩,(R u43 Z2218 43),Z2893⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z6430,Z1579,Z1579⟩,(R u109 Z2356 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z4951,Z1002,Z1002⟩,⟨Z1853,(R Z7372 u16 16),Z1853,Z1853⟩,(R u113 Z2605 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3759,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1187 87),(R (R Z5350 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R (R Z7790 u64 64) u94 94),Z2050,Z2050⟩,Z2815⟩,⟨⟨(R Z509 u90 90),(R Z4328 u22 22),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1394,(R (R Z5642 u26 26) u90 90),Z1394,Z1394⟩,(R u107 Z2240 107),Z2989⟩,⟨⟨Z773,(R (R Z4809 u8 8) u22 22),Z773,Z773⟩,⟨Z1610,(R Z6588 u94 94),Z1610,Z1610⟩,(R u109 (R u107 Z2420 107) 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z88,Z3555,Z88,Z88⟩,⟨Z1025,(R (R Z4989 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1884,(R (R Z7460 u64 64) u94 94),Z1884,Z1884⟩,(R u124 Z2665 124)⟩,⟨⟨(R u87 Z329 87),Z3813,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z5446 u22 22),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,Z2085,Z2844⟩,⟨⟨Z581,(R (R Z4448 u26 26) u90 90),Z581,Z581⟩,⟨Z1444,Z5716,Z1444,Z1444⟩,(R u124 (R u107 Z2276 107) 124),(R u107 Z3045 107)⟩,⟨⟨(R u78 Z817 78),(R Z4842 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6788,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2491 49),(R u124 Z3295 124)⟩⟩,⟨⟨⟨Z150,Z3613,Z150,Z150⟩,⟨Z1062,(R Z5214 u22 22),Z1062,Z1062⟩,⟨Z1964,Z7584,Z1964,Z1964⟩,(R u113 Z2719 113)⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1247,(R Z5487 u22 22),Z1247,Z1247⟩,(R u109 (R u107 Z2139 107) 109),Z2873⟩,⟨⟨Z613,(R Z4744 u8 8),Z613,Z613⟩,⟨Z1503,(R (R Z6257 u16 16) u94 94),Z1503,Z1503⟩,(R u109 Z2320 109),(R u124 Z3103 124)⟩,⟨⟨(R Z906 u22 22),(R Z4864 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6850 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2521 113),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z4894 u8 8),Z990,Z990⟩,⟨Z1784,(R (R Z7334 u16 16) u94 94),Z1784,Z1784⟩,(R u113 Z2557 113)⟩,⟨⟨Z189,Z3680,Z189,Z189⟩,⟨(R u87 Z1175 87),(R (R (R Z5314 u22 22) u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,(R Z7770 u94 94),Z2017,Z2017⟩,Z2780⟩,⟨⟨Z455,(R Z4022 u8 8),Z455,Z455⟩,⟨Z1371,(R (R Z5615 u26 26) u90 90),Z1371,Z1371⟩,(R u43 Z2225 43),(R u113 Z2937 113)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4791 u8 8),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1588,(R Z6446 u64 64),Z1588,Z1588⟩,(R u109 Z2360 109),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R Z4957 u22 22),Z1006,Z1006⟩,⟨Z1862,Z7399,Z1862,Z1862⟩,(R u113 Z2617 113)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3763,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1191 87),(R (R (R Z5431 u22 22) u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,Z7803,Z2057,Z2057⟩,Z2821⟩,⟨⟨(R u43 Z531 43),(R Z4356 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1404,(R (R Z5649 u26 26) u90 90),Z1404,Z1404⟩,(R u43 Z2244 43),(R u43 Z3015 43)⟩,⟨⟨(R u78 Z804 78),(R (R (R Z4828 u8 8) u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1614,(R Z6670 u64 64),Z1614,Z1614⟩,(R Z2457 u16 16),Z3239⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,Z5034,Z1029,Z1029⟩,⟨Z1888,(R Z7482 u64 64),Z1888,Z1888⟩,Z2673⟩,⟨⟨Z335,Z3825,Z335,Z335⟩,⟨(R u87 Z1229 87),(R Z5455 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2090,Z2852⟩,⟨⟨Z594,(R (R Z4456 u26 26) u90 90),Z594,Z594⟩,⟨(R u124 Z1448 124),Z5868,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2300 45),(R u124 Z3087 124)⟩,⟨⟨Z821,(R Z4847 u8 8),Z821,Z821⟩,⟨Z1658,Z6798,Z1658,Z1658⟩,(R u49 Z2499 49),(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3617,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1067 u22 22),(R (R Z5236 u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1969 u6 6),Z7633,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2734⟩,⟨⟨(R u70 Z390 70),Z3878,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1276 u26 26),(R Z5494 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,Z2175,Z2877⟩,⟨⟨Z617,(R Z4750 u8 8),Z617,Z617⟩,⟨(R Z1516 u94 94),(R Z6272 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2324 109),(R u45 Z3115 45)⟩,⟨⟨(R Z930 u90 90),(R Z4869 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2525 49),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R Z4903 u8 8),Z994,Z994⟩,⟨(R u107 Z1818 107),(R (R Z7353 u16 16) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1179 87),(R (R Z5340 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2025,(R (R Z7775 u64 64) u94 94),Z2025,Z2025⟩,Z2784⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4064 u22 22),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1384,(R (R Z5621 u26 26) u90 90),Z1384,Z1384⟩,(R u107 Z2230 107),(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R Z747 u16 16),(R Z4797 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,Z6464,Z1601,Z1601⟩,(R u109 (R u78 Z2364 78) 109),(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R Z4961 u22 22),Z1016,Z1016⟩,⟨Z1873,(R Z7410 u64 64),Z1873,Z1873⟩,(R Z2650 u60 60)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3769,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1195 87),(R (R (R Z5435 u22 22) u26 26) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2066,(R u87 Z2829 87)⟩,⟨⟨(R u107 Z548 107),(R (R Z4424 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,Z5662,Z1410,Z1410⟩,(R u43 Z2251 43),(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z808,(R (R (R Z4832 u8 8) u26 26) u90 90),Z808,Z808⟩,⟨(R u87 Z1618 87),Z6758,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2479,Z3260⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,Z5050,Z1033,Z1033⟩,⟨(R u45 Z1899 45),(R Z7522 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z342 87),Z3842,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1234 87),(R Z5473 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,Z2094,(R Z2861 u64 64)⟩,⟨⟨Z603,(R (R Z4468 u26 26) u90 90),Z603,Z603⟩,⟨(R u124 Z1459 124),Z6007,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u45 Z2309 45),(R u124 Z3095 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4851 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1670,Z6812,Z1670,Z1670⟩,(R u113 Z2509 113),(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z172,Z3632,Z172,Z172⟩,⟨(R u87 Z1083 87),(R (R Z5245 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1981,(R Z7656 u94 94),Z1981,Z1981⟩,(R Z2756 u22 22)⟩,⟨⟨Z396,Z3883,Z396,Z396⟩,⟨Z1293,(R (R Z5588 u26 26) u90 90),Z1293,Z1293⟩,Z2201,Z2885⟩,⟨⟨(R u45 Z634 45),(R Z4772 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6370,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u109 Z2328 109),(R u109 Z3134 109)⟩,⟨⟨(R Z934 u90 90),(R Z4874 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,Z6870,Z1754,Z1754⟩,(R u49 Z2529 49),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R Z4882 u8 8),Z960,Z960⟩,⟨Z1772,Z7108,Z1772,Z1772⟩,(R u113 Z2550 113)⟩,⟨⟨Z181,Z3654,Z181,Z181⟩,⟨Z1128,Z5257,Z1128,Z1128⟩,⟨(R u70 Z1989 70),(R Z7681 u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2769⟩,⟨⟨Z406,(R (R (R Z3997 u8 8) u26 26) u90 90),Z406,Z406⟩,⟨(R Z1305 u90 90),(R (R Z5599 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2212 43),Z2890⟩,⟨⟨(R u109 Z659 109),(R Z4779 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z6418,Z1575,Z1575⟩,(R u45 Z2334 45),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R (R Z4939 u26 26) u90 90),Z999,Z999⟩,⟨Z1833,(R (R Z7362 u16 16) u94 94),Z1833,Z1833⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),(R (R Z5346 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,(R (R Z7786 u64 64) u94 94),Z2047,Z2047⟩,Z2801⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4319 u22 22) u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1389,(R (R Z5636 u26 26) u90 90),Z1389,Z1389⟩,(R u107 Z2237 107),(R u124 Z2983 124)⟩,⟨⟨Z758,(R (R Z4804 u8 8) u22 22),Z758,Z758⟩,⟨(R u87 Z1607 87),(R Z6570 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,(R (R Z4982 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1881,Z7448,Z1881,Z1881⟩,(R u124 Z2659 124)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3800,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1200 87),(R (R (R Z5441 u22 22) u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,Z2082,Z2840⟩,⟨⟨(R u107 Z558 107),(R (R Z4442 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1430,Z5708,Z1430,Z1430⟩,(R u107 Z2273 107),(R u107 Z3041 107)⟩,⟨⟨(R u78 Z814 78),(R Z4838 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1630,Z6781,Z1630,Z1630⟩,Z2485,Z3292⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1038,Z1038⟩,⟨Z1939,(R Z7556 u64 64),Z1939,Z1939⟩,(R u113 Z2713 113)⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨Z1242,(R Z5482 u22 22),Z1242,Z1242⟩,(R u45 (R u43 Z2103 43) 45),Z2868⟩,⟨⟨Z610,(R Z4740 u8 8),Z610,Z610⟩,⟨Z1471,(R Z6242 u16 16),Z1471,Z1471⟩,(R u109 Z2315 109),(R u124 Z3100 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1675 u94 94),(R Z6839 u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u113 Z2515 113),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z980 87),(R Z4887 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R (R Z7306 u16 16) u64 64),Z1780,Z1780⟩,(R u113 Z2554 113)⟩,⟨⟨Z186,Z3672,Z186,Z186⟩,⟨(R u70 Z1137 70),Z5273,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2006,(R Z7722 u64 64),Z2006,Z2006⟩,Z2775⟩,⟨⟨(R u65 Z440 65),(R Z4002 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5608 u26 26) u90 90),Z1362,Z1362⟩,(R u43 Z2221 43),(R u49 Z2902 49)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4787 u8 8),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1582,Z6434,Z1582,Z1582⟩,(R u109 Z2357 109),Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1003,Z1003⟩,⟨Z1856,(R (R Z7376 u16 16) u64 64),Z1856,Z1856⟩,(R u113 Z2613 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3760,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1188 87),(R (R Z5351 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R Z7791 u94 94),Z2051,Z2051⟩,Z2816⟩,⟨⟨(R u43 Z519 43),(R Z4338 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1395,(R (R Z5645 u26 26) u90 90),Z1395,Z1395⟩,(R u107 Z2241 107),(R Z2997 u90 90)⟩,⟨⟨Z774,(R (R Z4812 u8 8) u22 22),Z774,Z774⟩,⟨Z1611,Z6614,Z1611,Z1611⟩,(R u109 (R u107 Z2421 107) 109),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4990 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1885,Z7462,Z1885,Z1885⟩,(R u124 Z2669 124)⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5447 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,Z2086,Z2846⟩,⟨⟨(R Z587 u16 16),(R (R Z4450 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1445,Z5737,Z1445,Z1445⟩,(R u107 Z2277 107),(R u124 Z3079 124)⟩,⟨⟨(R u78 Z818 78),(R Z4843 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6792 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2492 49),(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z156,Z3614,Z156,Z156⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5215 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z1965 u6 6),(R Z7601 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u113 Z2720 113)⟩,⟨⟨Z385,Z3873,Z385,Z385⟩,⟨Z1253,(R Z5489 u22 22),Z1253,Z1253⟩,(R u109 (R u107 Z2140 107) 109),Z2874⟩,⟨⟨Z614,(R Z4746 u8 8),Z614,Z614⟩,⟨(R Z1513 u94 94),(R (R Z6260 u16 16) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2321 109),(R u124 Z3104 124)⟩,⟨⟨(R Z907 u26 26),(R Z4866 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6852 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2522,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z4897 u8 8),Z991,Z991⟩,⟨(R u43 Z1789 43),(R Z7335 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113)⟩,⟨⟨Z190,Z3684,Z190,Z190⟩,⟨(R u87 Z1176 87),(R Z5317 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,(R Z7771 u94 94),Z2018,Z2018⟩,Z2781⟩,⟨⟨Z459,(R Z4042 u8 8),Z459,Z459⟩,⟨Z1381,(R (R Z5616 u26 26) u90 90),Z1381,Z1381⟩,(R u107 Z2226 107),Z2942⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4792 u8 8),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1591,Z6456,Z1591,Z1591⟩,(R u109 Z2361 109),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R Z4958 u22 22),Z1007,Z1007⟩,⟨Z1863,Z7401,Z1863,Z1863⟩,Z2626⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3764,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1192 87),(R (R (R Z5432 u22 22) u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,Z7808,Z2060,Z2060⟩,(R u87 Z2822 87)⟩,⟨⟨(R u107 Z542 107),(R Z4366 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R (R Z5652 u26 26) u90 90),Z1407,Z1407⟩,(R u43 Z2246 43),(R u43 Z3016 43)⟩,⟨⟨(R u78 Z805 78),(R (R (R Z4829 u8 8) u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1615 87),(R Z6672 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R (R Z2458 u16 16) u64 64),Z3246⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5036,Z1030,Z1030⟩,⟨Z1889,Z7502,Z1889,Z1889⟩,(R u124 Z2674 124)⟩,⟨⟨(R u87 Z336 87),Z3826,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),(R Z5457 u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,Z2091,Z2853⟩,⟨⟨Z596,(R (R Z4462 u26 26) u90 90),Z596,Z596⟩,⟨(R u124 Z1449 124),Z5978,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2301 45),(R u124 Z3089 124)⟩,⟨⟨Z828,(R Z4848 u8 8),Z828,Z828⟩,⟨Z1661,Z6800,Z1661,Z1661⟩,(R u49 Z2505 49),(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z165,Z3618,Z165,Z165⟩,⟨(R Z1068 u23 23),(R (R Z5238 u26 26) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1975,(R Z7643 u94 94),Z1975,Z1975⟩,Z2742⟩,⟨⟨(R u70 Z391 70),Z3880,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1278 u26 26),(R Z5498 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2176,Z2879⟩,⟨⟨Z618,(R Z4768 u8 8),Z618,Z618⟩,⟨(R Z1517 u94 94),Z6298,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2325 109),(R u45 Z3117 45)⟩,⟨⟨(R Z931 u90 90),(R Z4870 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1731,(R Z6862 u64 64),Z1731,Z1731⟩,(R u49 Z2526 49),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,Z4921,Z995,Z995⟩,⟨(R u107 Z1819 107),(R Z7354 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3719,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1180 87),(R (R Z5341 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,(R Z7778 u94 94),Z2032,Z2032⟩,Z2786⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4070 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1385,(R (R Z5623 u26 26) u90 90),Z1385,Z1385⟩,(R u107 Z2232 107),(R Z2971 u26 26)⟩,⟨⟨(R Z748 u16 16),(R Z4798 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,Z6502,Z1602,Z1602⟩,(R u109 (R u78 Z2365 78) 109),(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R Z4962 u22 22),Z1017,Z1017⟩,⟨Z1875,Z7424,Z1875,Z1875⟩,Z2651⟩,⟨⟨(R u70 Z296 70),Z3773,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1196 87),(R (R (R Z5436 u22 22) u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2076,(R u87 Z2831 87)⟩,⟨⟨(R u107 Z551 107),(R (R Z4426 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,(R u107 Z2269 107),(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z809,(R (R (R Z4833 u8 8) u26 26) u90 90),Z809,Z809⟩,⟨Z1621,(R Z6771 u16 16),Z1621,Z1621⟩,Z2481,Z3261⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z5056,Z1034,Z1034⟩,⟨(R u109 Z1918 109),Z7526,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u87 Z343 87),Z3843,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1235 87),(R Z5474 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,Z2095,(R Z2864 u64 64)⟩,⟨⟨Z605,(R Z4734 u8 8),Z605,Z605⟩,⟨(R Z1460 u90 90),Z6008,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u45 Z2310 45),(R u124 Z3096 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1671,Z6823,Z1671,Z1671⟩,(R u113 Z2510 113),(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z1093,(R (R Z5246 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u70 Z1982 70),Z7661,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R Z2759 u22 22)⟩,⟨⟨Z397,Z3884,Z397,Z397⟩,⟨Z1299,(R (R Z5589 u26 26) u90 90),Z1299,Z1299⟩,Z2202,Z2886⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4773 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6402,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,Z2329,(R u109 Z3137 109)⟩,⟨⟨Z936,(R Z4875 u8 8),Z936,Z936⟩,⟨Z1755,Z6871,Z1755,Z1755⟩,(R u49 Z2530 49),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z962 u23 23),(R Z4883 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1775,(R Z7141 u94 94),Z1775,Z1775⟩,(R u113 Z2551 113)⟩,⟨⟨Z182,Z3656,Z182,Z182⟩,⟨(R u70 Z1131 70),Z5258,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1990,(R Z7684 u64 64),Z1990,Z1990⟩,Z2771⟩,⟨⟨(R u1 Z414 1),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5603 u26 26) u90 90),Z1306,Z1306⟩,(R u43 Z2213 43),Z2891⟩,⟨⟨(R u109 Z660 109),(R Z4782 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z6422,Z1576,Z1576⟩,(R u45 Z2335 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,Z4940,Z1000,Z1000⟩,⟨Z1837,(R (R Z7366 u16 16) u94 94),Z1837,Z1837⟩,(R u113 Z2603 113)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3756,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1185 87),(R (R Z5347 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R Z7787 u94 94),Z2048,Z2048⟩,Z2804⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1390,(R (R Z5637 u26 26) u90 90),Z1390,Z1390⟩,(R u107 Z2238 107),(R u124 Z2984 124)⟩,⟨⟨Z767,(R (R Z4805 u8 8) u22 22),Z767,Z767⟩,⟨Z1608,(R Z6572 u94 94),Z1608,Z1608⟩,(R u109 (R u107 Z2409 107) 109),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4984 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1882,(R Z7452 u64 64),Z1882,Z1882⟩,(R u124 Z2662 124)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3810,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1201,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1201,Z1201⟩,Z2083,Z2841⟩,⟨⟨Z565,(R (R Z4444 u26 26) u90 90),Z565,Z565⟩,⟨(R (R Z1435 u26 26) u60 60),Z5710,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u124 (R u107 Z2274 107) 124),(R u107 Z3042 107)⟩,⟨⟨(R u78 Z815 78),(R Z4839 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1636,(R Z6784 u94 94),Z1636,Z1636⟩,Z2486,Z3293⟩⟩,⟨⟨⟨Z139,Z3601,Z139,Z139⟩,⟨Z1040,(R Z5210 u22 22),Z1040,Z1040⟩,⟨Z1943,(R Z7560 u64 64),Z1943,Z1943⟩,(R u113 Z2714 113)⟩,⟨⟨(R u70 Z380 70),Z3861,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1244,(R Z5483 u22 22),Z1244,Z1244⟩,(R u45 (R u43 Z2115 43) 45),Z2871⟩,⟨⟨Z611,(R Z4742 u8 8),Z611,Z611⟩,⟨Z1477,(R Z6248 u16 16),Z1477,Z1477⟩,(R u109 Z2316 109),(R u124 Z3101 124)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4860 u8 8),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1676,Z6842,Z1676,Z1676⟩,(R u113 Z2517 113),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3434,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,(R Z4888 u8 8),Z986,Z986⟩,⟨Z1781,(R (R Z7319 u16 16) u64 64),Z1781,Z1781⟩,(R u113 Z2555 113)⟩,⟨⟨Z187,Z3675,Z187,Z187⟩,⟨(R u70 Z1140 70),Z5276,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2012,(R Z7737 u94 94),Z2012,Z2012⟩,Z2777⟩,⟨⟨(R u65 Z446 65),(R Z4012 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1365,(R (R Z5611 u26 26) u90 90),Z1365,Z1365⟩,(R u43 Z2222 43),(R u113 Z2928 113)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4788 u8 8),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1584,Z6438,Z1584,Z1584⟩,(R u109 Z2358 109),Z3176⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R Z4954 u22 22),Z1004,Z1004⟩,⟨Z1858,(R Z7377 u16 16),Z1858,Z1858⟩,(R u113 Z2614 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3761,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1189 87),Z5363,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,(R Z7792 u94 94),Z2052,Z2052⟩,(R u87 Z2817 87)⟩,⟨⟨(R u43 Z522 43),(R Z4340 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,(R (R Z5646 u26 26) u90 90),Z1397,Z1397⟩,Z2242,Z2999⟩,⟨⟨Z775,(R (R (R Z4826 u8 8) u26 26) u90 90),Z775,Z775⟩,⟨(R u87 Z1612 87),(R Z6626 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2435,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1886,Z7463,Z1886,Z1886⟩,(R u124 Z2671 124)⟩,⟨⟨(R u87 Z332 87),Z3820,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z5448 u22 22),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,Z2087,Z2847⟩,⟨⟨(R Z588 u16 16),(R (R Z4452 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1446 124),Z5745,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u124 (R u107 Z2278 107) 124),(R u124 Z3083 124)⟩,⟨⟨(R u78 Z819 78),(R Z4844 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6794,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2495 49),(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5218 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z1966 u6 6),Z7608,(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u113 Z2726 113)⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1254,(R Z5490 u22 22),Z1254,Z1254⟩,(R u109 (R u107 Z2141 107) 109),Z2875⟩,⟨⟨Z615,(R Z4747 u8 8),Z615,Z615⟩,⟨(R Z1514 u94 94),(R Z6262 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2322 109),Z3105⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4867 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6855 u64 64) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2523 49),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z4899 u8 8),Z992,Z992⟩,⟨(R u43 Z1801 43),(R Z7339 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2574⟩,⟨⟨Z192,Z3708,Z192,Z192⟩,⟨(R u87 Z1177 87),(R Z5323 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,(R Z7772 u94 94),Z2020,Z2020⟩,Z2782⟩,⟨⟨Z463,(R Z4046 u8 8),Z463,Z463⟩,⟨Z1382,(R (R Z5617 u26 26) u90 90),Z1382,Z1382⟩,(R u107 Z2228 107),Z2946⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4794 u8 8),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1599,(R Z6460 u94 94),Z1599,Z1599⟩,(R u109 (R u78 Z2362 78) 109),Z3185⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3517,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1008,(R Z4959 u22 22),Z1008,Z1008⟩,⟨Z1866,(R Z7402 u94 94),Z1866,Z1866⟩,Z2628⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3765,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1193 87),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,Z7810,Z2061,Z2061⟩,(R u87 Z2823 87)⟩,⟨⟨(R u107 Z545 107),(R Z4368 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,(R u43 Z2247 43),(R u43 Z3018 43)⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4830 u8 8) u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1616 87),(R Z6700 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R (R Z2459 u16 16) u64 64),Z3255⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5043,Z1031,Z1031⟩,⟨Z1890,Z7507,Z1890,Z1890⟩,Z2677⟩,⟨⟨(R u87 Z340 87),Z3829,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),(R Z5460 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2092,Z2856⟩,⟨⟨Z597,(R (R Z4464 u26 26) u90 90),Z597,Z597⟩,⟨(R u124 Z1457 124),Z6005,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 Z2307 45),(R u124 Z3091 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4849 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1668,Z6801,Z1668,Z1668⟩,(R u113 Z2507 113),(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1070 87),(R (R Z5240 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u70 Z1976 70),Z7647,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2748⟩,⟨⟨(R u70 Z392 70),Z3881,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1279 u26 26),(R Z5505 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,Z2177,Z2881⟩,⟨⟨(R u45 Z631 45),(R (R Z4769 u8 8) u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1518,Z6318,Z1518,Z1518⟩,(R u109 Z2326 109),(R u45 Z3119 45)⟩,⟨⟨Z932,(R Z4871 u8 8),Z932,Z932⟩,⟨Z1742,Z6863,Z1742,Z1742⟩,(R u49 Z2527 49),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,(R Z4922 u22 22),Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z7356 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3722,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1181 87),(R (R Z5342 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z7782 u94 94),Z2043,Z2043⟩,Z2787⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4072 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1386,(R (R Z5624 u26 26) u90 90),Z1386,Z1386⟩,(R u107 Z2233 107),(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1603 87),(R Z6536 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u45 (R u43 Z2383 43) 45),(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1018,(R Z4965 u22 22),Z1018,Z1018⟩,⟨Z1876,Z7429,Z1876,Z1876⟩,(R Z2652 u60 60)⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u87 Z1197 87),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2077,(R u87 Z2832 87)⟩,⟨⟨(R u107 Z554 107),(R (R Z4428 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z5685,Z1413,Z1413⟩,(R u107 Z2270 107),(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z810,(R (R (R Z4834 u8 8) u26 26) u90 90),Z810,Z810⟩,⟨Z1625,(R Z6773 u16 16),Z1625,Z1625⟩,Z2482,Z3262⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R Z5195 u26 26) u90 90),Z1035,Z1035⟩,⟨(R u109 Z1924 109),(R Z7530 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z344,Z3845,Z344,Z344⟩,⟨(R u87 Z1236 87),(R Z5476 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,Z2098,(R Z2865 u64 64)⟩,⟨⟨Z607,(R (R Z4736 u8 8) u22 22),Z607,Z607⟩,⟨Z1466,(R Z6026 u64 64),Z1466,Z1466⟩,(R u45 Z2311 45),(R u124 Z3097 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4854 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1672 u94 94),Z6824,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u113 Z2511 113),(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z175,Z3637,Z175,Z175⟩,⟨(R u70 Z1124 70),Z5247,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1985 70),(R Z7666 u64 64),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2762⟩,⟨⟨Z398,Z3885,Z398,Z398⟩,⟨(R Z1301 u90 90),(R (R Z5593 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,Z2203,Z2887⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4774 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6406,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u45 Z2330 45),(R u109 Z3139 109)⟩,⟨⟨(R Z957 u23 23),(R Z4876 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1756,Z6872,Z1756,Z1756⟩,(R u49 Z2531 49),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21191 ok21191)
