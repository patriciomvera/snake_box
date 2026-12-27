import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 9002749775282748817420) (lf 57349)) (node (lf 1368103) (lf 7822320286348798918672) (lf 9003074054247129382960) (lf 1368103)) (node (lf 106115691389105) (lf 12214255662) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 1004407180440879124) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 3408225) (lf 8781505941087655018510) (lf 684626317392527492)) (node (lf 59927477723173) (lf 100065759117336) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197963) (lf 864793391090106426) (lf 13893197963) (lf 13893197963)) (node (lf 131957033566408) (lf 1004410480452206634) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 44533509398543) (lf 1008913529518686238) (lf 12348522552) (lf 44533509398543)) (node (lf 106114751766673) (lf 7084387480700872769566) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595533) (lf 8855446071655795523656) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 1044957721847988286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 765703200144965670) (lf 6715326495144419672198)) (node (lf 66524816023593) (lf 1080969471201902632) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 1004400582565707784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3326259) (lf 9002803818478277361676) (lf 1335435)) (node (lf 57727112241189) (lf 113259361976336) (lf 936856480001851452) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 1135017065582231598) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1826876) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3260781) (lf 91270471270436) (lf 10403045515)) (node (lf 1062944631225090188) (lf 8855355973274968883224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 8855392020763685584954) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1004417077924724784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 918841537910636588) (lf 130854635290686) (lf 114910844559503)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 1080976068808933452) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 1071984269629177960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822186296669536392) (lf 8855121781696298680336) (lf 1062940778772791334) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 1135019264605519912) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 14966423564) (lf 15101272217) (lf 15101272217)) (node (lf 8389599297) (lf 7674638242969750470664) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 91268994875406) (lf 11074084997)) (node (lf 57728185999369) (lf 7379409281792660979736) (lf 8560226103384309628990) (lf 57728185999369)) (node (lf 57729259987013) (lf 15033172014) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 116009483075620) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3473785) (lf 114360350015526) (lf 13758472331)) (node (lf 61027123585067) (lf 123155503644696) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300559) (lf 9298059838636526469184) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 1044957721042681906) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 8707610890496253411364) (lf 12013707411)) (node (lf 134152768077972) (lf 131951999451166) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 6272532570977943535624) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261708) (lf 954842291477217296) (lf 9002839863767970807850) (lf 1261708)) (node (lf 1564735) (lf 1135039055815114792) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1004410478438940684) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 1071931485487333384) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 8781397854696597929998) (lf 10134610055)) (node (lf 33538393350187) (lf 7379472332187444281368) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 122606687060006) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 1134996725959720976) (lf 97868346441776) (lf 113809185431687)) (node (lf 35737416605737) (lf 7600833264370896437278) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 1135012667536113728) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143398363182) (lf 1098994319904112696) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 954875284275494988) (lf 828752495416639524) (lf 14295408773)) (node (lf 135801968418983) (lf 837769590141796392) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 16107110512) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 114358336749576) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 1080943082922688528) (lf 8781451916583824146480) (lf 319523)) (node (lf 105565935583414) (lf 112161729380396) (lf 105565935583414) (lf 105565935583414)) (node (lf 12986944728738600517712) (lf 950357387439915022) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 91268860657676) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 765688906493804556) (lf 155655)) (node (lf 88859811084653856798556166) (lf 9298059812248247402512) (lf 1044936275599523896) (lf 88859811084653856798556166)) (node (lf 12953567408) (lf 12482723886) (lf 12953567408) (lf 12953567408)) (node (lf 1892547) (lf 1062972117538930708) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609030) (lf 3539297) (lf 96766955749396) (lf 900803498022609030)) (node (lf 97318390292621) (lf 7527136356769936703512) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7600959380553625829434) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1062972119015325738) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 13087522846) (lf 129754720993336) (lf 44533509398537)) (node (lf 105564995944592) (lf 102265185058846) (lf 105564995944592) (lf 105564995944592)) (node (lf 132506252353743) (lf 131954818023496) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194665) (lf 950373883738456132) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330428896601853558792) (lf 16107724912) (lf 792724797909237798) (lf 10330428896601853558792)) (node (lf 12416639129) (lf 918844280247222312) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 122604673794056) (lf 8120901717) (lf 8120901717)) (node (lf 8389566573) (lf 8707610875103090622472) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1089541) (lf 3506487) (lf 882782497342455820) (lf 1089541)) (node (lf 31338833174537) (lf 1008885489422041104) (lf 1098986069003108412) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 1080976068271767598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 15571083368) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3285391) (lf 11006345252) (lf 13624500363)) (node (lf 26941189349391) (lf 8855364980474223640600) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 8855446063959214129210) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1062972119417978928) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559497) (lf 1135014320024813612) (lf 130855843250256) (lf 114910844559497)) (node (lf 12416606373) (lf 9298086841542593069086) (lf 12416606373) (lf 12416606373)) (node (lf 8855446076609906966672) (lf 13691191372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856721) (lf 1071986468652433516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 711647908646338576) (lf 8781695105466144456742) (lf 1302683)) (node (lf 855786745484361882) (lf 1080977167783411752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 1004393985764278284) (lf 761931) (lf 761931)) (node (lf 8121098337) (lf 801715504489578504) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 9529950222) (lf 13221601413)) (node (lf 90068884532267570048622626) (lf 86871619387416) (lf 8781713142954398154832) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 138546787581998) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1044957720103157796) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758505101) (lf 3416479) (lf 134151559610406) (lf 13758505101)) (node (lf 61026049777679) (lf 1134990677303558168) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 918839885153534016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1098994319501459506) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981044251920580612) (lf 954870336271843392) (lf 765702100633337892) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 94566053412904) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 1080980466855444564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 8559928836122088685576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1134986279256391696) (lf 1044928579018129450) (lf 10551960965571011592206)) (node (lf 35738356211759) (lf 16912449576) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 1044957718492545036) (lf 8389402717) (lf 8389402717)) (node (lf 3375377) (lf 8707718961494147710984) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 792711603769704462) (lf 13356032135)) (node (lf 24741897609229) (lf 94568200896536) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 8855446061760190873654) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 950373881725190182) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 711647915559436422) (lf 107212584583192) (lf 107763951239216) (lf 711647915559436422)) (node (lf 62126769446957) (lf 837756396002197534) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 8265060189303468556360) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 116011630624828) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080579607) (lf 13691805772) (lf 882795691481989156) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 1135007169977434152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 950336496316022792) (lf 1777863) (lf 1777863)) (node (lf 8121147509) (lf 134149546344456) (lf 8121147509) (lf 8121147509))) (node (node (lf 1368227) (lf 819734305072136208) (lf 882802288551755824) (lf 1368227)) (node (lf 105015844192414) (lf 954857687056285740) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101313232) (lf 122605076447246) (lf 15101313232) (lf 15101313232)) (node (lf 3473695) (lf 9395732492) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 8707628891700623392780) (lf 1204357)) (node (lf 100066766635142) (lf 8855355968876922372112) (lf 8560145035292481929272) (lf 100066766635142)) (node (lf 1630403) (lf 105561169854510) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 14161362986) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3178857) (lf 747678906030800916) (lf 2885787659)) (node (lf 130303739125901) (lf 9298023787849274884120) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 109963645616186) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1004400585250062384) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750796) (lf 112163272884264) (lf 13153894460) (lf 10035389090457605750796)) (node (lf 131954281685136) (lf 9298023791147809767454) (lf 131954281685136) (lf 131954281685136)) (node (lf 132505178579145) (lf 8265069198701746569292) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194609) (lf 1098994320709419076) (lf 7584194609) (lf 7584194609))) (node (node (lf 10330573028832560988168) (lf 16912769148) (lf 7674647266661679644710) (lf 10330573028832560988168)) (node (lf 1531963) (lf 1080973869248479272) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 1044957718224109576) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245805) (lf 6789167505832317108232) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 1071933684510588940) (lf 1409392645)) (node (lf 26940786647049) (lf 9298239956233342550032) (lf 1098992666072973372) (lf 26940786647049)) (node (lf 5302198343) (lf 113257751363630) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 16376389748) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652990688889487364) (lf 3195253) (lf 129753378816036) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 8265096191712208519192) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697804) (lf 1080966173204283450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110016824881924623630630956) (lf 950360688390766642) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 936845489248256136) (lf 131954482479150) (lf 130857722298476) (lf 936845489248256136)) (node (lf 16443138213) (lf 9298113863140357341214) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 116562057658446) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 76974940848136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 711647914015047696) (lf 7231916403891613597738) (lf 10671579283)) (node (lf 1126002723126591642) (lf 116556286296104) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827019) (lf 950357387305697292) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391821) (lf 129751902421006) (lf 1105927)) (node (lf 129205167038635) (lf 900803493189976088) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135164195684672269221896) (lf 8264979114614571089974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1004396186532397094) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734477) (lf 878307490117713936) (lf 11408998442) (lf 13758734477)) (node (lf 35737416622125) (lf 900806791724859422) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 9298086860234290741312) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 950367285863284792) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268876947) (lf 12886237248) (lf 8707628904894762926116) (lf 10268876947)) (node (lf 105015777091751) (lf 112155286683688) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 14228062292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724918087124272316500) (lf 91268592222216) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86441664369572064459407374) (lf 7600833256674315042832) (lf 7231979454286396899370) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 837764096744439852) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 1098994316951322636) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 8707908112678497615880) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 855761998687207438) (lf 22541666230281)) (node (lf 59926403964941) (lf 954846689523777560) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 131953610063926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 1062972118746890278) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 927828394321764486) (lf 918841536568459288) (lf 130853695766576) (lf 927828394321764486)) (node (lf 62125695639569) (lf 86869472034846) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 112163608428616) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407344877774) (lf 127557509644348) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 1071946878650122276) (lf 10671562903)) (node (lf 1515577) (lf 954865381221548072) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 9127485448) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 6789140484234552836104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773096719422698307588) (lf 7527136352371890192400) (lf 1071953475719888944) (lf 10773096719422698307588)) (node (lf 4362592317) (lf 1080958476622889004) (lf 4362592317) (lf 4362592317)) (node (lf 942181) (lf 1044957718626762766) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 6272631652368769122316) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 7010555458514021908492) (lf 1204359)) (node (lf 1035927981061849222) (lf 8265069165716397735952) (lf 1044939574134423612) (lf 1035927981061849222)) (node (lf 55531042054213) (lf 954873077803057198) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 14966734898) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3342697) (lf 792714902304587796) (lf 9597722763)) (node (lf 130303739076749) (lf 8855337958876459368472) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 112162668904506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 122607358148656) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 131954482479144) (lf 15972810812) (lf 97316511015053)) (node (lf 11289920813158002606098) (lf 9298059819944828796958) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178579089) (lf 116561923440716) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 1062972121565462608) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007049) (lf 7379382255796850196496) (lf 855775192826740774) (lf 119309428007049)) (node (lf 67624059232299) (lf 927853678659469352) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272277) (lf 1098994316682887176) (lf 15101272277) (lf 15101272277)) (node (lf 139105000128748) (lf 8560054936911655288840) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8707908114877520871436) (lf 4630683653)) (node (lf 57727112224777) (lf 138548129792016) (lf 1071986461069115452) (lf 57727112224777)) (node (lf 15503843527) (lf 14227767342) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 950356289404665892) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 101166210285606) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 116558433779736) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 12483231802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 950367285460631602) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422740499) (lf 1597486) (lf 6789149506826970382372) (lf 3422740499)) (node (lf 16443187349) (lf 9298167906335885885470) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 131955220676686) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 630578718649188360) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627467) (lf 864770297587630096) (lf 9002803834970951778346) (lf 12550627467)) (node (lf 1423172670715281452) (lf 123153356161064) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056403) (lf 122604942229516) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 882780298319200264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 738668408241160206) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 1080947480969150488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1004400584578973734) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 1080971122617221136) (lf 127554758180906) (lf 43432789811215)) (node (lf 62125695688745) (lf 1080950779504033822) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523155985) (lf 116561118134336) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503521126143666995278) (lf 1062965522885083192) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1253525) (lf 1080973874818842696) (lf 7674638258362913259556) (lf 1253525)) (node (lf 135802102669479) (lf 131948911902760) (lf 135802102669479) (lf 135802102669479)) (node (lf 778329) (lf 1135030259722158176) (lf 778329) (lf 778329)) (node (lf 16980549861) (lf 101164197019656) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552459918) (lf 837748699420803088) (lf 8707908131370195288106) (lf 999903581552459918)) (node (lf 106115691405471) (lf 900814491527741484) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843423) (lf 1004392886386851854) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 639588116927201292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 1062927584633257998) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 7379517368183718068248) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 7379562422871689527354) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582820) (lf 1004399485335765034) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 26939175854093) (lf 1134996726496591896) (lf 104465550524466) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 8264961087021922041886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 113263120072776) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 130856044576828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 8707908128071660404772) (lf 12282159251)) (node (lf 31339772715033) (lf 1135009369000722472) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 1004393985495842824) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 8707601867903835865096) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348923200854310916) (lf 9298023783451228373008) (lf 8781587024572645507120) (lf 10773348923200854310916)) (node (lf 35738222010417) (lf 837769590141796398) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 7010501415318493364236) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 747674507984289804) (lf 90117)) (node (lf 30239724216359) (lf 8265042144118633463824) (lf 7231979458684443410482) (lf 30239724216359)) (node (lf 106115624272048) (lf 864793387331960878) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876131) (lf 1004410478975811604) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 9003074035555431710734) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 7379535382582227583000) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 9298023806540972556346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1004417077522071594) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 1080953531370700830) (lf 107764488110136) (lf 26939175837705)) (node (lf 132504104607917) (lf 7379535385880762466334) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858316945) (lf 123158724870216) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211025) (lf 1062972120357503038) (lf 7584211025) (lf 7584211025))) (node (node (lf 1253401) (lf 15033983072) (lf 7674611237864660615206) (lf 1253401)) (node (lf 66524816023577) (lf 105561169854504) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 950360685572194312) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 747672308961034248) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3359031) (lf 828739301277106188) (lf 1597579)) (node (lf 31339370061863) (lf 9298113855443775946768) (lf 1044942872669356092) (lf 31339370061863)) (node (lf 117111747322053) (lf 13422362670) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 14966833214) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3309933) (lf 93469494558756) (lf 11476787339)) (node (lf 1062946280693858444) (lf 918817894920978456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 954865383637680186) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1044951123838697520) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 1080971124496269356) (lf 127556503011396) (lf 97316510998665)) (node (lf 12550824083) (lf 112160789856286) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 9298239989218691383372) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 1099005866588143720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878684850651272) (lf 684626316250775568) (lf 1071947978161750054) (lf 972878684850651272)) (node (lf 138001528610987) (lf 13690830888) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 950349690724188172) (lf 14564270233) (lf 14564270233)) (node (lf 8389533793) (lf 8560081958509419560968) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 93468018163726) (lf 13221568645)) (node (lf 1400875) (lf 8855148807692109463576) (lf 8707908142365311565886) (lf 1400875)) (node (lf 40136939708425) (lf 131949449314350) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 122606552842276) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 3539321) (lf 127554489745446) (lf 9731940485)) (node (lf 61026049810447) (lf 1080947481506611224) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 109964048269376) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 1062965522482430002) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 13087752250) (lf 8781397866791225835556) (lf 12013723795)) (node (lf 134152365310100) (lf 1134993975838441502) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632900) (lf 1008922872817385556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 6493893499862860808200) (lf 16846332147) (lf 16846332147))) (node (node (lf 10335977612) (lf 1008885487810969616) (lf 855777391849996330) (lf 10335977612)) (node (lf 35738356244535) (lf 16107044904) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021966727823514) (lf 950373879980359692) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3260685) (lf 1098953083654209544) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 765690006005432334) (lf 11208351879)) (node (lf 26941055131661) (lf 7600833261072361553944) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 109963377180726) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 1004407181648838694) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 101166881374256) (lf 113810124972175)) (node (lf 26941055115281) (lf 7822194193255813709854) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 12885884992) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090831) (lf 1099000916973879352) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1745045) (lf 1080976073842098252) (lf 8560118002699601379364) (lf 1745045)) (node (lf 135802505322663) (lf 864791188308672552) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 138554572243056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 127552476479496) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 79172890640400) (lf 828759092486406192) (lf 352291)) (node (lf 864796144299327646) (lf 7822347323339725979692) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709958062288) (lf 1004400582968360974) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 93467883945996) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 7010528436916257636364) (lf 155659)) (node (lf 88859811120682653817520134) (lf 109960827043856) (lf 1062950674377441336) (lf 88859811120682653817520134)) (node (lf 12953518256) (lf 927847081589604398) (lf 12953518256) (lf 12953518256)) (node (lf 1892515) (lf 14161313828) (lf 1892515) (lf 1892515))) (node (node (lf 900803498022609028) (lf 3162467) (lf 9932603412) (lf 900803498022609028)) (node (lf 130304007577771) (lf 7600923333064909127704) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 8855337977568157040698) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266859) (lf 1071979318270083114) (lf 8255266859) (lf 8255266859))) (node (node (lf 10035244958226898321416) (lf 102265520603176) (lf 130854232637496) (lf 10035244958226898321416)) (node (lf 131954281685164) (lf 7527136360068471586846) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085573265) (lf 1135017065582624840) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 1044951125180874820) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573011789929414664) (lf 138551552344184) (lf 8560081975002093977638) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 927851479636181032) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1004407179635572744) (lf 5973385241) (lf 5973385241)) (node (lf 8389566525) (lf 8781397851398063046664) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 872488965) (lf 3178813) (lf 936825693676208140) (lf 872488965)) (node (lf 57728185999399) (lf 9298167898639304491024) (lf 1044949469739221052) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 13690830894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 15839420524) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 104464611000356) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 927825094175735832) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 1008908579166224442) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1071979318672736304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 792713258540826760) (lf 11544059948) (lf 129757942218856) (lf 792713258540826760)) (node (lf 12416606357) (lf 113260301500446) (lf 12416606357) (lf 12416606357)) (node (lf 8855446076609906933904) (lf 138552156323916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 1099008065611399276) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 6789194546121779052586) (lf 1269907)) (node (lf 1126004372998078634) (lf 1135020364117164072) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 1004396184787566604) (lf 761883) (lf 761883)) (node (lf 8121098305) (lf 7010564463514253410312) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 107761669537806) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 83565971046424) (lf 8781713156148537688168) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 983086) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1062965521542905892) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552868493) (lf 3383707) (lf 96768432144426) (lf 112711552868493)) (node (lf 61027123585039) (lf 10201530392) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 9298077853035035983936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 116010825252920) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1243039678052057092) (lf 1080971125838446656) (lf 7010528450110397169700) (lf 1243039678052057092)) (node (lf 34638307680295) (lf 11543085096) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 9298239993616737894484) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 8781289765007005958152) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 9664004112) (lf 1062942977796046890) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 927836086473179180) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 1062965519932293132) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 8781505937789120135176) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 9002803819577788989454) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 900803493190025240) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 1008906380142968886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 1004417077253636134) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600770206283894702214) (lf 107212584632344) (lf 114361021104176) (lf 7600770206283894702214)) (node (lf 62125695672337) (lf 864777994169073694) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 8855355999663247949896) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796814) (lf 122608700391484) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 936838887815741476) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 12214255656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 1004379691844468744) (lf 2023641) (lf 2023641)) (node (lf 8121147497) (lf 6125057697579801018376) (lf 8121147497) (lf 8121147497))) (node (node (lf 1400995) (lf 9297978747454954586128) (lf 936845484885508144) (lf 1400995)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 1004407180038225934) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178789) (lf 107761535320076) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 8781415867995595816972) (lf 1335429)) (node (lf 126456052375714) (lf 918813496874467344) (lf 8707908139066776682552) (lf 126456052375714)) (node (lf 1663171) (lf 1135012667535654958) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 14966669354) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3211625) (lf 6494019607249497178132) (lf 2885804043)) (node (lf 97318390243469) (lf 105563317338136) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 8855355991966666555450) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 950360688256548912) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750792) (lf 116561319460904) (lf 13959299132) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 105563719991326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912724066449) (lf 8855365009061525962828) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722499121) (lf 1099000917779185732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 16913031292) (lf 828753594928267302) (lf 10330573028832560971784)) (node (lf 34638710399027) (lf 109959216431144) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 1062965519663857672) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128748) (lf 765686707470549000) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2483134469) (lf 3326269) (lf 1098955282677465100) (lf 2483134469)) (node (lf 57727649128485) (lf 131951059927056) (lf 1062977062656868412) (lf 57727649128485)) (node (lf 13893181639) (lf 1135020364117164078) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1004393987374891044) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797105876965343236) (lf 3228021) (lf 93469628776486) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 8855392002071987912728) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 9298239979323086733370) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 1004403883919212594) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936845489248239752) (lf 138549404860462) (lf 134156257230956) (lf 936845489248239752)) (node (lf 16443138197) (lf 116558836432926) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 8855446074954330406990) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 6272523563778688778248) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579275) (lf 9297870661063897497616) (lf 7674638261661448142890) (lf 10671579275)) (node (lf 35738222026797) (lf 1135023662652096552) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056415) (lf 950360685840629772) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 8707691939896383438856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 130851414065166) (lf 1006706695)) (node (lf 837764100167843978) (lf 918817891967893528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877768) (lf 837769594302578742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 950356289538883622) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 900827137522073616) (lf 104465013653546) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 918821190502776862) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 113262583201856) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 1004417078461595704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220755) (lf 13087801408) (lf 8781415881189735350308) (lf 1220755)) (node (lf 105015777091735) (lf 113254932529192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109332) (lf 138552693194836) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936101522781798484) (lf 93467615510536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 105014031999119) (lf 8855211853688846254096) (lf 7674701312056231444522) (lf 105014031999119)) (node (lf 34638576082975) (lf 102266124582956) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 1099000914021089292) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 8781695088973470040072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 882783596854083598) (lf 40133852274697)) (node (lf 33538393350181) (lf 10200924184) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 1135007169977974838) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 1071979318001647654) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 954870333587488792) (lf 134152230699056) (lf 927828394254614662)) (node (lf 62126769446929) (lf 1134993975837835294) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 8265069196502723313736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 127558314950716) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 1098968476816998436) (lf 10268893319)) (node (lf 35737953558569) (lf 1008908577555300392) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 14966390792) (lf 1728663) (lf 1728663)) (node (lf 8121032761) (lf 738665109706276872) (lf 8121032761) (lf 8121032761))) (node (node (lf 10773348923201055662114) (lf 7600923328666862616592) (lf 1098975073886765104) (lf 10773348923201055662114)) (node (lf 35738356228145) (lf 131952938975276) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 1062965520066510862) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 6493992581253686394892) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 7231916387398939181068) (lf 1335431)) (node (lf 26940786663461) (lf 8855364976076177129488) (lf 1062953972912341052) (lf 26940786663461)) (node (lf 46734143692805) (lf 1008916274136809518) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876069) (lf 14161477688) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3178861) (lf 8707655917696434176020) (lf 10403029131)) (node (lf 792728653582860428) (lf 900803496411463704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 8855364999165921312826) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 1004407182319927344) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 13087211560) (lf 16375513148) (lf 114908697059469)) (node (lf 11289920815357025861650) (lf 109961766567966) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 8855446073854818779212) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 1071979320820219984) (lf 7583965233) (lf 7583965233))) (node (node (lf 828746454143238280) (lf 7526956208386795044880) (lf 882796790993616934) (lf 828746454143238280)) (node (lf 34638576115755) (lf 1008918473160097832) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 1099000913752653832) (lf 14564368585) (lf 14564368585)) (node (lf 16980541676) (lf 8707628889501600137224) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 9003074034455920082956) (lf 4630814725)) (node (lf 31339370061833) (lf 711652306692849688) (lf 1099008059235991612) (lf 31339370061833)) (node (lf 13893165191) (lf 1080987063388209198) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1004399484933111844) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940491) (lf 3375481) (lf 11140562982) (lf 9731940491)) (node (lf 25841409253391) (lf 8855446045267516456984) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 138550948364346) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 1004410480989077554) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422773267) (lf 1008913531129298998) (lf 747687702123823140) (lf 3422773267)) (node (lf 16443023509) (lf 123155906297886) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 1135020364117508174) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 8559919828922833928200) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094669) (lf 900799095143464976) (lf 828755793951522858) (lf 10403094669)) (node (lf 11658900736126696767532) (lf 1135030259721961512) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1728667) (lf 950363984375562252) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 936823494652952584) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 8707601871202370748430) (lf 10134560903)) (node (lf 1053944578863022218) (lf 83570937102360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 864791192066850870) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 950360687585460262) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 79172890550288) (lf 129753781469226) (lf 43433863553039)) (node (lf 35737416622097) (lf 86869471985694) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 123158187999296) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995246) (lf 1062972119954849848) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14295441557) (lf 109964249989192) (lf 8560081973902582349860) (lf 14295441557)) (node (lf 105015642841255) (lf 8053440552) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 15033368672) (lf 729159) (lf 729159)) (node (lf 16980549845) (lf 9127297032) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552427150) (lf 864770297587679248) (lf 9003056036550084984874) (lf 999903581552427150)) (node (lf 106115691372703) (lf 109962706092076) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 1004393985898496014) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 6272559594774731063308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110510650499207) (lf 3473755) (lf 1071934784022216718) (lf 110510650499207)) (node (lf 59927477755949) (lf 7527091320773662916632) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 7527136375461634375738) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 1004403883382341674) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 1135014318682636312) (lf 127555295051826) (lf 44531361898509)) (node (lf 91882494649641645491191824) (lf 819742001653530654) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 8855392028460266979400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946225) (lf 130856849883196) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546503) (lf 123156242038880) (lf 8781695104366632828964) (lf 10671546503)) (node (lf 66524279136297) (lf 12482723880) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 1004396184519131144) (lf 2023623) (lf 2023623)) (node (lf 16980599027) (lf 8781388844198808289288) (lf 16980599027) (lf 16980599027))) (node (node (lf 11611185285) (lf 105562780467216) (lf 8707908134668730171440) (lf 11611185285)) (node (lf 4362575929) (lf 864791188308672558) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 8560027917512914272268) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 6494019602851450667020) (lf 155653)) (node (lf 88858040197222780681601030) (lf 8855337954478412857360) (lf 8560145031993947045938) (lf 88858040197222780681601030)) (node (lf 106115624272048) (lf 927843783054671918) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925351) (lf 1004417076045676564) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3473761) (lf 91269397528596) (lf 900799099506311300)) (node (lf 59927477723149) (lf 837753101628162072) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 105565599039546) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1044957720505810986) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 1080971123556745246) (lf 114361557975096) (lf 44531361882121)) (node (lf 132503030833297) (lf 8264979101420431556638) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 1080973869785677896) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210993) (lf 1071979319612260414) (lf 7584210993) (lf 7584210993))) (node (node (lf 13745439023113) (lf 131954482544752) (lf 8707628905994274553894) (lf 13745439023113)) (node (lf 66524279021593) (lf 1135012667535654952) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 1004403881100640264) (lf 6510288981) (lf 6510288981)) (node (lf 1135045111048913082) (lf 7010510420318724866056) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1597587) (lf 3408183) (lf 8707691942095406694412) (lf 1597587)) (node (lf 26940786663433) (lf 116557896908816) (lf 1062957271447273532) (lf 26940786663433)) (node (lf 117111478853765) (lf 927853678659469358) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 14966980688) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3342701) (lf 96768029491236) (lf 13624270987)) (node (lf 26941189349415) (lf 9298077831044803428376) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 9298113878533520130106) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 1044957720908464176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697043081) (lf 94568939716652) (lf 129755526299716) (lf 114908697043081)) (node (lf 16308986035) (lf 8855364983772758523934) (lf 16308986035) (lf 16308986035)) (node (lf 8265082710607389065360) (lf 131955086458956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074417) (lf 1099005867393450088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 9297843639466133225488) (lf 1098969576328626214) (lf 1269787)) (node (lf 102816351084699) (lf 954876376337989672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627771322520) (lf 1004392886252634124) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8389533761) (lf 8707655911099364409352) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 96766553096206) (lf 10000375941)) (node (lf 32438747504683) (lf 711652312061558808) (lf 8707908152260916215888) (lf 32438747504683)) (node (lf 57729259986953) (lf 1135039055815114798) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1004407181514620964) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3187075) (lf 129753513033766) (lf 95117487743109)) (node (lf 34637770711055) (lf 9298239960631389061144) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 7600977398250670227520) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 1071972721737187378) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 6494019616045590200356) (lf 7748434236364146507923)) (node (lf 134152767963284) (lf 10604183582) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762089264516544363790356) (lf 9298167936022699835476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 639585917903945736) (lf 16443662515) (lf 16443662515))) (node (node (lf 1212556) (lf 1080943082922639376) (lf 882798990016872490) (lf 1212556)) (node (lf 35738356244527) (lf 138546787581992) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 1004417075508805644) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7231979435594699227144) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 7010528438015769264142) (lf 13355835527)) (node (lf 59926672416811) (lf 7822194189957278826520) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013001) (lf 9298077847537477845046) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 950367284655325222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 10939924496) (lf 11811651632) (lf 113810124955787)) (node (lf 62125695672361) (lf 774706005379743774) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 138551351017536) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 116011227922492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 112163273244748) (lf 8707691955289546227748) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 918834384642424872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 16912449656) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 129751499767816) (lf 16577781943) (lf 16577781943))) (node (node (lf 417827) (lf 1134986279256440848) (lf 8707691961886615994416) (lf 417827)) (node (lf 105565935583390) (lf 927836089292013612) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062288) (lf 1004403881503293454) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408159) (lf 96766418878476) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 7231889365801174908940) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7600977371862391160848) (lf 1071957873766400056) (lf 88859811120685952352403462)) (node (lf 565315) (lf 954868679756480558) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 14966620196) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3228003) (lf 127553281785876) (lf 1138699)) (node (lf 95119232770189) (lf 7822284261949826400280) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 900822188109135930) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 1099000916034355242) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389073414974177288) (lf 107214866432040) (lf 134152767569976) (lf 10035389073414974177288)) (node (lf 131953275011216) (lf 7600923336363444011038) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178595473) (lf 13422755912) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 1062965523690389572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988180) (lf 1335416) (lf 9002803832771928522790) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 954873077803057192) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 950367282642059272) (lf 6510288969) (lf 6510288969)) (node (lf 8389500989) (lf 9002758780282980319240) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2483101701) (lf 3244349) (lf 1044912086343712780) (lf 2483101701)) (node (lf 57727112241161) (lf 123154966773776) (lf 1062963868517138492) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 954876376337989678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 15839518828) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3482023) (lf 114360215797796) (lf 1155085)) (node (lf 34637904994343) (lf 9298086838244058185752) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697860) (lf 9298167921729048674362) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792233005) (lf 1098994319367241776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638247921714299016) (lf 13087637548) (lf 130857453863016) (lf 7674638247921714299016)) (node (lf 16443187379) (lf 8855392005370522796062) (lf 16443187379) (lf 16443187379)) (node (lf 8855446076609772716176) (lf 8855392031758801862734) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 1099008066416705644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 7379409277394614468624) (lf 792726996932493354) (lf 1269899)) (node (lf 1126004372998078618) (lf 13825065000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 950356287794053132) (lf 614427) (lf 614427)) (node (lf 8120967233) (lf 828737102253850632) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 114358739402766) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 819738698689347608) (lf 9003074085033454960744) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 16912449582) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1062972118612672548) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 107212047712272) (lf 97867943788586) (lf 11610988677)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 112163071557696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 122607895019576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1243039678253408260) (lf 107215269593152) (lf 7674611236765148987428) (lf 1243039678253408260)) (node (lf 93696104730989123407757334) (lf 105557411610664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 666607515668217864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399822) (lf 774698303832293392) (lf 1071950177185005610) (lf 10551960982613777399822)) (node (lf 35738356146207) (lf 11543101484) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 1062972117002059788) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 8560172030501967134728) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3539285) (lf 801718803024461838) (lf 1122313)) (node (lf 33538124898317) (lf 918817891967942680) (lf 33538124898317) (lf 33538124898317)) (node (lf 7969930299079227113608) (lf 9298167919530025418806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 1044957720237375526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927820697673220230) (lf 878307490654584856) (lf 127555160834096) (lf 927820697673220230)) (node (lf 35737416572945) (lf 1008893184392413214) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 918844283200045128) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268750) (lf 116012436029500) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 3691241495) (lf 1080977173353726030) (lf 1044925280483246116) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 864793387331960872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 1004380791356112904) (lf 1777815) (lf 1777815)) (node (lf 8121131113) (lf 6272631650169745866760) (lf 8121131113) (lf 8121131113))) (node (node (lf 1466531) (lf 100065222246416) (lf 1044931877553012784) (lf 1466531)) (node (lf 35738356260921) (lf 8855446056262632734764) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 1004410478573158414) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 127552744914956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 6789194529629104635916) (lf 1597573)) (node (lf 126455045701766) (lf 9298077826646756917264) (lf 882809985133166652) (lf 126455045701766)) (node (lf 1613893) (lf 12885426222) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 14161412144) (lf 1990819) (lf 1990819))) (node (node (lf 2885902347) (lf 3260777) (lf 765693304540315668) (lf 2885902347)) (node (lf 130304007577765) (lf 7822320290746845429784) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 918836586618650682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1004403883784994864) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605734408) (lf 123158389325864) (lf 15570108476) (lf 10035389090457605734408)) (node (lf 11289668611578869858322) (lf 8855337962174994251806) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353741) (lf 9298086866831360507980) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 1044957723055947856) (lf 7584161873) (lf 7584161873))) (node (node (lf 101715094462601) (lf 684626310882066448) (lf 8560118003799113007142) (lf 101715094462601)) (node (lf 34638710399019) (lf 1135017065582231592) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 1062972116733624328) (lf 5973286937) (lf 5973286937)) (node (lf 16980590836) (lf 7010528434717234380808) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8707718963693170966540) (lf 4630618117)) (node (lf 31338833158153) (lf 1134986279257047056) (lf 1071984262045827132) (lf 31338833158153)) (node (lf 15503794375) (lf 13825065006) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 950352990869733412) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483274) (lf 3277173) (lf 96768163708966) (lf 9887797121270329483274)) (node (lf 61027123601455) (lf 954846691940007960) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 131953878499386) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 116010422599730) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 138551552344110) (lf 6272640672762163413028) (lf 1204243)) (node (lf 12416491669) (lf 8855446048566051340318) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 6493884492663606050824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550660251) (lf 86871082516496) (lf 8560081977201117233194) (lf 12550660251)) (node (lf 68723839311931) (lf 14227767336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826971) (lf 1004403881369075724) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 9002839845076273135624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 134149948997646) (lf 2617319431)) (node (lf 1053944578930204834) (lf 927825091356852248) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485861384) (lf 9297996782744185028662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1004399485067329574) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 918841536031588368) (lf 107763548586026) (lf 1171471)) (node (lf 35737416622121) (lf 927828389891735582) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 954868682172563520) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007367613317292) (lf 1044951124375568440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295408787) (lf 918844288233209928) (lf 792723698397610020) (lf 14295408787)) (node (lf 135802505339063) (lf 116553870065704) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 9298240000213807661152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250566740) (lf 96766150443016) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 999886538786652302) (lf 774698308798349328) (lf 8560145027595900534826) (lf 999886538786652302)) (node (lf 34638307647519) (lf 105564659515436) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 14966439950) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 9003056017858387312648) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 936826793187835918) (lf 40134926016521)) (node (lf 26941055082509) (lf 6863008534118911098904) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 12214796342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 1098994318696153126) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 1008913529116033048) (lf 101167015591986) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 10603577374) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 8855365006862502707272) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 129756532932668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 116561319755860) (lf 8560145024297365651492) (lf 12282175639)) (node (lf 35737953558553) (lf 1080966172666970152) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 113643491687329514818043960) (lf 7010501413119470108680) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274378863047984037892) (lf 8855301925681393827856) (lf 8560226095687728234544) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 11543707692) (lf 4362592313) (lf 4362592313)) (node (lf 942183) (lf 1062972117136277518) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 6789140486433576091660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 8560081960708442816524) (lf 1597575)) (node (lf 31338833174565) (lf 927820696129224720) (lf 1071961172301299772) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1080973869248479278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 14966784056) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3195245) (lf 855765297222090772) (lf 11476770955)) (node (lf 1062946280693907620) (lf 9298059816646293913624) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 9298086856935755857978) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 950367285326413872) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015049) (lf 138549404860456) (lf 127556100358206) (lf 97316511015049)) (node (lf 12550856883) (lf 8855355976573503766558) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 9298167931624653324364) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107241) (lf 1062977069569114216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972861642219094152) (lf 7600743184681767469072) (lf 936839987327369254) (lf 972861642219094152)) (node (lf 105015911276715) (lf 1080976068271767592) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 1004380791624548364) (lf 14564368537) (lf 14564368537)) (node (lf 8389599345) (lf 8781415865796572561416) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 666610814203101198) (lf 9463472261)) (node (lf 57728186064937) (lf 6346391613663047041048) (lf 7674728344649111994430) (lf 57728186064937)) (node (lf 1646665) (lf 123153356161070) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1004400584444756004) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3408249) (lf 104464745218086) (lf 95117487743115)) (node (lf 61026049810471) (lf 1008889887468552216) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 7527172407557188288576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 950373882530496562) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 13087719478) (lf 7010510435711887654948) (lf 10134659219)) (node (lf 101167016476820) (lf 1080950780041494558) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327672045637) (lf 13825409102) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 78074452492296) (lf 1990771) (lf 1990771))) (node (node (lf 10335977612) (lf 918813493921382416) (lf 8560118005998136262698) (lf 10335977612)) (node (lf 1423205656064114732) (lf 15033172008) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056395) (lf 1004407179904008204) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 1044909887320457224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 747675607495917582) (lf 11208302727)) (node (lf 1417261) (lf 1134990677302902808) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7527172402059630149686) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1004403883113906214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 79172890812432) (lf 130853293113386) (lf 43433863667727)) (node (lf 62126769446959) (lf 1134993975837786142) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 1080969471739166784) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 1071972722139840568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 1135017070347386952) (lf 8707655926492527198244) (lf 14295441557)) (node (lf 105015642841239) (lf 138546786975784) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 138553498501216) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 104462731952136) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 900799095143514128) (lf 9003074050948594499626) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 7600977387255553949740) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 1004396184921784334) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 6493920523659648335884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 1098956382189092878) (lf 110510650499205)) (node (lf 59926672416781) (lf 819738703118647320) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 7600923351756606799930) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 122606955495466) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854089) (lf 13087473688) (lf 129754318340146) (lf 26939175854089)) (node (lf 91882494649641645491159056) (lf 9297978755151535980574) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858317001) (lf 954873080219074632) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211049) (lf 134154579509308) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282224791) (lf 123158389522528) (lf 9003074047650059616292) (lf 12282224791)) (node (lf 66524279136281) (lf 918839882200645672) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1004399483054063624) (lf 1630359) (lf 1630359)) (node (lf 16980599019) (lf 6272640657369000624136) (lf 16980599019) (lf 16980599019))) (node (node (lf 15369347237) (lf 7527172381168909221904) (lf 8781695110963702595632) (lf 15369347237)) (node (lf 4362575921) (lf 954863182198259758) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 1004399483859370004) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 8707601870102859120652) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 6789167508031340363788) (lf 90119)) (node (lf 88859811120685952419553314) (lf 900799098364952592) (lf 882806686598266936) (lf 88859811120685952419553314)) (node (lf 12953567416) (lf 1135009369000722478) (lf 12953567416) (lf 12953567416)) (node (lf 1990887) (lf 1044957719029415956) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3514795) (lf 93468420816916) (lf 900803497552822404)) (node (lf 97318390292645) (lf 102264782405656) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 7527172404258653405242) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1062965521945559082) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398541) (lf 107212987891742) (lf 127555697705016) (lf 44533509398541)) (node (lf 132504104607889) (lf 9297996769550045495326) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 9298239987019668127816) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 1099000917376532542) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 1135039060579942512) (lf 6567833615037838524454) (lf 31337759285257)) (node (lf 12953526455) (lf 12885426216) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 116007604027400) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 8560036922513145774088) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 855760899175579660) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 8855446040869469945872) (lf 1071964470836232252) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 1008918473160097838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 15570985064) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3162479) (lf 101166076067876) (lf 11476885643)) (node (lf 34637904994347) (lf 112160387203096) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1062965522348212272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114910844559501) (lf 107213927415852) (lf 129756331606096) (lf 114910844559501)) (node (lf 8929061901273685835922) (lf 927828392710619166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855378520966094717072) (lf 1135019264605880396) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 1071986467847127148) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 83572547584016) (lf 8560145025396877279270) (lf 3959676955)) (node (lf 138001260109995) (lf 1008919572671741992) (lf 138001260109995) (lf 138001260109995)) (node (lf 778333) (lf 950350790235832332) (lf 778333) (lf 778333)) (node (lf 8389402689) (lf 9002803816279254106120) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 97866064740366) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9297870665461944008728) (lf 8781695128555888640080) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 16107044910) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 950373881590972452) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611021453) (lf 3219847) (lf 130853024677926) (lf 11611021453)) (node (lf 61027123585063) (lf 131951596797976) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 8855355995265201438784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 1071979318806954034) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 918841539252813888) (lf 6789167521225479897124) (lf 1220629)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 7010402333927667777544) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 79172890591248) (lf 936842186350624810) (lf 1302559)) (node (lf 35738356244511) (lf 983080) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1044951121422778380) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8560145008904202862600) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 8707628892800135020558) (lf 11208417415)) (node (lf 33538124898341) (lf 774702706844860440) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 954863184614424630) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1004410480183771174) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 13087408144) (lf 104465416306736) (lf 113810124955783)) (node (lf 35737416605713) (lf 94568603549726) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 7600977402648716738632) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 122608297689148) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 855774093315112996) (lf 1237015)) (node (lf 9076653869361651925158) (lf 100063611633704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 116010825539640) (lf 1827033) (lf 1827033)) (node (lf 135805928259766) (lf 130851011411976) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 9664053264) (lf 855780690384879664) (lf 1351843)) (node (lf 105565935550622) (lf 113261241024556) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101313240) (lf 116008006680590) (lf 15101313240) (lf 15101313240)) (node (lf 3440927) (lf 101164465455116) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 8560054939110678544396) (lf 1138821)) (node (lf 127005875298439) (lf 8265060158517142978576) (lf 1098979471933276216) (lf 127005875298439)) (node (lf 1614019) (lf 1080969471201902638) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 14966636582) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3342691) (lf 129752305074196) (lf 1006739467)) (node (lf 130303739125925) (lf 864774699392434200) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 9298059835337991585850) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 950357389721616432) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429028706310520840) (lf 109964249595944) (lf 12751192124) (lf 82209907429028706310520840)) (node (lf 1080969475564863632) (lf 7822284265248361283614) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556937) (lf 138551887888456) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 1062972120760156228) (lf 7584194641) (lf 7584194641))) (node (node (lf 84628054252196339615170568) (lf 1597560) (lf 801731997163995174) (lf 84628054252196339615170568)) (node (lf 105565532897432) (lf 1008916274136809512) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120967257) (lf 1004417075240370184) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 6494019600652427411464) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 1062926485121630220) (lf 4630585349)) (node (lf 31339370061861) (lf 1080943083460100112) (lf 1071971067906097212) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 1080977167783411758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 15973736558) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3178869) (lf 127554355527716) (lf 42334217707533)) (node (lf 26941189316623) (lf 113259898847256) (lf 26941189316623) (lf 26941189316623)) (node (lf 936861435992506508) (lf 123157785346106) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110016824881924623630630988) (lf 1099000916437008432) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 936845489248256140) (lf 107215269134382) (lf 134155988795496) (lf 936845489248256140)) (node (lf 12013838485) (lf 954849990474891294) (lf 12013838485) (lf 12013838485)) (node (lf 1728595) (lf 954876378753957966) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 1099009165928333422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1532059) (lf 8855148803294062952464) (lf 7010555475006696325162) (lf 1532059)) (node (lf 1126004372998013082) (lf 1080980466318344232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 1004399483322499084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7584096321) (lf 7231952413996934955016) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 127552879132686) (lf 13221798021)) (node (lf 102815948431499) (lf 864774695634141208) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1071979317867429924) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472325) (lf 107212047761424) (lf 101166478721066) (lf 13758472325)) (node (lf 26941189365801) (lf 86864505929758) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092016033906830) (lf 7822347334334842257472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1004407182856798264) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876947) (lf 1135014321366990912) (lf 8560054952304818077732) (lf 10268876947)) (node (lf 101717107957927) (lf 109955994992680) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 1135023662652391508) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936103172250681444) (lf 90169080578056) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10551960982613777367054) (lf 7379472327789397770256) (lf 1098971775351881770) (lf 10551960982613777367054)) (node (lf 34638576148527) (lf 100067101294636) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369933) (lf 1071979316256817164) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 8707745983091911983112) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 828740400788733966) (lf 40133315338247)) (node (lf 59927477723179) (lf 927825091356901400) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 123157516910646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 1062965521677123622) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 927828394321764490) (lf 900827138058944536) (lf 129754184122416) (lf 927828394321764490)) (node (lf 62126769446953) (lf 1080950779504082974) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 9298077857433082495048) (lf 53331750395921) (lf 53331750395921)) (node (lf 131957436235982) (lf 122609505796156) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10268893331) (lf 13826023502) (lf 1062939679261163556) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 900822184887795752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1004384089891045384) (lf 1728711) (lf 1728711)) (node (lf 8121131065) (lf 6493992579054663139336) (lf 8121131065) (lf 8121131065))) (node (node (lf 1351717) (lf 102264245534736) (lf 1062946276330930224) (lf 1351717)) (node (lf 35738356260913) (lf 123156845821996) (lf 35738356260913) (lf 35738356260913)) (node (lf 876645) (lf 1004417075643023374) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 129751768203276) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 792710504258076684) (lf 1138823)) (node (lf 1035927981061849222) (lf 112159850332176) (lf 936853181466918972) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 927851479636181038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 14966718512) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3309929) (lf 8707628896098669903892) (lf 5033517067)) (node (lf 130304007577741) (lf 8265042148516679974936) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 9298077849736501100602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 116010288382000) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 131952334995496) (lf 15838576700) (lf 79724190736521)) (node (lf 11289920815357227327522) (lf 900806794946347038) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085556881) (lf 113263388508236) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584161841) (lf 1062965524495695952) (lf 7584161841) (lf 7584161841))) (node (node (lf 101715094446217) (lf 6346364587667236257808) (lf 8707691956389057855526) (lf 101715094446217)) (node (lf 33539064487979) (lf 13422362664) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 1071979315988381704) (lf 8120901657) (lf 8120901657)) (node (lf 16980590828) (lf 7231889363602151653384) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781505939988143390732) (lf 2483200005)) (node (lf 57728185999397) (lf 9664659472) (lf 1099005860212703292) (lf 57728185999397)) (node (lf 13490512007) (lf 116556286296110) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1004396186398179364) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 3309941) (lf 97867675353126) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 9298113859841822457880) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1135009369001230394) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 1004407182454145074) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 1335342) (lf 6494001601647080685604) (lf 3422724115)) (node (lf 16443187365) (lf 1008893186003435550) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 1080977168320561230) (lf 1990867) (lf 1990867)) (node (lf 1085498367919390896) (lf 6789032397843495747592) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550627475) (lf 79167924535312) (lf 8707655929791062081578) (lf 12550627475)) (node (lf 68723570860077) (lf 1080987063388209192) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 116007872462860) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 855758700152324104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 6272631653468280750094) (lf 2617368583)) (node (lf 1053936882281627786) (lf 954846689523728408) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 102266795671606) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 950357389050527782) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 1008913528579162128) (lf 114360618450986) (lf 25840603766799)) (node (lf 26941189333009) (lf 954849988058611742) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843434573) (lf 9298113881832055013440) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 1044957721445335096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268876933) (lf 954873085252239432) (lf 7010555471708161441828) (lf 10268876933)) (node (lf 101717107859607) (lf 123151745138728) (lf 101717107859607) (lf 101717107859607)) (node (lf 729171) (lf 131956428636256) (lf 729171) (lf 729171)) (node (lf 16980549875) (lf 97865662087176) (lf 16980549875) (lf 16980549875))) (node (node (lf 999903581552459926) (lf 94567664025616) (lf 8707718980185845383210) (lf 999903581552459926)) (node (lf 106115691405495) (lf 8855337969871575646252) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 950349690858405902) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 1044913185855340558) (lf 40134926082057)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1099000915765919782) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9346855575561) (lf 1080971123154092056) (lf 11945869362) (lf 9346855575561)) (node (lf 91882494649641645491191848) (lf 7084369466302363254814) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843385361) (lf 927851482454802504) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211053) (lf 129757338239036) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546515) (lf 14228676692) (lf 8707718976887310499876) (lf 10671546515)) (node (lf 66524816023607) (lf 102262634922024) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 950350789967396872) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315))) (node (node (lf 10773348921001831055364) (lf 864770301345923088) (lf 8707800048277673082928) (lf 10773348921001831055364)) (node (lf 4362592305) (lf 138550008840236) (lf 4362592305) (lf 4362592305)) (node (lf 942187) (lf 1071979316391034894) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 738667308729532428) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 8707655913298387664908) (lf 1204363)) (node (lf 22542605918217) (lf 9298086833846011674640) (lf 1098982770468175932) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 109959216431150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1728572) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3244397) (lf 936830091722719252) (lf 13624254603)) (node (lf 1062946280693907596) (lf 109961363914776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 113262180548666) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 1004410480854859824) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 138551552344104) (lf 129755123646526) (lf 114908697059465)) (node (lf 12282388627) (lf 918821193455861790) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 123158993305676) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 1062977070374420584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667668) (lf 7822104113566684741648) (lf 1044926379994873894) (lf 972878684850667668)) (node (lf 138001528610995) (lf 112158239719464) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272265) (lf 1004384090159480844) (lf 15101272265) (lf 15101272265)) (node (lf 8389599329) (lf 792708305234821128) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 90169483231246) (lf 10000343173)) (node (lf 57727649128457) (lf 7084261376612771282968) (lf 8560172060188781084734) (lf 57727649128457)) (node (lf 44535120453701) (lf 1135030259721961518) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1004403882979688484) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3449251) (lf 107763280150566) (lf 11610988683)) (node (lf 34637770743823) (lf 9298167903037351002136) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 7600959383852160712768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1044951123972915250) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 1008913531397734458) (lf 8560036937906308562980) (lf 10403094675)) (node (lf 134152768077988) (lf 9298239963929923944478) (lf 134152768077988) (lf 134152768077988)) (node (lf 51132995510293) (lf 138552290541646) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913395) (lf 6051171642093026263048) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261716) (lf 927820693310341136) (lf 8707691958588081111082) (lf 1261716)) (node (lf 1423205656265465900) (lf 131949449314344) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1663131) (lf 950367282910494732) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 1062924286098374664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8560036925811680657422) (lf 13355786375)) (node (lf 26941055131685) (lf 10200875032) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 900819989085880374) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 116009617293350) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 107212048367632) (lf 134151828045866) (lf 87420906365063)) (node (lf 62125695688721) (lf 10603528222) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 131954281152576) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503521126143666798638) (lf 1071979319209607224) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220741) (lf 13423370312) (lf 9002803831672416895012) (lf 1220741)) (node (lf 135802505322675) (lf 376872) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 1135039055815180400) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 107761266884616) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 303139) (lf 918813493921431568) (lf 801737494722134064) (lf 303139)) (node (lf 864796144299327646) (lf 8265060173910305767468) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 1004399483456716814) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 90169349013516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 8707718964792682594318) (lf 110511187435657)) (node (lf 33538124849165) (lf 9297978751853001097240) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772278987) (lf 7822284280641524072506) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582792) (lf 1004407181917274154) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 44531361898505) (lf 918841536971112478) (lf 130853829984306) (lf 44531361898505)) (node (lf 91882494649641645356941328) (lf 100066161770526) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085573325) (lf 116561655005256) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 134155384815676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 6494019617145101828134) (lf 12282159239)) (node (lf 35737953443865) (lf 954868679756480552) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 950357387037261832) (lf 2023575) (lf 2023575)) (node (lf 16980598971) (lf 6494001586253917896712) (lf 16980598971) (lf 16980598971))) (node (node (lf 1026915284114751620) (lf 7600959357463881646096) (lf 8781713125362212110384) (lf 1026915284114751620)) (node (lf 4362543153) (lf 100063611633710) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1004403881905946644) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8781388846397831544844) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c0cd812303894e560ac9393835e06fa9c8c0731ec54e3e218886f919621bc2b145e38bb2146c2cf85e2a71b051c0df485f915a217a9c5c74d26914e260398190a70f1d6c3ca5385871a066a9c1c38d08154e0629085e8a6b306a49ac537f8136009a9bec77b0f294dee28684cca6f301cc0c547938d6e1df43c953758bba4dd29bbc5770afe4dd61ec85a6a6e717043ca4827917e209a9b8c8830fb722fc3ed536f82aa009a9b6c77f0f294dae3a7882d116722e4459535d82d60f449b5535b8ba6069c2f0887f119605a41e9935a8fc74d743f1536b8b22174c0d3934f03954da616191f0a6cf14cc2a953658a0611ec25753638c621b322a7c5330a9d4d3e1d5818c811705a49a7408981120034045536180e611429afc31d07594d76465887ea6b71f8c0e553598bba0f6c0be81d681bf05ec06f53498b1614c49a453578efe4d5635f8796a6a705640df415787ba05f42d3414f82ae053c01353518bb2179a9a7c5d7078e069c0e5534d88aa219e433934b9192211a434c8bf10d14d262a3818d268f219c46487d8a68b05c40cf534381b2044a2f2c5d90bc94d062c885e0a67f06cc0eb41f5807607d299ec59b0aa14cee2118550a6730e0c2cb81908dab027436a46598cb619642c053378d361ba299ac61f0eda19aa10bc1e90cb6085a443c6110c0a017410a47df910e1f7a999c8170fd54cc63188678a65f18cc33c532d8c621b3a995c6fd0db54ca60228026a64f1a5404e829104b14b1696287eca5e3195497853258cae1ba2991c0a70b854c8634a8254a63f1cac318931b8caa19e2402c6890586024c12547f78caa4a3a2f6c0570576077c3fb82090bda17cc0f9931326351fde0ef87f70ff2231446387eb100a07cc2f7931aa63b03a40308580905f22a4417531b81260aec125531983da0d6c10953178f1a0eea98ac0a304ad4c4e95087ea908321f442053118ff61faa0fcc1df03f1128e25185c2a61f0a2404e8252a61b1a1c35a530b8ca21862984c40106214c1e1448258a5f31bd497c53058f1e1ac22fcc6f50bf14c0e21b8026a60310342a0841ea5ef0aa404992f6a5ff07b4302860d0432006419352fd83da005c00f82190c0e0c9a97dc1df0c5a07ca97cc6850d614bde0ef825f048d4bd62cd8580842f01a410b5271809a49c2979c68f0d9906e60dc81b7004d4bc60318218a5df078c1ca83ef2559200e1fc82f68f63200c3d892ed90560ee2975c60d0dd14ba615a82f6a5cf07841a48316a5cb1fdc462880d05e94b8e31e86cca5c3074c07452df8e0219aa96ec69d0b854b6e45c889ea5b322c44638892885f103c255842e88431034315854108414b5e25085c2902f231440b47e183221eee3dd87e0a5ab16f425852d38ea6052c3db88b69117206c45c88068bf31a1432386b10bf2226c462888aa5a3103c21752cf8c9e1ba2966c64f0cf54b2e3278678a59320fc45ac8a911694b1e44e92c5918e203a452c2110426005c302825a8f731ee445247fb918a1fda3d9c7b30ff5223e2fc87b9111d4b0e3438248a5831a4434985c2a57f1fdc462880ca57b1864013820f0c32009c3b2817f06d94aee1fe82f6a5731fe495bc8c710094a7e0f392b503fe17ec2fe929ea56b003400782150c0a095a959c817118a22ba958c69504ad4a9609b8314903b079c95247b58f6a2072957c1af07594ab6048826d0772091c955d2a110554aa60f381fea54f079c34a925aa54b003c0ff52a3881e013c321842a8fab103c027864308591ede3db87d4a54323144014819918e206223ac1e504560d2423a800906314a7e10a801704ad4a7693681c28f8b21f43e2529b8b36154a945d28b10054a663e09297917220f2945c7b125154a560488271016d4a4e0f3804f0c8607fa948c89f0fdf22e43f7528f80c60852946c69f01520962945c7bf016d22363d9888d0bf11b5634d82568bcb16642f246d18da217f436a528983c6015c15d8208949b1f24078c8cb0fc503be077801701e10dde1c083770706293253bc37b070a29da943c79d0f42337a940c76d25014a1602a864904112d265a4866517b14a0e5e08bbf0e9a2eba940c7090f12357a7dac5670aca06b47cec0a90b853d2e3b9876d1f693d1e051869504b53d067a38f411e960afc7ce4f4185960b047a04f479f2a3d1c1618fcaa4ff195c34786f0962f0c14063812e8d031a045688b170cc62c52425c8ad109549f62ec859f0a3a179206fc0df24ed2b6e19581c48d031a0456d866115b11a063328667167919fe34085fb0cfd49ee113821b1eed49e62ec84ff08f6132293bc1a903a9499e2ed92669d3f3a7c74e85809b7736ec6de8580a4eb1a7412b47838f061e0430c52738366009a23ac649041511be23a856908dd49c6207854d0c7e10ba937c6990d2e170a936c1ab035a009a935c8810ce32324433466f8ce217b4337526988f21242933c433099949962ec850f0bc5498e23d84ac8ddf1a6c12d46ed8dde181437652618bae165c0b48383039e497e0c883ab8fc6232c3eb41a384a6095c0d7869d0d3e170a0cdc1a30ada066a1d4c3ab0b820ea292ec6870d61496e0ff800f04ad496632386890db9495e30285fb24ab032406386ce8d8b1ae43628618a4a71aec36386188b4f06d40eb45598a6215642d38546a4a306a40eb409f82da072a04dc09b013e170a927c1df03e9) (ReplayFast.packedGroup 6 0x49a4a088542a8b351640e4546f8c7e109aa36d44d038551ae21984c6a8d311e443a5467809210a2a32c5bf096112e621884b8a8c71dc48845461917e06fa956c4312559498e28092628fc71f8c2e9545f8c864b42a2ec4ef0ba5516e2a386711102174aa2cc56109754f369e68494a8af0f440d393f8a8ab16b40e454538d1e1b3aa28c59926a1513e3bf8796a69b105c2e5934d0a895136024842aa7eb02b49fa544b82d203640c594238fb6508aa24c0e724ed511e04c80d2a88710c406c9443284551160be9276a887212422954418b3e4d42a1fc5bd096550e60d7877f287150f602c8082a55b0364956543b90be1fa2a1cc7970f2a170c31c86930d9d50de25480d2a86b1a8c0568498a867178c35f935527ca16f42589431895a0124216542f8c7e1e6a0c4d347031150b63b183210e9150ae04d80d2a853158c425845283bb06d40ee5427807e020aa12c6070ebd219e22a831f90ce150a0bcc179063d508e3f3885d2559508601e80d3002e020a937c59b0aa5131693784c50905507e21984c8a83b10c425d52c3808610a20bfc17f2585506e2b485eaa8334b4431d863f0f31505e35f873aa82b105c2a29413891e504642a886aa817037c08d80bb0186502a9ecc5cb082e4f642a2540f82c61d7aa06c0c303894d2e227934b091d502e93b940982ee009aa03d11108964452a02c1d5036a0f82a01c41722490c7e18f8144a80318fc21553ff88f6131a9fed24f258a0bfa9f5c5ad09754f1e0bb8144a6f7167c2f553718c6a10aa9adc66108a94cae3b98454a6431dfc1d644b988f212e2983c31d06c94be61bc9370a5df00fc0218550a58705e401352b5891e12e442c884ea55b17549f552a589be4f1a942c1e32559496e180925a834707ac0d1527b8b224d6a53bc6472655274e15392ee85c30b844e948cb8bb64dea0fac62f03e923260f49320914b07ac45248c78c3a4be2462c1eb264122c60f5930687030e0453b48ad844a49ea455c1e5254922a61169284914f078c961489d83d64ad20e6c5d7039908160f082048633079418c431783ca0c5a18dc1e506350c560f2831484130784104420d83c20832103c1e1040d092e0f1824a848f078c123424d83c60932124c1e304911076206841c883f103420f45498a6215220f9c1df03e512ee2ea84ba8a8f14c42a345438a62150a0e8c5d703a107262eb81c8839f175c0e744bf8baa12fa25cc5d5097112f62ea84bc83ef077c0fb41f183be07c244cc8c7116120ee463883a8fdb231c3f6487d918e227242ac8ad10a91f3e45687ce90e7232443948519192214243ac8cb10e920d641a88aa90f720d444c4843906a210a3dec87d0f791f4e45487d290f3231445345af90f616ba43bc8790b5d21d643a85ae90e721dc2d7456390e6158a438c8710ac54fee324820b83c2082a9fcc16d0397175c0e545e18b22174e2e985e083af06a40b881d6a67f177499f533d8a664cf2210c03908414bc60f492f0900b078c402531583d64c52947c1e9251d1b560f586d481bf177406f52778bba49da7a3c1eb1e8d49d60f592748ddf07ac3774427881e109a216c40f08591d2629b8748828b14e40a2421983d20862129c1eb04a517a62ec85e8842b07a410a421383d2084a108c1e90421155629985548aa314cc2a844838826120a214c40f085110ae207842a8993176c26445eb8bb217aa12dc1eb04b509560f5825484b307ac12c425783d6095a265c5db0995131e2ed84c6899b176c26644cf8bb6133a193c1ed064d076e2ee81da83ab17740ea45a78bba169a0ebc5dd03ad07662ee81d8a64f07ac99347f783d21fda946c1eb25194a7e143929ea4cb167c93253f7808612ba9fac14703794fce06481c083bb17740ee52518bba49429f8c1a707824f529f7c4350b014fb62ee80df0176045c013817724ed4fae0e485ad09754dc60b593418b22174c0c8937126814fa623d84b0a7cf00f4040434d82d60d320aac1bf038205840aa93e08aa714cc0b18552a7cb1af43ac879aa7c706fc0e0815302be4f8605d8026a7bf3ce4801822d20594b6e1bc816b269120f635992db10794f76218926908a24d2e9a58850a7b718dc33d53d990ce113a9ebc4ff09594f562eb816903954f4e3ed8190a7934f245fa53d18efa1dec30c48bf8b821e62424c8bf10914f3e35e86b70c3122e65fa87ad17dd206e45c881aa78f01d49e353cd8d461e5a9e5c859108915162988544a7931eac5f953c7a6de044c42488bf0f992f5e331866717ad4f162188452a78721643e453c18c7a1e6a9dfc1e7067d4ef620b844e83ff0cfc0ff8340a7771f9c413c82706994ee60b4818ca76f086c87153b580e206420ffc04b03fd027e2eb83d5013d20de42587dc8fa320dc3e853b383123e2e3ed87cc9ef73f4c7bd82211f1521664658858a5631dfc9af49d385de0bb44e94a6180e201d4530419383d64ac20c4c1930abe062299dc53326754dbe333859300ea10c426f845286cf080c1a6416582ca4dba1b2c3650afe0d9a9d8c16926914ebe0ad8175275b16740cf53ab8a621d342a345538eb6154a0abc5dd02ad4ea60ba8389274f05640cf45e78bb2179a9d2c4c301dd4e062ec9380a7470c1c205529b8a664a6a9d0c531082e150a9cfc03d01a5208e46588228bcf16842f3539d835e4db49cdc339037d4e660ac838d272f)) (q (ReplayFast.packedGroup 6 0x56262ed871d0dd93016aba83e495d3176c2ee8af5186a03644f349d98bb617745748c0501b227625c7cb8f171613545c45587813203aaac2ce311c19560e2ed95738d3655caac0c5db0d36193c378557f870e0db2abec0a30ddd55ee19d81c2aaf303bc6ce55698b6a070a5cdc5db0bb22e9c26c8b9a9387176c2ec89bf138655a427086c3138955d62da85b32ae955de0778deea90f1614a435575863a0ec2567c5db0bba2b3c06c8b52aae7195c378557186620da2ab7c66d2adb21ec400556b80b203aaab4c5db0bb2270c4df84d513795596ab28e79052636aaab2c287051a36baaa5c0930552552c17a4e3184ba368414682990526384c7168e211c2e559470e83f91c6238bc70b95691c4238741fc930588162d32718c68705561bec17b880d101e4a8443e8249072e38641988e310c4a4c12ab4c2a9054a375470795678cae4a3aab2ce211c5a384c2da85b306520cdc70c83b11c621e641cb878f16f1558e2ed85dd2abd55862ed85dd054e0acc7458df72abf028caaec06301e5556eaad8ed71d2a08cc71f555baab63a9411b8e3aaab708bc11e8e48aab33a6c73c82c11d5502ce01a841d253202caaabc02d249d555603480630991554e34a828b2629554694886b2aa9b0244aa6554f88be4a8aaa6c68905560be4aa5d2b704954afe15782f9257e0822aa3d54719d6136c6894ce789da339aaa4c4d709ba33a2673c4e109e6339aaa3c4d509ce33d2aa2c6e50872131aaa1c4610c6a010c21654738b0e51ca09fc13f0142009a2fcc61d0bf1550606881c2aa7f405c8aa828323dd54f612a825b013a0a8a973c74125cd54ee021863508c210aaa9cc6950c7a0a3c36755378cc619845c75535a26243c4386912caa670e34203553182b61542a97d52d22c644fc1148f76aa5b54b410e82351f0d54b67d8821f232953361838408a85f18eca17513789ce53327bfcf7f0466089c11f8f6a9eff44dc11c82211efd44de89b8f6ea043457c13f9020aa5754ac8e4916d04be47b2a95d52b04c209cc8a7552ba2b6099c8da5529aa5245b4816827523d954a6a94901d04e63feaa94c27f04f2456a5f8cf632186087c8574b4996962f5c5a48bf0aa4f0d14a92c141064d543ea92950f201209ac7fb550f84e2543aa92d02f22de09a48e55523aa4609b413f9150aa4740441338ffcaa43046409384c8aa3f08841139154a90b1c74998494192f224144b988f712825214498551d895214a28abd1af22ae099c8f3551b8c7a4aa2a2dc58528b554663b99022aa2f1f44444551589fe17aaa89d49d0cf154467f182671fbd543e1419148aa1b1a6c12a5137845a44da85ec3cf040642f2a85c5a90ba554260d781c2a82f1444a0b44558b2e19840398191106e1152a83c597031954160d781c0aa07494c3cb44818902009a99dc59b267554063498482a9ff166c23954e18c0a19daa06c045009215420b0c161281949ce0d481c082ab49b40aa41dba9c2076c0ec817b24e553f604c80eca7db04bc09880c327d953ee336887b0fe953e61ec8408a99b105c21885c5299953de87090e529eb0e5c86554f38b7a12b2a78c1b503b153be2b6857d08e153b621d80e1099153ae06381c4a9d31ab488b54e7878210229f0c0c327c15396a3d841ca78f06c49e354e38f3a2aeaa70c17724a1537e0d481bea9bb1b243cb54db898614a225ec479097953661699016a9af1ea456254d58f522b1aa69c6c10f2d50260bd9408a9a316242c98a949e8f0a8c7a3829aa99f28e43ce8a32a71f17549c754cda4d251c442988490eda113aa14c5d5086250a2a65c5170bd1532630686cea98f497ca2b5497a92e0742a39c5cb082e51caa62c0c70545530e07e9054a7f3069c9a7c3d102da4d3c9fc544b8862512a65dccbb0f3e32ba830c2b3056a0ab483054c1a3721db48da53b1a762530ca6091ad04fe4012a61c25f04ea09cc80454c184ce09a480b53b1a76245547f9826d22894ec69d88ff104f24522a5fc25f04ee09cc8e5541584ce09ac8f753b184c609847fb4ab187aa0f3c58448bd8b8a4ec2222c58f15611106298844110ca21b4338886f0f7622f40c784450ee9230e06882a2917705a49a793d48ab3013496845498b9611e49ec87092829110629885590a9222ec0c787d70f7621bc46184409177110c225886f11761dd2a25c073289552f60b6816b14892ac62c48597156152ee2e5854688af118c22b85808ca7194c3288580a97317142a34a97a97252dc2c785970b262a5aa5cc5850b16161c54b54b7956a16446a1549d8c665272a5ac7a9168152ce35f86c101a552c62ee83e8a95f05ac0c64545882e1512a56c3ad24ea0ea2a55c41728e152a628485e8a94f0a440c9533d8a2a17a295bd2b7101d3f5e7eb8f3d02064112212c42502c24cf2a52c6bf0959528e1d59456a943003c041549f8b0e5052a4ec6310f35526e34d8256a5c71a5497154998e5a17aaa4bd43b097d4ed61c293b4a92b027412b549390461f5aa48c05d27cd523e20985c2a917522c5f7548d8c821d7aa45cbf70f3e2fd2220c4410ee9522603a8112a90f17142e954858b8a49eaa41c3d501ae073aa40c3d3039951fe3478618a53b003c060929ca8ab0364a2a84bca8fb03640e452f980e24be2a3dc8430fe951e631d842aa8ef06cc07281d4a8eb0364a0e54738a86504424c54718b96) (ReplayFast.packedGroup 6 0x1fecad78dd49737077c0fa81f103e64bec01b86230c52370243ace250202375204ac0f5024a025417c409784ba3a7cac28d9f1bf6001c14880290732025c2f745f1959e376a2f7cd6d1b2a1bec56782f8812f0974ac28e9f1b3e37ec003829100520e642f782f7012e0be22f7c5db0bb21bcc37d8701012a14ac2338f1e812f0974ac28e9f1b3e001c148802907322b3c04b45d187de0fcc76640979bd20fbc04b439985620adc1cc8df51bd218a434281f30a471fd43dc959e8733176c2ee80ef2ac6045c6bc4029852237ec12e85db0bba00a415882b7056a025c1cc80ef01ea046c04a82fe873300b40f887f50f7237d4ad38de8812f17741f580971bd2376c6f583f907ce0d446f24097aac6383a014c2911bf609742ed85dd0052025417c80f501fa0424abb40958e0e1bec78c402984ba00b40f887f30f7a0a446fd8029087a034404a80f502360be403c86fb00a637d204ac5db0bb2177429486f305ee0be407e83fd01de37a2014c25d01a2176c2ec85250732148a003d5851d3e367c6fd82cd1c62097414e8e0500521fac3f987fb254221e442087bd0bde17c4317803b012a025c43a8449000e12a42e840078bb617747418689100a092c6f7808d000e562caae8e6a90eb38142ed85dd083a12142e8887501ea03f40848def013203ac02880632b1639aa43ac2f900f21c1c0038e830c971a2412545d18bb61764291864b07331bcc07a82f8812f01b42ed85750bb2159c21e846d08e212a4394852901ea046c03c80531ba9025612e85f1007618bc3518dfb012e10f47468094812f381412e8399083a21d438380970952032c2e8487584ba0e6470285db0bb20be407a864b0ba2137c27a8d330d863442325c5db0bb212a429245d18bb617742e843999c0a176c2ec85dd090a025c17c80f50a4a0e642e8ce831b1e1a24402824b1bde0234ab543998bb6176427784d909d633ca04bce050bb617642ee86f30e0e148c7418d8f0d1220141258def011a045cab540958be210f420f841d0a62172c2428e050bb617446b78689100a0924125808d012e02543258707092a213c43a83991bd2362408b805901d9192e17c8b9b092a213c42c86df0db6192c25d4d6f9af63a142338e830e0e0be45cdc4ef173517c66e986891d0117be0148049095618ec217842b087a17bc74685f0805307c401481f28be3381431d8049095610ac2f88689085e1fac3f892a10fa6092c0018d9b02c635ba2f7ce05087a3a342f88689005a17bc98981f08be33a146f685f09d1b188c380864729f607ca2f7c43d1c0a00b40f887f10fe61fd43e987bd10f617bc3118e098e02381e323866c9c0b176c2ee82ab05620adc7288ddd1c07018c04c80f28bdf17bc7428ded88ba3a0c383810905f117be21e853b049617bc00380790212058c703845d1c09374e2ed85dd1d020aac402824b1bda0234003958b2aba399a6cdc049095610bc215853b0be20aac2f745f19af6118474245ef8496002c0a540298c5a188c31785f10bde186c0148003000a00b401b8dd30556092c403881b1b363bac7018f1306663aec1cb831a9b3712ac2158d6f24e23c94a9d8d9a9adf35bc2308e069bf7077c12e8811101a1fbc95081f503e207cc001802d006e186c2f786230c5a18a46e082911ba60aac1254dd39d0237ec74684ab0a9a15626e0ce091e3d367e74f958504ba36e49fd8d9f03e21fb4407870507fa3c3a6cfc62d1ba6188c6e4862f1b8200b401b8d6b2a86367a787c5db0bba3c3a9fdcdb90bb617740f987ed101e1c141fe8f0f85ee0bfc15b80f52af13a7eac2825d0aea15dc2bc85672b2e3a7c78787eb0fea1fec3dc95a905160a246dc8dcd1b7618a49fd8da92b0656946e753fb8512176c2ee95ad1b3a015cad78dcf2b021bb46e4830327f60d1c1f355af80ae0b24ac555ad8512176c2ee80a301de03cc180830500a20f9c37683471b9e193410555a9ab0a3a7c78787f50f721fac950959704ba176c2ee95a91b7a39fc77382971e0618a4ad68f05100a56346f555ad8bb61bb4379878d24b956a6ac28f0f0fea1ee43f592a10bb617746028301060603bcad495ab8dda38baad4c25d2b521a244028d9d1bd20a5c6fa86292b3d56a612e8dab1cfa0a5c74495a78c525696342959eab3739444028dda980b177460283e69d3f5614718825d0bb617746d7959b053a39e474f87eb0fea1fec950887b2b4a3aac4028ddf013203cc03180511caa0af4ac555a58bb61774ac4868f0dda49fc3788ea50de61c7c72a86450c4619b475085ed089a377c6be95a3822e03baacdd5971b5e5614718825d0522566aad0c05d004d566e754862903e61fac40b8e9b1d321774ad083eb07ce0f941a3959aab433aa431481f30fe220bc04e8e992b323aa431481f30fea1ee474c953d0dde1a0c755959f8dee56763c686b0ab370e441ce8e9111560c5c6fe87411d5e0ce41fd8e94ab330e4498b55978b6a16cc1e09595075a0c745af8b6b0bba0f5456f559596f656542ee8adeab2b0f4c5af558f87a2302274fc1df0aea15dc2bc856703ea07c497d8e9f006e3abc25592711bf93c3e0ef825d03ea07c40f9802d006e188c31686292b1e382414b8dc11ad6367caa18dd29c1336547048f2d1e1e550e2a69542ab27015c10455918bb61c84376558f9e3e0a5c6e4558d823203baac5c64d0411))) (q (q (ReplayFast.packedGroup 6 0x1e346ca4f139d323b3411d823d1b123bcc787c05d1dff195410a4eaf9d5e3bfc3c48ef69d8f3b1c74c8ef704461e2476683371dfd3b1e75082231d5e0cdc75dc78d1db53abe3c6878b1e593a863c68ea88f870fac00385db0b6a16cc2ee86ed06061f0c1c383e91bf20ca419b83b1051e5604ac18e591d06089c746ce9f1d313a0e779878b1e493966730878d1ce137e66fc829d2b02560c4094df98bb6562493f8813902637e471982331cd937e6113821b1c91204e71d8ea5044239523e1c0071d061e346fc95892ab6001c741878d1bf2396414c88131b5e3a8407d87c29027001c741878d1bf20a6440980f90f8537e67548edb047608f41118d951e3e39c402e864f0429204e7468db5044636a23e1c0071d06176c37686f304ba15dc2bc80ad011e3a346fc803101621f0c3e2882f10260ee41c894b106d60cc474f82fb055e1e2c73b4e9f8f163aba6fcce9f1bf237f43c5833b1d5d3a7e6ff878b06763b8a6fcc23d044639b46fc878d0f161c7419d8f2c9d1b176cac1927f053d3a0e74c8ecd044608ec73080971b1138c62d994d2959f38c45674e819c660ac47274e598bb61c7c3764b6b95be0f545b54e318bb6177456a4e259c4a37741658e8a9c4b0b0415f8df69c0b0ae4aac927f1ca9174698895ae87db174474c83ed1d29380e2ee839d07c91fc670187f1056a21d23f8c7f11d35380e6fb8f0505663aaa6fdc5b5038137be415878b077937b63f58817062d378e1fd83fd1d29374e2ee83e6800f001c2da80ad0381371671083fd1c2d370619795689b3f38841fd8e1c9b370cbc0e14ba7842a007430c4b9b8f8a02c24e1c0552b1521d616582c71bbe558c72a47f1856e0ac46f595631cc5032e1e98b12812f017404ac657042901462ed85dd023a03ba014c7af0f4a3572004c5dd079a0f145844007ab0a38c412e85db1d3e0b340038009005a07c43f587f50fda1fec950887b101e00a402882a31b9e1a54ac48dc90c461bb437886f30e3e19140658dc480a338c4ac28e9f000e002412e802d03e21fac3fd92a10fda203c01487f1105e176c2ee8291013a014404a80f505b603f40778df51bee37a4acc86ee812b097474f80070012561401681f10fd61fec3f6880f1c624a84014829100a2176c2ee80950d36560c37686f10de6191417f83eb012e08141f3834707c60ff473043e380aa082a17ac5d9040f1eb43d08d5c840b0ff477340cb889a19b204bc5dd079a2b7a04ac0071c5d014602882f505f20ff404a40518bb6177407a80fd01de37dc6f48207257500a616681df04ba0a7414d80291736366c102958900a2025c07e8df11152376a04bc68f2b12176c17c86f30dce191404b88a91c1d0146ac4806d04ba176c2ba85d90ace0f8c17c86f300a2032c08d84731c4a339caa48ba680a3270c02843e38bb617741cc40518bba176c04c80eb00a21a3c2ec86e70c8a082473584a929b508162ed85d90bba3bec7398055040a08241a385f304920e441ca8f0507c60fac17a82f701ea042437988749b37176c2ee8e030bba366c77d8df701fa4bdc17a8391072e0e541f58ec71e0a0d6c1f14d9b8bb61a3c32b86e70de61c7c17c80fd021237ba5cdc5db1d16562474288a924fe3942014c5db0bba2e6c04c80f300c6383c1528e128013001c74f82cd2b0a38c42ed85dd00120a7414d8029173602642f680f31af6018c1528d789737176c5cd927f1ade37741528dda9adf0aa41578e5097373a2c1548df6805309740148e2e90eb547478d45ed8bb61774ad140298bb61774ac480291d0a36442f695a31be117b6ac485db0bda49fc73640298bb6188c0f987ed101e00a46bd88751ada17b493f8d7890eb176c43a86f30dd921d62ed85dd05f20e6607a80ee8053176c2ee802910ea568c1cc48758bb61764254871f024a14a21ccc62303e61fb4407887505f21c647418def0bda39aa014c5db24fd00260038e9f2b0a097400482911b9e35acac48dc90c4607cc3f587fb00520e642f7d5831b510e662ed85dd0c92082402880571b3a028c07940298bb6177493f8da9055e367405183988013001c74f82cd2b0a38c412e85db0bb20a8c04e8b9b0fd61fc43fa87ed0ff6205c41787b910f6203c01485ef0012365c79485f11bee0abc1598e731e0a35bc6cd86f30e1a1c4c7908f1b08ce04942954d9b8bb6177417f8ad581ae036c56a4d6f8bba0fac1fc83e706a23b7a004c09d1ae61bbc1c8869b0bb61bc432286ed0de6560cac085f10012376c73882b30c52398c1ce8e591ade0c5c2fb959c9adf17741a383e707d64c5a004c391055e0ab46fa8deb1be218a41ce866d1bc610f46b7820b00120c526b7c5dd068e0d241f38de507d60e3417f80f5011117c62ed85dd073117be2ed85dd1df63624ac18e61055e37a41ccc05901e500a612e802901ea0be41038e2e805309742ed85d900520bdc37982071b2e3ca438687131e423c6c233852a840f1bcc2ed86ec812f39b4ac98df0812b1bcc2ed8ef71df61c3434d86e70c9e3bca014c0290bba176c07783eb04ba2e6c3f58e230ff60f941f38251068e38bcac186ed0de21bcc32282f9040e17c2014c3ef1c41001e74f958504ba176c2ee8d9f1bf6001c1488029073202540778096812b03d404a82f90df6365204bc25d2b0a3a7c6cf8dfb000e0a4401483990bde025404b8b9b0fd6) (ReplayFast.packedGroup 6 0x11aa4e9c5dd040a1f0c2da85b313a617b42f880a30536102c74f840893a7381400383ed0f8608143f893fb13a639da741c2ad056a39ca73bc00707da1f0c3f885b50b6615dc2bc85dd1d8e10143c58e7706620dac7414e779dc6088c73b49d3800e0fb43e182050fe238149fd85b50b660e1c19483371d8e3abc1d89589053252c47968e8d1ca2398c4e98da89d1b0ac46fe4e05800e0fb43e182050fe239547468d7d043e08a47028e3a9d1b1f0c1f68ddf0bda17c4051829b1d1a49fe19b840a9c0b3a5419b8e8c8fe3385c3f88e051be219541098215070e01746f2823b1ad9381611e823f1bca35b443ac3871e5d1fc6031928f042219541c38e29047a38721f7d58f2ab63642102c7c3000e49fc3f8957110ea56141028e05251e195432b8739023e564c1f78c15056a5582ac9cd8b047e3c02102d5931cfe08141528c14ab270fbc1568c14ab1f08fc11d8ed69c0b16d42d983af1ca23814731558590ea1fc400395632af3028c2f88ec727f53a8674d85b50b6639e41d78e05872a380664280098012380243ac7c30fe255c474d85db1d420fc460a88751c0a39e243ac7c3000e3b1c43a8df91d5555c63e180070bba0f94602824f2ac617c4763955da7f639546be821f1c754fee9fd821b044a35d29fdcd79046238ca3f8c7c307da001c3f88c0527f63b1c78c53fb980a17741f387c307da377c00383511bb63b1c10d8dd8a4ff0fb42ed85dd24fd1fc66ef8deb07de4fec60a82ad0fe2560c6ed53fb9bd637741538c148f870fb43e185dd0bb60c1493fc0ef1ba91f0e1f68787000e176c2ee86ed0f8637fc18080ef1bd237dc3c68df5052a0a2c6ec8ddd05820af46f58ddb0802379411b823527f64a126ffc5d91bfe337c792c7a71aad37fe2ec87a51bfd1f0e62385d90f4631021f6c3ed24fe1ec43e14aef8bb617744f08aef01b230ba3e1d27f0f863c9477383ed0b6a16ccab883af2aba0c1460a87a5188d55762ed85dd13b20ed45758c0b981603644ed527f8f863c9477383ed0bb655c473f82c305763c14731927f2ab955c6ab88ee6aaef1a143595571851655763c68f029e4b0fb43e185db1e4a0b2c15f83c906061bb477d8e8b05161e3479443c98bba5574589800907922e6c57f555d8bb60f3406e8cd29e4b0fb43e185dd1e4a2e6c3d88af518020f2c60a4f259c021ec460a4e01981217741e38af48f630c0457443ed8f8609742da85b31e4a0ebcaae8e011d363a6473c8f07072a024c40c824707da1ec2700c7c31e4a55742da85b3075e3804783881907da101460a4f078bba2bd4ac78c009c031f0c0038ee71c02398c111821b1d9e391419b8f069c031f0c7928e7f1dce001c12e95711e0a2014403881b1c023c1e3c58f06a4b312dc92c4e01aaee3c647228339065a08cc1188e011d6e4a1409b8397068e0c52abbc5770af20cdc19883692ab155c677380070bb615dc2bc8df924fe195c78182130f1e3c1c19b9570aabb557415982a91cfd557674d82bf1cf1556e11e823f1b09556674d8ecf044608ec11e935fa50a398a792c7c301aa001c7638df90fe237f275dc7a7188137f62ec8c410f3e312a40cc38710323a6c74c83f118292e6e2da85b326bd206660a83f704091f0e00385dd0f860f9c1f28c05068e0e4418e8b9b06a23b1c75d95811e4a4bec40c8e551ce60ff415b8c149033206415788ab87fa305240cc0571d223aac74682c90c9a0ce41068dfd0ff2206445552fb9c863a6410d8e609e4b1f0c6028b9b0b6a0a2c1448eaf0672070a75dc8130516396497d82211e4a3bca5cdc7c3173630147638ebaaa87550c12082351c91550e6c882371ae9547601f80849d7730140038f19051617741f383e5063a15e42bb836b25f608dc11a92ba9bff1e8c66d4b9b8bba1f0c1f383e5063a0e441a38c0504ba3acc75d833d1bfe0a3414388ab1b6a3a5440f808f01f200c45cd4ebb9d9a001c75d8f19051e0ceca8e4ebb85163aeaa8ecee30f1e3b6a989c655174d4aee6b98f0f1c513c66aad8f1925763a5410e82352a393c66aad95431c751f0e00387c326263c64166955b2576550e71f8223047638cc7878d74a577086c11782311cba3c3c6c24f19a6261f0c3c3800725763c6470e8e0d000e087411a951d0602383c9fdc35b067a0cfc31c8d7300ba00fc10a93fb01015476aad8e551e1e35f278cc0071d764bec78c83011d423a6278cceaf0f0e087411a8e5906b60cf478c805d007e085404085fb27f7181c0ae875e9e333c646c4531780ba085295dce1d1c1a08dc10e823525753aee75d8ecca6271f0c0038401070e4bdc70b52fb9c861e3472652f79c1a086c11982312577383c942c2130422195402e8d909e5f01741084f2d9df61e2c79747c38b6a16cc2ee8ec70f863a7e1c383291d070ec41f447c38f8638826b7c2231cc11f0e76387c307d63cb414a82991ade3a7c73c8eab1b5e0cc41618e91072e4a126b7c78b1d8e35bc76f8db51cf63b8c15b928506620e5c7594d6f9d8e16d406a85b1015607ec003825d044608ec11e92f71d0639cc6d4959b1ade1c1407c92ba9d07017474152f79ad6365c6bd80f9056e1c1440292bba56e0bea741c1e70b6a084410a86090caa009c741833b02f13cb63c68e2c9d8f001c14782871d8e396475783371e263a8475d823b047a3c6402e82150caa3c963c68f1e9e33)) (q (ReplayFast.packedGroup 6 0xfb46cd8c05079215e42bb83ef1c060dacac181eb0bba0f94128824f07220d1c102800704ba3c6419e833f1c7a393c1458e4d1b0236543048655041e550c724803f118e009c44d8135102e0c526cac215174e017431995429b031d5c6d4473d879215e42bb83ef07da366c6028e0306d607ac2ee83e504a2093c1c88347000e09740f78237046a3c6419e833f05160a246dd95431b2a36046b586550c6618a40198ba703f21cf46f64dbb80ba00fc10a86090caa009c78f8dc91d8204d43148033062a4ccc0fc4d9b87920fbc1f680070aee15e45cd8dbb06da00247678e45046e08d46bccf011e1e362a1e4c3ef07da0814003825d0b6a16cc2ee83e71b3636ec6e0800907220ebc14582891bba0fc460a83bb079220b43f78d791c7e3b6c6da8629006607e26bccd791bb20144ab18d75045238ca6bcc21d046e08d49428ddb00a235e26eececd1c86087411b8235250a39826e0cecf1c8a087411b823526bd36ee6cd83ef07da081412e85b50b660a1c1498295075e00247738ecf1cfe0fec2bb85670aea15e46dd80911e061a1c7738dc11d6e0e5c1dd92ab0499366e1f783ed000e16d42d98e991e323a6c750828d0012366c1d643ef87da385c10285db0b660fbc37687210f2e36a667282f51ac9363e0048e2287df38bc1f78305040a38c46728d8f1b2f38841f88e229b1f17742ed80ef07ce0d446ea8e0f193b0b246264aef9c1e383410f8d7287df0fbc64e820504ba16d42d985750aee15e42b38aef0f2e1e541458297065a0ebc0048ee71b7639fc75b80910d1235b61cb824d25560ef2577c3ef040a2bba64ec2050b663014145879715df176c6268aef0dae34fa577c5d91063337c404cd550f5a357a1f7c007062208142d985b10bba0fbc1f38c0506a20a1c14582891ce6393c7948dcf0f2e087c6cb81291e3612c4387848b1a450fbe2da85b31e0a00241d683af06560a240e140098bba002470080cb819630521f6c5db07de0fb418195aa87db0fbc1f68387040a001c2ed8eab0dda1f0c72a8e3118ee080c62647c38cae084a1f7c3ed07de385a3d8cc4b188e1ea462046b5818e07021f7c5db0bba0c0420080ef1baa2ba41658e2287db081400385db07da0fbc6f48e9906020c0c3768efb0d6a39f41618ae88d6b176c3768efb1d9a0974143828b0512390c35a821d1cc10fbe1f683eb040a001c12e83ef0f62377c78c8e950f863aac4188ea5048235f402e8211101239e41478ea9118e228441783be90631ec43e18eab000e3c641f68ddf07de0fac102825d0caa084c10a805d1afa2024ab2808f005603dc1df80b10f8a20c2404c805101220bc1dd8395072e3a6c1ad8e908f871ec41f68ddf07de08142ed85dd0dda560c32b8e79042655d4718840506b63a441cb8c9d180e037458347b187de07a41f68205000e176c2da85b106020c0c37687c30f622bbc76f8e4f03f60a4c6b680ab1e4209046cb805d042208540408609004e05440bc4d6d8caa07f433c4aef87da3754003820507de0c043e18ae913a70b0c70947b1800e08143e185db06061bb418081ef0e921fc44e98aef046e1ec47424aef9cf63b5c16186fd15dd274e00385db06061bb43f88655042a01744e982350f6239ea4e9cd7b0f630b0c3d847f18fe23b7a3e1c5db06061bb4180825d050e0a2c14487c31dbe393c3f8c237046a3c847878d968f87383435ac5db0bb21f0c76d8db50d0a18a401981f90fea1ee435a8485091614a476947c38bb6176411b82350f86017410a86551b923c7c01986850c5207e43fa87b90d6a121424585291e291f0e2ed85d91ad6365401986850c5207e43fa87b90d6a121424585291b1d1d266f28dd9046e08d46f88f0f1ad90fbe1f6840b000e176c18186ed07de0c045748dd487df0fbc2f88df71ce60aec74545f18be20b2415e8ddc8be3376c1618e5087df0974143828b05120fbc2f88e331ce236a4291c6290d0a00cc29181f88be30b246f2821d1bb10fbe7398edf043a393a1f6c5db0bba03bc1808e16840b1f0c70b85db07de081437687c307da001c3a487f113a637fc6fe8e8d1cee4fec2f685f101460a6a746ce8d04460ac476f4e8d9ce63974155823b1ca235e4741c0a30be1381670782231c3937fe4e9800707da1f0c3a487f11bb6088c10d8de51cee37624e9c00707da1f0c1f787490fe2176c10286ed0b6a16cc40c8dff13a6376c830822304363c1c6f28dd906520eb26ffc5db0dda398c7468f0493a7001c1f687c307de1d243f885db040a1bb47418749000e0fb43e187f1103216d42d98f072af20eba40cc5770af255fa3a4c3ef040a37fa1f7c7c307da001c6f48e991ade274cab88ee70e920fbc40c4d6f9d323c4c6b78ecc93a71f0c74c83ed1bd2001c1c387491cee4bec409c06304211d2600385b50b663b9c1f78f07075a0ebc12783292ac617c49fd43ef855a0a9c73095631cf908163e183ed000e16d42d982050fe238141f78ddb0446086c6f28dd9070e0ca473b8deb075a0ab478343ef9c0a001c1f687c3040a1fc42da85b313a6204c3a483ef070e0ca473b83ad2b263c1c1568d79047e39b273bc329070e16d42d985dd07d23b1c1d84749800e204c0fe81fb0bba176c07785ed0be2016408f80a3053e1b0c73b840a864b16cc2bb85dd285a1d2419283e89cef15d42b3838d066e0cd4043936725a2) (q (ReplayFast.packedGroup 6 0x17c473d87f11d0a1dcc5fa47f18caa2f9410a8b4b1c6e017411a8d7a8aeb3a2c15d8e730aea2f9472787f116952f9632a86372552003410a45759dbe176c2ee8f210ee62f9406e8ae48777176c37695910e4e1c945a5857507760aec73d822b1d0915d66f280970e790eee2d987970aea159c949846b193a39c472c8e6b0776399a64ec5db19392e6e00385ef0bb639fc5cd8e45179a0b0c15d8f051cc6327632b82150de200346ef4b9b800e07bc5e68007055a2f542ed82c305763c1473186ed0cae1c943788b4b110e1f0c1c3873c8bdf001c6cf85ef2aa61a54ac8825504ae2e6c00b800f013a546c64e8e451dce37ac7828dbd04fe2f3416482111cc532766cf8e3f000e17bc34a8257001e546c04e8d948bdf16cc3cb8c9d1b3a17bc6f48dd905960b1477d95831cc117be6ce8c9d0bde37d46ed82cb058a3ca4ac18e709bb716cc3cb8dd99bfa31322f7cd9d1b3e327471f85b30f2e001c14282810bde1e346264d9d9b3e327471f80070bb61774051931501e638b42fe800d2552148a2f7c5ef1bb2367494f86d51bb60b1c6fb45ef85960b1471986d50bdd38ce727929f1ce532762d987971b3e001c7738f030f1a2fdc71982810daa38b47228f051bd64a7c64e8e629c931a6c98a4e3f800e2f3400385dd15ce001c1e983d517a62e6c5e74e339b7a38cc7734e3d8bba3c1c5588afe9c670a147814dfb84a609540078dde9b9b176c2ee80d71653036c5944d9f9b3e37ea291c5231b7236941408dcc9c6307ac31e869524b538b62ed85dd2b19367e003809d294e1b541568d9f08022f541858309024e1cc46e08e2c9b3f0274a5385b30f2e001c12b860d0bfa07ac987839d0ace07fc3af940d255207ac00385b3013a4c3ca538257073a1e5c2fe860d067a503c19f42ad855a367a717c09d294d38b67108e2d050238326e2c1ed03d60ec26cbcd971cfa09ac77b4d9784ce0a0474446a18d4218626bece171c4209cc7064aef80ae4afa454c1e111510ab66be82ad1b8a37ec0038d9702462bba6fccd891c86087c7304d979b8a0fac003830895df383c6b98aef045a370471442ad9afa37ec6e2800707d6365c18481231bf216d47068d73047238a432a821306a24ac41564e05863a0f9a701c12329210fb602e808087930f2470b42d987da0b62700c60504ad37fe2da85b30bba36441d64df99b2e37ec00385b50b66011c19492a9076217f4a4a4df183d6096430780269b2f17741f583e51b2d37b677b8e9904ee390a6f2cde51bda392410e8e6c9bdb08ac11b8e329bcb397476b82211c7d378e023951a9bbf17f49544ddd813a094a6e0c6371b77011c9544d9b8f5a32ba6cacda11c1a09fc7104d9186a20f9a6c7c3511b1719541094d858e820c6a6c0cd811b5e36e41398da49b03360471d82791c85360613a827f1d3135f62ec8d79977a1eb45e34d75834e4f526b7c593226d345631b88ab80824aa2291c523050609fc77b473daa8638fc6c282391dad16c630286ce8a47390c1428e4c87df098caa643ed87da36441188e4887db08cc29143c99c1a086c1198e0f040a38a21ddc5db0b6217642688487095a345468e84db19dd0c9619283bb1c7608d46be43bb847608bc6ba43259d2a38fc1188d8485eb119c04242d99c7635f411c8ea4855b176417a8da90f4e356a128c9b5078e27ba127c24f1d2a38ec10e8e54849f093c719822f1cb9093e111821b1c7d081632a81fd80ba08620fdc687049504d631481f8800f001c2da85b3040a0f2416683ed026a07ec16b82d903fa0ca419b82510f86084c108824f0caa018c02e959329621e541d8828d051e04ac3998a3084a30fb40fe833703f604d410280070b661e5463b82031c1d07f60fd813507920b3400381fd2ab20ad415682a7049e39747398e51047a5604736424f856a1f0cab041fd826a17741f383c9059a102a0fdc13507da08142da85b303f652c40fe833107620a3c3cb8c4c83fb08140fe41fb800e08141e483ed026a07ec16685b50b6655647838c4d075a0ebc198828f0f3107ee19b81fc826b001c1e48135070e07ec70e823d04764aea0fec5b30f2a31320fdc007079204d41c38e04826b001c1e48135059a1cf46f18d6e826b1cf41f7834707da07f40fd81e707920b34102800704ba17746b788ab07ca30147018391049e09441dd882d103604d41078ba7064a1d5c6724135842a182432a8027026a0c54759823d1d8122ae2bb857917360da400483211d9e08f411d8f011b16221c989473d87de0fb42da85b306520d441d68d8e87df0fbc2bb857906da0dac7018c0487df0fb410285b30aee15e4194833706de301414787991b510fb61e482cd000e3c646fc83ed25f60fbc1c3873d04363a04455473d800e0f241668f1907de0e1c1f693fb25f637e473988ab056e0aac6ed8e831ca10fbe00392f707910fb61f682130422195402e83ef1c92148e11f8d7487df08cc118928487db0b3478c838706a22e6c0048e45046608c46bc43c984ba15dc2bc83ed07de0f246cd8c051c060dacac1873d1d9a3a5476f828705160a2471f8edb0a4636d239ec3ed1b3630141e485790aee0fbc701836b2b0607ac2ee83e504a2093c1c8820504ba16d439e81fb03fa0a1c146828f1d223aac7548d81174e55ec1924d81868e182432a820f004e3a9409a88c7062a206c44f473d8e7a) (ReplayFast.packedGroup 6 0x18343654f87813a034a76fd29b1dbd3dfe31c875e9ef72eec796d4a31cb13ca635194729e430c0c39b4f1b8b7e06fa78cc3d31ae93c56630807313d53c4e0d581789d1b3a348ec413d835249440ec809902793c1e93783bb08dd3c160ac93849e07168c01e840306da048c780c05d01093b9e26584cf086614b2771c9c500e62e4276fd2a30aa93b6e3cb829727053b5e0f3833c9da7139c5024e738b3a39ca767d26d27c53b360d786b49d8f519c74d842898af198433189ba87970f2c1e38c5687870f0c58444bd8dae12f2760c00d001e03a275bc2e105ce2d2a759c47901b20724a1d84ba9d570bbc1748b4a9d530f1c0b48d7507564ce22a9c5990aa53a968ae8e3f236d3a868ee923b04ce45f274fc0cd1d37057c0e24e95a0f2416c13390669d2306b405f81c09d1b46fc3b891dc818b104429a8580817b02f406280269d174cc431885b09d13274c2ce94011ce53a1619181449d0717f4302867c828b05bc0a24e8183da07a41b54e7fa13a48542a0921e87870f1c1e14e7b80b200f4042444f89e213b426b8a18863f0c7c2274e7789d2198472a4745868a0cf43a283269ce7056c9b34e71a8c250d40e24e6d837e054c99481c09cd706bc733c163037d14162cf85050bd5398e2cc8aff82c64d9a2a2c5cb0a8904f60bd813d004d2946331866114a10f0e1e18afe974f07a45d34e5d83d24c4a72cc597276939562c3934c9ca3161c9ec4e4f99ce551a726c4e12a9139162e2945a9c7f097ca0a4e3d888a52da71dc16d29050f2631f83c89c6f193ca424e338b2e53420fac0a304a5077e0ef81f491930a2c4644e2d82e24dd2712c5990aa1388e3bf938689031334265843b0901384e29992f4898b170c05284c49c1f11e495a4dfd868a0cf43a2875e910b13bc24c8885290d35f620781630aa12a5e9059023091a481a4b6c0c7053d25064b681c10b822a5c0e2816324e637f49d18df7081e104c30786130c2e18243008d7d0f2e1b3c25784d112812a5e9d1860f0c0235f4a6586cf0f2d25b64b685e9024e102a4a0c8b1128125b69d18da51b9203240568df7081e104c30786130c2e104430486010816048c09395212a2611bc54b8969116225cc4ac897912da26126fed3a32a0a1dfc6d287969bef05649cb4df586025312494c9211252259c35589869bdb103c20980c90a3212ba6f5c1970815258e914923b091a40ca491c0ad0389248649086a70d5a248a490c9630d5224826f2c40f08264f5a6edc5990a9d376620784110c1218042cf851d0cf211aa4e6c9cd1ef608b411c91429bab145c2574dcf8f0a170a6e4c1630eb651826dec5db179525b689b896c9b6b49148fa86fb248d36a637484ce9b4b183c30092549b43102c39685e89b3f031c3608d9d8382365e2e087969b2b262436b8938939b3f4c8d4821f22f524ce28f89cc915b3dfc49988ad227e08c47c34d7d8602102a6bdc071268135ce28c89d89ad717040df41ef83de543c1409522993b0e842e14c0589d651ca5f2d53d05392f2e209853510312e6e3bf85c295d314044ecc40f082652924e9c59d2a6127460d485c2910b215444249cd881e104403f85a308d924d64a987ad131d24ce7bf8fa322b6087c8c548b18c321d244c7861890331dfc0d785c28fe338bc1d847498f52260a39ec27704d60a0c8f191bb204615de04e88b08a9b142c2f443c98a9a10b2192c3251796035c4e8432581ba03644e642d9866a06fa127c007049e2d2c0048d7c849f002416c82ad049e0e1c1e4955c85b300242bb82d90caa0ab419285ef870e084a2bbc05d055a15dc1c382108aef002478c4575801a005c069442f9bda10bc13982811d5110be71d827b1c990eee024863b085d0ab60048007055a2f541dd8d810aea3a6471d8267050239e47178ea88aeb002400382ad17aa0eec6c085751c86098413d8e371c5e39322bac009000e0ab45ea83bb1b0209cc12f8ded1c5e39f21ddc0070aea4aa431e83ba8aeb011c0259568877716cc3cb86411d5e36a21b4cb8316fe1d345c2432188c212ba028c38d274d002600383bb0b6a16cc2f783c1075e00243f88387103201440f485770af20da41908e3f2b2a15d43a4873d1cf638dc11a8d97046e35ec74288870c624c4a39ec5b50b660f041d79595057e1cf402e82150caa24cc133839504da27640918da492673b3477982371c851cf639e82671b1208d4766473d9c860e546044575877616d42d985ef07820ebcaca800700121fc41c3881900a215dc2bc83691c7e32745f283311c4a15d4954863d0f323abc6264575808e01042ba873d12660904766826d1b6924ce6b5826d1b111cf66e4826d1de515d66bd8e85048239ea028c0512b2a15d494787f70bf64aa439e47f18bba3c1c71e8ab107a6315a2bac5db0bba003400780f2877717bc70983bb0aea1fc47168dd48fe31fc46d0826d1c411fc60038dd51c3a01446b98b4b048208a471487f71c1d15d671185ef080230121ddc3bb0bde001c2ba893313a61fc2499c575077617bc00385db0b661bb4ac88d970f2e24cc73e8e7f1d121e346028dcd060e28e2499c2bb126609bc7308c9d1c8524ceac88e71193a39323f8ce8b1df609b4133826f1b9e393c6f18f288aeb17643d882ad0ae917c649989350c3115d6574830718290eee2f782ad000e2f545cd8401179a03541dd85750586))))) (q (q (q (ReplayFast.packedGroup 6 0x57b60ac94deabd706a473355e98d3a0962af3c1af0fe25412af2c5dd0352523a9d7c38b275d578e2e081ab26fd57060d49273288e075221dc4c7099610ec07440b1806202c2a9fd0a5214e08f485741d9835207627fecffd2a7e09cc13a902eaa7f3ff480f827f2a7d3ff6140828304ee405a7f9cffd2b823fcc142953eab8309ecae04ffda2ba3ff413c916eabc35784119822f220d5786876823721c5577e34e8254abbb06a435a55dba9061e5aaecc85901e25162909d213154d563627a958cabaf13bc3f18e3aabab1d841bd8366839b21fc0e6558588961072a5cc26f114d52b61ce86eea70b01c49c2469f8d3e095aa46d48d068152269b99352a85f06bc06080d12959157e574942e839f327c1e38cd2839b073c0e6855f2b09515642c80f128a94bfe1769488a5fb338c3d38d6487971e8c56143c387960f0a95fc585297115162c385449cf7045c73d45498d3e4afa26ec35b073a4bf497f825a88831654220445589ee11520b0c4dd0a9105560b08154a55b137c95648678b0e219a9eec4d327b931263d18c48aba71e8c658550b8b1a13d406c950aaba3520c3ca55cf81b230d2ae6c0d901ae30c2ae5c657266d542e218950aab931b0c25955c789c656c2ae2c6c30a2212c2ae1c1af2a81570613e8ff6938327040398b8cab7f271c0398b92ab7b33943d18cdeab7728bc3d18a34ab7335943d18d60ab6f17242e28d4eab6b01c4ada559f8b0a567aadac379032156ce00e8023082203a426455b190b203c406c93eb839e07342b093eaab5b05a40e7541980925062ad3c6752b4d4d6e20b935aab57011ca6841a18b4653bc0d055a987a6313aad3c6730c31569636482a0a91f14d4a4755a385ce0442a46d48d0679567e3a594b8a39f48ec8e7826523e5566e35f851109593b5e0f68ed6ab331b243cc47d38fa620faacbc47b0a0212c2acac2e705da2d2aac9c0dd143d5646044867f1159563e41d8892a8ab0364a2a548181fa41ba789c1531e255156a2a8561097d22860d3948089fb11ec36480d10f2e1e6c25884fd114156360398112a85f1afc23d850124c655149aa942f27a1542e3f480f110be21fca8584baab1316f42588511114317042de88a10385560e27185c70ba621fc07888592b0551762e3945cab0b16ac2e9558388f2516606c9458a903035ca4048cb8872232aac0c385170d416e3ad8163270e1e6c2e0905aaaff19cc237537f8ae605cc9bf557b88721602abcc39721b155a60569568aaeb18ec9684dc5835e3712ab8c26b21a1228625983c9809a0f22417c82f114106de41a880082a305440db5569825604cc06a84d1097544163839104a78b08944e14ecf9d9e3a6e0618e9aa77707b40f583a888a310c4269845086cf05b41ea8366813f05b41ea809f04064eea41bc18f106e4f120e8c3d303a1525e26e843101ba525aab2c6050d9955860ac81c4a7ef16fc9fb926caabb16fc0e0555b8c221b32a4bc3d30dae525a0e4c16924be0722742c3870815329602c8026991f323c6528c969447288c5048417142906de0db8e8493cb279416d82dd146127964f282f318895566023809d051a377c12b4eb7949a044a619cc3301b22792755c0d103890b861708eb71d562712aa6c09b0905552603180e8aa8f036482844b989a612e2937c5cd24dd550eaa18ceb0cce2e72aa1c6630cc22e22a0dc4ff28364ffaa98c1af27e5549e06881c0a48b145c922551b882e53b2a3ac47928e9322e5b78663191553b62c485cb0a854c4e4e98e8902b64c4a9f7c76527dd50ee06c8479287553461468f86a9930974a1554c58eb21d5c30c54b78a121792a51c7b30f814ef627493bc90af13c40578857294550ee0e7943b28e952c634f8482a94f136493454a5a4421234815547589b212eaa08c4eb08f251d2981c4112605215e08887d110ad125ea088496a7e303c49f84e7190a239c2652c4171949528e27880af0d5612529b3c50b29d93e767ce81a29c0b18c433b475d82c61d726fec3450c7237f24b6c3b11c0a0eba3aec75d26cd12f6182896c88af115c33e41d189ae03740e8943b0979524637792bf035a170aa42c85f10d516be42f85aea90717040e1547d8cb20862a36c6010c1219e292dc5fb24b5517e30486130ece0312a2dc6130c1e104c6e754358c02182433b4da98c12104430784131b5150561f48406a80301d427586671ca94fee301860b0cf115662fd8558a7c7003406953d981324f5e02c80e8933f295c03a899ea7ab01d47e653b5809e517a9d5c41722454e5e34a825aa70b01cc5b75371a85e109a9afc017035a4f8a9a6c5fd0c0a19e29a0c4670cfd4ce6a93833ea667026407453298bfa17fc3c253138092070a82dc5552536416ca36530f8eca1d8c92952fb8c06184436752f78422084c0338658a5df117c977842aa5eb06ec2e152bf8152096a95dc5ff299116a634a82588933079c0f5829a8927124c2d48498a56b32bc1e88c6ea56315ac2b6836aa55701c47b1528588ba4dc2937c5892755496e30286caa4ab0c0c20552478e861e12922c50b090548a602c8080a4272ae420b8a9ea35317f4306875ea3171d84638517d8c8245ee1498dbaa2b7484c8b282391f65450e1448f86a27f18fc02492d09fa73f4c7bf513782d251f276fc3371dbd419e14b86d0a0c3159c2e1505b8c7218ec2aa4fd38bfe) (ReplayFast.packedGroup 6 0x3d4c1a381fc912b1a8cab890a3029a10f4b3f90d50c4e5a0486f825d1fc6370486c877121a21e3c023827b21961d54843832f219a1d043a788b5112a121424386ab21ae19bc093824101a63d4c0ac950e8eab370486c80390ea95a0612e86412552011c7f1530180724c02b3fd5712146108612e9292829b55c485186a304ba053486c8dc11fc505360a68f532ae2428c12e929321aa1a8c22584210676437c19a90d1219e1e3c120879b172910860a68f532ae2428c12e929321aa112c01784210d46421c7f18755a5264354313917d21be1504980883f116a43443c787550ea61dc43a090cf065243320a6c14d0843432c13d90d0829b55c4851825d00821a8c45586410c86437c86a8fe3024658a404480d3030605642429087084200e42a0814cacdf016c0ca80809b0b04dc6c24fe3acde3fa47f1826f1fdd4b4685190b104de42a294dc04908564a6c968567dacfa55c61409570acfb436c1339116a65b1cac996466b8c9219aab3dd67b214609fc868567b84da09a48545679866a0712b3bc1c500964aa2b3ad12b08964492b39d0d904da4452a31d13328c644aab37d66f21b609b488b566f850a09c4868510dacde44343b9912eacdf1dbc3b691068fa71f4cb28d6512cde09e413190d0acdf3fa41308fe2aca31f4c8658fe504da4392af7c60d0da51f4eb35966f2ca20984af7414d8fa60532b38c43d010559beb3590cb214609cc868566d8da21b3c3be809aacd709746f19669acd259ac86d8261222d59ae13d826521a159a686590ef04de4392b33c54100724b4a952c7ad1a3e599c50b8c2b05b6510467887ab1a4a52a468b80db254a2e8ab33c7ad2cce347a9f0c0df27c1599e9c087ab1a493a267448428a7d7216c3f293eaa84f42d4852821f1ea906f6a138083007a06f225cc4b90a89599603984df0219598ea048580aad310c423c956924d1521621884df097d394e7498e8f0692394aa16ce970f1e3ab29c3c4792909416e3bd942c8aab1d6c0b18555270e416c3cd84ab290552260ac93952ac24d4ca44819b0b8206ac3ac803d0f2e1d1414c92a88973219442c84b8acc30bb408948a18b261d34a5547e3914213bc3f1565f84fa3efa241c699090559760b4837f24bd596e3338f62acb315b49a8565789861bb2ac2d55d09650d960f681e906c918863109584acab595427484d3185d595660e84d7182d594e8e4919f057641da335c2092ada19aab28d0cb21ca099c852564f8d82513a211c423095956262739486a60f0344ac4417382e65122201c31d07ae4c1c1d4833f253e100ab26d28d0d2a4c8c12c564b80360084076526f8ce249baa8ec17124ed304602e951c93ef27dc66e82df182155960d79526aa9b310c16d8a2e85cb1e844c242e185c22f541728b8105d626e2172c2e305ca27d29bfcfe501ee3d5294cd299016d02ce22580b2980719945034bfbaa9a170a050c0a1035203aa5fcc5fb2ac90e6e6018aeb07a22fea1a5c39b05720d2c5fc416f82de4dfa9c4c595271139c60a3874b1ce2211a71fd64b297e38fc8d6564ba2aa45bc13291489e0705d41c693a91e0a55842b58f02ab7b56f49c9525f80e2162c92f8d74ac93051ca6f55e38af2578a0d9c1b303a930fe3ce8c3ea46f1dcc91b5647846a08a489d52378ede48dab22c41710cd1b8e371946aa8ab1394a2a564385621b72b20c0df1d9d58fe0da815f027a0702b1ec3d9080d56f63bf944f26da0cccaf3543382be04f2964c51528651a8629a85370b6e16e43504a958c564b22500d5bd19b5267e4cf89c1938201dc0388a00933f267c54a563b8c6a10b2b1cc48708921072453d2a1114d58de12e86cea593150498092c90ea958d62a0930125921d42b19c34f042558c60348214ac5f17f437444fb8df212dc27d52d38e8204dc96954058ada0d5ca0256078f121d3ab02d0d3221e0e4c1cd90d0ac07581cb0196050f52336a869c393072e434ab16c6870499501610b821900ce16022f7c6550bdd4cc63959330a2632d6c5ab879f16b917462e881f687cf50141f35129a2521c0c3879130a25344a437b9126ac5714c4a145629802e003c0425627832e0712b12d0e5043642eab11cacb0f3e2b32a91ca2d0f3e28e2a87c017001e02027f8d50f2a460a141378ff0aaef1becabb5621a3d245a410d919aac3f1be4abb4149826e0522b0ec4630cfd0c663a083188c5b18b401b81f6a95f4e749d1538986ea52ba09fc595271101f6099812f0382071403e807b027d17862e384ef0bc1586e0689272a90b1514a4284baac2f585c25d40518afa15a4028561980b253f2b0bc85b092321443388490836306c40ea5615890a14ec20b8ec71ebd584e7aa87171ec558460af80cd038506260c4854482b7056c9c9560f886a11c2b06c023002a034ab05c0210026034ab04c63f2899276e23f84ce85df0bbc17682f1181d0bbe4f082ef13b5581e6718d610f5e356ab02ccdf2c071eac3d68d56abff57fc3d4879f1781580659e87a3168557fe5df87a3178957f63ce8ca8abf72cd43ce8b38abf32d0c59b87a3167931a66348c6cabef028c12d4c698f3e1e7463455f58f522cfaaf9cbc72bc32ef43d48bc2aa2f545c088553fabc254fa9fac79f0f3a355a248c4170a8a4fd424855f18c4222a420e883b0ff157be854825f21a13ff602c8083001e03b27f9cffd1fe5)) (q (ReplayFast.packedGroup 6 0x22e04584bf28822f6a25fc08b28a212fc5fa85930bce17a42688a6917d62f9c28584ff0a12275c5f08bf300e6105c2e5879d0cc239dc9ad8bf71ce2219a570c0892c2912fe57384bf15c12b9e457808a897f022c25f945108622fd42c989d717d64e04a658bf317c21e74330816108f2105c2e58bf7063e4d2c0a3874b0d46518225fcbf5097e2b96039859302d2510c3b98896897f2fd425f885d10924dbc5a544bf88622b9c04593510ada49dc06a84bb097e11e45728bcd0dae2fca572c08b267a2f82571c45100da55a2570ca690bce022a558c59526f1225e06c84df086205a4a11813e912b03bc82544158b2a01cca21431f8b0e105c2698431063d022e44a948b082a022c9c18ae1112e2f3c9d18ab095c30d1ca45841501165222558d3a926a6558478280090aca170401e935528552a5686182372141073606c950b2b8e07324e7c14712451056a458895112e022c20a834727462d2c5348bcd06f2080c4eb80710c433d6479790b8882b2f3c20a935915cd10565f78621082a15545f54415912e022c53385c50b0a29a420593a3179a2a543a58bd301164e8c20585c50b0a49ec78c84d10fca19c495f8543028e10540e281bf0b8206b49aa879729662f84395803d0fc6139c23789ce952b022c3cd86bf0e562f848868bd10fc62752533c3d7080d1886ade81c7011650520c0c02f0c41031600e802503020312532d6471f0529860ac8ed6947b462483482bb2359265e20b93dc925b428411990c2925708c485048b7a2fe46241cb918689b70d443e1432582d604fa0edc17b24ed04f60b595b4811722dc5f78bf5011622dc5e7889729160c945a5858f027a2f340ed94af13ad076ea45889726ae2f842e395d70eaa2b9c7168a68827b2f345e9813d1696199c5ed876d116e24ac0458bcf112e0c9432f820309b6177449689d705ae265c20081da932f2f3c44b948b1696505c85a8e1517c24bdc2e387550b4629a2496c2030cbe0c1c28f87390f8642f453290c889b72f4c09e8b4b0ed6022c5e7837115ce069c04f41db83b642f2192c8b7112904f645b8895125a22dc5f78a611256022c5e78a3d1696265c9b6879b0f2a1e4c35e86bf118a16e42d985bd0b821dec9e881c1037e549409e840107d22f3410183251b161ca4ad3954517a62f6c5f384db233a46441cb9182864b0c9438f940b117215b42be857f25ee1972192c7390f86430a09ec7950b8206fc0e080450f361af49e885bd0d7e2d2ca668409027a034c396872b179a2b9c00b80992a8a080c108832520bd265e530808b179e28f4532840906724e4c0df94df0b822f343cb8ab1132d299619c8a63a726537c1f44a61916e522a51ec8b7112d076e10988130422182400681da9383141ca3549978e564472493c6330ebe181c33e48b797ea022c5e785e909a24d442c1856d2882179ca288b4b0ec222dc9c0933d295222e45ed8667124e28f45718ae102d601dcb15492781122d2c0b6892714ca27045f18d712851249e493899714c62984a2149278a6201dca14961517b922e6a6f815f2b8122de2f484d126a2160ca2085e728a22d2cb0e8bd7116e532c27f8beb0a622f6c3b088b8924b0ce40e248b993ae29a45f3807102d650a245bd44116962f5ca288ec717d62f6c9d58be09133051c09281c48fe3105c7e6475589de4be2045c38701162f5444c838911724f243f8855517aa2d2c2f18a6917d62f4c5ed875500ee3aa4573408b81160e24533408b91320e1c5ea8b4b06e215545f4858b116e2b940b487f117a20f1c045925f0fce27543ed819100ee2f6493e88b88fe30c743bf944f26da0ce43f848b7870e2f540c18927124a2d2cb2089d52b2a01c445c81a902fa2d2c9289277037e510445b835106123ff419a9426916f4d44a5485e9288258745a480891ec5226644c838717a922d69a3818e915f13442f448a980e207260d381c891332fd43d08bf6912f2fd45f987a917dd1fc60d787f12a11225645c8bd4907f171c2e947558bc62f6c534938113ae01cc29d81a925924a94b0a942103811d4634787210d9d19be21d80ee8cd32d745a687a716ad17d62539284829318d4a2640058292001413795710d4609749689293222111d62c0835928f90c66324822d0cda55b4944414d845a1924225802f0c4e57c445486ab2add0526351957125a23f8c023800504de0994872862704ba37048be91152236053484580390632440419490f70e82052421e876d2c6905263b687410072150431384750ea2112c45b8f5b0f6e048c0a4818301110c6688d85410ee211d421e844b1eb6048c18c44758072189c9808a952c6a210435485f5112e19a218cd11b0ee20214044805d1ce642ec1158bb0829b09bc13290e522fa446c12e8047255217ec6e09115066a0cbc88090f7029a10f42258f5b02460564044414d8e821dc4137814d1eb60c64384866f04564c5c85d43198e821dc431388931132581a0a6c7710c4e00bc120814d083a1ab4355874f25b219ba0a6c83f108222d444b874f0d5219ba002d5710d460974851814d087a59fc86a8005219e3f8c868827b21961d5419a9086800b1a8cab890a3029a10f4b3f90d50c4e5a0486f825d1fc643440238dc104f61e3c95490d9219617ec3b88755210e0cbc86687410e9e22bc45b87fb102e210423a90b3112a1074002802f0632) (q (ReplayFast.packedGroup 6 0x7441f89691ae61afc075954711cd20fe0d39583107e239c43f93f12999155ea698303186e367c3bb840912d2239c1e0855692671e7c4c947498e92073430986011ae25104a1a890512661d7c49e912e92675104499893d927a19843338918927b2564331890e92670c940e68d7103a65104a1a8905038e25bc011801d225e24cc4a080eb209e036406e88ce926744541c8832d27360ce487d8d97038a0e5c99390d8920b17a4a208015003a1d2c3b680871ec624143ca879b0b8207042548da50a4d24162b1879d11f6257403b891e8ac725cc3a68986839b0c949cc81cd03a6071c4b7860f0046182400e80eb0dce239c06c8d9520a5153e06c9054839b074c192896f039a153c1c58df711cd153e2a7858f081e274c2ea8977127a239c3b0816d1bda24cc18389690ac6257a2a7c5e72732235a0e6c5e71306074c379840f13a6069c192896f0b1e560c0e683c12a6507364b784e3038e571c43f9487039a25820e9c90903a614ac2a786d794e6264a2a7c52b064a0e444b780150c1e008c304860124e6096c378854f13b21b5ca6695dd060e06340458245255224044c184d512d124068e391b304e6453236bc9d9002a008ca598f212c19153e304860f064a1bc41c8802304b649cca6f852b12de103c00a84130dae49dc0ec856d031a153ca5989012b365834181840b066a0a72480c01524e6008ca59879b0c1e0e4412d94df0a56149461b833b11ff2f64045454fa4e602b430783910046096caf286090c0237b428f95dd024e022c122867d0c26185c30486010e661e442a794c1059e245448889131ade243a36bc023003a046c076452b803a14aa0e9c01d03a62424295d3510bd215b45f041d383a624043d4890483a723fc5f9832526b206a42ee8609003a517c10c81d30dae537c9cd9273066a18043048679081e005400e879b1b4a0204a77852b16aa180430486790c1e1b3c14b88ad2bc11b5e1c88bea83a71824300867917e6184c0e98d7d0ebe44320e9c32526b217745f9945f0dae074c20346d7864a250430786090dce25bc0ec818d11ce262406d86d720a52d5630986170c122d525f9c3250722008c00e856d24ee03b4af581a90c2618045f9875f273625025f9c1a927e6183c3008beb2bba1b3c3cd4beb835217745edc53528b524d69548bf691ff0c949cc8bda864b23fc19289350bc6260a4bad27d081e0054208801d0b3e146c78c49078f56261a192c32511ff26244c787ab12a523f620784130c1e18043658da51ba90c964a98f3112be4e0499e83250bce23f2192c96f064a241c1c188ff09a625d247fc8d5112e23fa4bac8e7086230d448449078862259446f890709a630d2192c59512de2fcc9a885e928a215b4268927701aa0c944b288df17d625d2192c431064a12ec23c8968864b0e0c42e87db11ce0c9449e505b8d82022a7fec7a113253cc64a98f311fe31eb44c14f31926a25f278cc08108d922a62cb838511513ace03b8fcc9cef01dc7b14e738e9a25226edce250676376a738c1a7292d35c62cc8d7c986f103c20980d12b9130d60d381691d6530c69ac8c70985b443c86990f89833069c89b4c01831a10225fed1f1072e47825fbc08b03df07bc7f84bdb82e22f6a2abc5c708f2138c2ea81a701b24facac1855710e52fd64278865091e1e242a14bf382fa2f6e011801d17b5255e4258450839b25bc011801d01ea138c06c81cd01d6521c82689570a2225ca41fc4d5107d2fae0398a6c97d3103c20984ac97cf17640d7948e97c717645e54be1a4e649dc08d94fc97bb182400e821497b703b493b4bd9acfa4b425ebc6130c2e1804307860911612f4e34286290d624a44aab4bd18d2a4c525d8d385150d1e4ea8b85d28dc3334c36b8c148dbf548c51b45f38dbe17cc3704207840e4bf46ad4207840e33943cf8cda8a9f1e4c2a7840f0c312d562f58b550d8a1d263a4898896ab4fd46b187a91ab910560b4841494e71e7c4c14937906a202a45ac61f08964c020c6c18d188e22d462087a9189522d6a208c2318960634623893713ce22d45aa8c2b0bce29cc03996491ced2d565aa85e714e52d561ed8c010ec206346238661126e279c27b88b50b0e14c40b58073285230d4538c4ff0bd122d6a288c38906f161c45a8544831b0634a5481a9106d29ae07c8f30906f063441b965903a920de0c688af14e224dc06a818d0bce0dc4a28933d0bc60f6c9a881bf14d6160c0a38c2b106e2d4e52589e6906f2ec45a98bfd183230b45aa816b0cce20da5a9cc2314da39543338b52979f3d4c7ab83971eb52ec660f8c371862161c5364a71831a4cf449b93510ada495445c4a6f81324f8ca7e4a6d8862105c23c8451279612ea535ca6b14da29c453785cb08f210c4b0b4a4b9762292c0398b4e976301c403a8a6a95c73d943c48f68831b0634441c17124ee0564ab0838d1e0a4d142d18e7a82bb05749d6418d831a21c65d88c40831b3104a6f8147126e0f6c60089e7189629cc2c7837d02d606343ec87db0ce2220c2f08c2b2bd61afc61c959f0f35158e26984310a62172c20b887110de158c428884510be2b8a5e6c33727824aa20ffd3bf03fd2ec6625879f189907860f0864d111d2d267b98225227524de49c89372c812b9e3ce8c4694d34d442b6937490cf170c24f942a8b271d5c82d44bf882e4d82201c3870805) (ReplayFast.packedGroup 6 0x51247365291a98a4f443ca52898c4e00d420e527b814603b25b1cb630202042479e4b639eaa03fc822437586ea293c1bb8a5a86eb0dd45b1837d17050dd61ba837716cd497e14a9292a3c3188c11c924e84971a2415e824a8b6317ec2d851b78f2e081a8d9c11929f90d4e1a98580a32301849705187aac248a271ec26501fa0aa40fd92b705f1111671e84450b0a162c55e43cb87962af2576c3cf15d9460e88b8789223545fe7e187891f7d458eb0290f6a29b08e48544b43abea2d0a89cc011010944de182808aa23f0aec16191a2a21f0a6c87cd3b10115437e14e8e3f01153c5e7cf822d23d936f66de80c497d713fc23d943127d12f8e5f18beb1e2d435622f92c2a1a7181494750bd856e0be2843c27d1de9419e78e8f2b0ee23b62830c28f0115417e37d8685091a1aca82ac7890d61414e72082331de13c8e3c78f22a08316dc29993b50faa11742584be389122f8a80fc3511025222e6c2888b048d4016403881b1b093ff611489c29fe31e3c6c3464b8556192a421c8430f8e02e2336d58f0cd93c863c5897e9e33378c158822525c93c26111834916c53b7e299856f0aca11c423984a727693a1e2dd81c29c6b010caba4df78c460884324866c9bdb16ec0df4de5887a02226f1c2b1278914d632785349bab15949a84da986a23cba6d2c565293114d629b85350c6251fa6cac29b01151bae390868f0dd535f602980fd00f135ce2dd81c096970a6c5a54ca5807a14d429c8099194935be6b78e4b04de38d26b7c28104ce3a1a675c56520c113ee07f848709f5327632695af036e1b7261bc261205d30ce6198c37200a09bc80b4c37850a09c48d64c33a03e46dc13691ee97e72d546664beb891a3c225f3c5fb2c5d2f8e2458f0c89eb13d427c8cea97c314cc2e14bd7803a008c0744bd58b0e4e825e5cd610f4a35925cdcb9b09e213b45014b9b93fa13e46744b55a54a34a2574c7a11a51092634482bd049129ce0ef88a12449270e34482bd13864ae412548638746327227dc97708924a5c43184fa94c340c48b8828324711d8e3b1930a86970d2c8fe870923fd276661980d72b25252e3a6951a926301cc7e6492f8cc23d8a467c8cf129624bc16f88d0919f233c49882db11b1233e16e82f3119d264e3959066930f1c9ca6d457f8afe50121cdc3c3073524ce274893282c310c40b048f1807623c24bfc62b2ccd0c7e2e5831e91d3165447447558b8e1d524bbc6272c71008601180209227008c48941fb84ca07ea4bac28f25c525c61c68a608dc7045c9ec447f88fe1b8a4b7c62b26012446209891092c336a4062495f852637024aec2991bc5255605494b08d3f02a434f49439bca03124a0cae9018924fe16d82d317a924f6947860526290d961b292bc926b1a6ca4849338b124d6a42bc2eb10ad1cf6140873c910b171c44241618b0e0582010c02126bd24a62e5949e9227008494e4911ab660312487c591277124260b18ede920b3fcc151808a91fb0fdc97441f18c4600dca7d81f091e7024494c48f18c5e53940ef48ef89d613dc35948d587c206341f448cd80920eec25594ff28f12286314924e83f70aa404981fa8e93458c11691388a9f135450d452b8c52555a201d53506961bec380912a869743bc37a90ec864b57845df41cda23e43f486d834b2189071e1ec80e329e106d6192897e818b1d244c780c50a5624ca062c9830bce14ac309898f0c0235c43af81cd0bb206d40e3860908061d9c062859f0a9e4e04766953111fa50d4494893d2255153e0da81c7131e073430986090a5618046b8875f035e100c3b385d9018a167c0e080ad272625bc00a8023003a020c2a78485119a034c2f485270cfa0864450830324aa0cd4456454f803a06d40e3802301d6263c0e686130c1214ac3008d710ebe100c3b385d9018a167c2c19393028e25bc46a933d286a533c482854e91ab2354478895511d3137ca25474992a614ac7fe898e8a570734295874911a7593c04547498e9214ac0e688d304ba0054011935701a65412469d4af12a51d260e6877f17ce3fc44c7452b93122f5c5f181cd839a250a0dac909039a1d240da852b127d06d63a489832cb206d241fc79d129506d648481b526ea254a0dac98f121206d441f8ffc8e9324240e68943131e1e7c2ee8748919b136426988d2907f1764209853517351d265e589928b1f254c3d389928aaf01c4b3041cd839a263a192c74d12e1074e8209043057a414a0e6c325072225bc30986090c02074c0e687490b1e155c4ba8d71267a4e042f4875f09a220fc056960d0606495420483710cfa22841e088cc907f17a426886130c0235c43af89751c664e04304801d11d2102c0e283350cfa0e1c56d8219107d23a62f480150c1e008c30083030e5a096449a48cd919a23a447788d311d705a492f48e98862199c47488fb12ce30d447148e98e9a44ba466ca2511e6036445448a1921e244c48888a1123d20fe00a801d01060d0c4568147121e23a4a2588cc8b1f0c943a481cd0722005430780230c1218042ab89750bd2096c378858f06061cb404592a917b1163e30486010fa6022c33e86c10e65155e4c18749039a074c0e38325072225bc3078023003a163c499855704b2022c41f80f3128223aa41fc3250722183c011896f0aae0964002883e928303741229042907f0c940e3896f0046)))) (q (q (ReplayFast.packedGroup 6 0xfac16a82ee981709740694aeb807a48a2189c25d06251a7634e95f689d3393467984e91a2129062748a0e947732bc63783cf188127ce4f98a4100ea28ea568c0d7149527ce0388ad0935726ac60580d701ba27ca4d5c9ab161a036c5754d5596462ccc20b8b1a8a931a542a4932304b53476748825a97db4d4c9cc95611e0a170401e942a8baf11e42eb429d853a2f945efc54925b91a9e3538d5527423472353d48f17da1a9c5ef508f8d521ab469241cd800a0732439c005211d216e63f8c810e9a320a2ebc5d710e61f9442d94589b9f1bbc34d80a71b9d52660029116a92f09d485449d7a22e275c8545491a2c20a0c905548f8d521ab468d548b8bfe57baa44c4a91b2d521e8b8903104d24732a42c2df05ae2edaa3fc0d72b9d51e63328f62a8ef446415e90d0a8d34c5c09653f18cfa1cd26d7d3f11455038e06280e31b5e2582a30cf9f01ee41a2a2fc68900aa193415e945b8412512e0db86da94f71dc48f64a7994f2105c53d54498cfe47b2983c2db16b13ca63a58f2890030784400485f90be1fa24fbc07300ea297a361c6c3260d1f8e2e387e285bb0b744fb54438c9a590a240d14509010dde1f5837689f700bc27d49878242261a92cc6ff24b115fe2b9857e940300a450051e1805a4782944c48d251125de01789769227005c48945f5809217d2248c5cb092150d605f966ca8634eecb1f5427887a58520b7c57902dd50963bf95e6986b136461a5259858649629bfc3c72cb93f5e331915e94d73f5c9bf80fd14d532769818472964f12dc1648c9c90bf217ca054af1ab9a2bc406d8b2686470c8c9e353c3a8164f0cb3254238bb61d94abd540b88f2502a99dcd0b2676349a9afc41108264d7aa0ed20d23760b0c837541780e23d62a05c4d32839501642c9474a7e30bb45dd53eb80e20dfc0c84bef995e31041228beea7d31b0c0454a6d8b0e134c53653e38baa51a29eec6a31b2d11fe283847f2a8a53129c3c43109a64e1a4ebc2831fd10b46aca89d705a2279a9ecd22b22d608848ce49db93b6149a792c5810cb258c24eac2a1096612c428787d4901308745de402980523c9440442e985d20bcc4ea42dd85ba5532728c43109a639423d3c7a714512d6e9ec82db05da2d6a9ecc9e305aa271a16ec2dd05e6278a88dc4ff27d1207640e8256a117422c888854122354f2e15790ba92df4444845896f22354da6834936923594f2614f808aa78b42d4876822d1ea92fc65f890baa7834f048804ea5853a3a929e0c3ff21c94ee6a9e90de81cf51dc0738026822701cc26f8112a75b1e8455b53aba766043297ed2fd1a8d213610d916a8fc31f8442653a18d56022a9c2c7cf02293b9e7738528a6f316f43ca441589ee165403980d9082a1bf427b8431290a217443088490fa2114c38b8112a5871cec25692c309614dbe12290daa6c3040c871535f899e0312980c4a705454bf666c87ad1aa14ae614b830c95cb137c572515fa5722f128acd15922be45b41428ffaa2bf0a04141902ca2b340e48bc827f24653e061108f80a06725544314b4ba7622d2a465c6e5119540868dd82bb20dd40065c38bc90f4e2ef24c6cc410f5a312a4c0c9810f5a263273cce79200209cc13a9032a00340848f94e79a2e6457c13c90009203240473c8267260139e68ac916a897b39e497e86c109794d164098f2f02554bf69a292fd008e4f9495453459cf20c1c9a290f8a6b7473415b90629fbb3f7479a818720294d1e3bf83b09b5f104c6d75345a7ca46c674d92a8a03747a480d826d23614566480826122b14c068e3825f23d54bf61838e79011645740459301060e39e497e5301860e39e4980530ba2ba4bf4980c26704e6432a97ed0a504c2428a8aed0a921a2097c87251458822104c26380c49d4b022c71fce3f1d4a4514130827b22a145168ae826f22893a9671f94bf05023a92619cc330115404680892fd202a09ec81252fd850a09e48f25011a3c6408c13e920a960b02749938af9abd21e5a576d2b515f22bb45824e799b3e52bc8088e78a5f3027412c52f7898e392434f84c8a5c738d423550119b3e1adc717900984ae029c0e04bd58b962f5273ec8c51cf3577c3cb45d18c5e17426dcc7370c9e1cea6d7c41125c603126d5c5bd2a8a4f4261bcc371d3236bc1368e78986f30dc73e82791b5530de13182611b7130ce61990092022098c61b5011a012472c13c9010a01309ec13e826520114bae39d87330bf617f428686f0a5d30abc8c052e58a3e021a971c50d09914b860029108892713a420b8492a1b7001486d52d999d64d42968c2e31ea94b26a5a8b448ca7194c33e52c3809258ea494c4791251449e8959125088e449a95fc5fb28492a5695f8a9521714afe95f9107043a42ba95fc2210456429a5f8cbf1044208b47a752bda2023d6c12091148c4301c41bc8620925f4af418083031786272c2f3944114be24bc5e34ad180e62b4295ec3032be524be044867f125d4ae65e0866117294adea93929d8b8253728e0c60725d5458e0d7877f03820a241d74ee3938a26f435389c8985b30b44e284ed137930b627c84ef17392dae616960522c60e548664a599dc6296257bcb6b16bd24be5cb8073125d0f0e1c6808887370f0c1cd8af7079e0f545804af7ab522bda1bbc37506ee4a728ded1c10eda46f294ec37f06e629f2736c1a92812) (ReplayFast.packedGroup 6 0xd2c02c8905013a1ef49eb434b80523efc02c890505ea1cca03cc029069601e236dc64d0562015203cd0df27fa07ac482852b0fe6033436d807923363e0c22f8e8928791b6e314868521be07ac482852b04ba02740ef87eb0fea21e43dc86b10db639847c193d703520b7414e47f3920a0274ab1954900c61ef607684c1035207ac14e81bf29f2218c46794328a5732946c342dda9f20b721a5d3fd00521ccc1a5852a80ab1a1402a87ea8a5724142fa80cd21be02740f5852b1f72466c9eb846700b20ac4a1e8939029e537a295c68504ba077c3f588790a561b6e32682b10db514ae4828f8308ce39ea1a5c7f70e6507de068808a805300a40fb848522aa47bc8f886850dee0d2c12e8e971d321ef21a5c6292aa214aa0fbc1f706963904045842f0f7b437c215c905013a068a1a5c08b085e0bf686f8905013a09dc77a81a283ef230c01440538c5255da014c02921ca014c85441b7887a10aa029c08b005b09dc88b402980521ccc482825d00a600b49fe80c7146605260849112805b00a412e80530e6600b488c93fd00f30ac45ac4053920a45548f791f123da0d2c3148bd30a561e243fa91f310f6381c21e844b2c1247a2016c25d00522414016911927fa014c8b79079246642f496291e080a74ff4342805322da416432382b7217a203402ac8790db5014e9fe86290a561fd43f6887b101e42f483b8d7d1c0e10f4225960920e500b688c93fd04ba00a43998905215200b491986230c8e47843fa887b1c124cd421e844b24765824912402da176241412e8bd30f0e046c86f809d00c603a4726821126b22e02014d0e5120a06dc02981f70116015439b93fd159e378c3ff87bd005a09dc3428a7322d62c9c25a802920b100b6916916f021200b403c843d0892052491240299bc61fec40682b1011610bc48290df04ee39048b581091bba30a4b2a8a6f05fa50e493e802883ef0154482825d03ee47ac8aa91ef23e21be4016852b0d0a18a432687eb0fe61fd443c88410f7a1ee44bb961f23d2052421e807909b21b620fbc05527fa07dc91c922f22e20424016852b0fe621043de897700f2489c21e814883ef378c15887f90ff61fb440682f9021245ac295922c80a724140db806d21be07dc8f5915523de47c48c4805304ba24f483492f109f647a2029c02d23d614ac3f988410f7a25dc8f48149087a1fdc834805301fe01e20fbc905036e437c0fb808b20aa24f42e893fd0e6e01b409889c4a5e301240988f8683ef4ff448281b70e6e07dc2e880c71389174608480fd20e907de48281b70e6e07dc86f436381ea03a20fbd3fd018e07dc8ce8109146507de8a2809d03d6195403192f101d24d642f48b5d140106de87281f70bea0d8c0db85d0959f48e413b9170836f4ff42fa836321be06dca2c808b173a53a45e041b7a1be046c04e86f3036e12d453745d1959e41e491c916f244a00b42e84acf811609dc85441b78116437c5399239036e1a0c12b4a7384ee45c434281b686c70974539871104ba0d8c539d23922de378c016931114e50d8e1b191710d0a19346f182b128950d8e12e802d14e61fac3fd8de3223107de86f8363159e022c0fb91ef23e21bdc5ce86ad28b22f020fbd3fd159e022c82a836321be2e740fb945922de1ab45e05055a0aa44ea567c36304ba52c4567825d0caa527c8aa91ef23e21bdc5e98789265e47caa4fd3fd0caa097406389c501fa41649978d7c959f46248d091a30df62b3aa47c43d0ced4ff6388870524712d76a4e93d10f2d0b7694382dc86c7437c1b1808b27fa45548b79171227624f482c82b716a21ab4a2c8b5ca7fb0d8c04586f320aa43940fbc08b21be24f49fe85f503ee027493a8d8b1b1e37741a792ae83ef00b404580fd04ee482c91c922507fe0adc31782fd10221fbc0fb53fda0d209dc83c5055a31209dc8d043638de60974a588363159f462489d91a12346417429592c521790d8e1b1915522e2416407e82b7018e26da1b1c25d0de600b41b18d8f159e186c31995571afa1fd43f687b9101e523c82a4acf9b160d6432a821500ce4ff4567867d0a3e272a567c0fd159e3a5c22b53fd9bd2379c22b43638bea527c31781df0fea1ee41b186331afa4ff482ad1ef23e247cc34290549afb41e4a57878920f90d8e32a85f5293e077c3f6880f06c635f4a59c43d0cf935f60ef87f30f7a00b46be90e486c7195410a80671b1637a46f3906920f623f4838836308ad52c63fb90baa7fb03f49fe54afa0f62f4c83c549f805a489490391e920e618a41ff949ea7fb077c3f6880f0c5e00b485e93fd07fe4832a4fc0fd27f9523e85e80fd243a0fdc9fe547b807a048cb3752dd8d36493a336c66d0301493e1449494916b017417a489388ba4a8a448c72b0c6250d2104c6230c9237dc44888930ff61fb41048001249d18b6316947b116916061ac858088eb1cbc23392dc88b359bc042845908ca11d217ac03d024a0bd2478c48711e113b627684f589de13d2a2cd44f1609153e2a78a10a89b079c03192f128873c4c01341b79bc606dca2150bd81fa42f2703c6f51c0d4f6e31e829511554a661438e489da700d494c841c908700d413e848d10864a22279c64f27b513b627984ed1da54e86b138088a5bb04a429640b38c3a123405944f3942213cc4fe4ee38c765132726ccf31dc60b6c1798b5899e7)) (q (ReplayFast.packedGroup 6 0x46ea0f8c1f30002011ca6893fd053a01e40f883370f360ad4399834b13c201e49fe80fd22fe31121a5cf45047e41da15ac001008e07cc0f88337053a534431b8335253624242f7879b056a0bb41fb8a251cfe0d441c785e705fe28d43d68a2a85ff1e843d342fd81fa3d6a17cd07920e640f483e906d0f1225fa0f8c04729a20a7403c93fd0412370417e825d07d607c4950880d05f20bea0f8c1f1047648348dd880520dd0be617c8f5a85fb4f0402394d1053a0ad217cc23b29010bde28d8206856b01e460a429da7fa0ad419b901f0f361fdc399829d08120bda14ec2ed07ee0a7451842f7a7fa1fdc39982ef93ea0b5c17742b58fee08261048fbd04764822104c23f047a3eb20f9c001008e53449fe81f30e66082403c8b588413082419b901f0f362f0414e83f708122e0214ed21f0f12486a104c9c5081607ee9838b8083e7011c9fe8dc1017e07cc8a28737289a2714080c5d11e8a04047b041f39b82011c003863729a2079c32a86a103e6362c32a857f06b2115a0f9c04729a24ff40f987f703bd07ce02394d10fee01e41ff930483e33e4c7df81fb1e89077e7d6906f241638f48dd4079a6b60aac154907a80a747247de92331c7a41da016d1ed046e478a000d0e5000200b402990a9043601e4787905480f308cc13b923280a700b4000834b046242a2016c90501160344045802d21524ff400090df120a08cc117821b00a601e482e919f23264684a9d919b03be1cdc8ce8101090e031c50841df824a0bd4233805f0112179c0cb81658a4a3c6c2674079a1be241400093fd00a608bc119803d00ba3c3c399923520ee414c779920900aa48ac25b8101018e02149338a1a80ab017401e812508b1014e1178233007a027408b8059010258943fb88132a9248241a881d6805b0004016917104623f02016c001005200dc32a87f727fa00b439b805322de45ac7b9905909f645a431a867880a71fdc118822f1e8a3eec7d682b7020212dc6c78fb707ee17cc17b82fa806f00dc7b9823f22d900de11982311f7900b6000802927fa24140168053006e45bc7b990590d0a08fc11d80fd056e45b48b085f50caa363c8b491670c4e0fdc17d880f10fa1ac43c4932f22e500de0168001005208cc118822f006e3ef2029c02d000200a49fe89050e6617d432a805322de3dcc8b490590d0a08ec31380fd056e45846c7916707ee0bec407887d0d621e1c3c491730c6619f428f851b0dbd014e399802d000200a4118822f006f3eb46c78f45056e3edc1fb8d8b070e3052016c0010052437c482809d023655244098063042a05f4302825b07ba169a014cb490462086c7c14001a1ca437c000802d1c8200a2016c2fd000100a6217825d0855000648281f7000200b48544001a152446401480790ab2022c48280c700a64ff40f88001245a468483c864d02022bba000c7ff0d0a00dc0b2953b0f7a0154450800105ba0be4408880d0f6621e4ac586dd096e41720b2c6850fe605948cd8b2720e500de31487ff233a41d4326805700aa077c4509221006e54ec15a41f180a6241439b93fd21be07c49169079056e0a720f8c03d013a45140f5862903e254ec104852b056e41dc0f986470d0a1fd43f687b910f6203c4638e0725be1e8447782fe8a5707ac04e9145007a0a7410442dd8202412214ecc2913c213642758c2f24ce3072104c05d245641d432382b700aa228401b909f029e02020f8cf0f03e22d6415b90770ff641ca0f8d22b244241d432381df056e0152029c90521be07ac295911900b2241401e90df03d6451493681170e6e4ff4029829d2a760b740f892332342082421e943d2626519a16ec2b1217507c6314953b0f7a045c02a88a1000200dc15a81f118510ad6915919d213e19ac938876d24610a7688b87f302ca466c91082b103e317a441a416583be121c36d919c80a7016448281170e6e45149fe90df013a1fdc07685e9096a2d6415a81650db218bc0ef80530fea48b4919887b088e38220b2c90521be027408b95490bd200f40f58059004e07c40b28815242d07c648290df013a045caa485e903d600f43fb8059004e49b42f6808b0816445432381f109ba4f1c938829d0f360b7441841f1807a075ca198083213a10f40f846d9902a4882029c68503be1fac3fa88790f72014c243922b0c8e1b622acc0291eb5059603181eb09ba0d449e3821902ca156241ac9e109de30ea40acc2d138a52145ac47fb888e23c203cc90521be027403c825d085e0bf472081a285fb10bc12e82fc883b18bc01d841d2b1e37da03cc90503ee01e23f9c0531136227c3fd87ef03be22848cd80010562562a03cd1190052241403c81251eb501e601490df120a01e40458f87007a0d2e7b982771f7d01e603c90a885ef20d440a407984ba4ff4014890500f20bdc399834b222e1ffc3de80550fe51ffe15882b720b91fce0ef8f5b2222117ca3394510a591ef6323864d233d0d2e86f890504ba0bdc88b809d03d618a412e834b03be228401b8b59056e3d14839903d00ba117c207816528cd0d2e34287eb0fea21e443d8b59056e41dc3238e09087a149c25a86d885ef17d417b90bb069641e491295af2622077a1a5c2b10c9a17d402a81df22210bde2fa88b51f723d140ef82b70fda203c47e82f71f6e0ffc6c78fac80f300a448290df03d614ac03c8ef71f7e) (q (ReplayFast.packedGroup 6 0x53e40d782fd05c219d448895a70f0614dc12784c505ba444a17ec72302924e4c0cb8f5a85c31b7c04481491eb502e604e80c704ad00e610385e700720e3c2f1890528a2437c34d80b9124e4afc39d85090de107ce17e904881733c4c2f185e7270202242ec809d03d617a428480c52ae602e41a1815f02fe009c9a885650ad215ac035836f206655f205cc31d0ddd00e6482820728a2437c04e869b00721cec28484832ae607cc04e8345067e06ec0a994ad26a215ac2b68ceb06da02e20f9d2bf0de102e61d38747064d00e639185e8805f4f2c824400185c200040178039017249940f9879b0fea19041f641f3a4ca47bc8f886f703e65122170c0b9007200bc00082e10f3619040f883ed808e034495442e185c247ba1f1c04107d902e601c802f23de47c437b8001017247b422e85e703e610ac8f1840b0ee612d45df41f38bce4a048f9927f03e60f8c25ac77319ba0dfc561445da3de580c170842b08150f8e19b91e285c347c437b8458817300e401791ef23e21bdc00080b9005e00e4000863723e219e432a91891b820a348d682bd23de47c437b8c46853b05fc1b540b9a02e3494246848b23d2224c8f5403980021ccc05c80390f4e1faa01cc0010e661cdc01791ef05c20a7495191e9066a00e484c42e1881602e63998737000202e428a87a70db502e60008737005e02e419a90990856081c9c0851b0bce4a8c04491e91c4a0cdc7cf899f0a8247ca14ec335213211748f480398c4e00e419b832923e613ec8ef40b98e6618dc39b91ef23c602e49c0851b0bce4a8c8f4867d0112191432a8f9f231208a41ba834707c61fe441d82e1053a405a170c48d2512294c03989bc853b47c48c486f7008e5344a2f91ac81731ccc31b873723de47c434286f703ce081c3c381f10f2e37042fa877b0efa0974063828d23d20a7429291ad0c4e19f425a925d0c8a195444d918910f20af436e40b58c9a516a017c001005e1ef417086350fd9000e05a800301711fb69fe87ed24ca51443ea9585008e0344060833701162f3495485fd04ae473c94182e3299e28ba3f6d3fd0fda07c422c47ed808e03440458bcd08ae0b8c5e14635819259e2170c40b0f7a00bc3f682e124ca18d43fac79b2bb61e5c3f9c3c9287d1fb601780010f7a0b840f88a0085c3032406882e08287050c19347bd80021ef4b3c87bd0e6e00bc28a800108161b6a3dec02f00021ccc3d3c0d11b81017e04586df05a621c2017c02f0e66017c00087eb03e218d69fe85ef99be2f2c3d08d62805f017c000802f0bde1fac9a0867f2c0611a42f545ef800200bc02f85ee8c5f036453645ef8fd61cdc68a84670bde14846cf82068bdf02242f381590c6900be000805f0fd61e9c01780f50002017c9fe81c5066a058c9da862f0bde1ef23d3c00100be1e9c3f5d67908151ef681190111f5a48349058a97240e00ac05c86270f8e1ee482f47a78e6e00bc290800100be1e9c19a86348f4f00bc39b851f000218dc33e86552546148407a805f0c6a1e9c36c833b07fe08ec3cd8b7d02c60da44b147a79f5a408c808920d152e464c0158de3294602e231ad5db040d00be000802f066a017c0e2402f881600ba2f7c3ff04762e0217fc7eb07fe2a5c4de82d513bd00be000863700be4ff417f867f0cf21954b0186350bde0cdc3cd802f03e518d69da845d0bc917be31787a70c690bfe000805f27fa1cdc3de83350fda1fcc21e845d0a3617bc3d395db13f60bfc6d787ad146917be79c8fbf1f8217bc7dc92890d0a1234313883c8fe70cd495185251c4a0cdc3cd87f3211628923f9c7a71e723efc7dc82b522fe12341768cca8fdb142421582068f7b1ef421e845d0fda162c3fb86d90206400c811822507fe2e1a3f6c7ed07fe27ea3f6d0232416210c90347eb937227c411d8a968f7b18dc951867d0caa1b643d387bd04760ffc4dc47bda3262a5c11289bc8f6726fc4ce807713fd1e9e0818fe88db707c410346d99e723efc7c18fad1f72088c1ff848d16f91a8679c8fbf091a3ee2323cf39020e3d8231aca1113ea0ffc54b462f9e723efc7d68fb907fe1234663458b8b163ce407c8f448be7040c814429f853e30ca2f7d65f1e7117462b484ce8b1703f40818fd883e31e6c19d95da82cb162c2e58073132d017e00081f100be17440929145022e1ccc02393fd03ce031c05d93ed0bd24aa42fe86410f36095c0b245d180be07c4000873327fa174422c85ed8bce510404441658dc601e46218c3b0f3e311202fc1f10002345406381f100024ff402f873702ca17466cb879b0b4f0cec0df41658cfe510422c405f85ea119c02f80590112179c0ac816483e300040f8852b808e031c95485fd018e022c05d8257293107ce5e08b810f422efa0f8c1f1000207cc29585591f7a089c7c14559847e08948cf452b800207c40f9804727fa00bc9da92850aaa1cdc2f28458805f00bc7c18fb904463eb419b8335065245fc7e18f4d12fe3ea2017c225047646848cd9193005e189c19b833506524694848918f09f715043c492d288570cdc3cd41f3a7fa07cc2158733066e1e6c8c18bc088b335849fa8d6288af28c4513879f145d10ae0f98637066e0cd4484929b06971e6c8c1908b17650ad67a6917f1f863ee42a08bb283e7102c0f9429d8a0e0314ad341f3808e53445c393fd07fe3eb4906919328be) (ReplayFast.packedGroup 6 0x1cbc72e91450af6576c15081eb04b61a74ad3808d2c520fb4032854b10620ce4019867d0f36576c93885a519e202dc3e087ef0aaa34640fc8629083248922d2c6a12c8e2a5a2a5c3e107ca05f4a8e86530a9616922bdc72f060a15dc05f83ed0c8e14941f09191037e0ccc2bd939b06d515ee8a2857b0ec6131cb2548a1a89e228473e82a091431e5c3bd877d289e2c14184812702321cc4a4e8e5d0c8e0fb239ed1610e7a482a44fd1c322ce09ac90d483b845608848b0467d9af22e1a074c00101d220ec10383030cfa18dcb3b467d800203a441d8207060659e4183867d253e37ecb1e889f116a228436f48b5915617f4ab0950f04ad2286045887100ca02bc5d19679257901960329002913f4c547608dde8cfb19f40004893a51e3b042fd92a890fb084c10885fb001a4aa243dc041230d20f6244902e907703a4000895f0526011c3988127228615d40698099255217ec10a84b78c8e21c2074c00101d212dc1818206906b20c411c8fc11e8a0b2c7db4831a2e2416416591668e8f1d1c1109235059241da141d0791fb20a0c82c4815a2ce486c14190269023084410980171c01203e0328747050648e416490788e771cec8d045158a2a46821a5d16d04d64722074c34b01d20bf23ffc9d915e51fee83c87bda0b209ac83140e980020d2c07483030292434482482c3223119a67c98fc105863d120a4cc151d763132074c0e90e62049c38880bf019a0c0c0a487bd0fda19a23fcd2231f7208b48cd47eda8ee42ea334cbf10cd114963f6852523460ae48e647eda386487415e91988f7b07a43d3c81300c6510a388ce7b0a0e586233ad19f227608dc8c94525858e0b048c0434b80020a246ee924f013a49d434f80e90e62049c8a1889d0002049c0d79143024e012401e80450cea1494212834a8ceb176c5f0834ba3522fc41a544b793ae022a074c0e9060e081a074c67505421cbc10383030d3e018426580e920f248e4916902f01f612dc50c8a1f0f3e2872074c3030e5e018404580e90e211d1e8b882c920b11cee8018283227503a636f887101d23f6403280ff20063c3c79c40e9850603ec82c4065a0620b247ec40618d3e07d405180e900c20194263937501dd0a861508bf68e2345ac141902a8dbb400c07d905c8db352942458487205119d633a867d840e0c0c17e46758e5e027414491430aea00f433a889d1bba1a7c07486df10e21b64295867d20f603fc7e046d9a33a3e0c07f905c8cfb0b2482440e9a4f603a4263857d26e919d614483088c8f191c8d1918105864172323c647223e0af483d4647a39a0b248314635984a277c2718c268c0f45a413591c48b1f471c135916a8a5748bc16490748a2b44ec135918089f71db43c48d0a898b29b469d40b393f628dc3d08a38811f023c07b80b2896b1234769448381ae27ca23ec21f1f3d1176a3090168003000487243f781fe41a205ccce919da1e7c677402f8172191a000c00107ee00ba215c42b0436089c8b6442ba27608cc8cf43f78f361e5c34b944f2772365c2d343ed931a3052177cbe1085907ee0fd8cf305dd07ee0fd89c485f3031c045405f84ba0952017c02f0002017c14f890505c20fdc17c845880bf00bc02f800085c318dc965405f97ce0fb4023805f25964aa41fb80c70bde116420584090bd20cd426d838705c24e4c15a88d487db437c36a9337018e193c1f683f70bda00dc5e143f78e221c5c91943ed88b221c416f86de874f4aa4949836d8bf617f493186f085a30b444fd893f18290bfe2ee966285fb526404542afa81249da0a4c58f1305017e14686d4805f00bc000805f2b2e0a7cab9869b05fa4cf437888711b7214640a482af0dbd017e017933d01a2032402f42fd840e14549328db90bca4b0c23d847d0de105269d294f92af9014e00b8256805f00bc02981490a561faa0a4c053005e052400041dfa22a089c85d414982921cec17081df053e0be436f88710816102426d82af855e412217cc5d926a21594a8281c10b8224d20efd5ab03be17b443880970569077e02381e703be4d4428485690ada102c20480c509b601ac93682d883bf56ac36f887103be03f482442e1a74a06a416c840a8293193c391803928821b7c43882d70292040498b82b52b560abc7ec810720e90ad61709063054a41720a4c72302920a7c05c957d014653e49eb8646829318dc391804708160e349148337066a242494d814905690abe07c82af20050b8615492e885bb3abc6e68de883bf3d141548f9281730424081902a80a7081c000802f0bc600e439d85090bce4e0404492a30bb21bcc029829f0d362554ab986f10c0e02e4abe825b1b9e162c0468db71dea3bc477480b31b0d02e605c950901de0cd42c582ff0db1014e0008039040e179c04492a32b56077c16e8053071e0cdc19a832905f251141f289ab07ee2d6c90c876d243d0b7602380c503ce559c04c93a503524d44a0481bf0ad6494419a832f06d60f820efc1af017203bc16c80538412077c02983ff0ee62e0a05cc2070bce055c1c7820927822e1a01cc64f0c6e19f2017c00121be241404e8039005e1a6c2ec93510aca52a4204848304ae218c5f2402fa1be00e4482869b0172102c16e873b05c253e443893a50812136c01742e1813a1bba16ed0df120a027437787230c9e437c482869b007202e436f840b03d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd4150957314c20b7414188710dbe0b2c56a881506a20232074c1c3122616ec0d1406580660144acb80610542000403280e90a320b7428887f50e4e40040a4958509360bbc0218f0085df023405c835109ba36444528211042637fc0d483a3001a17ec17742dd80c649ea074d5972ae61cc2030c0610066014400080e903030c0c949958481d30184047c0510db50186019805100020a84030830301161a7c39d84b10e4e144407487f510e10186028803300c214440474061800200cc02880650fea023c28c806081d3203ca8281f480c30184800408faaba12c2032c72f096216f48db406197e24e842c7405180660344028851100c2019428a8dc125261cc404b846e80cb018401980510a2214ac06080c901a21b54a2c82570d3e3774408893d0bfa183421183d70ebe21c436f82dd03463be46f382cb1dc9018601980510a22034406780611b824a4c954836d0e61018601980510a2214ac068808b0182032428a949b28b2095c34f80610e6217f43068423095a1d7c23088710dbe0b7430380e901fe379c0d14051800214ac01980c10192033c06883a71e0201446e0887d253e45f494992a926b2498c2fd85fd1e0a5524378879b0dbe21c4334848320e641dc83e84fb20f1014601980010a560e9c06884b700a2377440883d7063a50ba028c0d10182022c06780c91e02181c1a580510e4e195c3e1956700ca08549ac87fb089a03fc04789dd13fe03744d6408f88f65552028c34b0c3a121437987310a02129c04780510ff606042258839108221e44518629011a08e4200916f22e220c430d86a514ed18a65a78b8b01b626ea30dd16f22921a1c35744b780660344060808b019e032400083a71e02181c0f4872f0caa1fdc5f48b5d096e3a0c12b44b780ca1fec07f86de874f00cc06780d1096e0e9c00084b725ba145601980d111fd12de000852b0066032406780d10a2a12dc6e0929325521cc443892630bfa17fc004849f249e191c29280ef07b206a43c285c31cbe384415e8ef8896f0004019852b0a2a034404580c101921bcc3148731094e186c0448e7b096e4e546ee461b890a181c30d866b034639847218eeb0ca63bca335ce5f1c823ba4778865388961072314c0d10116032406786f30e5e18a40448bd90d3e3774256815b2c7518a6068808b018203240678bd904ae1a7c6ee927500c21a0c25681af2c762f847308df91df63bbc5938de88a2b034404580c101921bcca2c879b1b2e45f43148731094e186c0448e7b037e065c2c785148c3712145f8861b0c0d18a63cd93550b7a365c39784ad079206fa28ac0d10116516431487fb00ae1452314c0d101161bcc9aa935728b21df439e834b0a2a191c3b9861d0cd5186e1a5851500a21874324844b0cd9163e33a858f241208748b646079b12361c0d185a48a5700cc00080d101920c2217ed161043e464a0fcc9bd171201cc52940fb9f763ce407d8f4481d314ac8ce40b9906a48d483b82cb2431023e03191b280a3181c91240338de6000401987270e4a03a417e81f9060e0c0c045929300a202e4915922d2056488413891c7253222d483a808f1ec102e618186f30e4e1c94074830700a259e49498629017221ec45a80970e4a0c0c045861b060e03a436f887117461b7411586528c3748cc8e48271205902e6949846f01720c6635086d880a34a4c04592dd008e15d406992a9013217ec30d821500a20c649158f61245a46748e3907524420aec0a64051810202142d1805108d50c662378319238a466c3fc9073057644c218cc6a101721a7424391cb20f2468418c8fbe8db3488c2268fb88c531b6491286d910790ae615c86288ec72e3c350c44708923ef227dc44b09f51a7691984872445194e810919285fb000401981f906060bf4150869b04ae005c04a82fd0606022c150869b04ae1c948ac83070d3a0c0c04583070e4e272c5d18653015e40aa34ecbf10b1e589ca8742fd86060bf2329cba309de2ef20fcc00103f200ca311c6dd0c4603ec83b822120b1188e7fb82212059187630e862322dd0d2e1a59232858b48ac8b582391f750afe85490bb044244520fcc20701d31e6c0fc80e885730afc82e82b920c50afe16282bf230103a63cb85b30b72513c07483070606022ca8681ef0aea025418183070116543439380650e4a022c0f7854b0ff615d4329803d17da0202329cbf1139603fc2d2cf731f7e09ac7c940e99b2e07043cb86970b7a1c9c07482fd019a0c1439285a50cfa2fc437195ed2451169696e944f1b2e1c942d24629a0e2466415d91c28b4b19f41f68bf12ca6163c2d2947b0442460482e82bf233207541f245a5a29244ec15d90588b1f20ec33a42fda5ba0bf2074c6570de2555410a4033800203a43cd803303f345f40f8403381d21e5ca27800100660c0c0fc808a8af70e1c203454b8aea026499980d3008a537a0fcd5df293101962c7922c806703a46cb80010066070439888a1060a1e5c3be944f0aee033405f8064811b02348b68f7304824582046c54b046a08dc7de40659e6219f41f6806503d207e43d3808c8a97482411c8fac811b0fb40468835083348d48e482c320ed07e62d985b91c063cbc98b805d010a05d423293ee811b07a479882af07c901965f887110c8d00ce00080e911420c1412e87970ef61df42de85b30b72513c3cd8d97293a) (ReplayFast.packedGroup 6 0x4395869d005203a4717861b1bd60712357c0010d3a00a431880e90d2a1b4c25e849b0d4b1a5480446a1825e4fcc02c93f68d3b0004b01872b0c8e19f234bd0172006086c7fb461baa1e064a24dc09d273d10ce7208e9704ea36da014c029093657ca014c0010e5600a421980e908b212f436089cb0d2a38bc12b80a308b910ce00096030e5600a433e43f787ee10ca2acc299013250da22bc2b502910db631e86c1255105be1b6816f231103a630d80e90d420004082c1052c0510ce8f886fd23d90fde3828717246905be1b6816e850710cc22b416f8ab23e0a082c95d0fd503a60b786a1020a12f434b82830e72047c074845885071a840b780010c361fac14c8dc0820b0fdc350861b00020a0c082869d08b21b7c43d836d27be3e0c08191888d3b186c000863d0d824aa402583f703890416000861b0d420a0c1fb816f0e521a7436f802f00824e0c914402f805e3e7c80b810523d51a760008729228a186c350828307ee18f40f386b70d824aa4006804b0d390a0e15a869716be279c360828287ef00044ae861a86c30fdc7cf428392ba18f404592a905c601048c48f9f202e0db4082872923d505be350861b0002081c360808b0c7a2574954867d009601040b783372ba105be1b0816f0506098c8c446a18002186c4ae82950c7a59da34ed291038616fcaa280a08d33031c3684697856a21c233cc651145919d633a87030e3647c233ad1eb0e0a48ba30dc61b0fda2d7a134d16d205a09a48e4466da2ce470c13490268cd759ec7f44321a6820c8230dc61b0fda1ec2329d4d51595194651987a9146d186e30d8647ac4a42a2215d1eb109a46721acc42b2312547c8f6402986b200a48c4461d852e0464184461b80021cac15f4607970e2f0c3d78bbc81ff03fc7ad42fba34648d4110917081f3189c15b86fb04fa03e482f92c705f5176e31b931a8b170a346ee45238caa544a03cc07926d10c96623832514660b5c9b44209841247b48f182411f3d12de02e852327cd00b6623832514660b5c0169154806f00dc8aa8f9f047247b2165c2cb23cd0fde8f4844b23d9040608083f71f3d11f625b8f5a81f711f407d452b8596311a046c08d06a202e2029c5fb0bfa014c10a4525915617ec98b452387163cba28ac5151eb503fe82480ff222514568a691148a0324dc92c445d8b16117227dc0f9209113760398f5a87ef0fdc8f541f383e6439225bcfe901ee412223ec47d205603dc83a447d820a03fc7ec447581fa552a15ac2b5147911665e48bc70f3e2ef2211c2c701690db678b8227044a3ef21b0c361044a088c7d643619f3e08a48f14359805211f48aa40e981d242ea177d43f0f2d0a0e801902304523ce20b7d181237608a47c940e9a22a08b47ad405180a21162033c637060246c2019d50501d10006019806700020142074ce910ddd019e0198459000300046ce406595862b143cf8aba80a30144adc8d5a80a31ea43ce8d5c8003000402880c901a200cc18640619cbe3b2c1a48eb480a300cc000805112be0a4c8be830d0f36049c030845880a3019402880e90cae00cc17780970cae1f0c5f384b70cf20e1c0464051850600040288127006614a42ed852d01d2019418680bf019a1374773935f0b6e16f43cb816f00ce108a0b7c1e91c063cbc98b846502de508a033c4b700ce023498480b880cf195477f8d8b08c64cbc0338f2506b20d8419f428380660194141865705de0db2141c00100a2049c01980e900ca0c3405f84dd26be13ea028c0650066014428a80010066019407480510a022f74091811908e9014602880610fee0a0a280c03300ca140428ac65705de1162280d14500ca03a427dc1e90066000418680bf019a137423a8e0300ba3cbc04285a3029e0e2c0bf819e88eb00cc23a845889bb204c9ac954888eb00cc0008c4708ea0c94253c0b90802023223ac1e90caa2d721d3c123007a3c02177c7970d2e1ba2141c64f0dda1ba45f38699283e4b320ebd1bb241609ac8b0406581d200cc0008283074e129c211812703ae0c3423a828900ca261c17782b880cb019449744b7abfe2ef2253c3a700a201840198be72595126e85d8f5b043e42a2219c4330f521e745154433ab7628a2211c423189230f2211c7a9187d0bbe20082ee874f0a0c1b6c03308b1075e186828903ad0a0e000803301d21e5c3be836d074e1e6c6cb944f0aee16f42d985b905062d7c211939b0b1d108e019800108ea52749658064874f0144967806086db0004a2787970efa15dc2de85b30b721e6c074803306da311c141c1270a5214b4219830d03ae02fc0668463293a4fec997946d259619441418ee686db0004a2787970efa15dc1b680c711fd0db6000944f0f2e1df42bb80e90066311c1b681d7861a02fc06683a72be60ae45f880590102075c9eb43a78802163c497436d8b7a5274186867f259651ac292864708025864177c08f125d03a601980e900010a0e17f931c830313dc5cd40e98616031c188408f811e29948c9408f811e087cb239160811f3dcc10e8fac80cb019437b916f2342087c7df4065a34645c410f8fc080c30184916870924550186387871524650146028922f0dee48b2028c7030e1e48e2019c001006601440308181011e0186030803300a2565c00082a100ca0c1c18192731022022c34f8523096203a439785111822)) (q (ReplayFast.packedGroup 6 0x17ec4558f2f110e017407f910f09822274202838b010103fe25b840a805b0fdcaf983250f62188c159802c81f702a45f983ed00f238bc17d408d80a6000404680fb0dbe014439680fe81f70004029808d01f621c41ab86de856f17ec34b40fb811a014c01480010cae03ec3908283061a0a5c23e4101835e0eba07dc68f0dd21b7c38f8100811b014c0148001056e1afc36082cb0e561c84184872d01f638bc4ae8575042a08449ac865b099a233423782cf058a023422b8ad50ec641d2162c72b0e5a11bc5af82c506321a6431a42cf939602344f340fb80020adc01482cb0e5a014c36083090e421cac04580fb1396279c253929f0a56140a165c001056e1b0435f805300520b2c167895d0aea3bfc20ec0370cf90b3e165805308ba02a2165c001056e1b0435f805300520b2c717895d0aea3bfc10a80370cae01e45af42cb80020adc360808b0d6e1af4029802908ba126c4e589e7059e01e483491f109820b2a15bc053000219e423e92b90002014c01485230cf20adcaf9435788ba38bc03c430586ae160215bc45d12ba00da05cc54f144d014e014800100a6257405c81231c5e4c7c15b8721060e0fb416184190cd208e433e42b7800200a402980b902464c7c14b895d06160adcaf984a70f6102e6000805312ba02e420e8e2f00f20c1439c8125006e2d7a182c029017200043948655060910ae33e84bd08b1107600080b90e3e00a432b8305a62e04c205cc053000238bc0148961083a01e43d8405389d2081c05c8053060a0004014858f08560eb6464881103261dfc1a8834f014e0eb2215c42b017213a402983050a4a041234ccc1b09aa305a2c7c00101721adc21584e900a60c14045872b00520fb433e90090a0514961038001005219d494f808b0e560fb4281867c80a702e421580010052149439c851909d2163c0458699221e10cc6c0869500a6231434f88190da51a66000862300f20fb234bc6050da5191e000863d25520104104867c8b1f13a405c81b1000113a605c8307005213a49a283510811149632a872928d113a69d180b9ac061494274842b005200041808401263e57cc3d8852b10ea02e2295c38710f91496292960285870b0c8b8452589d210ac01480010602022c98f95f30f62140c4648a671021140e20c941d048208dc3348525290e0b0e82c82c3229113a6b01840b085600a400095f30f6201e431180510a460ace1fb80371e5e0d4441882b320d208cc83b44c18d3a2042215c0290002195c21587210e3e51a224dc6570f86164c5d34457a44e41cc16191c4885700a400082b78d1e4c92159c2b323e214ac8f342b3856e0acc90e441d83d21a3c32b8be7238218621b6c6bf28550d66064869885a30a4424d42bf9c9e340468d84d31a6505be9158fbb089648820a4cce709d10416335808a805300040148e37029257cc0b7810506b105beaf996031c6e1a3c0b783010dda1ba421c85b10a0611ec2649521023a4d949498bf082df57cc71b830d052a0afa0a4c00102921b04014871d0e4211640ef90e4829300040a4836d02dd0ad691b91ba82df05bc01480010e3a1c84323416f800200a4390808b02de10cc6c093b104aa00020b7c00100521c840458e2f22b905260008029029218f4390871f0e3a2574017816f25523a6c4e541498052000438e872102de116401480010e3a1c840b781490e3e12f415a802f13950ad60a484bd00021afc014871d0e4205bc045871f0a9638bc15a890116ae2d4427789b6829300040a481b18d82081a0a4c149000200a438f871d0e4239240d882d106db18f445542fb815e5362168c08b0de6443ca9589010132045c01e80d305a21214255918922aa47a4223841c836300a40d88000851f35ac3ca41b18e421c740b7867c82930004014872105f60524360828f08ad052600082fb0c7a00a4390868f0362052440e82b48363000417d81b100820db20d8c00105f600a438f871d0e4205bc4ae845d025a272a0bbc17703610bee01480010e3a1c841ac90010d820bec0458359200238bc26042fb800200a438e872106b20ad45af40e98f3e246a014c00101d2188c01482fb06b210acaf942fb8d2e03a40009553085600a43508e312be61ec42c782fb0e8e10048cf905d23321bf429546a18856580a34bc00101d20a2c215830c8ceb0cdc19a95d088570004074842b0c470a3c31e92a68c37005ca50442b8c360004215802906b21afc22c461b800210ac35f802901d2554c30d8307200205243a390ba8c3703a400095530e5a10ac35f80290d2a116436f93d9249e188a27dc4fb21c910ae21580290c36191e1ac84588c370004074842b0516554c3968029040e11641838bf127b2126c31186de898310cc6c082558d2a130412a442b80021b040748e2f085513063bf81af1f3910ae00086a501d10c8640c84c112a900a600080e9005218c4000828f254d02a64fd8a370f5a28b2014c0a90002186c01486c900a100a600080e90052186c3238e2f2a764d0433a95f31a4a1a5c21584892c4102a630d80010c6203a434a86cf005238bc0c980a9064219fa323c61b00520004074869505164cb432386a102521a7c25784610cfd1a86074861b00020a2c18646479c5e000230dc0010c361b04395864708b1186e30d80010e5203a43958e2f005207ac8a286a10d5d1a761eb82548c37) (ReplayFast.packedGroup 6 0x38c0d781bf028e55947669395134e0c942f18acb154e500454f42ff8f3a2f0a0e3c2d701ae3d543109044836b3e7c3c58fa682f71294980415b8f1a3d92071c15b26b20f640bd93751c5a038caf582ff1d3e180430980c5122a24ec47a897d127206d43af81c70406235cb3780711f19056e07184fb07ae55949c9814708b2056c7358d5d012e31bc6a380010f164b6a0adcb3b028e0dc44388d5d158231bc6ad815b0ec20d9c6a3926f10491886a8793d68afb16ac63544fba726541419583a905121022215c7551a45059e63b8d2b0eaa28e2074c1690c41038e1b8842b2c364dd40b380e909f60bfc07188e312ce188448f44fb9c5a23ec17f40e989f610ac9ba81672c360dc417f80e301d2239c310879f1a5113ee2158e2d0cb653e217fce9f26ea15f42b9856d26ee0f649dd943105fe02fc0e2442b88560f5c0288303081110ae1b884fb0c6a10ac57e8b6902d2559463286211d9a27aa310c5c70c8d10ae31a84fb168e0dc431094eb028e243c3eb8823085621c4aea8d648c431b7c438862108b1196e18187a3158d191e2778d7a89f718d41b884fb29d639ac0a3879f00021e2c2bf88bd1aa113ee31a879f2aca13ea31ac38d2c45188e18180508c43164430ece3b075604f2303c2271ea117ce0d8823304623d8a2d5c1dd18d10c3e5a0830f1689163e5eb89608b03199c6454019803244e22bfcb450f3e2d1a2bcd58924d62f522b3c2f105be2d322acc4e301b60b5c3c9454b81b61e4a296c1ed277d1146296879f08a114b6ae98cb683bb31c43d181dc8a57177c292ccbb197105760ae819b0a4a00643a288ab0bfe0c9ca46452998ae300a292c19f0b46021400880410e89148e37a91f88a2b07b430181e70c2a1d7c19f450398e21ea463a447d88fa32d227dca37178e13a663a87551a5111562778454883b159c20e44d78b965912202c4d708090eb626c83ac858b0974162442b885657ca266c58727790e2e97790d4857f134c1c5411d86fa0472159c37f056505260a482be830303d40c044c78236156208bc11715d513062bc857e896f12ac77144a7868e188224dc27111e5123e060943488fb1ea465c41dd8f5231ca0ecd3b10b523fca0bdc813042205ec0ee40fba4ee03ec0ec44578a8243a222ac5c7015e1e4a228c7a9196510762b281a32bbe3ed220cc76f08a9101617580af01b211e408888570f9216acaec434d998227e41a68a908717105c2e5838a87ef1e8455143db8f422c821d7c4790862134c437884f091d0e9e1bf8077074d03b62c380ec875b0364ad887c9015e568a1d3c5950fc211421c5c4311c1d0d5e3d583568703158409f43578f3a3392192c32515950d5652287a1148d0d4e3798ce5250e338a1a6cce119a22b945884325959a1e7456343199a7e1e7469c430f8f3a2d1a17dc79d1a1d025e2e6809685d3306452682c2859f199472a42cb9d02568414e42c585d20b9c51741bd83520b1400e81bc858b06a40de861b001a006c02c82ae858713949a142b383060e041bc8c5a851717f4a70420980ee20da0d8cf5521da08e4852416f9eb24d847f3411d8ec20d32082c74d1a3103fe27b8073061e3e8207dc17d07c103ce1aa835281db172c4cb40a59eaa43a422590ec812f173c68c408d87020dd2029c0051ec900b6016807100ea2a6a016ca0700ee268a014c9f7172d0006000802d00a6023408e8029061206c418840298052014c046802d262e196c7978001012e0474076872d014903b6014802d00a6023408e93170cb63cbc04b80ed014b4d640779549014a131a076c029005a014c046811d00a2000418686c92be6018c79780f3262e4f6c3fb85290a5a1194a11838701d903ce0be81751d820202076cef11c8208dc765408d811a081c04680f3005a0004029955301f61b04045861d0cd50236016800100a600a4031808d01fe0c1c390872d06064a3c40985fb0c0a196c36993ff01de03b40be83db267d03fe028808d81e600b400080532aa603ec18383030d7e022c046866a81f703cc01680290fee1454af940f3805200b4029800101e60a54184863d236103ce14a887d251e18f4954800f12ba4a4c03180f3060e4d6444940f3861a16c49b2935901e5014e014802d00c60004ab380ff1dfe03ec082816f14021ce408f871100a6443a0b7c001005200b407f80fb020a018c77f956702de1ce4360811f127a1c44887416f805200b407d9602820b4a3c2fd88ab040e1b04b0140ff820a03fc1034105805200b40318eff01fe0004082895d08390416014802d00c63bfc07f8001020a443c01b8bd10d82181a082c67501fe000410486070d82191a07fc029005a03ee205901f08110236360854a80f3112c2f9405383622f4201fc31902dd00b60168207011a00a401f8f2f110e00049ed802d00ba014c028887108b20c0c03c869d113a3c0c040407980ba3bfc04b81050586106425b8237283900fe014808d262e195c0168053000221c422c86df00f20b5c71784fb202d00b6014808d00ba014c000802d27b64c5c7978eff0cb600fc35f86c10e5a0c2407d810511920eb453340fb9c060e9c9d785a325c500fe014808d005a025c02e8eff1e5e00049ed805306220c3414b828b2be61ec41618419046e50741c58081007e0712016c029011a01740298001262e3bfc32b802d0d7e1b0404580fb262e))) (q (q (ReplayFast.packedGroup 6 0x509c6a642ff95422acc54c80750cce1fc2151c6632556077690993d5153d01965bd80650b022ec47b140e9abe60e340da80e91ab60e340da80e301ce03a40d381dd0c6903a60b383712be60a8c56580e91a510a8e3d4865301d234920dac38d000e19e4a2893510bd2059c512859f2c3a13442f69371139606d414dc9cb0546268450886a5140a1db414d42a3939614a44d38a1714160a6e03b87f0836b28bc01683ce82cf4adc003413da9ea4382073c47d195d001e0718007060604f407380c729d6037c1c68e9b066a3d1c58b92e50255039e0738bc901ce04f4003961b26b20e34af58167159a28e46958d531aba01c4a5485e324e634fc0da8d0e81cf04f4003961b071a57ac0738bc70f3e272c5de8bb5174652a42f19273175a00a45cb81b5815a03b2073c007060604f4b0d9359071a06a4073829b0546300463789ed0bda01c416b81b48547001c181813d2c360e34073829b035210240c682a3146e01c416b8d5b0bda06d69cd81b4854704f400383032c360e34073829b0812063410194e702d657ac0d483710b2e047441288290ce21f7c1518071271a063a151ca250dbe285c4a585e314150a6e9ac89a715024d640d48ac126a210249cd856d031a49dc10182d7102613ea073d3590bbe1b7c3cf80e6850705a426c95b128761f5c2ad819082cf059c56641dd870e4ad404f413d800e0c0c204838701c60fa2073c4e92c45027e0b48e590756072a032cca3005a0f0a003c0070352027c0289273037e031c19a8bc70bce4d64032409f800e06a4b0d85dd01c6027c0289273037e2f6c06380cd02a617a49a894410ada149c93b899101cd027e17f800703524d640289273037e031c2f3833500cb4d44a20856d24a249dc20088132b21001e1c3800705360a0c003806503ba51446354065800e514414195f901c60e3414182a3297a001c1b880651ab232dc51a935d28ae051c3f380f10fb621fc09f85e126750196071838d05060a8c1b883cb034e515c3f387db00ca28a45dc813d0aba027c61e4065a8ae16442e495ff00ca56ea1e5c45119550a8e1e58ac88507001c141829b82c653aa141c00728a216ac0039451053657ec14d828302d6038c151879d144e2edc7968ca8854705ac5158f7b19590a6e141800702c63aacaff879f0f5210ac5184283871a0a0ca718abe85071e7ca6b400781c61a64003838d0506038c1b889e914fa319c6298b6715f623ac1e98bfe8507001c141838d01c60dc4a5e829b168a038c1b8857d0bd24d44b0e85830bda51040718371054617cc49795bf2c2517ce01694c70be50f3e1e78a248be751e464642a3950a0f44151457d945e2efc5618cb10cea35221e7ca13140e14a43f843c3991a509c64a42a394b6268c17883c3005a19fc2f98a9a853728a455e8d43177232ac33a8b36800f001c0b6d4eb066a37d418080c705361a540718d1c800f0a0c1c680070afa31c49a885e9288217b43ce961d1fae31845b48e7714fd001e141838d01c6001c0b68b39160e26cc56e8b3f148e4d442f485ed00e20bc4331961d1f4610041e78fc682db1e744d78b2d166a2b6452180710e9a4d442f494410bda58742688681162a3f5426b83391d562c72003c37101c60e34192816d0db21b5419a8147000e19a406895270b761704310892f169615241514621aa4e06941b880e30b2e1d8445d809f07a2301a0b6c6d5028e0e34192859701c60dc43ce816d27f22dd20b6c79d0daa051c1c683250b2e038c1b886a12a4e06940b6934f194105b60b686208dab0dc4071838d064a1b5436c8eab0cd11b665188d4b196619d45e04669871a0a0c1928669177627249a885e9288217b4b0e8fd727222e52334c38d05060c9407183710cc61b643348d448db34d442f494410bda587476392ab14463acc50446698cd219d451546d58f3a0e341418eab0d422edc5d78b9d288217b4357ca59284e2e42350c79d071a0a0c19286a11a8228949a885e9288217b4038961d2cb633ea350c79d071a0a0c19280e306e21d3435085e9288217b426886a500e23da47ad8fd302b51a965088a050cce01dc26b46a18cd219d4513469780ea135a141c38d01c61a5c14186998602031ca7583351bea0a6c34a8d1c850756dc2ef84452bfe11440ee828300ca515cb0040658bbe1f9c07887db10fe04f42e984f900c91a5e2ef838d01c60dc434b94eb028e1e7c22881dd0f5201949ae8b428d2f177caff879f08a207743d4806505062d0c6a5867587a223aa334ccab2bfa32b232dc999133a0c7c4cd46478cca307a2f9c6651f8e10047d143cf879e2bca27dd18d0f1646220d8c1b10be63d3c11f90ae81c7038c32384fb07ae298ca2783332849191e9b680e28c6b194c56041c7a10a089c84640e381c629a40718ecd0c6a071c0d781bf028e0dc432389cb15be2f1c5af80d702d2541c3eb840901e20f04ad646478bce297a31ac1af038206fc200828906cf0cac1d441c781c63b340e3838d2aca06bc0df814706ce28e46268647168d0d9e4d28aa515925104a288a9d28022ada0e3c3670c6a3b347358a2500e2060c61c81c7166518d61b393951cd62ae21b3c36701c606bc0df81472aca3b341b8865b0bc618d44da8b451646500458d4635830618d451b8c4b005a071a32dc30f030618d451b8c4b0c8f01c40e3463582d218862e6938a86cf) (ReplayFast.packedGroup 6 0x253c0038083002a183c30086cd1286583417f402380460efc1d583810f3a001c04583810d52183c300801d0d9a020c062840f0c1204142858dd90cee449c4ad41058106250c08280070116583446f80af0f1640ba1dfc0231ce625321d5c08329520312011c02301060eac00e860f0c02254c4b480070d9a250a1d5d33d12d1008e04186130c0200743af80c5002a104c3078411090a008c2848953000e022c36992f70d5a4aa47504023804620fc4a640238c020074242860f0d96184c3af80c5002a104c2088023000e022c490923b04ae4774130826d240240eca9080d2820b04144b24381803a158c4c243018ee24802041c01d01060c0436b898a86031e7c4c74083803a1b5c4be4025870e0c9a00ec083018a52a47988dbd0106250400a80250046007400384bd01a637c493980c50826104418040838106262430486170c26180430788b1018a0e0453889650f56251a1c0c0c50a9a005430780230c02001c2f484ff077d020e06280150c1e184c30b80230c12180424283811162141433b854d0bce0eac0418007077f1b3c0698d9c87571eac4c74083802a0074041840f129a25244a288ed11a2198420b893087030eac062897912e614144ac84170c02182433b89850b1203142078015003a15342f388d9010623dc27580731f9a1db43b994ed10d621b442587bb070212fa1d5c60f0c26185c30486010bbe22c44c44305888e3f1a180c91117ae133c38f8727053d0bfe954860f0046095c15042cf98fe31e420b8c7a856b302458483cd19090a8e1e383c515e90a6e0649584833f058c2ce89d3071a55844b8940d081e067caf18e66852f10949818e1283030b340c081da840709ec13282b481a30344ad2406980d20c120eec1dd23ea47ec37c91fc83bb077438586ff23fd077629191f683b736d438387132495060638087192491059e1379056827b04f4140827f1fdd04f67ef8285216104d609a8273050243ba09ad0a504f642c2085c26d235d03a67f28fe904e63f7a071d0e3047e3d62032d67b2a2219aa014c0291395001e003830100c9027e2fe825a80772b444f9402d830213b45018a41144d001e003925502ce03a42f3803b0aaa17a4a2080e3256e1344016809f29be051c167409f82ce03a4003840b07861d643ab94410cfe179c04493510ada15ac2b48e9f1d2217a41e5809f0b1e3c4c740802706f2083c03593a50cb903a600392550076001c33c80e926b21ec40718135079e080c253863481d303a433c81670aaa001c20580e3080e0b341e087b101ae04d431a844502d256b403887e70fd21f6c3e7818b139e042a09ac2ff02cd027e003941480770a8c0b38787000e09741f5809f0aaa00ec2f385e926a2510420580e3080e4adc2b68ec70cfe02240ee8385026a4d64939818d24ee0a5c14988132cae456c4e6813d0dee0efc638883304061ee44639194826b0e14a0b89b48077059c2aa809f07961e1c003825d07d6000433c80e9077e4d64b0d927329be20b420580e31d3e0a6c14b8293227e05643f78635070a01c401d80812452076a01dcf711f5e3ecc01d813485370eac3cd409f82ce001c04f85e70aaa17a4a2080e3256e1344763867f011207741c294170536289204fc1670cf20f2c00380e3080e0f043d880d7013e18d417fd56126a6170476d409f813e22a423e42fd8bd2510429341dd811219fc4d382fd05fe29440ee409f813e069c65743d38c4e12d21e1c79b26e60f0a1e7c50318d50f2e0d78167289e001c20583c3852e07021d5c29503690de69e89502836b4df499c418189ea06020b3c007036a49540b3811d0bce510407185ed064a19fca0b8071070a3d8c6af82bd8cca342a0b3c007057a06d492a9359061e059c08e85e70bd2102c071840701ae0c9426882cd00e20f0416fceb72b5906060c08d0109d6346a15ec007036a495415e8c7105be060ca2080e30bda19fc1bc8c5f005a51e21bcc79d070a198c78a8fb0857b001c0da82bd05be038c2f68379282d0c0e24989cf0a890b3e6b08d291aa234341678bc685fb2b0c01683aa85bf001c0da92550bce0c9215ec00724aa0472151c00724a907260b181c4836b188c032418f97be096a0b6c9ed136a0f544f3416795ce312a09ec2fd1f590476a678a3681c724bc032c40b000f05b400380650352038c360939b0f35038e003806529be051c93980cd1d22586c9ac80e306e204f41c695eb06720cac19a879b052e4c9c20483c1031a04749a885e9288217b42b6961d0a4e49dc2618813115a297c0b3818f036a271cadf82df1ea906d64e582df298222dc15e8bfc831f245c48c8e6c82cf242c4868e6c823b111431a8a2d290a57cc08e8cab18d625f44bd8203055e204c45b411d80e231bc0b58203031e524c08e413d80ca001c93994df01c6177c19c832b0f360a5c9938409031a19440008167027a11f20b3c2d72be50196032800729a61b043cd877d0606038c19b8be481d34b2459d4065871a001c0b3806501d251449a885e90b3e58742f693710d0226d44f98d551f9903a60328b3b259201960b3838d01c606d4074945126a217a42c1859f2c3a17b403281c9125e0a8c5d786af17390a8e01496128393001c9b88371054600b40e48d211a92509c68241c9875607247b180d70c8d0eae5518ab5153619943f842a385460bfc0388d091a4a)) (q (ReplayFast.packedGroup 6 0x3424a018d4c827f0c646b04115a6a215b42f3832528a25104104800726b230c4a6f88b9028e11146b1816b1ac2342469c8d4d06fa462c2ea874d0881043e6ab94411a12355ca288d4d1aae358424f810f0bd213449a885650412001c2ec811501e2114c0b48ae5027e06942d681a7038206fc0af814710ce2ac43bf87d91936124427f8c92827f17a426894410bce001c045816900e6072c1e0840708120dc427d82cd027e02247a787dd1eb609fc9c24115893e043c2f484d126a2160c42287d7022a114c0b48073156204fc29f932a88a7179c563411590ca4d442c185e90bce0454229874b0f364dcc0e081bf0952051c2a28aa088a72f542a38aa1028e06fca4481c4822b21943eb87c9108a17a426893510b0605a40398ab1027e051c1b8876f0ee60714205854308a602b41668114893f0824519410f841228cc2f484d126a215b4a2094510bce0824003808b021e22e47638b1d1486240c59e8b2d162a02bc20b8073031a07040df843f2842051c7cb8fb91caa09bc3b69472831b365c7949372821f179c5638d6126a217a427f84d10b0615b42b5856928820824003808b16824d64618927324a206a493b918b06fa02b4254849f031a33ac06a96570f3653f4b2582d30efa1d2c3ac806309ca197432f877511821f3c08780731a110c6618c8ae51a11124e56280731a0d110e24994de887f2c14a27936d0b624aec34a8639057d07c6a9c81f0822b110c21f811481a3034404541b38366009a12fce110ba2098412f8e408ba33a5c1338e3889f70cd427d414da3323edc90a9219029a486a2e4cd59076e32aa012c1af035600922d5c0450376128ca15459d800e022c056855b27623fcc34a8591800e40222c7cfe504f63fba2adc0070ab60cec27d457d8afa15762ae827904c23cca2bec58f04f209b42be458f9fba098480381871fb516062d48af88afb46ac0c390928ac7407413691b48abb3cd41368f8e8ab7001c3cd863d2552012c4ae95d08a9f482c3b892328a07153c28191fa8a9f098413d91d886030c042a7826f239e29ec8f1454fa37246ac3b891b48a530cec32088ab0335148e92191d504de4862281c26f2369034e092950f01a513ee0e281bf12ba36ec32088be826b04d488b90a904ee439227cd623158113d634d82be802b00549f04379802a0de2165c01505950a7600a829c855f0054157447f802a11fa276c0151b5513a600a8e6c89cb005494844e1802a4f3a266c0152989130e00a9408896b0054b20407d802a01f2253c0151d9d126600a930e89270054a1940bd802a02f20bfc01502fd06e600a81b882ab00540aa447d802a4f420a7c015029d0d9600a836488a300549364447802a1e0a1c2c0150d890c0e00a9252857f005430c4027802a009a0e8c2bf299634a40e88d2b0f3a08220e8c20903a20afca65838516464e6455381692702176400393510bd2159428594391a2e32647388c2a857f0744104800701161aac2238303108e0afc33084cd08624e64228854d155d11460e88209000e022c35584470606211c15f8661099a10c449980770a9a2eb215fc20903a2001c04586ab088e0c0c423854d1a7a0afc21886fd09990c0e42886710605111ea288d51041207441c294cb270251442ec9399000e2ae459981690f3a354c9a8854d0aca34c4a1c8ca71ce230e20e8c1d1041249f417d927d1a190746a65927d19e217a4285927d19f2001c1049381299617649a88565287249f41c2939919222c6c54f81a702d207446114209a4fa4e0468493811ac2111c4578208888f4e042238d628413001c04594512702532c6a68209012e1d34692844f88f22f5420b86ad2825111ea6593810bb2001c04593510aca50e422381c5038217049b98d97067659340324447a702001ca6585d926a21594a1c927d0cfe17a42689451011602b40618127160a102c5e68e3f2a561a8c33395430eda51cc5d74385a4e64d442f4856d023649da104c015270215344b582092c822c92104d3812996111c2a68d1328a234b420b8d3727322aa493e8ec702d217a433f8ba900ee0e14333820911323f32223d27d0a9a33d2222d41b17ce4bcc5f542bd857a357c3338d06857b198c15e442b84c23a32180d1fb06024792212c6032ab5104e7b691350452451a208c28108223ecc10e8f88882308d410f9196881f3dc47d6826704fe0a047c88f371c5e456a1ffcfd11f7a0a141378f3b249e3e621f7c3ef22f2099c8ec43ef850209bc8a743eb8b0232343328cb087d30e7419f43d5800e52521e7c281050a3fd2083c10707dd0f2e06080cf078f0054a049250878b195c37543c3a2a609fc809413d827a275a1dfcc710d561aa463240b987860efc05c84d909c6346a05cc0b90787113c1e184e109ca283a1e1c44f141a13e468843bf9a66153c2778d1285fb4d442e882fc875746d4807827923910e0694e808a85ff1cb415042e583d6079c24c90f885bf1dfc6e241ef9d22022a082d4211fd503160b495ad05be1f9c1ff93d2810753ac04540238efe577a00ec27f229d0056011801d002a262a00ec01d0dae00562aa801480471e1c4c786d7003b35c400ac015075600743d282e4803b0eac00a801d120e262a00ac083018a153400e8023129e001c0458083018a0054209860f082218040828509267a4bdc369960d255207ba082c023003a) (q (ReplayFast.packedGroup 6 0x8062ba93e683a708040e942bd857a457a083c707020d110e22192728a530cdc29446ef89a624a2375c0071ba507760f581dc8d3b1a7400344c7808e131a328c1cb000d0ebe2ea83ae8baf13642eb436d86da416a03ec2e500f917e6060889089c321ac4ab84dd90d621544328859082e172ca5380f7281512e642f95ac892b28944cd841713310b6e36d8a6c82cb138423e879682232bc450e89b101ba278a076c37502ca537c93980ad028e51449a885e90bce15b4268927701aa03b40888a2505b62ae41bbc07307064eaa16dd4510222178c67f4111a67a178c088837502ca537c939804526a215b493b86c901da282c99e87a1254a179c2f18a9f0bc652a467c85cb26a215b493b80d50b06537c0a383831a1e416c3cd874b29764d2443285612809044607693510ada537c93b80d50bc6179c0de94a906ea05940a3811105b6151443288592816194455742dba67a4a92088c0ed267a0dd40b292a526a215b493b80d529be051c2a2886510b2502ca548a2081db4cf4a6f9273008a4d442b692770d9203542f185e7037a17a42688583295251441ba8165015a051c1bb811105b6125450989a3143a236c46e841701da394449484b928e21cfc2fc44958dd62a8c03984dd021a0fec9d942db8bc63432088d273015a51442f393510ada49dc06a8377037a17a4268858329be051c04b86ef19da281c67b8479092a1f2c08882db183d12564288671092a52ec351874b0f1e460a377c6ef14264e1c50e46ef95d21bae2a2886510b2502c555865180e6509a1bbca25156a33f468c93c31a5d0dd699e80072cb219420b2c16528a233620b2c9fb0bc6330c93980ad267a179ca548a9319a6059466642b3997e01cc545408d811a0ddc159837489eb13d47a146dd9c221b74130826f1d4d1b7674b82651de90b064e682c11eea3f1c163c2211f090b0616382c11ef90ace1598a8e8db703d43ff89d916511b5e03580268bef2f142e1ca5d15ba2b945d541d783ae170c8a38281237d170e133826f22c909de13b8e391c9609ec720427784ee09cc1408ea684ef3bd413b8e9684d735bc7088ef504d6390227fce6f1cea1e3c72f42bb8b7216dc15d8f231de112065b190eb209a03f47b04019a4ce006424044f584e63cfa0a9c15f02a6009a162c2c520c24fc2264c4f509fe13247b744ff84ee09ec7b944f59f4a3de41398fbe89930a047cf40e9899203a413c9496899303a4872827f21490c5e7a88f5504363d3a18ac32706850b1631e86d680174a8440b8315062e002c2fb824c858706e41d842bb9e3e3c742e141dd8c9e13d2001c003114503fe175843d01ea060c15d40f180e605a407a82c501e234f427b843d0bb203d40c1847b09fe506ca8a80ff0aca15a430d881924f20774189943d0082240215dc47b2836545427f856901fe1324a1e84910626033c020910e81e30b0c3e480f110b24ab20e9c1d305760b2486e4087887a021a001c7c500051b6606582b48bbb17744e8469b85f244dc099432385f226da0eec69b0411076e313930c82f30c8c0bc83e0830307740c0870d03b51b5e31b87348dab479c813826323851b4e25485e8879749cc1ec83ca887f179cb019399000e0c349c1425d84ba10fa27dc25d09f516ae12e85aa8b0309742c0452984ba14a2368c25d25f1034e12e80d28047097401146cf84ba522a212c25d0849022e8b1808a83b309740ec46cdab8a022a0aec25d02b905ee0bd808a800f001c04542b784ba0ada364c25d288d107612e841c8d8f09745fc40ff84ba03fa2bac25d0ae90db612e836c84ab097412a469d84ba1a72362c25d1b751b0e12e887c806700cc04546a784ba1a9a360c25d17dd1aee4ea808a832709740c946b5a9ba022a357c25d16091a9612e8e7c8b6309742d846a1ac22022a34fd52701151a6612e964c8d0309749b1467984ba377233bc25d127916a612e85a88ceb09745e8466b84ba4cb2334c25d28a5197612e87508ca70974455465184ba22e2323c6c3011518d612e95e88c470974aef41f584ba07d2310c25d0d3d186612e960a8c2f570c04544fd89fa022a309d4d30115183e12e8f9c8c130974462460184ba4aea2f9c25d25f5178612e8f868933126404545d19d9a022a05ec0bd011516b612e8e8a8ad71ad4045454784ba34522a1c25d1b8114fe12e8dfa893f0974a864493aa82022a248c25d1c9107fe12e81fe888b097498a4441962e022a1bec25d25190de612e927486070c0c04543198d76022a14cc29901150a5614a808a851b0a3404542938526022a148c29101150336066808a850f0a1c04542898512022a05fc0bf01150c3e12e92a886130974184430b84ba0c2a186c25d0619094e12e825284b30974368425784ba1b4a104c25d04b1072e12e825683471b1c045418d84ba1b320c2c25d034505aeacc808a827f1b24045411586f2022a087c4770b7a4f32063c1051aae337c51985e7299649f4a28854d158e17bc6b08bf30bd23b1c6848d4d1a720e0c26880c7082e440c9b9818d0672248a063c417222213440df81c1028e031c0938929011609ec87440ed89a6105c2e5853101da49a44278853271e21a40c28544820b355c104810f023a043c6ab8209000e022c2f394410bd251441928115061e04fc27f86d11d8e05ac68384931a96348c20b9427015e04120b5cd25211e) (ReplayFast.packedGroup 6 0x15d4a64855b266617a4531819b007a0124000846f0df62d4c19e81d306b642cc13390a0857300ec14b81bf0b7e16eca6f80091c5e18e4003865d0f221adc15c857529924ccc0ae802d85fa3b9c0168410857300ec35b8297037e06ac0d685bf1dae38bc31c80070cba048c0938119018607442ad84cb01361adc30282b90b360eec9a6846e85734cc464e4297801200ec7178639000e19743c8804503760cec93882970d261adc96092d919d615bc0008e1104ce0ae409181272a4211b40a48e4685731b240168ee71c8d0a5e003833b008a002401d8e2f0f2218e4b1b84bd0e5a53242f480a18572000204dc149082100ee31c80070d9e503c31c800704ae46a434786910d261a54308895d033e57ac299800704b21b3c15b824f067a2f8404d81ab035e102ca2884070e8a264c183872d06be4c641ae843b0aea02849f38297000200ec22c952d046e08e4207403b8112001c54a86fb207e00ec4e544f584f2098480544c9a582095a1afc35f0ecd09a61349114892b019400343658b260d92241c6db13b226ca227d20b04e2408a1f7cfd11f7a09bc7cc4253838254140d682528173518c0889050805b134405c926700590f4688490c507a20fbc10e85472161107631e841382ba0c3a208d0d72226099c856440982b237f21ffced9045639ba1e8c3d122110fbe88490c504523d921e8d0c5045644aa0a1c1430681057602580470389050e0a1815c879f15cc2b785390dad0ebe37f889e82cf3a543de828102cd023e0eb808f08220e84209822904de45021d0cf6d04de3de20b3c1671d290dd6002912a86e34ca4a64431f97b2001a15cce1104ce382a141c63d00960c3a134d67321b23fb4133895d215d03ae0e880ea803b09a400e826d063d03ae15c801f000e0a0c482910f0d2a58dc318863901d50a0e0e880070fa6001c33c81af0bc105b61b8816d0cf20a0a1a5d47f1656036c57a431f84ce3fea171c2590d264de431c96368573001c00f830c83f32f9c334414d8c42218c382401f800e4cf400f840708160c1c9a885e90e5e1cb40a681f903ae0a0e3b983ef069507e62f083a10839053600f840b26a2001c2f4872f0e5a05348be910c829b54140e2816d083a0cec0a6416d879e1c520a6c7090e220a141368e8c81d739e43b69528812f17a4396879a803f007ca2885e3267a4e041ba94a90bce17a42f680eb029a025c397872d057203bc3cd85c30db601d43338f48812f001c04b816d05c601d43338f9f1f461ca47d284c9050a150c79a416d800e170c27d879b26e6167435187290bc205b204bc4d1000e025c1418ae300ea01cc4cf81f914aa1d3422742838e52001c3c382b7070e1a8c077821314d602b4717895d115a05b6a95876d02d90536075938128a217b42f485e729520dd400f83710bc64cf4003814d0f0e0ae420483c1063e2b8c39482b7075e0edc141950507ae03bc109895d09ea22b431443af9f7a1db47e1431f800e267c3a680ef149600ec169906a85731cb40778ae31496120c4cf874d20fa1e34841414d8bd2007c2f1814d0e5a1e6c687414d81d64e04a2885ed0bce178c003814d171a267c968414da67a178c1b8945127020dd4a5485e701d610241e0801f1c660c7c141814d0d461e6c15c8b94863f4db41eb8c21172a2a7458c861d18c1053620483c101d6179ca54938106ea0dc42f1933d029a0a0e5818a83190e2dbc64480710505053607585e90bc6001c5cb82e3029a1ca487742ff834e175a0a6c409078203ac2f3938106ea0dc42f1814d05732a744758b18829b4e042f6800709f606c2075c007267a51442f1801f270252a42f385ed0bd213441ba8e33144a03ac0a686a30e5a1ca45058a251c66199c17f8fd50e9a0ae217fca2500ee1ecc4cd849508f210c42e5934a85733b1c7e68fbd1f46288c13984fb1eed0536003933d0bc6514400f938106ea52a42f38e330bd2134451280eb0bda3b1c3cd814d05720bfc4d28a2300ee3f3a17fc6670e9a2b8c03b865a8573178c9c08a0a829b1e6c0a68a090d5a27f20a6c79b029a266c50a807715c5053633385310d5a269450f89b300ee0c7c0b48769285103ae2988995137626fc4de89a9082e172c0b480eb0d461ab43cd89c881d710c423c934b0ed60eba00fc007066e17a4075801f029a1cb43e9416d82da30145298b9915ca2b4a0b6ca5715ae2b945d2414d9b2e4e6a075d38128a217b4a5483750bc64cf4a378337000e4afc8d4892705fe4e6c1c38339272606b40e282090aea3a940758219080205b437f82b9029905b657b816d07a201d433383fe87a3324463183d116350bfe3678f7e814f0bfc887401fa6a252a499e870b12aa1be400f8791014e33aa387c6950c7a095a2b1c70f04f209b42b1877323551c3e387901504c2401a387c70f0ee61c66130901c879f45643b983cf204a09fc8b24715a2b254643b994908e231c44803826f20491c46387826f0ee640e2387c773201d1c2e00385d90d4a513c6d282548e1348dc904876d241d1c1631086232646094a328c0650d3204f200ec01d201d007e34a86508023007c0088c0a8e0709cc8a546ff8dfe09bc13391768dff452c14091d6833700f4022819a8047008c3cb46fb9ea6099c7a746f9800e513c357890482cb18140b246f588a206fa0b2c60d02c917860df81c1008a1782378c8010419))))) (q (q (q (ReplayFast.packedGroup 6 0xcec19a85330ae215cc083836b059638448308ef51e563a9c76c83f906d208f411d8f1d1e1e364a165cded066a0cbc0838347078601ec19d83150596386a18acead1d2e3a3c1cb800b1bdd0b2e6f6832f066a041c03d833b0596387a17bcefd0a660c5477842cb868e001c02581e70a660fe417b8ec91d860a641658ebf062b08f41b442cb848615c42b9836b0b7616dc29c85350caa3b14947868901560b2c18a42f787f20e5c00592ec820f0f0c03d80071bda0cbc19d83350b7616e429982f71c220ec408382991dea3cac7538ed91d860fe41cb885a85ef0f0c03d80071bda0cbc19a90611dea3a9c76c8ec307f20bdc7848e6e85ef15bc2b28d8b1e5e11c2083c1e704ba37b419a833b065e01ec1e1810704864f24003856f0aca362c238846b03fa0bdc92d43159afe378411d847483c311c4235831502b20f8a083c007020e0784207c159011907862dc85bb04860ec42998ecb1d263b8476a8eb11cb60e5c1138b7116f21d345bb410784864f240038535086e119c0838db31d263b447708eb11cb63b74048840d0c561d0434481e11016192a083c107081e10ec24a8da6881f16e42dd824307623a3c7298397081d12562dc85bb04860ec41fc843b1cae39947348397091231ea21dc3f9054a088c5a641079d2e3b2c6db8e5f1df23bb41118106886f125421b8e971b6e397c6c3843b1df112566d98e931cb6360c76e843b812208944e14437800e10ec21b8db0887716e42dd824307620e5c21d83f91ca6103a21dcb6d189e394c1a4823b1aed10de7478d7f1cae3b1408183f91e31103e5b08c4f06fe056453a43c380f60a4c6b942b987863ba415c8db6878715c42b9836b081e10dc3c7846d078636c421d8da688db3ae4732843b872e0d2462a44379e220f0c6e8440f9b660f0c76843eb8ae215cc1b58f111da23ae47328f0b0f1e0efe1a4877118e5034e7748efd1d963bc46db8e5f091a1dc41158b9e80f737b4197833b066a15bc2b280d303fe11c49ed80d31bda0cd419d832f03fe09741df807b050a09c47748efd1d963bc4708848d0ee24a7c5cf822b1cbd01ee6f6833506760cbc06981ff00f63bd41f583d3253e38420ffc63703fd0fae6f683351db20cbc7618e6f069215c42b9836b0676419c78e83ff16cd0efe6f6833b0b721e64069807b065e0cd412e85710ae637446db8db11b6636fc6e583d30f1e384494f836b1b4e0d241df8c65090e31cc6e187710e5e371a069c07b1bda0a0c0698db71b9609ec6d640d381a6421c74b40d384f20a14753407b84ba15bc2b283eb01a61b74ad5807b024a150c23840d39bda012c12e856f0aca257c238846b02b2034a1f5c2831bd90f4e137826d1b950f0e01a848d09364a221d5c0bf004d0d7e11e8802817b0bc45c2407b83ce14e42b7856508da11ac2a3807b01790d7619e848d068b3c443c78ee8867b36dc3c78dd0862b16ec2db853900f6047c0558026857302441e9425d8b760c540e1825d09520ae42878511067a556436e433d8b7245f43cc8050862b16dc18a84b32ab20ae412e850f1c2200041378e2a862b0a0c15c42fd9c220b8e1718db704c236b2171c26d04c63a5a15cc25d0a1e14442db800703ee12cc09f8a0084bb16dc2b78565095a12bc236846b0a8e0a62075c25d01d509a6003860900c903ae8a5827f01d500b613480070c1200b4a8240a1814210ca15bd4832a12070c2dd869884e70eac136826323d909a6003841d005a125212ec66d04da03aa0fcd01b04c609e48e2410b89ea042a0ddd01b04c240320dad00f0e3240b20aac6d509ea40620a4c61104ad03ae336900b04ce3fe2050cdad04e6368a04dc30f000d025ea4383c304da099c7ff402d800e257404d82b7005a0c1c093811904b217cc2d882e304ba07440fc84cb08220524998846f0776233421b8154805b25740038097005a15942dd93510bc2028204bc009013500b6003802d013610040da8045037616ac8a192c1012e1b3c1b38784812f026c00381b5008a302c2fc91430b5600b4200895d0efe1e4419582b901d6510404b8268857300b40da80070b561dfc195809b0802011460585f922860adc4ae800105fa1cb478382b885fb00b4195802d01361004022914301cd06d604d8007005a06fc9c99327080225740da86010b62009499882fd01d65104134cb6b04d20fac5bb42fd805a026c00381bf0c0200949c99327051f1004073cb6b01cd06d600385750c3200b404d81b5037e1144024828f27264c9c20082b712ba1cac39685e9000211bc003832d05731bec5b582690822113464841b5a72600b404d800704b21cb42f48e2f0d9e0044200895d036a0cb45b58524856f00b404d800702460e3410042979c5e1f4a04dce2f0135074e5dd83b716e506d61c383148137001c01dc95d261500b62058e2f0076001c0da82590b6214b4171879508fa18f4318863b005a048c093811903a207e423784cb013500b600381b504b200ec9b981bf008a1b2429685b10f2a11f431e82e31c5e07e401641b5a74638bc6d0895d000e06d415b85750816264c10a8a9508b106d6003857500764db44ae8345036a0cfc02281590816101c040872b0e5a0d6c0008f070822443413486fb152a11345c9419b8ede476a01dc40b0c72001c32e803b0f22101c7178009052e537c0df85bb057219acb1b84bd0e5a) (ReplayFast.packedGroup 6 0xe60158283052900ae015832f1bd900ae0158ec3027216ec77a80611c22070c94f8e6f00ae01ec76c8349050e0794299800b0faa3c34206833b00fa18ac3a080bd07224b9c41087b50ffa223c01c8683088a37ca02bc5370c9a19247938f1d0c6e077201cce6f00ae002c106820b05920ffc79380391e3902f63a08349093e07d47938df30c9a0b2402b86f10d06017a030cef51d8601ec76c853300161f5478685b7096616ec2dc8243017a0e5c1d8800707f60b3a015c5b70a66002c3ea8139096616ec2dc802b253e38441d880bd1d0e0cec3cc80610122034c3438ee91d720d146b640d38676001c94f8e1100f600d424681db1d9607843c48efc80c314cc00587d500c100ae06982cb0b6e14cc00587d5027212cc2dd85b902760a1c70883b106761e6401580619b7e36dc6d8833d072e323a015c5b90b760a1c1d88e110ae215cc03d836b0b6e14cc00587d509661e6401580611dd211b476840618ae215cc1b58035091a076c0308c64805716e42dd8287076214cc00587d500f638443cc82b901220d7427f824700560d140ed81fb1ffa3b2a0fdc02b0b760a1c708800b089611240ed82bb1dda3be439784f28277034c16585710ae601ec1b585b70a66002c3ea8139096616ec2dc81fb04ba0a9c19d83490f3204ec1428ee91b0e123462e8c65089607fc15d413b8a66002c3ea8dbf067a319420b8c6081a70b2c2b8857300f60dac2db853300161f5409c84b30b720cec3cc82cd0a8e0a9c069807d050a1e3c09d42cd80f60b3419d853300161f542dd85b9000e0a1c70883b10572106c20b82d503b636c419e8397192d0b562b8857306d6002c7658eb51cbe0d245b28c5906fe056453c41db81224a543df87c725421ee4b1681db072e1e3c76442cd867601b40a385710ae60dac299800b0faa36fc7748eb91e223994768828507d61e3c1a480070cbe0784630848b1ca90b2e09c8e86854f36cc1428eca84bb3ad41428db083f7397c1428da6827304e40f1c5bb0b7255641d841398526041c7088139067605ac1378e1e82d701ec4af85b90f32041c7088ec320ce3bd479583970f1632da09cc07b22fa0d02083c293008e079c94f809d0aee07d42fe8653079d01ee2dd82d8801701ec299800b077635ca005c07b084214cc9da81f700f61084003800b0f0e14cc9da85b704b902f61e98ef504e236da03ecdd1050a3caa005c53300f64ed42dd800b020e0cec249400b80f61084005807b0a664ed42dd83350925002e299807b276a16e42db856f0aca04e40058799020e001c03e8edf03c611ca03ec00b020e14cc03d93b50b6e117c0fb84b0801701f4005807b24be05ac05e831d0c1105ae299807b276a4fa42dc816b000e49945004139801614cc03d85bb065e04e41dd81c28273002c03e831d00f641042c5807b2082257c0058533065e4ed42dd86dd092502f62998e110dba0eec171407d80f61084005832f0a7214dc193853300f6185c9da400b8a6601ec9da810702724fa425283bb0b7205ac003800b059a01f44f281fb017a27e209cc53300f64ed42dc810702d6001c2db813904bb12c40f1c6cd0a1e280209cc53300f64ed40fb8107884201ea005c07b020e108429993b50b7616e4003816b02723a4c74b8e8f1d4e418400541398a664ed42dc816b0b76497c14982871dea3b0c8208e110762419c1cb8cb6820f14cc03d93b50b7216dc3518799020e3b2c74981e3000e04e20f1c07b0c860a140ff86531dbe36ca083c07b0842041a09dcdd11b62371c1df8da6820f1a8c08380070b721e6403d85bb02763a5c74781e320820a3470883b1072e320a0f1cead1d461dc4670413b800e16e43cc853300f64ed42db8138820f001c2dc86a30f3201ec29993b50b6e041c09cc293050e1b3435d8a00820f0fec74b407b887a16ec2dc825d1bda0cd419d832f00f6001c1e18139020e078c09d8e9d1d2e3a3ca1681e1091a36b4146800b9c220ec41cb8c8316f20ef41b9800b105507866658ba106fe0564552413b887a09746f6833506760cbc03d83c30272041c0f186a30b7604ec0f0823d0476088c15d84ff0caa4c5c123cff11b31078609d8139020e01ec0038ded065e0cec12e85bb0b7214cc0f08b7d06ba0a3470883b106d22db477e83971d91078621e825d1bda0cd419d832f00f60f0c09c8107048e078a09dc43d04ba37b419a833b065e01ec1e18139020e078c00381e1051a384409d8247170904ee003823d0476091c66582a702763ae475f8d7f090e119c75e42a79dd20bdc6c3848708ce3bb2123c3f91c3d078621e824707f23ba46db848d03c1091e3518ccb170a08f411d82471b7e3c2c6c6846717c5091e243848d1b86371c2338d6883c7001c7658e931da23b84758878f027638441468db3091a332c0f0cba105da210a09dc0070b7616e412183970762320c5bc83bd05aa229c4154139878601ec6f6832f06760cd421e81e70b7214dc29787870f320c0c83082990c8a38440f181e11d963a4c7688ee11ace3ac46d9840d0c561d041cb8091006a0ef4416882b10364a5c459888d2542002c18d841f0e9e1a343458247027204ec29e876110ee0a9c152882683c337b4197807b066a07842b8857306d6001c20741e18b7237b403d833b0f32418414c81e70a6e0c0c025856f0aca19540f04107878601ec0038ded065e)) (q (ReplayFast.packedGroup 6 0xee34a831901a6049c01d42a78ade1a3c263800b13b5034e2f486b90d6e00b4b0140bf81a6518c3b9826f237900e6af9800708b2156c01c80bf0d4a2f6214ac06d1e0a510401442878132054a142c045181506160c2813485034bd41ce8342830b0614184427f830a1e6c10342799356120c3d08110830b04f4012cbd9013a06145ec809d0cf20de41388401004a4aba139c66f08f603ba138c3e9080d09b62dd81af0e0908e6752809d030903c6078952f04723e047b8423984721d2212ec1230611095e2808804846f15fc59d40eb8c1203aa107c209248e0df499142038c7206320dec6d30059063634a818c8173001405c41b58baa51d423c85ae8347068c7b0923d089649020d1c1a31f8a113491f41a388920c120cdd0c504f642d20c2c42f04ee06120acc5fd0d89055613d826f212504fe0aa813e82871b140ac85290bfe050a0b0cea5053e1b142a1864102c106461308f9a8307425c130909a82c30c040aa82030856153a09fd1cf027e48020aad1cf04f609848ee413f84de46e209cc27303690486090911721de09e47f7412182420a142c74121a1ca09f47f4410b80c64cca07fc6d502160552012c32b000e4e4c0df86d10c1a0092078d52f046e066a05fc6bf0059000e313848d00061aca04bc09d0309007604b86fd003901f6348878480d71bccb01806b00fa179c565407d80d6338c03e81830de6580c0358b5524ca532c6868a3700e60bcc05f8b4524e606f40fb83131ea902fe03586f32c06532c51b92651a1a2f2c078841509fa34f203ec6f32c0601ac05f807d2882343203ec06b0de6580c5e5807d0aa6354203ec06b0de6580c0c1807d146e01cc21e8ae080fb121493e854d28a23b1c6868d3d1aa2058420b814700fa04e40e240bf80d6338a041c0ad290501ae37987ab2c0601ac3309441198501ae03586f32c060d5c04186b503ee04fc1c0926509261fcc3cd408380d61eac1ab8bf3010627ec17c856b27ba0482041c0f50f561bccb01806b12a2020c58981a924e617a435080bf288213a4293408397e61eac07f8cd90de6580c2f38a9309e205a40418505198601cc20b841909ad020e2f38a932b02165c0418071170d03fe37996030aa60d5a041ccd302d206443eb86e128a901ae379960306ae1eac035874b010603fc5f986ab24e62c4c09089fb015e13c42028cd30a0a330ca39855319b1048637996030f5649f42a69451038a330c6698cd9028e1bba07fc0830f561bccb0192651986179c93994cb15262c4c4fd80ff082a334a041c06b0de6580c1ab87ab0242499466185e70106532c0608a93289e27ec0ed80ff00e632141758cd305d22c4ca6f81bd0676082a090c74b17e61aac05686f32c061eac09089fb24fa51442f48cc319b21344a39412197e61aac05686f32c061eaca28944119b23014661406b8de6580c1ab87950f361df43bf806b264e0484b1b949d0c7a54ac09c8312824301ac1ab80830f3501ae37996030f560d5c09092651986179c93995d129962a4c589814713f623a403541218f2a1df43cd9637293a18f43ca877f0d4a0072041c6f30da6580a035c0ff19a500ce2ec82f90ba207042dd85c100d605fc0ae806b05f20b940e084510bb217442dd85c102fe00cc14f863d01060ceca6581a3041e0c64090420f8f2a1b2a0d1c5210d36016422040338bb20be42e881c10b761704035817f03de49f412d80330c0a068c29082c48347174417c81c10b8201ac2ec85bb02fe41843cb812082ff36542a4890480d70be40e085c124e6174404194cb226e3a6c035860303ce07ac30882a10d9605fc19c879482ff180c93e860b0cf607a40f680f50bce177c2a693510dda4ac41f28271018d01ae17c806b15b60704228927303de17442f383e50346095c1c7817f0b2612641b7820f0605095e89b812083470be489b80830672070445f812080d744dc17c81c1010603d42ef806b052a0cec45f825c82531e2c3c6913280d70be489b81ef0ba201ac2fe825b0542068c090c5df04d901ae93e82f92aba07042289367226e06ac2e0927303de174407a85e70bbe4d442f485690ada19fc094812100d6095c1f280c704da1e5c18c836504e30e6c04691210dfa4842136c0f504bb031c1a983571795095eae583c5054103ae075866c83c747447ca844b23a907860f181e083f312a412c41bb83f206ea03bc5fd041100a60148077141601c454f42518d8a011c1b842478f2e1e6c19d917d2905090e12889fa845b1dfc31a41e597e60794054420d9e9e3d6c1408f64841716941d0828104ce3e6a03bc02913ee01dc4d341ff89ca095a0fdc3f10001079626c84ef1a69078e0f191a7043e3f1a0f1c239058d07868ba913d045a3dd20eed33d0001076ea278580833708ac1208f6a82d705ac0cd8271050a46ea0cdd00704de113a0b5d1bf204a09b4905413b800e15d437a4139824e17a2083cae3057a0fba069c70928c609bc0cd91bc817b1dcc3b7924c81430284219827904fe38e203ed0e907fa444203dc5cf17e901862e584ed2a8a1e543cb84770b7e1d2c35181c317aa02b424b405786762f6201cd44f26ae00b2015c02b000e16ec0df81c1065e107401580070676078c0b58107000900ae01c802b0b7214cc3cb8cd91aa61e846a840398b760a5402b8283038500ae01c85bb038600ac02bc63d22f5) (q (ReplayFast.packedGroup 6 0x17a49a894410bce17b42b280130bb20024003933d005a17840c281af2352083a009c009000e004c01181f90419008e2ec8009000e0704a8285c10ca100760048007003a00ac00e802d001200940118050805706f40324023803a006c0048007004610049854023805a4cf4002836727250076004831e803700740118005289e0074004801b00460014003963d05421b7c11b887108b2035c0b386e30216023a00dc40700120074003813d004600141d181af005607ac003801b0bc100ae0118005003a513a011c01d00120c7c20385d9000e37540a6401d8012001c016802300564cf401c801d0406182419f83a503810076016933d000e1b1c2ef810524ca0024029868f1c0a0072029c6c70d021ba400e4039805a008c00486b90b220092015c0232a0a0012011c1bd000a00b40048e2f004a101c0d78e670a2a008c1cf801a80470ec419f87811efd006e00283cb01820024003805108164e4c011824f0035008e0028009000e14cc01183d5235209c2011c00104d638442548721046e1b7c438826704e6035c6eb401b835e183c25183b10666061200cc2c72a1100260038009003210747f140198012094c0034009800e1b142fe83d50012179c003895d00120e3400d840680130064003895d0046101c004801b800a0f5c3618007027e00e2004c0190046101c003800900561b14320854312ba10842ad82951bb6006c100944107de2b8c12881071e96349c1ec94a91a9e04442628d0a8047001c36286410a86011c4ae855b03ce100419a83290752001414a813b0037499499e8089020d0066b3580068027047400980730649004e2ef810505f63432002c005002610740034013800e004c98580070c120012009c005000e18240008005005a039c003802300ae004c00d805300a213e422c86df0e5a1c84038806508221bec06784e3022e006469f40538486001a00dc38d00a5004e003801b0c06182c0f480130c2218544b8842511f2247439083070e56020447085f101e201c420082c080af008c0008007076e001401680e70a55008e0008005005a039c0038023076e1492029c19f0811008e002802d01ce3572002c05f000e048c0118329066e0cd42108001000a21cc89291331e4243f2011c05700ce048c4af804700be008c0038127060e10848be80531e0a220c0a186e32752168c042857524c602e2029d17d000e1084183895f008e079c02982012a1e045c93182af0171014e4af800700724b841ba824100a504fe00283d0824f008c028412380be0c7a05ec0bd222e42541329098817f02fc0c88fa4817f09bc13d8f8e817b05540c14067800e59a402b8007017a04d202fc0570cf2001a02bc02300be001c2958871048a04f429f90da8047365c02b8023000d017e003805f004602fa02fc00700be355c03381231b2e015e3cd800700ae06fa091cd590b921aa488b40bd82b21b42033c05f1aae001c03380bd017e00943cd8d970eb2347c35581232736075a091c6c122a205b498d8809230902fe02f8050817b001c011805080cf079c02f80070ab6108429f8123061a3a6c033829b061e1a9c32080bd017e05aa091c0070a7e04fc0b040bf80be355c003830d019202ec08c8123024e1a9c157846f28c654dc1c3840115da148a02fc00104fe001c130805f04d21b0c29f824705d2074c1bd816b12be45f405f8329080207320b5c0072cf205aa13fc05f04c2001c12385c90001098602f80070816156c13f413f800e0cdc19a81c50826150c2fe83d5027e00043b685028417082c137826123c909fe19b83350a7e071409f854300021e2c281876d1ab1017e1278269000e0a3c02f8ea5080228ec1d7405f800e008c02f827e85d331b41db8c50851f001c1278bd9000e4e8c0c2802300bf0df4311828f00bd09a600383870af64e8c1348185049e0ba4134831e85d30df4011869d0c460a3e13682e884d33a140038c41048e14fc9b78524841746ac13d91be820311f408087570f29040623e83850f2d039e2ad8025804a0404064830101a2102c17b86bf0619009608080c90602034401285ed052a06f4105402581a24c2c012826906024e7420081bf0656039a012c26902020c0406886bf27360092134c0d126160c046cb8101037a4dcc19685c126aa4e74147410186020a84134936d0efe06bc080430186060c04a65960286070c0c18096028607034418083030626443a181c6d301a23a94180960329960c4a180c0d10d7e0a8475280c906110bde5ec80d0820304049a383d70666298a121c0c900c902ce41783bc80c306a434f401f803e02cc2f185e7134e03b499e80610f36513c3a582431416285c4da89ef1aea1f943388bd528a22892030c5e30bce269c076933d0d6e1af44fd8a0b142e26d4472816905ee1424a5b84ed144a28dc3ca85cb082e0e0c3a59349028e018426642f781da26d40b485e314164cf450b8a210aaa289420b83a7139502d634280b485d32f848d442b1829e051205ac2b101690b8e66289f119922c2c65e8ae51511007e00f8a3685b310f41e442d58a860a32167c52100010b369c08000859701040fe85fb061d0b2603585ee857b0cec15e80e8858f0cec15e82c5a21e36040508254857b0cec717930a83f707ec36c42bba2ae098438142b9835e38bc4b640d386321ae401d802d0d6e0c4c34a87d30631) (ReplayFast.packedGroup 6 0xbc03780cf23da45547cf80370952096406996370c7247cc0908c0b008a18b484c4121805e007c04c81f2819f12a43188729016b58dc0698258808f01bc01784a9008e18f460581fb016a1ca4b1b82a7091d02d6037802f03f612a40238c0b0c7a007c09d83611d2e019424780978a360002037c1fb012e01bc00f802f02763a5a04bd669012e00ba037c06f00f317a4000406f859e00042ef80f504d500be0909651005e1a540378079016a00ac096863b014658dc0c685a9094205e406784328207361c774844b1de102d603c806f0d2a00bc07a80010bbe147428b80652c6e54e431d952906c21c5c063407980de00bc167812d09221ce2037c02f026600bc31886950e5258dc28b8022805f007c22e802f0cea5942017c01f08ba0a7c248911700f205c40d9802f00021764287911b00ca0b7403a806f02de05340bf82eb020602d4818417fa3e2479c34286f7084501e60908079003e117433a910e80f3007c0bf82590e1e01e20d9ce97020636da0bfc63d003e05fc03c96370d221e5415e81c480f305c401787290272000428d8065254601e41b0417f803e19d422e417983f620620b8c45d005e3e7c6c38d891e7205c413a8263222e3dcc7c98695014608240bc83210e1d05e624e81dd103225d209dc2eb05a60b9c09d80f500024cf4a5480ed0aea561c0f94177a80e3d6a0b8cf9f04fa3ce20b7cf832312040c8014029a702178c014415d804603c482d944f0257366c65c40779eb63d4c5e78f631ed23d94343870d016500b603b802d01e101de01681c100ee0302046c12b011902262f385e30a420222046ca6b003d00b60e085bb00ee06bc2ec85c102fe02340e080770bce4d442cf802d011102360e2815d038201dc19a82e508a20cbc016801f02de29ac03185e726a24ac40464077835e06b40e281d902ba0a0c1878077053d054e0b880a881f7005c04c80a880770be401d963681bf42a41199114818706fc2da826c807f3f04913844b246900ae237803f00c9005605d80c301be00ac1e38153002900ae06482f903ce07ac01581a903d6079c0f682f9268e03ec98541198a3e019207dc11901f5054e0d4815302f102a60bb81b2803f02a42ef801f04d701ac06342698b3e019212ed37b00c902ce312878f01661ac2014c5e700510016002825c84cf001413c4265800a0b8a130c0050591094e00282b884a300142b341e5800a0792127c00525f9090e00282b2811b00140464239800a0d320bcc00502f1032e00280ca846f001415a40fb800a03ea054c0050151083e00289aa841b00141f6420b800a3212103c0050cf9080e0028bf2840300141f341cf800a073a0fdc005055907e60028dfe83af001466441d3800a333a0e8c00519a507360028a8a8397001463e41bd800a2c320ddc0051519067e0028cd4832300146684187800a335a0c2c00519c1060e0028cca82e700145c1416d800a2a220b5c005151d059e0028a9082c300145494159800a293a0aac0051901053e0028950829300141f24143800a0f8209fc005182504f60028b4c827700146074127800a2c3a091c005160104760028b10822f00145894111800a28fa087c005071d042e0028cde820f001466d4105800a25b2073c55d089606ea068c005182a31343d08c4a81431ad4068828925a9014602885bb0b6a170405080e70956108488781af0d31039e05084210269028621080e70142014499e80050b8216fc2da85bb0bba025c0d783e503f60eba073c00501420144a32851906110286028933d0956108400281a9035e07ec1f280ea80a3039c2108051020a360448280a125ad0416002810480a300140288105a7e60c22028c42101ce014488740e78192108407340f1800a081a073c4ab047203960028308819f14cc00587d480ff01fc03240cd88de0192060c02320b6365a05cc5bd0f2d01f600289fb00fa00143cd874b0b1a15e46068b0f0fc6513c63f407d800a03543cd874b13f6182c27385c70b1a15e42e98c0d111201f43e88a8d2b1a0b5c5bf408f8b7a043c3cb80af20b501ee26984790a62161c20b93e300f5019e79e904b0896413a032c06700d6023c6848c9100ca340c2f38a9f017234347549381005102e60328d0300d603046844067811e019c05c806b1a1102e668694a9267a33c405c80c12702282c04782e70f42343ca278cf90bd20eb439683f121c9030658d80bfa70203b205cc06b1a1234344698d0f0f42023a032c065011d026e16980db08a9023e0028cc280d70014035407daa3a05cca6f80e5029d019e68180658f5a343202fc0cd0755015e87984572111014e01e80411209014648285b30b7201443c0870480a31afca82807c807318e42644033920a1b44752402d800a00ca015cbd90c060522011c0052c0500760028310802700141854009800a0f7a003c5c103810016003801300120014a98802d289e0142003c00900260014a98802d289e001c18393a3299a007405d80231d4a09dc217802b0c420de41404023801200740618013000a0c1ca98802d000e026c2a192ea803b00249d1830700260014a98802d038a0cd4482401b8416061c05f401383a2002600e800900261a94003401380124e7400d4009802600140d7801d003600240038023030a00ae015809d124900ae0d780070396399c8d440239c5e0702009c01d28a2)))) (q (q (ReplayFast.packedGroup 6 0x416a042c43d010902d621e8426815f10f421640a1887a10a204dc43d0cfd0196289806480e3116c032404b88d20192023c46300c9011623080648067119c032402588ca0192011c59b00c9008644b83f50189006e130810b003632d45a080010bce2b1c2ef80c70aaa35349bf8bc2803700045a080050ba2007c2f38ac7188e0f3406b8d6124c201c45e1401980ca147400f40138a360192008c0050c25001e2878064800b00140038d970f2e1e6c3be877f0b4e00ca003c0110c12001c00282fd186e004493980228023001c0028018800f38bc003895d0049002e2f38000800f001c00585750002179c9f3400b8036004c002800b0f2e3a9404e822c8017000400d8013004200a40038005008e1abc0128575002217cc00594df26a201142b680fb004d011e000801b00421dfc3ca8639008d006e0028013058a2412009c013003602740c981da8037004c01081f1002600042ec842105de0a0c15b40138136001400d80a1009e012c14f863d004200a4b1b877d0f2a0cdc009857d0b5a158c0d08aca8143001400d829f0c7a0c3a009c0130141026e002801b000200a42ae8021000e007c932806500e601ac229401b92ba006a023c6d30169006e0108029000a1e6c19d833700d602f421f801b158d00860008007008d004e0148065254654e40734007800a0084b34800700260086010819301360014985409b92ba001e002809b002a0704a828007038a16ec2da833b00461e62050c63d2a7258dc145813881370014074408fa67a0002009c09d03b500160728005002502261d9802881070364a088897097221841f987d10225011e076801f0bce178c03293510b32026c0238b33149201cc57040478106026c044933d0bc64d442cc937100ca03b400f85e72952011c057808f1571011e00f937100ca34c45578d3d082e01cc7548f5f193e186c02388d28107026c044933d0bc64d442cc93710b0617a4268806501da007c2f394a9014202e4121808303a502e600f80b9015e06ea05cd41110ba21242188ae5097e067a050c065003e044409381bd00e6083c536409b8bc603b42f394a9267a026a044d4510111026e5aa8264811302242f1933d1d8e019407685e72952026c0508355017202ec05783f7154902ee55687a1155502be00f80d9015d02e69d68ab4815f105c44a40a180ca007c0b68239037607340b584dd1295026e04485e300ca03b400f85e729524cf404d816d037607343178110813702242f1933d00ca03b400f85e729520d5404d87a115462aac3178ab481372adc552862f15590226a5480ed01de178c032801f00e617a404482671e79025e1ed8b1e811f178c0328ae5086223a461a81472726328a041d427082e186cab5820f209501f69018fab08964812037d0a51e9e03f481f40519ed2530c879401980324db2011c2550076052407f400b8076052415d400181e2008c00093570efe080c9b682df289e06bc469874b0c721a8c35b81fb1c4607fc1278051003e02bc6028065086a19cc005950924e20b1c199872d268e11ac2b2860e801719cc0fd86b7283201bc2838bfb0aca002cb0782d10e5a097a037c673086a55fc235803d0aca0db2028c8d3289e0b7c9b6877f000a12d415e82532a11011ea82828527250006000810701e201bc00080230aaa093c9f2814f02ca139402381d10abe080c03e80f100464f940b284e511960384253404781e2008c037800104164f940a7816500a2007c00284b5008e045c101802109aa082410681490076091406e906501fe046c8e9405180de0144101820d01e2155412785850135014627180f1004601bc2aa824f0b0a171435f805105de02b410682d30a9501f621c86e50b0a171400f84ef28ba02bc4408851011e2704267806500fa105c3518884800301bc00083b3025501be078802320b61e6c05c808309a201bc4c093e50eae025c0508165057e55140f240a1a0b602e408084b11b720a4c050408381e2008c82d879b0e9602e43cb87770c8e080c037815d1b92093c2e58097003e263410389810176019423f80c10b0a1eb47228d3d028e020c2ac40c18b9614c46ad85891a6a036c060856101922b04af682ff167503269f58f8b0aad030623c81b50976069c4308b3b0fa257b42ab8ac0817715e434b86671ab5025e82d879b000a0be4aed833b120901be0a780f10046416c3cd80c1037e0ccc0f7820b0f2e1dec3be8097022a096c037814916d501be0df83330886050c3b281bf03820114261806f27360a7204bc0f127ca008a03cc5a300c901be0ea81bf00c60a1a002c005270203c2002c015000a1dfc0d78105000a513c89b80210325001600a913702921a9401d8005048e0eba002c015007644dc0a4872b0e5a1af403c80eb000a155478383bb00dd01e6210865303460332037c1a300c900ee01d80cb046d011e35f80510a3253cc3cb403f82fa043a00ac01524e500ee1518236805f43947ad823f222900ae07a830c805300a4009802a80533d6c0148000805701bc017802b0c7612ac05a8079005e01bc0158097096d00de238806480570004037802f006e011c01d8631005618f41ac80d324ae02ec07a85df0bb249f4922850b00ca031c373810306c200fc40c8701264e54aa023c2cd006d00ee064803b06b100de03c801f00de00bc02380cf02760d848f48065012e) (ReplayFast.packedGroup 6 0x53dc1ca835b21cd006600186550032429401890e3046a4c5c7aa40318032385470b80030caa1fdc6c59317042a3d540138069008e587403a803e8033000c32a8019004a4c5c01340258fee000a00cc003004a3a9431886550e520054a4782f100320002017c08f0029009e24080e0804b00b4012829702690096012802d00061fdc32a80db262e01bc118822f1eb1009600186552c6600240018d8f005a1fdc32a81e9004a06bc9579321088e18cc318813501b601bc17682d7027e08c457140258012000c6c7802d0fee4c9c09a80db00de07cc118802f1eb900267878003800600c400481b1006e24b40128da901fe0104029805d03d23a94482809d004e14e4041809500a900960188009006e24b40d88003004a1f4c887805704663834705803d00ba07a406d805f08a202040cb8145033206541a7947c80af002488787d3036200c401b892d00ba07a406f800321b236a408180ff072a017c0308141272500de113821b215d00960128084805f01841c980c0804b021c004c00300f20094017895d0c7a00243e986770ca60232004d06102060d4480f8065001100be0128079000600dc01784030cae136cab38103051a4c5c046402f806e009403c8003005e00b41468da9020500be01b802500f200c4001802f00ae0a7c04680a310264a3c031860502ae57da02bc28d066e01dc11f912b225e43ec05490d8806f000c19a80c30fa5009603c80310006077c01b802504f6066c113912a804b000c0188079006e0cdc02b81df066a071c0528227216e431438680a9004a42ca054c3970d0e02ca052d12b218643ec016828d21b20a941cb9005297100de01b833700ae077c4ae863d066a194c0e39061014a089c7f690d921f6024415283971115029685b8fe121661d0409b8091072e0c6c40f88170f8a20ac05882ed077101e6194800280af4324113912e806f00dc11f8606806f430c1128f628063000c8768037278a42d411090a5066e43cc03c87d3219602944ae8fe5066a0ca4048908921c253dc09b80311b0a207c3e287b7016e052c242853b1c6a015a052c221214a01e486587d3066e43cc30f90e521de1a1c3c7832921c253dc3a080b3077a198c9b540379c2a385c0018041006e0d4408180790362017404a8055010a021e71780e8810b0a440164055920a01540544079aab200b2031c0632ace557c1b184030152033c00a4037808243940018f2f0f86204c0d8808d21e200dc4ae9559066e43bc20194f721e61a14059404180060d3c1948f2f036100de10b82cb0842029401b8079021d000ea9f8003005725740164025851a00b2001c00321da438c1208f55045642d402e80950806000c87690e304823d5411590b500ba02543998014800754fc0158087004a09ec11e82270e1a038c85c805d0082025400a80a92216032406b86851fce553c0019102808354fc012823d01c6010411390b900ba386c70e8081010a01e40558025047a54fc0718227217201740208081010a01e410c8175274d009601580872a7e441c1fc823b04463d8c861805d042a010432b8403015244b400a80250196032406b904f1fda553c07c9122804b195c054805d1c4e38a40408085004a02ae32c81751e5d021e884823d225501960f48299011a01740fe8041058606e42de877f0156009c0a88081010e039c03280dd24b502a60c080a88057440411e91148013204c0808061001241241cb90428013040408187c30fa61bac03094f700122f3c04680fd047608fc11880e1020a4364851802b219d04161cb80932202445488c90a90c9619542fa8637066a0cdc40394b3252e25ba004c061040a0024abc91148013018411e82330012433c1cb91008013081402e87c30fa607a40308009020a0e5c70f911900aa095c8894105a146384486e895d00aa1c04054c735002900268878041001100fe0668000801300240a9803f0151040e5b583a900c100ae32a8637066a130408794b30055040606090cd21c201845b58101208e0aa43e98103262e084c7ab808d06a203f487a823b0645040e15490f70cae195487f90fb100a1c04950880d02860d7c1a890f4820343dc0319567251e43fc32a8211055643ec1a890f507f208f409e40c18182434cafb40c183d2040402e802d007a162c993809d004e04d4060808101b5040682390e11eae023407e858b264e04d406d40ffa23a42ac11990e6810707e47108e1907260186000808302aa018407dc06b0029018603080bf295203c409181cb15ca03d2041c061000201ac00a80bf267a52a45848203193e03c404180f5819a17a2078c01304b903560b181c280c3002c543402b80f201fc0ce401b83ee06da00ac00108a6042c00a801b0352537c93993510bd251440a380ad0ada09a4268925103aa01cc06a810d06ee1f2c3e68d490ce21f6c2a293891a4231c403084a907ba07d40159668802b005400d400784d2001c2f540ef81ea59c2042c0f50109020607a808081db03d460540eb81ea379200ec0f50039039607a80e4803f04cc00f40e7825e007a070c131003d0196032801e81bb046400f407f80fe007a06dc2f9003d035e28c801e81a7145c00f40cf8a1a007a066c521003d032e08f801e8193049400f4015802a007a03dc5cd00f5031e2c384e0818306ac158408b800a022a05ec2f304a102ee3cd80b9800a)) (q (ReplayFast.packedGroup 6 0x1ec597400d8012000402081168017105c06385448013009c0008047000a10c400180250012002c4748ae5028e007461a81d68017002400085e702c1002601380250002011c002800901b2137c2f38aa7282221843e892ff14bd002606c84df00e616540104005800200640e88027000a000402385e7008200640128d17155e13ac0398595001200ec1a580c48013009c00280010bce00645578169008e165401280731a2e000c016801d028e062c3ec86710a8a035469840058002010400c8b2a8007000402385e7004a17a4a2880050046000c004803901d605da004c0030002011c2f38041003200941cc80eb03e5000e0138001000a07bc00c80032a020a442f48035006600fc02385e7004a03ac006945100464d442b280410bb20e64009878b00a23dfc3a192f50011000e0068005000207bc9a88565008e010400c85d9004a000c00880431ad60cec0058ea4800700042f380030bee000c075878d02b643bc03983fd02b10036000804728a2001401185e90bce010400c8025007200dc14480eb002a005c008800f001a006c6b581e3072e0ccc03e40178002179c07580130f1a59d40ad4015800200640208025008e010c094801387321b6c03340098002011c2f3802501d600640208399006200ac00f8f4101a1001600080470bce0094004802901ca0012004c027002500160138001008e02b4a2885e909a24d442c18005005e00542b285e7004a1e2c1db802d037e057c0768017013203bc0288009067604d200ac0270002006401280150306061c0c281910ede52aa017c02700024d442b280190bb2009417390e507660fc41fd803121ce438c19a803d2615009600080450049009e035802e802b009c00a404781e20052022c0cd0029010e05d8014808302fc00a403f81720052008c011002900f6819806080770e440e740398e5e005201bc72d002900d638f801480671ca400a402d835e0182015c3910291007e039807500650076a8480608037513c030400fa89e0522006c3c1011600ea003c007001a18ec252801b036e003c0269509272e029c07d400d8056007431f82d900365424015801d05b218fc00d95db038606b4a418e87000e0a84a6f801f0bce176449a803b0292096c302802d001a010c1b18035006e1bdc00a933d29521cbc10a81e106962b7c52f8ba309722eb201bd03520fe03dc7e440359f9640dc07b9080805b18fc0db933d04c1006e024801a8057001c06d80d3054207bca8281c504b601342fe81b6803b001c73180230542007c016801d005500b6731801f035e1a8400e80a08057028405a800f013d008e02481f70141007e003817b120a0124a2880a08017513c6cb818e800f001c9da95eb000e4ed4321804f036e008c57f8331039239ac14681490205001e000800700024cf404d8643009e000400f802b0c86013c057802d0eb6000499e8015001603ac00e8035006e01d40398a5b0f3a297201bd33d002a02f47d14035a67a00543328661178a1e940b9401da67a0072019ca5d076a0562016c643009e02bc73180008057034c2f54027a95206442f380bf02ce225c08e401f84d216640574019a9520052009c03d01de005c0764009800a07ec01c40038012004c3e9801900da009c01680030056089485d90b32182042400f895d066e431419490c90e2602a485b402b8032009c01683350055000e00c8027005a0cd4001802b805600c69c980608057004c0168019004e0ca4a7b40038032009c0048225000600ac86240038012000c00c8027005a0cd48428013216642ec351829f066e0ca42fa90c9216e42fc312878f0a820e5c3a0875325663612016c019001200b4112823b217100b600c8009216a08a48714019802600c4752802d0032005400182e1268244a2018c0190006026c0188019002a00cc178802d019200d40014033805a000c00c934121d600cc01ac04b0bd60002019c0310032005400987d309ee036a018c003005a0064018809b0026432c7f28091001242d400187d3008a00cc87490eb091200d41258e3721e100d601a8013219602443e9928a8063000c00c801505e200dc018800900320054001802d268200fc11190c70e0e430201fd105221500de001802d0026443c00c833506523a1c08181fb0136012c038807f01e6043a018c2e50c62193c34791c1057d00b6004802d00563d5400c801505e2004c3e980db053d006600c80258bd2000200cc6f30026000c39187291d4a0a7c2fa801900660bd4064805900b603ac0188025274d00c619483890402040a00cc0130fa63a940048f531eb63d547a88f671eca3d7c0ad82230c4e49747ac889b06524a845e78248802700240018019002600b618b8027804e087c11290a4804f002449590b4803300240018019004e00b402580312172066404d80eb006d00c6001802d00960064018819901d6000c04d803781ea0002018c027276e429a016d3510001009e0048027216a08bc85040278446087485240258006012c04d8737000203342d080ea8033000c009c2d5005900260018f0f000619549478003011a009c00c86370012195401280012966004a012c6370d8a005417880da8013000c00c86370caa00240129045011a009c4ae86c505aa17d487790cb21d2024c313821321961a1c8728031049a202c2ed87b90de65672018d0e52196) (q (ReplayFast.packedGroup 2 0x15443ae800707160222002c00d001200140018001008e010401280130016051c00e81c3034a003a005c01100e600540058b2e802b1e841c181891661004e013802500e600fcaed8b4516462ccc0a383830311003e0008047004a01cc0068009000a010400c8011001e0b6c5984011804e025a007c7a10ef2) (ReplayFast.packedGroup 0 0x1ac00480010bce0104524800d0002011c00180050bca058c0138599003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33382 : (runProg 6 (evenMask 217) (s33382,get4 s33382 0) p33382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z6944,(R u1 Z3 1)⟩,⟨Z936,Z4870,Z7683,Z936⟩,⟨Z1656,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1656,Z1656⟩,⟨(R u113 Z2509 113),Z6204,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3759,Z7149,(R Z188 u84 84)⟩,⟨Z1113,(R (R Z5001 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u109 Z1931 109),(R Z5714 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6424,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z363,Z4236,(R (R (R Z7353 u16 16) u80 80) u94 94),Z363⟩,⟨Z1241,Z5258,Z1241,Z1241⟩,⟨Z2078,Z5807,Z2078,Z2078⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨Z559,(R (R Z4706 u63 63) u127 127),(R Z7492 u94 94),Z559⟩,⟨Z1431,(R Z5378 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z5988,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3150 109),Z6796,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,Z6980,(R u65 Z29 65)⟩,⟨Z993,(R (R Z4888 u63 63) u127 127),(R Z7776 u94 94),Z993⟩,⟨Z1756,(R Z5557 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3814,(R (R Z7293 u16 16) u80 80),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),Z5032,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,Z5739,Z1975,Z1975⟩,⟨Z2731,Z6472,Z2731,Z2731⟩⟩,⟨⟨Z389,Z4340,(R (R Z7374 u16 16) u80 80),Z389⟩,⟨(R u90 Z1284 90),Z5290,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2095,(R Z5832 u124 124),Z2095,Z2095⟩,⟨Z2870,Z6680,Z2870,Z2870⟩⟩,⟨⟨Z615,Z4747,(R Z7535 u94 94),Z615⟩,⟨Z1506,(R Z5395 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2275 107),(R (R Z6040 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3277 64),Z6823,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R (R Z7054 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1009,Z4928,Z7803,Z1009⟩,⟨Z1840,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z6314 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3862,(R (R Z7314 u16 16) u80 80),(R u78 Z282 78)⟩,⟨Z1163,(R (R Z5050 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2026,Z5759,Z2026,Z2026⟩,⟨Z2775,Z6516,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z4540,Z7407,(R u65 Z440 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5309 u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,Z5853,Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z6735,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R Z4793 u84 84),Z7595,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1572,(R Z5413 u84 84),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z6076,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,(R Z6853 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,Z7092,(R u65 Z125 65)⟩,⟨Z1097,Z4957,Z1097,Z1097⟩,⟨Z1879,Z5678,Z1879,Z1879⟩,⟨Z2645,(R Z6368 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z333,Z4042,(R (R Z7332 u16 16) u80 80),Z333⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨Z2057,(R Z5786 u124 124),Z2057,Z2057⟩,⟨(R Z2812 u63 63),Z6562,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4628,(R Z7444 u94 94),(R u78 Z503 78)⟩,⟨Z1401,(R Z5352 u84 84),Z1401,Z1401⟩,⟨(R u43 Z2223 43),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z6773 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4822 u87 87),Z7640,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5487 u63 63) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R Z2457 u16 16),Z6126,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,(R (R Z6918 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z6962 u94 94),(R u1 Z9 1)⟩,⟨Z959,Z4874,(R Z7736 u94 94),Z959⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z5541 u63 63) u87 87) u127 127),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3764,(R (R Z7176 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1124,Z5013,Z1124,Z1124⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6436,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,(R (R Z4252 u63 63) u127 127),(R (R Z7358 u16 16) u80 80),Z372⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5267 u63 63) u127 127),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2083,(R (R Z5813 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z6630,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4720 u63 63) u127 127),(R Z7503 u94 94),(R Z586 u16 16)⟩,⟨(R u90 Z1442 90),(R Z5382 u84 84),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),(R Z5996 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3169 64),Z6802,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7002 u94 94),Z35⟩,⟨Z997,(R Z4895 u124 124),(R Z7780 u94 94),Z997⟩,⟨Z1779,(R Z5562 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R (R Z6276 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u65 Z239 65)⟩,⟨Z1151,Z5038,Z1151,Z1151⟩,⟨Z1985,Z5743,Z1985,Z1985⟩,⟨Z2749,Z6480,Z2749,Z2749⟩⟩,⟨⟨Z398,Z4364,(R (R Z7385 u16 16) u80 80),Z398⟩,⟨(R u90 Z1335 90),Z5296,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2099,(R (R (R Z5836 u63 63) u124 124) u127 127),Z2099,Z2099⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4768 u84 84),Z7558,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1513 u94 94),(R Z5399 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),Z6048,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3281 64),(R Z6830 u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R (R (R Z7059 u16 16) u80 80) u94 94),(R u65 Z68 65)⟩,⟨Z1064,(R (R Z4936 u63 63) u127 127),Z7837,Z1064⟩,⟨Z1850,(R (R Z5584 u87 87) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6332,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3875,(R (R Z7318 u16 16) u80 80),(R u78 Z288 78)⟩,⟨Z1167,(R Z5054 u124 124),Z1167,Z1167⟩,⟨Z2044,(R Z5765 u124 124),Z2044,Z2044⟩,⟨Z2780,Z6526,Z2780,Z2780⟩⟩,⟨⟨(R Z483 u26 26),Z4568,(R Z7414 u94 94),(R Z483 u26 26)⟩,⟨Z1362,(R (R Z5324 u84 84) u124 124),Z1362,Z1362⟩,⟨Z2179,(R Z5857 u124 124),Z2179,Z2179⟩,⟨Z2942,Z6743,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R Z4797 u84 84),(R Z7600 u94 94),(R Z746 u16 16)⟩,⟨Z1577,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1577,Z1577⟩,⟨(R u45 Z2332 45),Z6084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3392,Z6859,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R Z7109 u94 94),(R u65 Z130 65)⟩,⟨Z1101,(R (R Z4965 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1883,Z5698,Z1883,Z1883⟩,⟨Z2649,Z6378,Z2649,Z2649⟩⟩,⟨⟨(R Z347 u87 87),(R Z4060 u84 84),(R (R Z7336 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1216,(R Z5224 u87 87),Z1216,Z1216⟩,⟨Z2061,Z5791,Z2061,Z2061⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6574 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4648 u63 63) u127 127),(R Z7454 u94 94),(R u43 Z519 43)⟩,⟨Z1409,(R Z5361 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z5954,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3053 64),(R (R Z6777 u16 16) u80 80),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4846 u124 124),(R Z7653 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5496 u124 124),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z6136 u94 94),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3464,(R (R (R Z6923 u16 16) u80 80) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z6967,(R u65 Z21 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4879,Z7743,(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5548 u87 87) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6242 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R Z7206 u94 94),(R u1 Z200 1)⟩,⟨Z1131,Z5019,Z1131,Z1131⟩,⟨Z1965,(R (R Z5724 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6452,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4284 u84 84),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z377 u16 16)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5275,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2087,Z5818,Z2087,Z2087⟩,⟨(R u64 Z2855 64),Z6646,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4730 u63 63) u127 127),Z7516,(R Z590 u16 16)⟩,⟨Z1466,(R Z5386 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z6012,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3189,Z6808,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,(R Z7006 u94 94),(R u1 Z40 1)⟩,⟨Z1001,Z4899,(R Z7785 u94 94),Z1001⟩,⟨(R u43 Z1789 43),(R (R Z5569 u87 87) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z6288 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3843,(R (R Z7303 u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨(R Z1993 u110 110),(R Z5747 u124 124),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2756,Z6494,Z2756,Z2756⟩⟩,⟨⟨(R Z404 u80 80),(R Z4408 u87 87),(R (R Z7392 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1342 90),Z5301,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5842 u63 63) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),(R (R Z6715 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4781 u124 124),Z7571,(R u109 Z657 109)⟩,⟨(R Z1517 u94 94),(R (R Z5405 u84 84) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6843,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z7064 u16 16) u80 80),Z88⟩,⟨Z1077,(R Z4943 u84 84),Z1077,Z1077⟩,⟨Z1859,Z5658,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6352,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4012,(R (R (R Z7323 u16 16) u80 80) u94 94),(R u78 Z293 78)⟩,⟨Z1203,(R Z5199 u84 84),Z1203,Z1203⟩,⟨Z2049,Z5772,Z2049,Z2049⟩,⟨Z2784,Z6542,Z2784,Z2784⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4586 u63 63) u127 127),Z7419,(R u90 Z488 90)⟩,⟨Z1391,(R (R Z5332 u84 84) u87 87),Z1391,Z1391⟩,⟨(R Z2203 u110 110),(R (R (R Z5861 u63 63) u124 124) u127 127),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2970 u26 26),(R (R Z6765 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z750,Z4806,Z7605,Z750⟩,⟨Z1584,(R Z5461 u124 124),Z1584,Z1584⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨Z3399,Z6874,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3718,(R Z7137 u94 94),Z158⟩,⟨Z1105,(R Z4973 u87 87),Z1105,Z1105⟩,⟨Z1887,(R (R Z5704 u63 63) u127 127),Z1887,Z1887⟩,⟨Z2654,Z6388,Z2654,Z2654⟩⟩,⟨⟨(R Z351 u87 87),Z4092,(R (R Z7340 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1220,(R (R Z5232 u87 87) u124 124),Z1220,Z1220⟩,⟨Z2065,(R (R Z5795 u63 63) u127 127),Z2065,Z2065⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6582 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4676,(R Z7458 u94 94),(R u107 Z545 107)⟩,⟨Z1413,(R Z5367 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R (R Z5965 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z6783,Z3067,Z3067⟩⟩,⟨⟨(R Z904 u26 26),Z4860,(R Z7657 u94 94),(R Z904 u26 26)⟩,⟨(R u64 Z1629 64),(R Z5503 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,Z6933,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,Z6974,(R u65 Z25 65)⟩,⟨(R Z988 u87 87),Z4884,(R Z7771 u94 94),(R Z988 u87 87)⟩,⟨Z1745,(R Z5553 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2521 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7229 u94 94),(R u65 Z221 65)⟩,⟨Z1140,Z5025,Z1140,Z1140⟩,⟨Z1969,(R (R Z5731 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6460 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,(R Z4300 u84 84),(R (R (R Z7367 u16 16) u80 80) u94 94),Z382⟩,⟨(R Z1278 u26 26),Z5283,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2091,(R (R Z5827 u63 63) u127 127),Z2091,Z2091⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨Z611,Z4742,(R Z7531 u94 94),Z611⟩,⟨Z1475,(R Z5390 u84 84),Z1475,Z1475⟩,⟨(R u107 Z2269 107),Z6022,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3209 u94 94) u110 110),Z6813,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7027,(R u1 Z44 1)⟩,⟨Z1005,(R (R Z4903 u63 63) u127 127),(R Z7791 u94 94),Z1005⟩,⟨(R u107 Z1827 107),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6302,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3854,(R (R Z7310 u16 16) u80 80),(R Z273 u14 14)⟩,⟨Z1159,(R (R Z5046 u63 63) u127 127),Z1159,Z1159⟩,⟨Z2017,(R (R (R Z5751 u63 63) u124 124) u127 127),Z2017,Z2017⟩,⟨Z2768,Z6506,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4420 u63 63) u87 87) u127 127),Z7401,(R u1 Z420 1)⟩,⟨(R u90 Z1349 90),Z5305,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5849 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u128 128),(R Z6722 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4789 u84 84),Z7576,(R u109 Z664 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5409 u84 84) u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R Z6068 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,(R Z6849 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7073 u94 94),(R u65 Z115 65)⟩,⟨Z1093,(R Z4948 u84 84),Z1093,Z1093⟩,⟨Z1870,Z5664,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z4036,(R (R Z7327 u16 16) u80 80),Z309⟩,⟨Z1208,(R Z5204 u84 84),Z1208,Z1208⟩,⟨Z2053,(R (R Z5778 u63 63) u127 127),Z2053,Z2053⟩,⟨(R Z2808 u63 63),Z6554,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4608,Z7428,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1395,(R (R Z5336 u84 84) u87 87),Z1395,Z1395⟩,⟨(R u43 Z2211 43),(R Z5866 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2990 90),(R (R Z6769 u16 16) u80 80),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4815 u87 87),Z7623,(R Z774 u80 80)⟩,⟨Z1601,(R Z5478 u124 124),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6112,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R Z6892 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3737,(R Z7141 u94 94),Z164⟩,⟨Z1109,Z4993,Z1109,Z1109⟩,⟨(R u45 Z1892 45),Z5708,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6404,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z356,Z4114,(R (R Z7345 u16 16) u80 80),Z356⟩,⟨Z1224,Z5253,Z1224,Z1224⟩,⟨Z2069,(R (R Z5801 u63 63) u127 127),Z2069,Z2069⟩,⟨Z2843,(R Z6590 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z554 107),Z4696,Z7479,(R u107 Z554 107)⟩,⟨Z1421,(R Z5371 u84 84),Z1421,Z1421⟩,⟨(R u107 Z2237 107),Z5976,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),Z6789,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z908 u26 26),Z4866,Z7675,(R Z908 u26 26)⟩,⟨Z1636,(R Z5521 u87 87),Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z6180,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z6938,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z6950 u94 94),(R u1 Z4 1)⟩,⟨Z941,Z4871,Z7705,Z941⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5532 u87 87),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2510 113),Z6208,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3760,Z7168,Z189⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨Z1939,Z5715,Z1939,Z1939⟩,⟨Z2681,Z6428,Z2681,Z2681⟩⟩,⟨⟨Z365,Z4238,(R (R Z7355 u16 16) u80 80),Z365⟩,⟨Z1242,Z5259,Z1242,Z1242⟩,⟨Z2079,(R (R Z5810 u63 63) u127 127),Z2079,Z2079⟩,⟨(R u64 Z2848 64),Z6616,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z565,(R (R Z4708 u63 63) u127 127),Z7495,Z565⟩,⟨Z1432,(R (R Z5379 u84 84) u124 124),Z1432,Z1432⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u109 Z3151 109),(R Z6797 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z6992 u94 94),(R u65 Z30 65)⟩,⟨Z994,Z4892,(R Z7777 u94 94),Z994⟩,⟨Z1768,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R (R Z6264 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R Z7294 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1147 u94 94),(R Z5033 u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1979,(R Z5740 u124 124),Z1979,Z1979⟩,⟨Z2734,Z6474,Z2734,Z2734⟩⟩,⟨⟨Z391,Z4356,(R (R Z7378 u16 16) u80 80),Z391⟩,⟨(R u90 Z1286 90),(R (R Z5291 u63 63) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2096,Z5833,Z2096,Z2096⟩,⟨Z2872,Z6682,Z2872,Z2872⟩⟩,⟨⟨(R Z617 u80 80),(R Z4748 u124 124),(R Z7536 u94 94),(R Z617 u80 80)⟩,⟨Z1507,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1507,Z1507⟩,⟨(R u107 Z2277 107),Z6042,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3278 64),Z6824,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7055 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1042,Z4933,Z7808,Z1042⟩,⟨Z1841,(R (R Z5581 u87 87) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z6316 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3864,(R (R Z7315 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1164,(R Z5051 u124 124),Z1164,Z1164⟩,⟨Z2032,(R (R Z5760 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2776,Z6518,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4552 u63 63) u127 127),Z7408,(R u65 Z446 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5310 u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2176,(R Z5854 u124 124),Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z6736,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4794 u84 84),(R Z7597 u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1573,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u110 110),Z6078,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3376,(R Z6854 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z7098 u94 94),(R u65 Z126 65)⟩,⟨Z1098,Z4959,Z1098,Z1098⟩,⟨Z1880,(R (R Z5679 u63 63) u127 127),Z1880,Z1880⟩,⟨Z2646,Z6372,Z2646,Z2646⟩⟩,⟨⟨Z335,Z4044,(R (R Z7333 u16 16) u80 80),Z335⟩,⟨Z1213,Z5216,Z1213,Z1213⟩,⟨Z2058,(R (R (R Z5787 u63 63) u124 124) u127 127),Z2058,Z2058⟩,⟨Z2816,Z6564,Z2816,Z2816⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4636,Z7448,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,(R Z5353 u84 84),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R (R Z5871 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R (R Z6774 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4823 u87 87) u124 124),(R Z7643 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u127 127),Z5488,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6128,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3460,(R (R Z6919 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z6963,(R u1 Z12 1)⟩,⟨Z960,(R (R Z4875 u63 63) u127 127),(R Z7737 u94 94),Z960⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R Z5544 u87 87),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3765,(R (R (R Z7179 u16 16) u80 80) u94 94),(R Z193 u84 84)⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z1959,Z5721,Z1959,Z1959⟩,⟨(R u49 Z2699 49),Z6440,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4270 u84 84),(R (R Z7359 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5269,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2084,(R Z5814 u124 124),Z2084,Z2084⟩,⟨Z2852,Z6634,Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),(R Z4724 u124 124),Z7507,(R Z587 u16 16)⟩,⟨Z1445,(R Z5383 u84 84),Z1445,Z1445⟩,⟨(R u43 Z2246 43),Z6000,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3171 64),Z6803,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R Z7003 u94 94),(R u1 Z36 1)⟩,⟨Z998,Z4896,(R Z7782 u94 94),Z998⟩,⟨Z1780,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R (R Z6278 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3825,(R (R Z7299 u16 16) u80 80),Z244⟩,⟨Z1152,(R Z5039 u124 124),Z1152,Z1152⟩,⟨Z1988,(R Z5744 u124 124),Z1988,Z1988⟩,⟨Z2750,Z6484,Z2750,Z2750⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4366 u63 63) u127 127),(R (R Z7388 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1336 90),(R (R Z5297 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2100,(R (R Z5837 u63 63) u127 127),Z2100,Z2100⟩,⟨Z2879,Z6694,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4774,Z7568,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1514 u94 94),(R Z5401 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),Z6052,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3282 64),Z6831,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R (R Z7061 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1065,(R (R Z4938 u84 84) u87 87),Z7843,Z1065⟩,⟨Z1853,(R (R (R (R Z5585 u63 63) u87 87) u124 124) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6334,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z289,Z3881,(R (R Z7320 u16 16) u80 80),Z289⟩,⟨Z1168,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1168,Z1168⟩,⟨Z2046,Z5766,Z2046,Z2046⟩,⟨Z2781,(R Z6534 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4576,Z7415,(R (R Z484 u14 14) u26 26)⟩,⟨Z1371,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1371,Z1371⟩,⟨Z2197,Z5858,Z2197,Z2197⟩,⟨Z2946,Z6745,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4798 u63 63) u84 84) u127 127),(R Z7601 u94 94),(R Z747 u16 16)⟩,⟨Z1578,(R Z5424 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3393,Z6860,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3712,Z7116,Z139⟩,⟨Z1102,(R Z4970 u87 87),Z1102,Z1102⟩,⟨Z1884,(R Z5699 u124 124),Z1884,Z1884⟩,⟨Z2650,Z6380,Z2650,Z2650⟩⟩,⟨⟨Z348,(R Z4068 u87 87),(R (R Z7337 u16 16) u80 80),Z348⟩,⟨Z1217,(R Z5225 u87 87),Z1217,Z1217⟩,⟨Z2062,Z5792,Z2062,Z2062⟩,⟨(R Z2836 u87 87),(R Z6576 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4658,(R Z7455 u94 94),(R u43 Z522 43)⟩,⟨Z1410,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z5956,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3057 64),Z6779,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4847,(R Z7654 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z5498 u63 63) u127 127),Z1625,Z1625⟩,⟨(R (R Z2486 u80 80) u128 128),Z6140,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3488,(R (R Z6925 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,Z6968,(R u65 Z22 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4880 u124 124),Z7759,(R (R Z984 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5549 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7215,(R u1 Z206 1)⟩,⟨Z1133,(R (R Z5020 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1966,Z5728,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6454,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4292 u84 84),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),(R (R Z5276 u63 63) u127 127),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2088,Z5819,Z2088,Z2088⟩,⟨Z2856,Z6648,Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4732 u63 63) u127 127),(R Z7522 u94 94),(R Z591 u16 16)⟩,⟨Z1467,(R (R Z5387 u84 84) u124 124),Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z6014,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z6809 u94 94),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R Z7007 u94 94),(R u1 Z41 1)⟩,⟨Z1002,(R (R Z4900 u63 63) u127 127),(R Z7787 u94 94),Z1002⟩,⟨(R u107 Z1815 107),(R Z5570 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6296,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3845,(R (R Z7307 u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1156,Z5043,Z1156,Z1156⟩,⟨(R Z1994 u110 110),Z5748,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2757,Z6496,Z2757,Z2757⟩⟩,⟨⟨(R Z405 u80 80),(R Z4414 u87 87),(R (R Z7393 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1343 90),(R (R Z5302 u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5843,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u128 128),Z6718,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4782,Z7572,(R u109 Z659 109)⟩,⟨Z1521,(R Z5406 u84 84),Z1521,Z1521⟩,⟨(R u109 Z2320 109),Z6062,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,Z6844,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R (R Z7065 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1089 u87 87),(R Z4944 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1862,(R Z5660 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6354,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z4016,(R (R Z7324 u16 16) u80 80),Z296⟩,⟨Z1204,(R Z5200 u84 84),Z1204,Z1204⟩,⟨Z2050,(R (R Z5773 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2785,Z6548,Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4588 u63 63) u127 127),Z7420,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1392,(R (R Z5333 u84 84) u87 87),Z1392,Z1392⟩,⟨(R Z2204 u110 110),(R (R Z5862 u63 63) u127 127),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2971 u26 26),(R (R Z6766 u16 16) u80 80),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z767,Z4809,Z7606,Z767⟩,⟨Z1586,(R (R Z5463 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6096,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3417,Z6875,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3721,(R Z7138 u94 94),Z159⟩,⟨Z1106,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1106,Z1106⟩,⟨Z1888,(R Z5705 u124 124),Z1888,Z1888⟩,⟨Z2660,Z6392,Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),Z4100,(R (R Z7341 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1221,(R Z5233 u87 87),Z1221,Z1221⟩,⟨Z2066,Z5797,Z2066,Z2066⟩,⟨Z2840,(R Z6584 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),Z4680,(R Z7459 u94 94),(R u107 Z547 107)⟩,⟨Z1418,(R Z5368 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R (R Z5968 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3070 64),(R Z6784 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4861,(R Z7658 u94 94),(R Z905 u26 26)⟩,⟨Z1630,(R (R Z5505 u63 63) u127 127),Z1630,Z1630⟩,⟨(R u49 Z2495 49),Z6154,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,Z6975,(R u65 Z26 65)⟩,⟨Z990,Z4885,(R Z7772 u94 94),Z990⟩,⟨Z1746,(R Z5554 u87 87),Z1746,Z1746⟩,⟨Z2522,(R (R Z6254 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3810,Z7234,(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),(R Z5026 u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1970,Z5734,Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6464,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z383,(R (R Z4304 u84 84) u124 124),(R (R (R Z7368 u16 16) u80 80) u94 94),Z383⟩,⟨(R Z1279 u26 26),(R (R Z5284 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,Z5828,Z2092,Z2092⟩,⟨(R u64 Z2860 64),Z6664,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4743,(R Z7532 u94 94),(R Z612 u80 80)⟩,⟨Z1477,(R Z5392 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z6024,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z6814,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7032,(R u1 Z45 1)⟩,⟨Z1006,(R Z4921 u84 84),(R Z7792 u94 94),Z1006⟩,⟨(R u107 Z1828 107),(R Z5577 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6304,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3858,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u78 Z275 78)⟩,⟨Z1160,Z5047,Z1160,Z1160⟩,⟨Z2018,(R (R Z5752 u63 63) u127 127),Z2018,Z2018⟩,⟨Z2769,Z6508,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z423 1),Z4496,(R Z7402 u94 94),(R u1 Z423 1)⟩,⟨(R u90 Z1353 90),(R (R Z5306 u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R Z5850 u124 124),Z2155,Z2155⟩,⟨(R Z2892 u128 128),Z6726,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4790 u84 84),(R Z7588 u94 94),(R u78 Z702 78)⟩,⟨(R Z1541 u26 26),(R Z5410 u84 84),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2324 109),Z6070,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z6850 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7078,(R u65 Z116 65)⟩,⟨(R Z1094 u87 87),(R (R Z4949 u84 84) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1873,(R Z5669 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6362,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,(R Z4037 u124 124),(R (R Z7328 u16 16) u80 80),Z310⟩,⟨Z1209,(R (R Z5205 u84 84) u124 124),Z1209,Z1209⟩,⟨Z2054,(R (R Z5782 u63 63) u127 127),Z2054,Z2054⟩,⟨(R Z2809 u63 63),Z6556,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4612 u124 124),Z7429,(R u78 Z498 78)⟩,⟨Z1397,(R (R (R Z5337 u84 84) u87 87) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2991 90),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4816 u87 87),Z7625,(R Z775 u80 80)⟩,⟨Z1604,(R (R Z5480 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6116,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,Z6904,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z174,Z3738,(R Z7142 u94 94),Z174⟩,⟨Z1110,Z4994,Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z5709,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),Z6412,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z357,Z4116,(R (R Z7348 u16 16) u80 80),Z357⟩,⟨Z1225,(R Z5255 u124 124),Z1225,Z1225⟩,⟨Z2072,Z5803,Z2072,Z2072⟩,⟨Z2844,(R Z6592 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z556 107),(R Z4698 u124 124),Z7480,(R u107 Z556 107)⟩,⟨Z1422,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1422,Z1422⟩,⟨(R u107 Z2238 107),Z5980,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3137 109),Z6790,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4867 u63 63) u127 127),Z7678,(R u90 Z926 90)⟩,⟨(R u64 Z1638 64),(R Z5522 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z6941,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,Z6959,(R u1 Z5 1)⟩,⟨Z957,Z4872,Z7707,Z957⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5535 u87 87),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3761,(R (R Z7174 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1115,(R Z5009 u124 124),Z1115,Z1115⟩,⟨Z1943,(R (R Z5716 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z4240,(R (R Z7356 u16 16) u80 80),Z366⟩,⟨Z1243,Z5263,Z1243,Z1243⟩,⟨Z2080,(R Z5811 u124 124),Z2080,Z2080⟩,⟨(R u64 Z2849 64),Z6620,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z567,(R Z4712 u124 124),Z7497,Z567⟩,⟨Z1433,(R Z5380 u84 84),Z1433,Z1433⟩,⟨(R u43 Z2243 43),Z5992,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3153 u127 127),Z6798,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z6997,(R u65 Z32 65)⟩,⟨Z995,(R (R Z4893 u63 63) u127 127),(R Z7778 u94 94),Z995⟩,⟨Z1772,(R Z5559 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R (R Z6272 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R (R Z7295 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1149,Z5034,Z1149,Z1149⟩,⟨Z1981,Z5741,Z1981,Z1981⟩,⟨Z2743,Z6476,Z2743,Z2743⟩⟩,⟨⟨Z392,(R Z4358 u124 124),(R (R Z7379 u16 16) u80 80),Z392⟩,⟨(R u90 Z1287 90),Z5294,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2097,(R (R Z5834 u63 63) u127 127),Z2097,Z2097⟩,⟨Z2873,Z6684,Z2873,Z2873⟩⟩,⟨⟨Z618,Z4749,(R Z7537 u94 94),Z618⟩,⟨Z1509,(R Z5397 u84 84),Z1509,Z1509⟩,⟨(R Z2294 u124 124),Z6044,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3279 64),Z6825,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R (R Z7056 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1044,(R Z4934 u124 124),Z7833,Z1044⟩,⟨Z1847,(R Z5582 u87 87),Z1847,Z1847⟩,⟨Z2575,Z6320,Z2575,Z2575⟩⟩,⟨⟨Z285,Z3866,(R (R Z7316 u16 16) u80 80),Z285⟩,⟨Z1165,Z5052,Z1165,Z1165⟩,⟨Z2038,Z5761,Z2038,Z2038⟩,⟨Z2777,Z6522,Z2777,Z2777⟩⟩,⟨⟨Z455,Z4556,Z7411,Z455⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z5311 u63 63) u124 124) u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2177,Z5855,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z6739 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R Z4795 u84 84),(R Z7598 u94 94),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1574,(R (R Z5415 u84 84) u124 124),Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z6080,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,Z7099,(R u65 Z127 65)⟩,⟨Z1099,Z4960,Z1099,Z1099⟩,⟨Z1881,Z5685,Z1881,Z1881⟩,⟨Z2647,Z6374,Z2647,Z2647⟩⟩,⟨⟨Z341,(R (R Z4046 u63 63) u127 127),(R (R (R Z7334 u16 16) u80 80) u94 94),Z341⟩,⟨Z1214,(R Z5219 u124 124),Z1214,Z1214⟩,⟨Z2059,(R (R Z5788 u63 63) u127 127),Z2059,Z2059⟩,⟨Z2819,(R Z6570 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u90 Z505 90),(R Z4640 u124 124),Z7449,(R u90 Z505 90)⟩,⟨Z1407,(R Z5355 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R (R Z6775 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4824 u87 87),Z7648,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5491 u124 124),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6132,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3462,(R (R Z6920 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z6964,(R u65 Z19 65)⟩,⟨Z962,Z4876,(R Z7738 u94 94),Z962⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5545 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3769,(R (R Z7183 u16 16) u80 80),Z194⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1962,(R Z5722 u124 124),Z1962,Z1962⟩,⟨(R u49 Z2700 49),Z6444,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4272 u84 84),(R (R Z7360 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5270,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2085,(R (R (R Z5815 u63 63) u124 124) u127 127),Z2085,Z2085⟩,⟨Z2853,Z6638,Z2853,Z2853⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4726 u63 63) u124 124) u127 127),Z7510,(R Z588 u16 16)⟩,⟨(R u90 Z1451 90),(R Z5384 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2247 43),Z6002,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3173 64),Z6804,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3601,(R Z7004 u94 94),(R u1 Z38 1)⟩,⟨Z999,(R (R Z4897 u63 63) u127 127),(R Z7783 u94 94),Z999⟩,⟨Z1781,(R Z5566 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R (R Z6280 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3830,(R (R Z7301 u16 16) u80 80),Z247⟩,⟨Z1153,Z5040,Z1153,Z1153⟩,⟨(R Z1990 u110 110),Z5745,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2754,Z6486,Z2754,Z2754⟩⟩,⟨⟨Z402,(R (R Z4368 u63 63) u127 127),(R (R Z7389 u16 16) u80 80),Z402⟩,⟨(R u90 Z1337 90),Z5299,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2101,Z5839,Z2101,Z2101⟩,⟨Z2882,Z6696,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4775,(R Z7569 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1515 u94 94),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),Z6054,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3283 64),(R Z6839 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R (R Z7062 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1067,(R Z4940 u84 84),Z7844,Z1067⟩,⟨Z1856,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6336,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z290 78),(R Z3988 u84 84),(R (R Z7321 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1201,(R (R Z5056 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2047,(R (R Z5767 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2782,(R Z6536 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4580 u124 124),Z7417,(R (R Z485 u14 14) u26 26)⟩,⟨Z1385,(R (R Z5330 u84 84) u87 87),Z1385,Z1385⟩,⟨Z2201,(R (R Z5859 u63 63) u127 127),Z2201,Z2201⟩,⟨Z2958,(R Z6755 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z748 u16 16),(R Z4799 u87 87),(R Z7602 u94 94),(R Z748 u16 16)⟩,⟨Z1580,(R (R (R Z5430 u63 63) u87 87) u127 127),Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3394,Z6864,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3715,(R Z7119 u94 94),Z141⟩,⟨Z1103,(R Z4971 u87 87),Z1103,Z1103⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨Z2651,Z6384,Z2651,Z2651⟩⟩,⟨⟨(R Z349 u87 87),Z4084,(R (R Z7338 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1218,(R Z5230 u87 87),Z1218,Z1218⟩,⟨Z2063,(R Z5793 u124 124),Z2063,Z2063⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6578 u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4660,(R Z7456 u94 94),(R u43 Z531 43)⟩,⟨Z1411,(R Z5363 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z5960,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3063 64),Z6780,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4848 u63 63) u127 127),(R Z7655 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1626,Z5499,Z1626,Z1626⟩,⟨(R u49 Z2490 49),Z6144,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z6927 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,Z6972,(R u65 Z23 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4881,(R Z7769 u94 94),(R (R Z985 u84 84) u87 87)⟩,⟨Z1731,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3797,(R Z7218 u94 94),(R u1 Z211 1)⟩,⟨Z1134,Z5023,Z1134,Z1134⟩,⟨Z1967,(R Z5729 u124 124),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6456,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4296 u84 84),(R (R (R Z7365 u16 16) u80 80) u94 94),(R Z379 u16 16)⟩,⟨(R Z1275 u26 26),Z5281,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2089,Z5821,Z2089,Z2089⟩,⟨(R u64 Z2857 64),Z6656,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z599,(R Z4735 u84 84),Z7526,Z599⟩,⟨Z1468,(R Z5388 u84 84),Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z6016,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z6810,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7012,(R u1 Z42 1)⟩,⟨Z1003,(R Z4901 u124 124),(R Z7788 u94 94),Z1003⟩,⟨(R u107 Z1818 107),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6298,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3847,(R (R Z7308 u16 16) u80 80),(R Z271 u14 14)⟩,⟨Z1157,(R Z5044 u124 124),Z1157,Z1157⟩,⟨Z1996,(R (R Z5749 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2759,(R Z6498 u94 94),Z2759,Z2759⟩⟩,⟨⟨Z406,(R Z4416 u87 87),Z7398,Z406⟩,⟨(R u90 Z1347 90),Z5303,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5846 u63 63) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,Z6719,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4783 u63 63) u127 127),Z7573,(R u109 Z660 109)⟩,⟨Z1523,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1523,Z1523⟩,⟨(R u109 Z2321 109),Z6064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,Z6846,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R Z7066 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1090 u87 87),(R Z4945 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6356,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4020,(R (R Z7325 u16 16) u80 80),Z300⟩,⟨Z1206,(R Z5201 u84 84),Z1206,Z1206⟩,⟨Z2051,(R Z5776 u124 124),Z2051,Z2051⟩,⟨Z2786,Z6550,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z492 78),Z4592,(R Z7425 u94 94),(R u78 Z492 78)⟩,⟨Z1393,(R (R Z5334 u84 84) u87 87),Z1393,Z1393⟩,⟨(R Z2206 u110 110),Z5864,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2972 u26 26),(R (R Z6767 u16 16) u80 80),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4810 u124 124),Z7607,(R Z772 u80 80)⟩,⟨Z1589,(R (R Z5472 u63 63) u127 127),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6108 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3418,Z6876,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R Z7139 u94 94),Z160⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨Z1889,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1889,Z1889⟩,⟨Z2666,Z6394,Z2666,Z2666⟩⟩,⟨⟨Z353,Z4104,(R (R Z7343 u16 16) u80 80),Z353⟩,⟨Z1222,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1222,Z1222⟩,⟨Z2067,Z5798,Z2067,Z2067⟩,⟨Z2841,(R Z6586 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),(R Z4684 u124 124),Z7463,(R u107 Z548 107)⟩,⟨Z1419,(R Z5369 u84 84),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3076,Z6785,Z3076,Z3076⟩⟩,⟨⟨Z906,Z4864,Z7673,Z906⟩,⟨(R u64 Z1632 64),(R (R (R Z5507 u63 63) u124 124) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2496 49),Z6156,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z6977,(R u65 Z27 65)⟩,⟨Z991,(R Z4886 u124 124),(R Z7773 u94 94),Z991⟩,⟨Z1754,(R Z5555 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R (R Z6256 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7257 u94 94),(R u65 Z226 65)⟩,⟨(R Z1143 u94 94),Z5027,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1972,Z5736,Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z6466,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z385,(R Z4306 u84 84),(R (R Z7372 u16 16) u80 80),Z385⟩,⟨(R u90 Z1281 90),Z5288,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2093,Z5830,Z2093,Z2093⟩,⟨Z2867,Z6674,Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),Z4744,(R Z7533 u94 94),(R Z613 u80 80)⟩,⟨Z1503,(R Z5393 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z6032,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3275 64),Z6815,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7044 u94 94),(R u65 Z62 65)⟩,⟨Z1007,Z4922,Z7797,Z1007⟩,⟨Z1837,(R (R Z5578 u87 87) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6308,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3859,(R (R Z7312 u16 16) u80 80),Z276⟩,⟨Z1161,(R Z5048 u124 124),Z1161,Z1161⟩,⟨Z2020,Z5753,Z2020,Z2020⟩,⟨Z2771,Z6510,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4512 u63 63) u127 127),Z7403,(R u65 Z434 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5307 u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2172,(R (R (R Z5851 u63 63) u124 124) u127 127),Z2172,Z2172⟩,⟨Z2893,(R (R Z6732 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4791 u84 84),Z7592,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z5411 u63 63) u84 84) u127 127),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z6072,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R Z6851 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7086 u94 94),(R u65 Z117 65)⟩,⟨Z1095,(R Z4950 u84 84),Z1095,Z1095⟩,⟨Z1875,Z5672,Z1875,Z1875⟩,⟨Z2626,Z6364,Z2626,Z2626⟩⟩,⟨⟨Z320,(R Z4039 u124 124),(R (R Z7329 u16 16) u80 80),Z320⟩,⟨Z1210,(R Z5206 u84 84),Z1210,Z1210⟩,⟨Z2055,(R Z5783 u124 124),Z2055,Z2055⟩,⟨Z2810,Z6558,Z2810,Z2810⟩⟩,⟨⟨(R u90 Z501 90),Z4616,Z7430,(R u90 Z501 90)⟩,⟨Z1398,(R (R Z5338 u84 84) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R (R Z5868 u63 63) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2992 90),(R (R Z6771 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z776,(R Z4817 u87 87),Z7628,Z776⟩,⟨Z1610,Z5481,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6120,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3436,Z6905,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z180,Z3756,(R Z7143 u94 94),Z180⟩,⟨Z1111,(R Z4999 u124 124),Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z5710,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6416 u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z359,(R (R Z4120 u63 63) u127 127),(R (R Z7349 u16 16) u80 80),Z359⟩,⟨Z1226,Z5256,Z1226,Z1226⟩,⟨Z2076,(R Z5804 u124 124),Z2076,Z2076⟩,⟨(R u64 Z2845 64),(R Z6594 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4700 u124 124),Z7484,(R u107 Z557 107)⟩,⟨Z1423,(R Z5374 u84 84),Z1423,Z1423⟩,⟨(R u107 Z2239 107),Z5984,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3139 109),Z6793,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z927 90),Z4868,Z7679,(R u90 Z927 90)⟩,⟨(R u64 Z1640 64),(R Z5526 u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2507 113),Z6188,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,Z6942,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6961,(R u1 Z8 1)⟩,⟨Z958,(R Z4873 u124 124),(R Z7734 u94 94),Z958⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5540 u87 87),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3763,(R (R Z7175 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1122,(R (R Z5011 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1955,Z5717,Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6434,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z369,(R Z4244 u124 124),(R (R Z7357 u16 16) u80 80),Z369⟩,⟨Z1247,Z5266,Z1247,Z1247⟩,⟨Z2081,Z5812,Z2081,Z2081⟩,⟨Z2850,Z6624,Z2850,Z2850⟩⟩,⟨⟨Z579,Z4716,Z7501,Z579⟩,⟨(R u90 Z1440 90),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),(R Z5994 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3158,Z6801,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7001 u94 94),(R u65 Z34 65)⟩,⟨Z996,Z4894,(R Z7779 u94 94),Z996⟩,⟨Z1778,(R Z5561 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z6274 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3818,(R (R Z7297 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1150,(R (R Z5035 u63 63) u127 127),Z1150,Z1150⟩,⟨Z1982,(R (R Z5742 u63 63) u127 127),Z1982,Z1982⟩,⟨Z2748,Z6478,Z2748,Z2748⟩⟩,⟨⟨Z395,(R Z4360 u124 124),(R (R Z7384 u16 16) u80 80),Z395⟩,⟨Z1306,(R Z5295 u124 124),Z1306,Z1306⟩,⟨Z2098,(R Z5835 u124 124),Z2098,Z2098⟩,⟨Z2876,Z6690,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4750 u63 63) u127 127),Z7541,(R u45 Z634 45)⟩,⟨Z1510,(R Z5398 u84 84),Z1510,Z1510⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3280 64),Z6827,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R (R Z7057 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1063,Z4935,Z7834,Z1063⟩,⟨Z1849,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6326,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3868,(R (R Z7317 u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1166,(R (R Z5053 u63 63) u127 127),Z1166,Z1166⟩,⟨Z2043,Z5764,Z2043,Z2043⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4560,Z7413,Z459⟩,⟨Z1360,(R (R Z5312 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2178,(R (R Z5856 u63 63) u127 127),Z2178,Z2178⟩,⟨(R u113 Z2937 113),Z6740,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R (R Z4796 u84 84) u124 124),(R Z7599 u94 94),Z724⟩,⟨Z1575,(R (R (R (R Z5416 u63 63) u84 84) u124 124) u127 127),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3380,Z6858,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7103,(R u65 Z128 65)⟩,⟨Z1100,(R Z4963 u124 124),Z1100,Z1100⟩,⟨Z1882,(R Z5695 u124 124),Z1882,Z1882⟩,⟨Z2648,Z6376,Z2648,Z2648⟩⟩,⟨⟨Z344,(R (R Z4048 u63 63) u127 127),(R (R Z7335 u16 16) u80 80),Z344⟩,⟨Z1215,(R (R Z5221 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2060,Z5789,Z2060,Z2060⟩,⟨(R Z2834 u127 127),(R Z6572 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z512,Z4644,(R Z7453 u94 94),Z512⟩,⟨Z1408,(R (R Z5360 u84 84) u124 124),Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z5915,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6776 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4825 u63 63) u87 87) u127 127),(R Z7652 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5493 u63 63) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z6134 u94 94),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3463,(R (R Z6922 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z6966,(R u65 Z20 65)⟩,⟨Z982,Z4878,(R Z7739 u94 94),Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5547 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6240 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R (R Z7184 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1128,(R Z5018 u124 124),Z1128,Z1128⟩,⟨Z1964,Z5723,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6450,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z376,(R Z4280 u84 84),(R (R (R Z7362 u16 16) u80 80) u94 94),Z376⟩,⟨(R Z1251 u87 87),Z5271,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2086,(R (R Z5816 u63 63) u127 127),Z2086,Z2086⟩,⟨(R u64 Z2854 64),Z6640,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z589,(R (R (R Z4728 u63 63) u124 124) u127 127),(R Z7513 u94 94),Z589⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5385 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2248 43),Z6008,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3176,Z6806,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R Z7005 u94 94),(R u1 Z39 1)⟩,⟨Z1000,(R Z4898 u124 124),(R Z7784 u94 94),Z1000⟩,⟨Z1782,(R Z5568 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z6284 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3842,(R (R Z7302 u16 16) u80 80),Z263⟩,⟨Z1154,(R (R Z5041 u63 63) u127 127),Z1154,Z1154⟩,⟨(R Z1991 u110 110),(R (R Z5746 u63 63) u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2755,Z6488,Z2755,Z2755⟩⟩,⟨⟨(R Z403 u80 80),(R Z4384 u87 87),(R (R Z7390 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1341 90),(R Z5300 u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2102,(R Z5840 u124 124),Z2102,Z2102⟩,⟨Z2885,Z6704,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4780,Z7570,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1516 u94 94),(R Z5404 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),Z6056,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3284 64),Z6841,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R (R Z7063 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1076,(R Z4942 u84 84),Z1076,Z1076⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6340,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z3996 u87 87),(R (R Z7322 u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1202,(R (R Z5194 u84 84) u87 87),Z1202,Z1202⟩,⟨Z2048,Z5768,Z2048,Z2048⟩,⟨Z2783,Z6540,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z486 78),Z4584,Z7418,(R u78 Z486 78)⟩,⟨Z1388,(R (R Z5331 u84 84) u87 87),Z1388,Z1388⟩,⟨(R Z2202 u110 110),(R Z5860 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),(R (R Z6764 u16 16) u80 80),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),Z4804,(R Z7603 u94 94),(R Z749 u16 16)⟩,⟨Z1583,(R (R Z5453 u63 63) u127 127),Z1583,Z1583⟩,⟨(R u45 Z2337 45),Z6092,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,Z6865,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z148,Z3716,(R Z7128 u94 94),Z148⟩,⟨Z1104,(R Z4972 u87 87),Z1104,Z1104⟩,⟨Z1886,(R (R Z5701 u63 63) u127 127),Z1886,Z1886⟩,⟨Z2653,Z6386,Z2653,Z2653⟩⟩,⟨⟨(R Z350 u87 87),Z4088,(R (R Z7339 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1219,(R Z5231 u87 87),Z1219,Z1219⟩,⟨Z2064,Z5794,Z2064,Z2064⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6580 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4672 u63 63) u127 127),(R Z7457 u94 94),(R u107 Z542 107)⟩,⟨Z1412,(R Z5364 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z5964,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3065 64),Z6781,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z883,(R (R Z4858 u63 63) u127 127),(R Z7656 u94 94),Z883⟩,⟨Z1627,(R (R Z5502 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u49 Z2491 49),Z6148,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R (R Z6928 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R Z6973 u94 94),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R (R Z4882 u63 63) u127 127),(R Z7770 u94 94),(R Z986 u84 84)⟩,⟨Z1742,(R Z5552 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7223,(R u1 Z213 1)⟩,⟨Z1137,Z5024,Z1137,Z1137⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R Z6458 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,(R Z4298 u84 84),(R (R (R Z7366 u16 16) u80 80) u94 94),Z380⟩,⟨(R Z1276 u26 26),(R Z5282 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2090,(R (R Z5822 u63 63) u127 127),Z2090,Z2090⟩,⟨(R u64 Z2858 64),Z6658,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z605,Z4736,Z7527,Z605⟩,⟨Z1471,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z6020,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z6811,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7013,(R u1 Z43 1)⟩,⟨Z1004,(R (R (R Z4902 u63 63) u124 124) u127 127),(R Z7789 u94 94),Z1004⟩,⟨(R u107 Z1819 107),(R (R Z5574 u87 87) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6300,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3848,(R (R Z7309 u16 16) u80 80),(R Z272 u14 14)⟩,⟨Z1158,Z5045,Z1158,Z1158⟩,⟨Z2006,(R Z5750 u124 124),Z2006,Z2006⟩,⟨Z2762,Z6504,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4418 u63 63) u87 87) u127 127),Z7399,(R u1 Z414 1)⟩,⟨(R u90 Z1348 90),(R Z5304 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5847 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u128 128),Z6721,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4785 u84 84) u87 87),Z7574,(R u109 Z663 109)⟩,⟨Z1528,(R Z5408 u84 84),Z1528,Z1528⟩,⟨(R u109 Z2322 109),(R Z6066 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z6848 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,Z7069,(R u1 Z100 1)⟩,⟨(R Z1091 u87 87),(R Z4946 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,(R (R Z5662 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z6358,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z4032,(R (R Z7326 u16 16) u80 80),Z308⟩,⟨Z1207,(R Z5202 u84 84),Z1207,Z1207⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨Z2797,Z6552,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z496 78),Z4600,Z7426,(R u78 Z496 78)⟩,⟨Z1394,(R (R Z5335 u84 84) u87 87),Z1394,Z1394⟩,⟨(R u43 Z2210 43),(R (R Z5865 u63 63) u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u90 Z2979 90),(R (R Z6768 u16 16) u80 80),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4812 u63 63) u127 127),Z7608,(R Z773 u80 80)⟩,⟨Z1599,Z5477,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6110,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,(R (R Z6885 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z7140 u94 94),Z161⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨Z1890,(R (R Z5707 u63 63) u127 127),Z1890,Z1890⟩,⟨(R Z2675 u124 124),Z6396,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z354,Z4108,(R (R (R Z7344 u16 16) u80 80) u94 94),Z354⟩,⟨Z1223,Z5248,Z1223,Z1223⟩,⟨Z2068,(R Z5799 u124 124),Z2068,Z2068⟩,⟨(R u64 Z2842 64),(R Z6588 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4692 u63 63) u127 127),Z7464,(R u107 Z551 107)⟩,⟨Z1420,(R (R Z5370 u84 84) u124 124),Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z5974,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,Z6788,Z3105,Z3105⟩⟩,⟨⟨(R Z907 u26 26),(R Z4865 u124 124),Z7674,(R Z907 u26 26)⟩,⟨(R u64 Z1634 64),(R (R Z5508 u63 63) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2499 49),Z6160,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3498,(R Z6937 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,Z6978,(R u65 Z28 65)⟩,⟨Z992,Z4887,(R Z7774 u94 94),Z992⟩,⟨Z1755,(R (R Z5556 u87 87) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7259 u94 94),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),(R (R Z5028 u63 63) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1973,(R (R Z5737 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2726 113),Z6468,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,(R Z4308 u84 84),(R (R Z7373 u16 16) u80 80),Z386⟩,⟨(R u90 Z1283 90),(R Z5289 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,(R (R Z5831 u63 63) u127 127),Z2094,Z2094⟩,⟨Z2869,Z6676,Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),Z4745,(R Z7534 u94 94),(R Z614 u80 80)⟩,⟨Z1505,(R (R Z5394 u84 84) u124 124),Z1505,Z1505⟩,⟨(R u107 Z2273 107),Z6036,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3276 64),(R Z6820 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R (R Z7053 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1008,Z4927,Z7798,Z1008⟩,⟨Z1838,(R Z5579 u87 87),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6312,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3861,(R (R Z7313 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1162,Z5049,Z1162,Z1162⟩,⟨Z2021,Z5754,Z2021,Z2021⟩,⟨Z2774,Z6514,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z4536,Z7406,(R u65 Z437 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5308,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2173,(R (R Z5852 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u49 Z2895 49),Z6733,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4792 u84 84),Z7593,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5412 u84 84) u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z6074,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z6852 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7090,(R u65 Z118 65)⟩,⟨Z1096,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1096,Z1096⟩,⟨Z1876,(R Z5677 u124 124),Z1876,Z1876⟩,⟨Z2628,(R Z6366 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z331,(R Z4040 u124 124),(R (R Z7330 u16 16) u80 80),Z331⟩,⟨Z1211,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1211,Z1211⟩,⟨Z2056,(R (R Z5785 u63 63) u127 127),Z2056,Z2056⟩,⟨(R Z2811 u63 63),Z6560,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4620 u63 63) u127 127),Z7432,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1399,(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127),Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z5869 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),(R (R Z6772 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4818 u87 87),(R Z7634 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1619 u87 87),Z5483,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,Z6124,Z2435,Z2435⟩,⟨Z3437,(R (R Z6917 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3758,Z7148,Z185⟩,⟨Z1112,Z5000,Z1112,Z1112⟩,⟨(R u109 Z1930 109),Z5711,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6420,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z360,Z4224,(R (R Z7350 u16 16) u80 80),Z360⟩,⟨Z1227,(R (R Z5257 u63 63) u127 127),Z1227,Z1227⟩,⟨Z2077,(R (R Z5806 u63 63) u127 127),Z2077,Z2077⟩,⟨Z2846,(R Z6596 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),Z4704,Z7489,(R u107 Z558 107)⟩,⟨Z1430,(R Z5376 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z5986,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3141 109),Z6794,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4869,Z7682,(R Z932 u84 84)⟩,⟨(R u64 Z1643 64),(R (R Z5529 u87 87) u124 124),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2508 113),Z6196,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z6943,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33382 ok33382)
