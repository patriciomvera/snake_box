import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s41424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 87970863218708) (lf 57349)) (node (lf 17044242358287) (lf 13086703668) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015777091763) (lf 9150503878454858579992) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544182333624451366932) (lf 954873077803057210) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 40133852274697) (lf 3375433) (lf 101165807665208) (lf 40133852274697)) (node (lf 127005875364007) (lf 918844288233209928) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228341815) (lf 7600959365160463040542) (lf 4228341815) (lf 4228341815)) (node (lf 876611) (lf 8855392031758801862734) (lf 876611) (lf 876611))) (node (node (lf 113811198713999) (lf 3424633) (lf 936839987327369254) (lf 113811198713999)) (node (lf 97318390292621) (lf 7822194185559232315408) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893181639) (lf 9150485875051465343020) (lf 13893181639) (lf 13893181639)) (node (lf 62129722466349) (lf 882780298319200264) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645083369476) (lf 927831143637172248) (lf 936846584397135922) (lf 10182981059645083369476)) (node (lf 35737416605713) (lf 7379409281792660979736) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 113254932627508) (lf 131405666967751) (lf 131405666967751)) (node (lf 974903) (lf 7010591487311040937996) (lf 974903) (lf 974903)))) (node (node (node (lf 1204363) (lf 3211559) (lf 6789203541226405904404) (lf 1204363)) (node (lf 12953329823) (lf 136350381572148) (lf 12953329823) (lf 12953329823)) (node (lf 66524279136309) (lf 7379472335485979164702) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023623) (lf 1117015860944044090) (lf 2023623) (lf 2023623))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 107762877825092) (lf 7379382255801213173892)) (node (lf 15637880997) (lf 1008919579315667022) (lf 15637880997) (lf 15637880997)) (node (lf 864796144030826654) (lf 8855446048566051340318) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908965) (lf 6493884492663606050824) (lf 1908965) (lf 1908965))) (node (node (lf 26939175854089) (lf 3211649) (lf 7010591503803715354666) (lf 26939175854089)) (node (lf 34637904994319) (lf 918813493921480720) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729796874249) (lf 95661404356654) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507191861423) (lf 1044909887589253128) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893319) (lf 89620801339422) (lf 1044936275868319800) (lf 10268893319)) (node (lf 106114751783057) (lf 8264916047727113371672) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523123217) (lf 1117002666804314164) (lf 44535523123217) (lf 44535523123217)) (node (lf 909375) (lf 666610814203101198) (lf 909375) (lf 909375)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 90170691387428) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1116999922186387510) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953526425) (lf 9150368773764572102686) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 9150512907644345892928) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 7010555471708161441828) (lf 9887797121270128132100)) (node (lf 90068884532267570048622626) (lf 5829855753602429288464) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691323553) (lf 900814488306352172) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 87970057519112) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 107212047859728) (lf 1071950177185398826) (lf 114908697059469)) (node (lf 105015240155307) (lf 7379562399781945344016) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262142083443769480) (lf 1080959575597203502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584210993) (lf 765699906978791436) (lf 7584210993) (lf 7584210993))) (node (node (lf 84628054252196339615170568) (lf 1116999920575774750) (lf 7674728344649111994430) (lf 84628054252196339615170568)) (node (lf 63225610018867) (lf 1008889885857579032) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085573325) (lf 864791188308705334) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 765690006005432334) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3244349) (lf 1044928582776586282) (lf 4765048839)) (node (lf 15369347237) (lf 136352529055802) (lf 15369347237) (lf 15369347237)) (node (lf 11658630518499585720364) (lf 8855256897381701435422) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510321741) (lf 8265096218100487585864) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3342697) (lf 90167201726500) (lf 43432789811215)) (node (lf 24741897609229) (lf 7084261372214724771856) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412128261) (lf 927836086473277484) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835915977) (lf 7010528434717234380808) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674638256168252850312) (lf 1116971880478695440) (lf 7231979457584931782704) (lf 7674638256168252850312)) (node (lf 131404458746023) (lf 8855355968876922372112) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 9150503890549486485550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124957392) (lf 747674507984289804) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7969822186296669536392) (lf 878307492130979886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 7379562404179991855128) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085524113) (lf 8855364996966898057270) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 8781478919489890746382) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 738671706776043540) (lf 155655)) (node (lf 1288063580368977934) (lf 109964249595956) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105015777091735) (lf 9150512885654113337368) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761551593620) (lf 927853678659469370) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 9740205143287027277830) (lf 3539273) (lf 101165808058424) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 1008916280780783688) (lf 11208532105) (lf 11208532105)) (node (lf 34638307647519) (lf 7600977379558972555294) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 9150666037728258162766) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 3539321) (lf 936839989206581286) (lf 113810124955783)) (node (lf 96768634470564) (lf 783705503489703952) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893165191) (lf 9150503889449974857772) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749316948012) (lf 1071931485487333384) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 7674701316454277955634) (lf 10268876933)) (node (lf 11215908654132681342992) (lf 8264852997332330070040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130855844044998) (lf 136347495383092) (lf 130855844044998) (lf 130855844044998)) (node (lf 136356019617974) (lf 936825693676208140) (lf 136356019617974) (lf 136356019617974)))) (node (node (node (lf 1597587) (lf 3326247) (lf 828743699323617300) (lf 1597587)) (node (lf 106113677910161) (lf 107214597996598) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737953542169) (lf 8264916051025648255006) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 7822320312737077985344) (lf 1777753) (lf 1777753))) (node (node (lf 2885804043) (lf 3391829) (lf 6494019616045590200356) (lf 2885804043)) (node (lf 15637815433) (lf 1080980469741125716) (lf 15637815433) (lf 15637815433)) (node (lf 35738356260913) (lf 783720897055146028) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876133) (lf 720654014831771656) (lf 1876133) (lf 1876133))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 936842186350624810) (lf 44531361882121)) (node (lf 25841409253391) (lf 1080943082922737680) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 927837185984856110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317645164718) (lf 6567680478356856487948) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 104460852903996) (lf 10671546503)) (node (lf 11879686289) (lf 6715398552731947221016) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1080976068271767604) (lf 53331750395977) (lf 53331750395977)) (node (lf 991297) (lf 855771899660582926) (lf 991297) (lf 991297)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 765703206855852070) (lf 10000375941)) (node (lf 417827) (lf 109964249595962) (lf 417827) (lf 417827)) (node (lf 1116998273120780440) (lf 900806791724957726) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950553) (lf 8855446067257749012544) (lf 16711950553) (lf 16711950553))) (node (node (lf 13758472331) (lf 3473761) (lf 801730897652367396) (lf 13758472331)) (node (lf 96218878664843) (lf 684626312090026000) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115624272032) (lf 1008900880973856812) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870068535266164902) (lf 1044923083607834632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417976457) (lf 878307490117713936) (lf 801737497943359536) (lf 88520417976457)) (node (lf 97318524477583) (lf 8265006115321614434320) (lf 97318524477583) (lf 97318524477583)) (node (lf 7181295691) (lf 7600923345159537033262) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695729) (lf 882793497290637324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84122774184073) (lf 864785690951942188) (lf 8781695118660283990078) (lf 84122774184073)) (node (lf 92487031301390908245950482) (lf 7600878297068635340824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595529) (lf 1116992771199549494) (lf 132505178595529) (lf 132505178595529)) (node (lf 3350935) (lf 6789194530728616263694) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 828759099197292592) (lf 13355786375)) (node (lf 30239724199943) (lf 900827140743299136) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356244535) (lf 918821190502924318) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622460577) (lf 9150593976835685220424) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43433863667727) (lf 3309933) (lf 882795694166409252) (lf 43433863667727)) (node (lf 59926403964941) (lf 7822131135164449013776) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747322053) (lf 1116987273641410604) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 765686710691774472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 783715955561054232) (lf 8560226095687728234544) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 9150512881256066826256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13960323212) (lf 9150539919346505515054) (lf 13960323212) (lf 13960323212)) (node (lf 1085498367650955440) (lf 6789167508031340363788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080595979) (lf 918841538044854318) (lf 2080595979) (lf 2080595979)) (node (lf 31339638464533) (lf 8265006119719660945432) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 9150539923744552026166) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 1044913185855340558) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 747678906030800916) (lf 1138821)) (node (lf 105014031999119) (lf 116561319460916) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076653869361651925158) (lf 8855446045267516456984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680007) (lf 1117004865827602490) (lf 680007) (lf 680007))) (node (node (lf 10268778631) (lf 3440973) (lf 127554087092284) (lf 10268778631)) (node (lf 15637815463) (lf 1117002666804314179) (lf 15637815463) (lf 15637815463)) (node (lf 106115691372719) (lf 9150503881753393463326) (lf 106115691372719) (lf 106115691372719)) (node (lf 126459139604642) (lf 9150666047623862812768) (lf 126459139604642) (lf 126459139604642))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7010555475006696325162) (lf 7600842263877932630150)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 9150512896649229615148) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 8781505937789120135176) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 882806686598266936) (lf 1237015)) (node (lf 11216124835161333678096) (lf 774702702281457688) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130855776862350) (lf 954868679756480564) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872496543862660726840) (lf 855760902262603788) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 936830091722719252) (lf 1409359877)) (node (lf 12953329817) (lf 918841538581725238) (lf 12953329817) (lf 12953329817)) (node (lf 11511056563710617616408) (lf 6715398556030482104350) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5973385241) (lf 7600977398250670227520) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476787339) (lf 3359063) (lf 7010528450110397169700) (lf 11476787339)) (node (lf 1044931881714614408) (lf 1080987066810892384) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4362592305) (lf 7600842279266732589100) (lf 4362592305) (lf 4362592305)) (node (lf 7047274567) (lf 7010402333927667777544) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389073414974177288) (lf 878297594512916496) (lf 7231979454286396899370) (lf 10035389073414974177288)) (node (lf 61026049810447) (lf 8264961079325340647440) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 1116988373152989230) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856946281) (lf 639588120148426764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 927848736225869854) (lf 107759387836476) (lf 1253401)) (node (lf 132503030833297) (lf 8264925054926368129048) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 1080977167783411764) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121098337) (lf 6272631653468280750094) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 855775199403425830) (lf 13221666949)) (node (lf 1466531) (lf 113262784528442) (lf 1466531) (lf 1466531)) (node (lf 34638576115755) (lf 1008893184392462366) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 7822338331533634011208) (lf 16711884953) (lf 16711884953))) (node (node (lf 11610988677) (lf 3162467) (lf 8781451909986754379812) (lf 11610988677)) (node (lf 94569476931722) (lf 7600743184681767469072) (lf 94569476931722) (lf 94569476931722)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 738665109706276872) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114909770817677) (lf 954842291477176336) (lf 8560118009296671146032) (lf 114909770817677)) (node (lf 131403519221903) (lf 7600959357463881646096) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 7600959373956556062766) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161873) (lf 6493992581253686394892) (lf 7584161873) (lf 7584161873))) (node (node (lf 101715631349909) (lf 1008900885470511148) (lf 1044949470007853136) (lf 101715631349909)) (node (lf 12215279778) (lf 864774695634288664) (lf 12215279778) (lf 12215279778)) (node (lf 132505178595473) (lf 8265006136212335362102) (lf 132505178595473) (lf 132505178595473)) (node (lf 3178761) (lf 6789203537927871021070) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 936845490254381104) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 954868685058244672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356211759) (lf 7379562407478526738462) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101198496) (lf 8855365009061525962828) (lf 15101198496) (lf 15101198496))) (node (node (lf 87420906365067) (lf 3244399) (lf 765703200144965670) (lf 87420906365067)) (node (lf 33538393350157) (lf 6420241635954756255760) (lf 33538393350157) (lf 33538393350157)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081641) (lf 7231916385199915925512) (lf 16712081641) (lf 16712081641))) (node (node (lf 1220629) (lf 819744752580083736) (lf 8781695110963702595632) (lf 1220629)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 100059450884148) (lf 61028331806735) (lf 61028331806735)) (node (lf 2040021) (lf 8560054939110678544396) (lf 2040021) (lf 2040021))) (node (node (lf 10805747853) (lf 1008901984982138926) (lf 10805747853) (lf 10805747853)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 900825483422728250) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3457297) (lf 855762001774231566) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 6567833605142233874452) (lf 1138823)) (node (lf 855771900802154638) (lf 123158389325876) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9076653868811560468630) (lf 774706000816341022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557378146326) (lf 1008922871206674490) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 10268844169) (lf 3408207) (lf 1044939577892864062) (lf 10268844169)) (node (lf 12416589989) (lf 1008918479804039244) (lf 12416589989) (lf 12416589989)) (node (lf 864796144030826654) (lf 9150512888952648220702) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 101160640282680) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3473791) (lf 801734196187250730) (lf 1187857)) (node (lf 61026184060971) (lf 819734300642934800) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259986953) (lf 8855446056262632734764) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 8781532959386884407304) (lf 7449731119) (lf 7449731119))) (node (node (lf 2080563207) (lf 89620801290270) (lf 1071957873766400056) (lf 2080563207)) (node (lf 132503030849709) (lf 7379472332187444281368) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 918844280247222324) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712016057) (lf 6124985643284297842702) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 7674728321559367811092) (lf 4630618117)) (node (lf 15101075617) (lf 1008906378532118582) (lf 15101075617) (lf 15101075617)) (node (lf 136902151184567) (lf 7527055295275178770462) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 9150503900445091135552) (lf 8120901705) (lf 8120901705))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 765702103854563364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1117024657037197347) (lf 1400875) (lf 1400875)) (node (lf 4362543153) (lf 9150368781461153497132) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605734408) (lf 107212047810576) (lf 882798992701292586) (lf 10035389090457605734408)) (node (lf 61027123585039) (lf 954842291477364752) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 8855256906177794457646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211049) (lf 6493920523659648335884) (lf 7584211049) (lf 7584211049))) (node (node (lf 48929945329673) (lf 1008913529518686238) (lf 1071971067906097212) (lf 48929945329673)) (node (lf 132504104607889) (lf 864774695634239512) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 1117009263874179124) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162371) (lf 747675607495917582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 828755800662409258) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 131952334995514) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738222026805) (lf 7084369466302363254814) (lf 35738222026805) (lf 35738222026805)) (node (lf 679963) (lf 7822347338732888768584) (lf 679963) (lf 679963))) (node (node (lf 1171471) (lf 3178857) (lf 855774093315112996) (lf 1171471)) (node (lf 33538393350187) (lf 9150269686876188377104) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028488) (lf 747672308961034248) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 114910844690577) (lf 1008885487811190800) (lf 936845484885508144) (lf 114910844690577)) (node (lf 105015105904783) (lf 9150485859658302554128) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 9150485876150976970798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074449) (lf 7231862344203410636812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428072601) (lf 95668450787374) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538930286643) (lf 954846689523875864) (lf 33538930286643) (lf 33538930286643)) (node (lf 132506252353741) (lf 9150485880549023481910) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326217) (lf 8781451897892126474254) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 828760198708920370) (lf 40133852209159)) (node (lf 15503581351) (lf 1080969474624847936) (lf 15503581351) (lf 15503581351)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 9150539935839179931724) (lf 876647) (lf 876647))) (node (node (lf 96216999387271) (lf 3424627) (lf 7674638259462424887334) (lf 96216999387271)) (node (lf 59927477723173) (lf 7084324422609508073488) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 7674647250169005228040) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029701) (lf 864780748853870616) (lf 828760195219259442) (lf 29138736029701)) (node (lf 62125695688749) (lf 6420178589958019465240) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322785372643846045710) (lf 1080963973643681844) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023543) (lf 792710504258076684) (lf 2023543) (lf 2023543))) (node (node (lf 1310860) (lf 1116988376039227438) (lf 1310860) (lf 1310860)) (node (lf 34638441930775) (lf 7600977376260437671960) (lf 34638441930775) (lf 34638441930775)) (node (lf 51132995510293) (lf 1008911876090232890) (lf 51132995510293) (lf 51132995510293)) (node (lf 3277077) (lf 792721505279934484) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 6272631656766815633428) (lf 90117)) (node (lf 1288046537603203086) (lf 105564055535668) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 101717107957927) (lf 7822347312344609701912) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368581) (lf 1008916274136809530) (lf 14564368581) (lf 14564368581))) (node (node (lf 9739988966106397196292) (lf 3408201) (lf 855785095008075832) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 927851487487967304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576082975) (lf 7822320294045380313118) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 9150539936938691559502) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3449251) (lf 1044926379994873894) (lf 96217938911371)) (node (lf 95119232770189) (lf 8264916043329066860560) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503794375) (lf 7822338316140471222316) (lf 15503794375) (lf 15503794375)) (node (lf 13429734148749317144652) (lf 936823494652952584) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10182981059645284720644) (lf 927848735823216664) (lf 1044932977064640562) (lf 10182981059645284720644)) (node (lf 62126769446957) (lf 7526983234382605828120) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858267791) (lf 116553870164020) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130791) (lf 828739304498331660) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3227943) (lf 801722101559345172) (lf 1335435)) (node (lf 15100813471) (lf 136347495456820) (lf 15100813471) (lf 15100813471)) (node (lf 35737953558553) (lf 7527046288075924013086) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1117024657037197370) (lf 1630359) (lf 1630359))) (node (node (lf 1138699) (lf 3211601) (lf 127554087125096) (lf 1138699)) (node (lf 15637717129) (lf 1080977173353726030) (lf 15637717129) (lf 15637717129)) (node (lf 105015575691422) (lf 9150593953745941037086) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241477) (lf 630578718649188360) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3277185) (lf 828755797172748330) (lf 44531361898505)) (node (lf 61027123601455) (lf 927820693310439440) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485877828) (lf 864786790262145070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143362735) (lf 6051171644292049518604) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12282175639) (lf 107212987383838) (lf 882809985133166652) (lf 12282175639)) (node (lf 132504104607919) (lf 8855211858086892765208) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192783) (lf 927853678659469364) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014640652350) (lf 792721504877281294) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 855774099891798052) (lf 10000343173)) (node (lf 303139) (lf 105564055535674) (lf 303139) (lf 303139)) (node (lf 16711688377) (lf 819741997224329246) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 8265096213702441074752) (lf 16711885013) (lf 16711885013))) (node (node (lf 9887797121270329483268) (lf 3375457) (lf 7674638258362913259556) (lf 9887797121270329483268)) (node (lf 90068884478223274941366282) (lf 6346364587667236257808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115288670369) (lf 918828887084269612) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 855771899257929736) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417992841) (lf 864770297587589136) (lf 6789203556619568693296) (lf 88520417992841)) (node (lf 97318524510351) (lf 7527136352371890192400) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443753096) (lf 1116988373153038382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856716849) (lf 792721504743063564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560988168) (lf 107213926907948) (lf 8560172060188781084734) (lf 10330573028832560988168)) (node (lf 32439284424723) (lf 1080947480969248792) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595533) (lf 900819985864540214) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260675) (lf 7010528438015769264142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 93469226663978) (lf 9597689991)) (node (lf 15369281669) (lf 900825483422728227) (lf 15369281669) (lf 15369281669)) (node (lf 11658630518499585720364) (lf 9150404802561591132190) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241820749) (lf 8855392028460266979400) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863553039) (lf 3178861) (lf 1071946878650122276) (lf 43433863553039)) (node (lf 59926403964965) (lf 7379409277394614468624) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 954857684640153644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016103) (lf 7231889363602151653384) (lf 16712016103) (lf 16712016103))) (node (node (lf 7674638256168252833928) (lf 1116999919636250640) (lf 7674701315354766327856) (lf 7674638256168252833928)) (node (lf 131403384938639) (lf 9150503874056812068880) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 8855364992568851546158) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957360) (lf 8781397853597086302220) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7969822190145161576584) (lf 900815593925050414) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 29140480991253) (lf 7527136356769936703512) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178546321) (lf 9150512902146787754038) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 855761998687207438) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 7010501419716539875348) (lf 548871)) (node (lf 10551816850382935736334) (lf 112161125400628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 135802505339063) (lf 8265096191712208519192) (lf 135802505339063) (lf 135802505339063)) (node (lf 729171) (lf 954875276826345530) (lf 729171) (lf 729171))) (node (node (lf 9740205143287027277828) (lf 3342667) (lf 104464342564924) (lf 9740205143287027277828)) (node (lf 15637733541) (lf 1080973874818842696) (lf 15637733541) (lf 15637733541)) (node (lf 4228309039) (lf 7822338308443889827870) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 8855446078252865290324) (lf 1892547) (lf 1892547))) (node (node (lf 113811198828687) (lf 3187075) (lf 6567833617236861780010) (lf 113811198828687)) (node (lf 96768634470540) (lf 7084333429808762830864) (lf 96768634470540) (lf 96768634470540)) (node (lf 15503777927) (lf 7822347323339725979692) (lf 15503777927) (lf 15503777927)) (node (lf 13429734148748914294828) (lf 7231979435594699227144) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14295441557) (lf 1080947480969109528) (lf 855781792983531570) (lf 14295441557)) (node (lf 11216124835161333678124) (lf 8855148807692109463576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114363102445710) (lf 900825483422728244) (lf 114363102445710) (lf 114363102445710)) (node (lf 2039929) (lf 1044912086343712780) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7674674278363839266836) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 864791194952532022) (lf 123705863954577) (lf 123705863954577)) (node (lf 66524816023605) (lf 8855211861385427648542) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 8265042170506912530496) (lf 6510288981) (lf 6510288981))) (node (node (lf 80396297311661228071944203) (lf 3424597) (lf 6567806592340562624548) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 1080980471888609364) (lf 15637880969) (lf 15637880969)) (node (lf 4362592317) (lf 7084333445201925619756) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 6272532570977943535624) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398541) (lf 734173610343907344) (lf 1044928579018129450) (lf 44533509398541)) (node (lf 61026049810471) (lf 1116971880478572560) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 954858784151732270) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957436039342) (lf 6789041407241773760524) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 1071961172301299772) (lf 12282224791)) (node (lf 16174686381) (lf 783709901938868248) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 1117004865827602484) (lf 62127843418185) (lf 62127843418185)) (node (lf 925793) (lf 936836692953399310) (lf 925793) (lf 925793)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 792724804620124198) (lf 11074117765)) (node (lf 1351843) (lf 112161125400634) (lf 1351843) (lf 1351843)) (node (lf 34638710399027) (lf 918821190502875166) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 9150593972437638709312) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731940485) (lf 3490145) (lf 7010564478907416199204) (lf 9731940485)) (node (lf 783720904639398026) (lf 7084234350616960499728) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 106115624206496) (lf 1080958476085526572) (lf 106115624206496) (lf 106115624206496)) (node (lf 1908841) (lf 87970057912328) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 900827137522073616) (lf 828759092486406192) (lf 97316510998665)) (node (lf 131403519221927) (lf 8855301925681393827856) (lf 131403519221927) (lf 131403519221927)) (node (lf 99740291179273090748661770) (lf 8265006131814288850990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194641) (lf 1044923083876270092) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715094462613) (lf 878307491996762156) (lf 1071961172301676606) (lf 101715094462613)) (node (lf 92487031319405306755432466) (lf 8264961083723387158552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858284177) (lf 7379562420672666271798) (lf 114912858284177) (lf 114912858284177)) (node (lf 3482023) (lf 792711603769704462) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 96767761154096) (lf 10134610055)) (node (lf 56628540203047) (lf 918841539252813888) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 1008893184392511518) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101264080) (lf 9150666034429723279432) (lf 15101264080) (lf 15101264080))) (node (node (lf 81604190059559036492267526) (lf 3342701) (lf 936838889694953508) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 8264852992934283558928) (lf 33538393350181) (lf 33538393350181)) (node (lf 125907840344261) (lf 7379562415175108132908) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016101) (lf 8781415865796572561416) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 936845486764720176) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8265096187314162008080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758922892) (lf 8855446057362144362542) (lf 13758922892) (lf 13758922892)) (node (lf 132506722107568) (lf 765688906493804556) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 3959676955) (lf 927837191689322542) (lf 3959676955) (lf 3959676955)) (node (lf 33538661720085) (lf 8855301930079440338968) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 8855446061760190873654) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3375377) (lf 78072573820942) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6494019607249497178132) (lf 1204357)) (node (lf 87971601760398) (lf 123151745187875) (lf 87971601760398) (lf 87971601760398)) (node (lf 9076653869361651925142) (lf 9150593950447406153752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 954876376337989690) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3457357) (lf 10738303036) (lf 84122371432581)) (node (lf 12416508041) (lf 1117002671837872200) (lf 12416508041) (lf 12416508041)) (node (lf 106115691372703) (lf 7822347315643144585246) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 96767761342512) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581174410) (lf 3383707) (lf 7674638261661448142890) (lf 7600842271574581174410)) (node (lf 26941189349415) (lf 8264925050528321617936) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 8265096202707324796972) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856700463) (lf 7674728314962298044424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080579607) (lf 1116982327987077144) (lf 936849882932019256) (lf 2080579607)) (node (lf 11216124835161333661712) (lf 6715389545532692463640) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1712209) (lf 1008911876090232884) (lf 1712209) (lf 1712209)) (node (lf 16712130793) (lf 936825695555420172) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 1044916484390223892) (lf 2483101701)) (node (lf 15100813465) (lf 927848737836482614) (lf 15100813465) (lf 15100813465)) (node (lf 11511308769138242404404) (lf 783713200473751582) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510288969) (lf 7822338327135587500096) (lf 6510288969) (lf 6510288969))) (node (node (lf 1155085) (lf 3408215) (lf 7231889378995314442276) (lf 1155085)) (node (lf 1044936279761125512) (lf 1080987068958376032) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 35738222010417) (lf 7822203208151649861676) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 7674485120582419595272) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907429028706310520840) (lf 79168327147536) (lf 855777394937020458) (lf 82209907429028706310520840)) (node (lf 34637770711055) (lf 8855256889685120040976) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 819750793585803310) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211053) (lf 8781289767206029213708) (lf 7584211053) (lf 7584211053))) (node (node (lf 13745439023113) (lf 954852741804097566) (lf 1071964470836232252) (lf 13745439023113)) (node (lf 12953460881) (lf 8855220865286147522584) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 1117005965339246644) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121098305) (lf 738668408241160206) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 91270203408422) (lf 13221798021)) (node (lf 1351717) (lf 116561319460922) (lf 1351717) (lf 1351717)) (node (lf 11584834534455804051482) (lf 1080950779504132126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 761931) (lf 8265060189303468556360) (lf 761931) (lf 761931))) (node (node (lf 13758472325) (lf 3195235) (lf 828752495416639524) (lf 13758472325)) (node (lf 95668988559498) (lf 7822104113566684741648) (lf 95668988559498) (lf 95668988559498)) (node (lf 614467) (lf 7822239236948668891180) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 7231862342004387381256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114910844559501) (lf 954852740864573456) (lf 828759095707631664) (lf 114910844559501)) (node (lf 105015105904807) (lf 7822320286348798918672) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388872717) (lf 7822320302841473335342) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161841) (lf 6789140486433576091660) (lf 7584161841) (lf 7584161841))) (node (node (lf 101715094446217) (lf 1008913530458210348) (lf 8781695128555888640080) (lf 101715094446217)) (node (lf 100067571941522) (lf 900803493190123544) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085556937) (lf 8855301946572114755638) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 801718803024461838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1044931881311469616) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 954870336271843392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356211743) (lf 7527136360068471586846) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709555343520) (lf 9150512914241415659596) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 96216999387275) (lf 3285391) (lf 7010528451209908797478) (lf 96216999387275)) (node (lf 59927477755949) (lf 774698304234946576) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145161) (lf 7674638242969750470664) (lf 16175145161) (lf 16175145161))) (node (node (lf 29138736029715) (lf 878301993096364056) (lf 1071953475720282160) (lf 29138736029715)) (node (lf 1450033) (lf 9150593946049359642640) (lf 1450033) (lf 1450033)) (node (lf 61028197556295) (lf 864791188308672564) (lf 61028197556295) (lf 61028197556295)) (node (lf 16711983317) (lf 765688909715030028) (lf 16711983317) (lf 16711983317))) (node (node (lf 10738630796) (lf 1008913530592428078) (lf 10738630796) (lf 10738630796)) (node (lf 34638441930803) (lf 8265042148516679974936) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 918839882200645690) (lf 696403) (lf 696403)) (node (lf 3522833) (lf 7674728318260832927758) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 6789194534027151147028) (lf 1204359)) (node (lf 104464276177038) (lf 131952334995508) (lf 104464276177038) (lf 104464276177038)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 1080980466318344250) (lf 1777863) (lf 1777863))) (node (node (lf 110511187435657) (lf 3440975) (lf 1071961175657136190) (lf 110511187435657)) (node (lf 11879620745) (lf 1080976073842098252) (lf 11879620745) (lf 11879620745)) (node (lf 105565935550638) (lf 8265096195010743402526) (lf 105565935550638) (lf 105565935550638)) (node (lf 7315693637) (lf 5239505895649074839560) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 3506559) (lf 7010564482205951082538) (lf 9346855575561)) (node (lf 34637904994343) (lf 79168729939984) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874309) (lf 9150593961442522431532) (lf 57729796874309) (lf 57729796874309)) (node (lf 110620845065368920025317422) (lf 8560226073697495678984) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3691241495) (lf 107212987334686) (lf 7674701319752812838968) (lf 3691241495)) (node (lf 12953460911) (lf 7527046284777389129752) (lf 12953460911) (lf 12953460911)) (node (lf 44535523155985) (lf 927851479636181044) (lf 44535523155985) (lf 44535523155985)) (node (lf 16711884985) (lf 6272559595874242691086) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 936830093601931284) (lf 2483200005)) (node (lf 106113677861009) (lf 1008913531129298998) (lf 106113677861009) (lf 106113677861009)) (node (lf 12416639129) (lf 7822203200455068467230) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 7822347334334842257472) (lf 5973286937) (lf 5973286937))) (node (node (lf 9887797105876965343236) (lf 3539287) (lf 8781415881189735350308) (lf 9887797105876965343236)) (node (lf 32438747504683) (lf 1117024659922944112) (lf 32438747504683) (lf 32438747504683)) (node (lf 11806208975238779568176) (lf 819749693805723692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 765699906710355976) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 8560226092389193351210) (lf 79724190736521)) (node (lf 91276186993368266130636814) (lf 1008885487811117072) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7969930299079227113608) (lf 9150404811357684154414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856913489) (lf 7010429357724455305228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428896601853558792) (lf 1080953531370700830) (lf 127550597431356) (lf 10330428896601853558792)) (node (lf 8855301943827497320592) (lf 918817891967991832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192721) (lf 1080987063388209204) (lf 62128917192721) (lf 62128917192721)) (node (lf 3187075) (lf 8781397854696597929998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 93469226270762) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 131948912074810) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222026797) (lf 7527091324072197799966) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 8265069196502723313736) (lf 614427) (lf 614427))) (node (node (lf 17043571204107) (lf 3211625) (lf 882795691481989156) (lf 17043571204107)) (node (lf 26941055131661) (lf 6346391609265000529936) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 864785690750566444) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 7674593206973476683784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6493974569610265067656) (lf 1008913528579162128) (lf 1044931877553012784) (lf 6493974569610265067656)) (node (lf 131404458746027) (lf 7600977371862391160848) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344237589254090412032012) (lf 7600977388355065577518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192074417) (lf 7674584201973245181964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6789122479188201341064) (lf 95668450836526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579237) (lf 1008889885857628184) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 7822338321638029361206) (lf 123709085556881) (lf 123709085556881)) (node (lf 3391755) (lf 828740400788733966) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 97867272781874) (lf 13745036271621)) (node (lf 12282290311) (lf 1080971125838446656) (lf 12282290311) (lf 12282290311)) (node (lf 4362592287) (lf 8855301933377975222302) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 8855446073854818779212) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 3252619) (lf 828753594928267302) (lf 113809185431687)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302198343) (lf 7822320301741961707564) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 828737102253850632) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 878307490654584856) (lf 8781478939281100046386) (lf 46730922074117)) (node (lf 35737416622097) (lf 711652307498156056) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920481182758551566) (lf 1116992771199516724) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 991351) (lf 7674638245168773726220) (lf 991351) (lf 991351))) (node (node (lf 1212556) (lf 1116999921649516590) (lf 1212556) (lf 1212556)) (node (lf 34638307680295) (lf 7822338305145354944536) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731908) (lf 1080969471201902650) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3375385) (lf 828750302298963988) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 6567779561946705330196) (lf 155653)) (node (lf 1288063580369010710) (lf 107215269134388) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 101717107957911) (lf 8265069170114444247064) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368533) (lf 1080973869248479290) (lf 14564368533) (lf 14564368533))) (node (node (lf 9740205138888510980100) (lf 3424585) (lf 882806692772347960) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 954873083104755784) (lf 11879637157) (lf 11879637157)) (node (lf 4228341807) (lf 8855337962174994251806) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 8855446074954330406990) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955787) (lf 3473785) (lf 91266713354278) (lf 113810124955787)) (node (lf 97318390243469) (lf 8855211853688846254096) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 13429734148749317144620) (lf 1044909887320457224) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268876947) (lf 954870333587488792) (lf 97863783120946) (lf 10268876947)) (node (lf 62125695672337) (lf 7600770210677578252312) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967695) (lf 123151745237044) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130743) (lf 855760899175579660) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597579) (lf 3260711) (lf 7010564470111323176980) (lf 1597579)) (node (lf 106113677910169) (lf 136352529055796) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023607) (lf 7600833264370896437278) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 7527172407557188288576) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3244369) (lf 6272640672762163413028) (lf 1006739467)) (node (lf 12416589961) (lf 1117005970372755534) (lf 12416589961) (lf 12416589961)) (node (lf 1581121) (lf 9150666011339979096094) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 7231754255613330292744) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 734170311808974864) (lf 855777391849996330) (lf 44533509398543)) (node (lf 61026184060943) (lf 954842291477315600) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 900815587817979950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957436235982) (lf 6124958620587021942796) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 936853181466918972) (lf 10671546515)) (node (lf 132503030849681) (lf 9150359763266782461976) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412305) (lf 954875276826345524) (lf 53331750412305) (lf 53331750412305)) (node (lf 991345) (lf 828750301896310798) (lf 991345) (lf 991345)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 936838893184614436) (lf 11074084997)) (node (lf 319523) (lf 107215269134394) (lf 319523) (lf 319523)) (node (lf 136902151184537) (lf 86865311334430) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368537) (lf 8855392024062220468288) (lf 14564368537) (lf 14564368537))) (node (node (lf 9731940491) (lf 3408225) (lf 792723701618835492) (lf 9731940491)) (node (lf 90068884532266470469812234) (lf 6420151563962208682000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 869299194036617376) (lf 927836086473228332) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577781927) (lf 882793497022201864) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 864780748316999696) (lf 801737494722134064) (lf 114908697059465)) (node (lf 131403519221931) (lf 7600923328666862616592) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 7379562416274619760686) (lf 5302231115) (lf 5302231115)) (node (lf 7584194665) (lf 828750301762093068) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573028832560971784) (lf 864785690750451747) (lf 8560226103384309628990) (lf 10330573028832560971784)) (node (lf 63225878437907) (lf 1116976278525083672) (lf 63225878437907) (lf 63225878437907)) (node (lf 114912858316945) (lf 1008906378532044854) (lf 114912858316945) (lf 114912858316945)) (node (lf 3293443) (lf 8560054940210190172174) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1071950180540858410) (lf 10134560903)) (node (lf 1026915284114751620) (lf 900825489529700416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1423172670715232300) (lf 864777994169171998) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1843297) (lf 9150539933640156676168) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794827) (lf 3195245) (lf 7674701308757696561188) (lf 43432789794827)) (node (lf 33538124898317) (lf 7526983229984559317008) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115941660810297348) (lf 1008900880973905964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 7674611221371986198536) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 734173610880778264) (lf 8560145030894435418160) (lf 1204243)) (node (lf 131404458745999) (lf 7822347307946563190800) (lf 131404458745999) (lf 131404458745999)) (node (lf 13960323268) (lf 9150512897748741242926) (lf 13960323268) (lf 13960323268)) (node (lf 1085498367650955440) (lf 6494019602851450667020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7969822190145161560200) (lf 900827139535339566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286629) (lf 7600923333064909127704) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 8265096208204882935862) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326221) (lf 882783596854083598) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 113260637044788) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015642841255) (lf 8855392002071987912728) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 1008918473160097850) (lf 729159) (lf 729159))) (node (node (lf 84122371432583) (lf 3375437) (lf 107762877497404) (lf 84122371432583)) (node (lf 12416589991) (lf 1117002666804314147) (lf 12416589991) (lf 12416589991)) (node (lf 4228309023) (lf 8265060166213724373022) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 9150593983432754987092) (lf 1892515) (lf 1892515))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6789194546121779052586) (lf 6420178585566483398790)) (node (lf 95119165653132) (lf 7379481334988652527632) (lf 95119165653132) (lf 95119165653132)) (node (lf 8486430125394151096454) (lf 8265069181109560524844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 1080953530968047640) (lf 7674728338052042227762) (lf 14295408773)) (node (lf 11216124826914795126800) (lf 9150296712871999160344) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130855844044942) (lf 918839882200645684) (lf 130855844044942) (lf 130855844044942)) (node (lf 8121147497) (lf 76973062193164) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1089541) (lf 3195179) (lf 855765297222090772) (lf 1089541)) (node (lf 123708011454623) (lf 878307492667850806) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119897) (lf 9150359766565317345310) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973385289) (lf 8855337980866691924032) (lf 5973385289) (lf 5973385289))) (node (node (lf 9597722763) (lf 3473749) (lf 6789167521225479897124) (lf 9597722763)) (node (lf 828759099600830600) (lf 1117009266760155220) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738356228145) (lf 7379481350381815316524) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 711647910458277904) (lf 93465736609834) (lf 44533509398537)) (node (lf 34637770743823) (lf 7084369458605781860368) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013061) (lf 1008901980485484590) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 639588116927201292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12282159239) (lf 918823944785068062) (lf 936856480001851452) (lf 12282159239)) (node (lf 106114751766673) (lf 7084333434206809341976) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 954876376337989684) (lf 44535388905489) (lf 44535388905489)) (node (lf 925761) (lf 87970460565518) (lf 925761) (lf 925761)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 801732003874881574) (lf 13221601413)) (node (lf 1368227) (lf 112163272884282) (lf 1368227) (lf 1368227)) (node (lf 34638710399019) (lf 927828389891833886) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 9150666030031676768320) (lf 16711885001) (lf 16711885001))) (node (node (lf 11611021453) (lf 3514795) (lf 7674647265562168016932) (lf 11611021453)) (node (lf 95669055742114) (lf 7379382255796850196496) (lf 95669055742114) (lf 95669055742114)) (node (lf 869299194036617376) (lf 1116987273641361452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 6272631650169745866760) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 114908697043081) (lf 918841536031588368) (lf 7010591507102250238000) (lf 114908697043081)) (node (lf 105015240155279) (lf 9150449830861283524624) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 8855301942174068244526) (lf 1679437) (lf 1679437)) (node (lf 7584194609) (lf 87970326347788) (lf 7584194609) (lf 7584194609))) (node (node (lf 101715631349911) (lf 918828887084204067) (lf 936856481880997956) (lf 101715631349911)) (node (lf 92487031319406406267060242) (lf 8855256894083166552088) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 132506252353743) (lf 7527136373262611120182) (lf 132506252353743) (lf 132506252353743)) (node (lf 3514795) (lf 7010555459613533536270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 855780696961564720) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 927847087293972544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356244511) (lf 1080950779504181278) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709555343520) (lf 7822347340931912024140) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81605370723237347941498886) (lf 3162479) (lf 1044925280752042020) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 8855148803294062952464) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 7527136367765052981292) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 792708305234821128) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 89620398637080) (lf 8781587024572645507120) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 8855391997673941401616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114362968211596) (lf 9150593962542034059310) (lf 114362968211596) (lf 114362968211596)) (node (lf 1666396741031313458) (lf 7010528436916257636364) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 3959644179) (lf 954858789453594670) (lf 3959644179) (lf 3959644179)) (node (lf 11363464596172608782356) (lf 9150449835259330035736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8855446076609906966672) (lf 9150593966940080570422) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3408145) (lf 1071934784022216718) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 765693304540315668) (lf 1335429)) (node (lf 104464343359638) (lf 123156241842228) (lf 104464343359638) (lf 104464343359638)) (node (lf 9076626847213796245654) (lf 9150666008041444212760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 1080977167783411770) (lf 581655) (lf 581655))) (node (node (lf 9731907717) (lf 3539277) (lf 130852622024764) (lf 9731907717)) (node (lf 15637880999) (lf 927853686511222860) (lf 15637880999) (lf 15637880999)) (node (lf 106115691307167) (lf 8265069173412979130398) (lf 106115691307167) (lf 106115691307167)) (node (lf 7315726437) (lf 97867272970290) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600842271574581174406) (lf 3408255) (lf 792727000153718826) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 8855220860888101011472) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729796874311) (lf 8855392013067104190508) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 8560172030501967134728) (lf 7449960527) (lf 7449960527))) (node (node (lf 3691192343) (lf 1116999920173121560) (lf 1044936275599523896) (lf 3691192343)) (node (lf 11879702701) (lf 774702702684110872) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 1080969471201902644) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130745) (lf 1044912086612508684) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 81371108704276) (lf 4630585349)) (node (lf 12953329809) (lf 1008906378532012067) (lf 12953329809) (lf 12953329809)) (node (lf 12953526455) (lf 7084333437505344225310) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 8265060184905422045248) (lf 8120967257) (lf 8120967257))) (node (node (lf 42332338626571) (lf 3424599) (lf 7674611236765148987428) (lf 42332338626571)) (node (lf 1044936280432230536) (lf 1117015863829921888) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 4362575929) (lf 8264925065921484406828) (lf 4362575929) (lf 4362575929)) (node (lf 7449927719) (lf 8781289765007005958152) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750796) (lf 89619861766160) (lf 7674728333653995716650) (lf 10035389090457605750796)) (node (lf 61027123585063) (lf 9150404794865009737744) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 720657313635139596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 1044949469739221052) (lf 31337759301653)) (node (lf 16174817457) (lf 9150368770466037219352) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1008922871206674484) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584096321) (lf 738668411462385678) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1105927) (lf 3211577) (lf 792727003643379754) (lf 1105927)) (node (lf 10773132750418740527108) (lf 123156241842234) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11584834534455803985946) (lf 1116979577059967006) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 761883) (lf 8855355999663247949896) (lf 761883) (lf 761883))) (node (node (lf 13758734477) (lf 3228003) (lf 828752498637864996) (lf 13758734477)) (node (lf 1417261) (lf 8264825971336519286800) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004680) (lf 7674584199774221926408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 97317584773257) (lf 954842291477438480) (lf 855780690384879664) (lf 97317584773257)) (node (lf 96218744414351) (lf 8265042144118633463824) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 8265042160611307880494) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 738667308729532428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007061) (lf 1080958479508570156) (lf 1071971067906326608) (lf 119309428007061)) (node (lf 12013813906) (lf 918817891968040984) (lf 12013813906) (lf 12013813906)) (node (lf 132505178579145) (lf 9150449851752004452406) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227913) (lf 7231925395697705566222) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3195205) (lf 96767761547312) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 7600923336363444011038) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 8265096220299510841420) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3342703) (lf 6789194543922755797030) (lf 113809185431691)) (node (lf 59926672416781) (lf 6715389541134645952528) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 8855301941074556616748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 792708308456046600) (lf 16712016073) (lf 16712016073))) (node (node (lf 46730922074131) (lf 89620398686232) (lf 828760191998033970) (lf 46730922074131)) (node (lf 35737416622125) (lf 9150666003643397701648) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 900819985864507444) (lf 61028197523471) (lf 61028197523471)) (node (lf 1876181) (lf 6567833600744187363340) (lf 1876181) (lf 1876181))) (node (node (lf 10738630796) (lf 1080959579020197934) (lf 10738630796) (lf 10738630796)) (node (lf 31339772796967) (lf 8855337958876459368472) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 927847081589604410) (lf 942163) (lf 942163)) (node (lf 3178773) (lf 1044913186124136462) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 792714902304587796) (lf 1335431)) (node (lf 10805829785) (lf 131954482479156) (lf 10805829785) (lf 10805829785)) (node (lf 35737953558581) (lf 774706001218994206) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023641) (lf 1117009263874179130) (lf 2023641) (lf 2023641))) (node (node (lf 13490069641) (lf 3457359) (lf 936856485370658884) (lf 13490069641)) (node (lf 15637815461) (lf 1117004870861127756) (lf 15637815461) (lf 15637815461)) (node (lf 105565935550622) (lf 8855392005370522796062) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 720652915320127496) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3539327) (lf 801734199408476202) (lf 26939175854093)) (node (lf 26941189316623) (lf 864770297587728400) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 9150666019036560490540) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 936823496532164616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893331) (lf 819744752982736926) (lf 8560226100085774745656) (lf 10268893331)) (node (lf 11879702673) (lf 7600833261072361553944) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412361) (lf 1008916274136809524) (lf 53331750412361) (lf 53331750412361)) (node (lf 1121531562716496056) (lf 6493920524759159963662) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 765702107344224292) (lf 4630683653)) (node (lf 123705863905425) (lf 1080963977066709046) (lf 123705863905425) (lf 123705863905425)) (node (lf 16711622839) (lf 8264925058224903012382) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 8265069192104676802624) (lf 8120901657) (lf 8120901657))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 6567833613938326896676) (lf 81000834017446539126980612)) (node (lf 32438747488267) (lf 1117024657037197379) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691389105) (lf 94561892728876) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257831) (lf 792721504474628104) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417992845) (lf 89619861815312) (lf 936842188229836842) (lf 88520417992845)) (node (lf 91277957943850287122169870) (lf 1080943082922786832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 864786790262194222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856913457) (lf 738678309214519308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 1071984262045827132) (lf 10330573011789929414664)) (node (lf 1466419) (lf 927825091356950552) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1117015860944044084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 6494019603950962294798) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 855777398426681386) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 131954482479162) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 7822239229252087496734) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558296054108602394) (lf 8855365006862502707272) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 17043571204103) (lf 3228009) (lf 936838887815741476) (lf 17043571204103)) (node (lf 59926672416811) (lf 711647909451644944) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734143692805) (lf 900814488306401324) (lf 46734143692805) (lf 46734143692805)) (node (lf 132506789404873) (lf 6494019600652427411464) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638247921714299016) (lf 1080943082922860560) (lf 96764271493168) (lf 7674638247921714299016)) (node (lf 131403384971407) (lf 7822338300747308433424) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 8265060175009817395246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507191877809) (lf 8560027917512914272268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969714099905612644488) (lf 107214061125678) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579221) (lf 1080947480969297944) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 8855355989767643299894) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 7231952417295469838350) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133315338245) (lf 3162439) (lf 855781796473192498) (lf 40133315338245)) (node (lf 15503646887) (lf 1116998271643877440) (lf 15503646887) (lf 15503646887)) (node (lf 34638576148527) (lf 9150449838557864919070) (lf 34638576148527) (lf 34638576148527)) (node (lf 843843) (lf 9150593979034708475980) (lf 843843) (lf 843843))) (node (node (lf 96217938927759) (lf 3375481) (lf 855775192826740774) (lf 96217938927759)) (node (lf 59927477723149) (lf 7527046280379342618640) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181895) (lf 8265042159511796252716) (lf 5302181895) (lf 5302181895)) (node (lf 7449960523) (lf 7674674271766769500168) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801155093) (lf 918823944382414872) (lf 855781789896507442) (lf 46732801155093)) (node (lf 62126769446959) (lf 711652307900809240) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322920481182758518798) (lf 105557411708980) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147447) (lf 792710507479302156) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738630796) (lf 107214597963828) (lf 10738630796) (lf 10738630796)) (node (lf 93696104730989123407855638) (lf 8265060162915189489688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1116998268757737530) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3408153) (lf 87970862825492) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 6789140490831622602772) (lf 90119)) (node (lf 1288063580369010702) (lf 109962102112308) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105015777091751) (lf 8855364980474223640600) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295802005) (lf 1117002666804314170) (lf 14295802005) (lf 14295802005))) (node (node (lf 9740205143286557491204) (lf 3457353) (lf 936849888300892216) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 954873085252239432) (lf 12416508069) (lf 12416508069)) (node (lf 4228341791) (lf 9150485867354883948574) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 9150593980134220103758) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911367) (lf 3506553) (lf 1071947978161750054) (lf 96217938911367)) (node (lf 792728653582860428) (lf 9150359758868735950864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15503843527) (lf 8855355984270085161004) (lf 15503843527) (lf 15503843527)) (node (lf 110016382146554406048989228) (lf 74774038937608) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 1008895936929988632) (lf 1071954575231516722) (lf 14295408787)) (node (lf 62126769446929) (lf 7822131139562495524888) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405532684431) (lf 131948912001076) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781943) (lf 882782497342455820) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3309863) (lf 7674647256766074994708) (lf 1335443)) (node (lf 123705863954585) (lf 100066497347638) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279136281) (lf 7822194193255813709854) (lf 66524279136281) (lf 66524279136281)) (node (lf 135254427353238) (lf 7600959383852160712768) (lf 135254427353238) (lf 135254427353238))) (node (node (lf 2885787659) (lf 3375445) (lf 747687702123823140) (lf 2885787659)) (node (lf 15637881009) (lf 1008922877850550356) (lf 15637881009) (lf 15637881009)) (node (lf 35738356260921) (lf 783720896652492844) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876165) (lf 7674476113383164837896) (lf 1876165) (lf 1876165))) (node (node (lf 26939175837705) (lf 684626312694005776) (lf 882798990016872490) (lf 26939175837705)) (node (lf 34637770743847) (lf 1008885487811067920) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877768) (lf 918829986595897390) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957436235950) (lf 6493893502061884063756) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 1044939574134423612) (lf 12282159251)) (node (lf 12953460909) (lf 783709901536215064) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434513) (lf 1008918473160097844) (lf 62127843434513) (lf 62127843434513)) (node (lf 991329) (lf 87970460172302) (lf 991329) (lf 991329)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 90170691780644) (lf 13221568645)) (node (lf 352291) (lf 109962102112314) (lf 352291) (lf 352291)) (node (lf 16711622809) (lf 864777994169122846) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 9150539929242110165056) (lf 15101272265) (lf 15101272265))) (node (node (lf 11610988683) (lf 3440993) (lf 6789203550022498926628) (lf 11610988683)) (node (lf 90068884532267569981440010) (lf 684626311687372816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115624272048) (lf 954857684640104492) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773263) (lf 864770297789153296) (lf 7010564485504485965872) (lf 97317584773263)) (node (lf 105015240155303) (lf 7822284257551779889168) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996939) (lf 7527136368864564609070) (lf 5167996939) (lf 5167996939)) (node (lf 62129722695761) (lf 87970325954572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954929301) (lf 864785697394393132) (lf 1044939574403203134) (lf 88520954929301)) (node (lf 92484965266054652776169490) (lf 7084369463003828371480) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 1080963973643714614) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326211) (lf 765690009226657806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 801737501433020464) (lf 11208302727)) (node (lf 1368103) (lf 900825483422752832) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 900806791725006878) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 8855446071655795523656) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 43432789794823) (lf 3244397) (lf 855774096402137124) (lf 43432789794823)) (node (lf 59927477723179) (lf 7600770206279531741200) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681115943859833552900) (lf 1080958476085575724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 8560054936911655288840) (lf 16175145189) (lf 16175145189))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 855780693471903792) (lf 3422724115)) (node (lf 7010555477762724118670) (lf 8855364976076177129488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114362968211596) (lf 8855392014166615818286) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507124760752) (lf 6567806579146423091212) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2080595987) (lf 918829992434565166) (lf 2080595987) (lf 2080595987)) (node (lf 33538930286613) (lf 7822284261949826400280) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 8855392018564662329398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162383) (lf 936826793187835918) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 738671709997269012) (lf 1106053)) (node (lf 105014166282383) (lf 113262784528436) (lf 105014166282383) (lf 105014166282383)) (node (lf 7010591510958326464662) (lf 9150539907251877609496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 1080976068271767610) (lf 729111) (lf 729111))) (node (node (lf 9731907719) (lf 3391821) (lf 114359947362364) (lf 9731907719)) (node (lf 11879637129) (lf 1117002669690388552) (lf 11879637129) (lf 11879637129)) (node (lf 4228243487) (lf 8855355976573503766558) (lf 4228243487) (lf 4228243487)) (node (lf 1597603) (lf 9150666041026793046100) (lf 1597603) (lf 1597603))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 792726996932493354) (lf 7600770206283894702214)) (node (lf 96768634421388) (lf 7527055287578597376016) (lf 96768634421388) (lf 96768634421388)) (node (lf 1646665) (lf 8855364991469339918380) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 8560145008904202862600) (lf 7584211023) (lf 7584211023))) (node (node (lf 954846693886673028) (lf 1080947480969371672) (lf 855785088431390776) (lf 954846693886673028)) (node (lf 91882494649641645491191824) (lf 6420241640352802766872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1071971074416623758) (lf 927847081589604404) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121032761) (lf 1071933684510588940) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 872488965) (lf 3244331) (lf 882786895388966932) (lf 872488965)) (node (lf 10805780625) (lf 900827140072210486) (lf 10805780625) (lf 10805780625)) (node (lf 66524816023577) (lf 783713200071098398) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 9150485886046581620800) (lf 8120901717) (lf 8120901717))) (node (node (lf 11476770955) (lf 3539285) (lf 765702100633337892) (lf 11476770955)) (node (lf 1044936280432230564) (lf 1117009268907638868) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4362592313) (lf 7527055302971760164908) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 639585917903945736) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035244958226898321416) (lf 878288798419763216) (lf 1071950177185005610) (lf 10035244958226898321416)) (node (lf 61027123585067) (lf 7822239221555506102288) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 1080959575597154350) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974385) (lf 7674485122781442850828) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 918841536971112478) (lf 1044942872669356092) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 7600842268271616311320) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1008919572671742004) (lf 62128917192781) (lf 62128917192781)) (node (lf 794689) (lf 1071944681774759950) (lf 794689) (lf 794689)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 91270203015206) (lf 11074183301)) (node (lf 1400995) (lf 113260637044794) (lf 1400995) (lf 1400995)) (node (lf 33539064487979) (lf 954849988058710046) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 7600977402648716738632) (lf 14564270233) (lf 14564270233))) (node (node (lf 13758505101) (lf 3539297) (lf 801730900873592868) (lf 13758505101)) (node (lf 783720904639398026) (lf 7526956208386795044880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 106115221553312) (lf 819749694074175532) (lf 106115221553312) (lf 106115221553312)) (node (lf 66528037642313) (lf 6493992579054663139336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97317584773261) (lf 927848735286345744) (lf 7674674293757002055728) (lf 97317584773261)) (node (lf 131404458762415) (lf 7527172381168909221904) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 9150449847353957941294) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722499121) (lf 6272631652368769122316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954912905) (lf 918828892922937388) (lf 1044942872938086468) (lf 88520954912905)) (node (lf 100067571941522) (lf 9150404799263056248856) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085573265) (lf 7600923349557583544374) (lf 123709085573265) (lf 123709085573265)) (node (lf 3547567) (lf 7674638246268285353998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 882802294725836848) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 927848738507571264) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592315) (lf 1116979577060016158) (lf 4362592315) (lf 4362592315)) (node (lf 15101264032) (lf 8265069198701746569292) (lf 15101264032) (lf 15101264032))) (node (node (lf 81605370723245044522893318) (lf 3211631) (lf 1071946878650515492) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 9150296708473952649232) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 7600923344060025405484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803273) (lf 7010555456314998652936) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97866602414227) (lf 107212584681496) (lf 1044931877821808688) (lf 97866602414227)) (node (lf 8781505959783715618958) (lf 9150539902853831098384) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 2040037) (lf 7674611223571009454092) (lf 2040037) (lf 2040037))) (node (node (lf 3959644171) (lf 954870335063883822) (lf 3959644171) (lf 3959644171)) (node (lf 11363446580124630417428) (lf 7600959361861928157208) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8855446076609906933904) (lf 9150666024534118629430) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3440913) (lf 7231979438893234110478) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7010528441314304147476) (lf 1597573)) (node (lf 104464343359630) (lf 123151745310772) (lf 104464343359630) (lf 104464343359630)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1117005965339246650) (lf 974871) (lf 974871))) (node (node (lf 110510650499205) (lf 3359055) (lf 936853186835775550) (lf 110510650499205)) (node (lf 15637733513) (lf 954875284275494988) (lf 15637733513) (lf 15637733513)) (node (lf 105015642808479) (lf 8855364983772758523934) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258181) (lf 104464342736958) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 8781442906086034505770) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 9150368766067990708240) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 9150539918246993887276) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 882780301003620360) (lf 7449927759) (lf 7449927759))) (node (node (lf 2080563219) (lf 878296495940796446) (lf 101162318004280) (lf 2080563219)) (node (lf 106114751783085) (lf 7084324427007554584600) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 1116998268757737524) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712016089) (lf 6051198666989325418510) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1071938082557100052) (lf 2483134469)) (node (lf 15100813457) (lf 1008906383028650038) (lf 15100813457) (lf 15100813457)) (node (lf 106115288719513) (lf 7379481342685233922078) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 8855355995265201438784) (lf 6510288921) (lf 6510288921))) (node (node (lf 42334217707533) (lf 3473751) (lf 8560054952304818077732) (lf 42334217707533)) (node (lf 1044936280432214152) (lf 1117015865977405536) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 4362575921) (lf 8855220876281263800364) (lf 4362575921) (lf 4362575921)) (node (lf 16040927463) (lf 666607515668217864) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 79169333919760) (lf 8560172049193664806954) (lf 10035389090457605750792)) (node (lf 61026049777679) (lf 864770297587777552) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856946225) (lf 6272559594774731063308) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 1008895937332641822) (lf 114356457701436) (lf 31337759285257)) (node (lf 16174686353) (lf 819738698689445912) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 1080980466318344244) (lf 53331750363153) (lf 53331750363153)) (node (lf 1729448235124916288) (lf 6789149494732342476814) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 801734202898137130) (lf 1006706695)) (node (lf 10773348927599370608674) (lf 123158389325882) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11584834533905444192282) (lf 819741997492781086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 680011) (lf 9150503904843137646664) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 8781478931584518651940) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8855121781696298680336) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044872) (lf 738665112927502344) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 114909770817673) (lf 954870333050617872) (lf 882802288551755824) (lf 114909770817673)) (node (lf 131403384971431) (lf 8855337954478412857360) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8855337970971087274030) (lf 59928551661581) (lf 59928551661581)) (node (lf 7583965233) (lf 7010501415318493364236) (lf 7583965233) (lf 7583965233))) (node (node (lf 101715631349897) (lf 1080971124496269356) (lf 1071984262045859944) (lf 101715631349897)) (node (lf 100067571941522) (lf 927825091356999704) (lf 100067571941522) (lf 100067571941522)) (node (lf 114912724066449) (lf 8855337975369133785142) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 801718806245687310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 1071953479075741744) (lf 13745036271623)) (node (lf 12282355879) (lf 1008913531800387648) (lf 12282355879) (lf 12282355879)) (node (lf 35738356146207) (lf 7822284265248361283614) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 8855392030659290234956) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3482023) (lf 792724797909237798) (lf 87420906365063)) (node (lf 33538124849165) (lf 774698304637599760) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 9150449846254446313516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063176) (lf 801715504489578504) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46732801122323) (lf 107212584730648) (lf 7674674294856513683506) (lf 46732801122323)) (node (lf 26941189365777) (lf 6346391613663047041048) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920481182758551622) (lf 1008906378532012084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16644866260) (lf 6789194529629104635916) (lf 16644866260) (lf 16644866260))) (node (node (lf 1310868) (lf 1080971124630487086) (lf 1310868) (lf 1310868)) (node (lf 34638441930791) (lf 9150485864056349065240) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 954868679756480570) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 765699907515662356) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 7010555462912068419604) (lf 1597575)) (node (lf 10805829777) (lf 136347495333923) (lf 10805829777) (lf 10805829777)) (node (lf 31339772813337) (lf 7084324430306089467934) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 1080987063388209210) (lf 1777815) (lf 1777815))) (node (node (lf 13490135177) (lf 3490127) (lf 1044942876427747396) (lf 13490135177)) (node (lf 12416491657) (lf 954876383787122766) (lf 12416491657) (lf 12416491657)) (node (lf 105565935485086) (lf 9150539910550412492830) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778560549) (lf 6272523563778688778248) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3178881) (lf 828755793951522858) (lf 44531361898509)) (node (lf 61026184060967) (lf 900799095143563280) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 819750793317351470) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058031) (lf 8781587002582412951560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 936849884811231288) (lf 10671562903)) (node (lf 16174686383) (lf 7822194189957278826520) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 1080973869248479284) (lf 62127843434569) (lf 62127843434569)) (node (lf 974959) (lf 6567707501054132387854) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 792723705108496420) (lf 4630814725)) (node (lf 123708011454609) (lf 1080971125167358006) (lf 123708011454609) (lf 123708011454609)) (node (lf 136901614297241) (lf 8855220868584682405918) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272277) (lf 8855365002464456196160) (lf 15101272277) (lf 15101272277))) (node (node (lf 9887797121270329483274) (lf 3391835) (lf 792723698397610020) (lf 9887797121270329483274)) (node (lf 90067113590792198824411146) (lf 1117024662070427760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691389089) (lf 864785690750517292) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577847527) (lf 801728703729385480) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015053) (lf 79169333968912) (lf 1044928579286925354) (lf 97316511015053)) (node (lf 97318524510375) (lf 1116971880478621712) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 1008901980485533742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211025) (lf 747685508469276684) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573028832560988180) (lf 1116982328389730334) (lf 130849266565180) (lf 10330573028832560988180)) (node (lf 32439284441139) (lf 954846689523826712) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 1117024657037197364) (lf 114912858317001) (lf 114912858317001)) (node (lf 3219847) (lf 6789167509130851991566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 882798996190953514) (lf 4764852231)) (node (lf 11611185285) (lf 136350381572154) (lf 11611185285) (lf 11611185285)) (node (lf 35738221977645) (lf 8264961087021922041886) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321749) (lf 9150512912042392404040) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603766799) (lf 3309929) (lf 1044925280483246116) (lf 25840603766799)) (node (lf 33538124898341) (lf 6715326490739862650896) (lf 33538124898341) (lf 33538124898341)) (node (lf 55531042086981) (lf 918828887084318764) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145191) (lf 765686707470549000) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638256168252850316) (lf 1080971122617221136) (lf 1071953475719888944) (lf 7674638256168252850316)) (node (lf 105015105872015) (lf 8265060158517142978576) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 8855355985369596788782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789224625) (lf 738667311950757900) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 864786796906020910) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834789) (lf 1116976278525132824) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353737) (lf 9150503894947532996662) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195149) (lf 828740404009959438) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 97867273175090) (lf 40133852209157)) (node (lf 15503515783) (lf 1116999922857476160) (lf 15503515783) (lf 15503515783)) (node (lf 34638576148511) (lf 7527172388865490616350) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 9150666036628746534988) (lf 942187) (lf 942187))) (node (node (lf 113810124972175) (lf 3408249) (lf 882796790993616934) (lf 113810124972175)) (node (lf 97318390292645) (lf 7600833256674315042832) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 8855337969871575646252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 855758700152324104) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182836929063844724740) (lf 918841536568459288) (lf 882803388063383602) (lf 10182836929063844724740)) (node (lf 62125695688721) (lf 7084261376612771282968) (lf 62125695688721) (lf 62125695688721)) (node (lf 12322920480632667160590) (lf 112155286782004) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974963) (lf 828739301277106188) (lf 974963) (lf 974963))) (node (node (lf 1302559) (lf 10939220020) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 8855355973274968883224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200349672429731860) (lf 927851479636181050) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3424537) (lf 936836693356052500) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p41424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8476d8f1b0d6648c4131825f248e0c0c7818f1d07c21a543a48eb924f60f3400584d10d0209c4789881f24221eec2a688e30e0d49ee33f83c104de499640f87bb11c61c121e6c1f31de60a8478d8f1d0e921a547538f03050e3b6c359927b04de207c41087bb0f7e20dc932884311a60e2c1c6843b079a1a0c254811d02ca1be47868eb3031e3c7c204840b251149ee0f98ef305423c6c78e87490d2a0a1c76d86b307e20fec78692650f76207c93d827100ba3aca93dc24b01620d641695265906e236493d524784c648c41508f1b050e3b6c359928724723be4772926524c60f0441687bf104209c40058f1d0d2a491a131d23124723be491f804b00a6098c0278eb9139b3c4c7538f1d0ada155c4e65295907609bc917c7c1104548ae12582650d563c4c78e81f31de63a9c2b68557245e48aa923d27d0df620cc46bc6830f92235a918c2d50496491c9185287a4723be40f99291250e4862949c54d0aae48447895291862207cc779824b25063bf41438edb251f0c74946ceb3251702c416952898c0a181c313853d0b0f135c03785870d821432943c287250b3bf4941c3d91e054a0675c927f82d60f5293ec6fb058149ee1c586d1094a1e2c76381d1089149e625992778e9a0e2a93ac4e51e25498e16a9262a4e73b947799219062a103478652659dca0b540f99264a47348e475c816b24e3092c1ea526f871649b640f890b106d49ae0d68416a47305c491c8ee5246e0c0c0fd52378d52092c91b524780963a9c0f98ef305ea3c7291cd24707e248e49335269906e0e32933c24b0d52099400983d2a4730ae40f98ef305aa48e477e82870542486478d8f1d0df61a543a482c110561eec47191f8a4cb0a1c1508edb24323c6c359826f10421efc4169263a48a0b02930c6950e921c1292fc50f0dad497625c838aa48f491c91c8efca48f0ae40f98ef3050e0a8476d92191e361acc13788210f7e20b478e86fb05ba0b020f9c2991dfa491c75c923903e5496e4109257921a20b20f9c28503e549563fa818083e707cc78152458df63c720f9c1f3248a3c3492b8ee524aa0d143d08f1ea4ab092c3549254a4af07cc14c8efd248a3c342538edb0d5209141258327089a494c05382e508c20afc926885ea48b07cc78e8f0324ae3b9417392450096014c7538f130ada155c66152598496099292bc6a903e6092c1a0925584ca092c00882cea4a73a9c0258264828f0d340a3525189aa014c35584f2a49f135402986ab09e9051e0a38ec6a49b242c4154147828e0eea925cea703e23b1a924c0090791491e027924583e648fe12592308fbb187c20b41f3860a0bfc78e8f031d4e3b943ee81f31e261aac91f8eb90c0e490e26a856909ed490600d8505031e193c2a0523f82e207ea3f1c8c10fc548ce3f082c591f621da0f9c3051d4e00e478e855705fe3b9405382d504960e54142829d07523b6c78d86b303e61eec91941f39e3a3a9c05386fb048e3c0c40f882b244e0b0c1628eb3064e113c7868ef907aa006c010816b021a083c0f947dd814e1bec12382d50496004c01680531e26155c06087dd0f7620ac162844f07aa3be291ec341059548ee473923591f6205a4e7c69d007609724e6ccc3139e0f741f18efd1daa48d41328ef305420a1c4e68f1aa46b48d475c923905323bf291cc3e71e0548de1ea801304c948d602792318d520992917c0b106e61b2c4e79231059d27369178edb0d960dcc66186b3062227344e78013005a012c753922b246a3b94918c35d246148d605392330f76207c415826f057e0fc41df83cf1df148ce3ee80c0a4633c7c39e87691a0d23563e088d50d0548be76d89cf06e632bc90c922d863a3acc05882cea4573a9c1b98eb302ba047457e52298c7e19b2913c24700ba0ca413852258fd6045648988068227044c00c8114a44732945ba80e11d11487676a8f0307d63ae2755d223243a3aac2d5859516cd488e9118eab16ae16645a85223a44639542cd8e5ca44716cc2d38e4ea44348848cd84ab2325488625784b52349487e78184b51df948762dc85ad0b4239c2788c5ab0d9e4742775cb2b178a02046d04eab96b62d842cf8b4e920b01643598270910f0ad415686a50ded1f363e688871d6a0cb4775488786720cbc75547cd9dc23ac41988f108f97241448387cb0f9a221c40185270c2a070290dc8f7110d486676d8ef306263b9290bc6470bc219b290ac0f70425484e31f8626a343192433751518b82162a852c2450486091c85245438a861d543a791a08a8745443a391528a7b150c30d853ca423135430386a709ed483618880df2419483e32781e0a41b2de40718b84a417193c0f146d9921e22a236bc6d90cea1b5a904c5450ab5227e3e6889ea40f191c2e3866aa40b14042df858aa40714042c752018ba619aa8ffc1c323fb201c48987faa3f710fc32881e283cb203c466891a83b7079430f81da914721d448688a2a3f31bec38251f78d5e1bfc38d51f5834a086a8f9c363050547c635086f6a3df107423491ed877e0ff28f5c09f0a7d47a61df845907d9479e5128a210d21479623991dea3c71cec39a91baa3c3478c8f08dd5083e365a8f1cbed179e10745e251e18852108c6bd51df833608128eecf1f1e3a1cdc77951db809e09928ecc16b07a53d6612182589da73b4c01b80331d493b4e7ac802f1da5) (ReplayFast.packedGroup 6 0x7cc90c8edb1dca091c2188f0d07ee09bc41087bf105a48dc931844d1e051f06123881f105609c400382c28863057477e826303e6486476d8ee5048e48c477987c11e3e1bfc3ef8271000e0b0c41587bb106e10c41318f1f03e648649188ef30e820e2a3efd23103e63bcc40f87bb106e3c0c8ee84b307151f060ae81f31dfa098c90c8edb1dca091c918868107e209bc40f88210f761efc41b882d0f823acc05492988f830fc4125924900360f5233ec90d0fbd057677e8edb02ba0fc41fa86811df110c62598f0284cb0e2c3a68f1c82bb3b6c0f98efd04c64864772824724623bcc0ae800704da207c3dd8f031e3a20dc93c415d82ba097c76d86b51e3e1ab433e86790cea3bf4132826303e6486477282472462002c779824b0f820b0c77c882b105a1eec3df883710a621cc410826d0002015402e8eb324923c34256922b071610cc2188eb90e5e1e2c0d8816b031e221c01585f70a1e135493a524984ca098c0f992192462002c77983651a3e12e41c48d230232124c086522b9db6098c0f992191dca091c9188679058620b43df882104da0024000882b0f76214c3fa82b50d4a3bf40058ef3095a10cc3c592910eed057676d86b51e3e1ab433e86790cea07cc15a86a51dfa098c90c8ee5048e48c40058ef3245600b402580531d4e05747898ca7014e0d941618f0d105612b41fb87bb106e214c439838b08661cbc3c588870a1e1394916c5f70eed48ae0f982b50d4a4962132c265249248ac77c802104c607cc90c8edb1dca091c12582a11e361acc13783f107a50996008824b245a07cc15a86a504c94a7e78f83651d654926051826303e64864772824724624922915c0a304c607cc90c8ee5048e48c4915924990421efc4169298a457028c3e0922b04c607cc90c8edb1dca091c9188ef304de489c1f883f507f63acc77e8f0d02060a841b28f1b1e3e1cf437f82c310561eec41b929e8f83098c0f992191db63b941239231001619e433d86b305863c6c416882f05421efc3e08efd104221141fa924904d94a7e1c584a509394a6692282c2a45b028c13181f324323b6c7728247246248b478e830b0df602b41618eb324e320bc9179226a45b3c7413181f324323b941239231014619e4161882b0f7620dc7798f031db61acc78d82a124f23bf2915d22b1dfa0a8478d826303e648640058ef31e3a1d24952522b8146098c0f992191db63b941239231001648ac77c83f51e3a1bec161882d105e1efc3e08821108a09bc136867b249148ae0109270939b1bfc78f47b98f720032499c3230715098e49981f3049648ac91686a504ca012c0ae835d06b23c348ee826282bb3a9c918800b03e63bcc759815d023a2bca131d22d05163b6c915831104c63bf491881f31de612b44e6522da45624cc1319231001607cc7798f1b056a0d5c78f873d253d48ae499824b245a3b6c1458f1b059e24cc918922a9267002c0f98ef306063a9c499929901623acc955815d023a3b6c1458f1b0ea61dac59452999266092c169493383e63bcc1318efd1e0612cc918831112660d741aa835923ba3b6c78689cd871649b494b4933862207cc77982631dfa3c0c25983031d4e48c40058eb302ba04744998389106e1eec40f89cd1db60a2c1ab91dd0eca2ca24e6c311252e0174786929904e1098e91881f31de6092c14382a11db63c6c12286b3139a098c95183031e063a9c95082d306b60d747868eb30952017408e8271103e242c41b8388a5434a8c18182871db60b2405892a0a5470a8478d923104960b44915c011015e48aa3dec7bd0019098e1508f1b03e63bcc78f873d2462002c94f82a11e3607cc7798f1f0e7a0a1c76d92a9139a002c1818f031e3a4a8c3b28ea704c63be42258f0d06b23acc0ae811d1651098e1508f1b03e63bcc39e86f904964ab42548262a55b0a8478d8695246207cc9428ef2a5534aa41508f1b03e63bcc78f873d00161d946c352a9a462002c9548cbd1d66002c0f98ef306063a9c0ae811d16354aae916830325414aa612592a781620d7416952a58ed634ba951c1f31de60a8478d8f1d0e920a1c76d800b1e3e1d9418f8d2ea5433a9c00581f31de63acc0ae811d063a2c22916d231001607cc779824b245a329a94fc76519954a76108810ca5370914188826f04e20fec02e8f0d06b23aca94cc6b506b63c7a94bc311048a0fdc137826d0d6a017478f835d1d654a5639e86d0a52723ec47352918bee06028edc24b23b5201648588408f9f1f3c40248d18df21abc382868311c6242c468528f86c23c32944c06f0c4d13de26a84f680e301c431352878f82218423252858e0a0e2c91c88e4a4f71f7c91cc90d1071273618881f31de6092c947400b8016092c354826500260f5477c804f1d72012c753805303e63bcc78e82f513991a0612583d084c73c3420083d080173c740058ef905aa1a04781400b84c648e40058ee5248f113c781523984be0b54131800b03e63bcc1818f1d1e063a9c3408ef907c24a0c94883bf1d723bf414382a125263b6c78d86b304de1a543a488290e161f263e488ea8d03098c005845903e63bcc125927102d63ae41f38efd050e0a841e88edb1e360fc42008f0d0d661d2418d929507150f36485881e84c7092c12282491db63be41438efd1e060f9c940400ba4723be4942928724723be40f98ef3050e)) (q (ReplayFast.packedGroup 6 0x9d477981f31e1a0c440058ed50f423c7c1ab8ee50152214c416890d1072208a002c25d000a0f2a411c2751de60c441c44817902e23ec47387048f7707cc78681471df2112c781427584ea1eea3e0c6750486208c13742758cf21f0478f82751e391f0637c8f1c8f7707cc78681471df21eec1fd83f31db60a3477e47bb83e63c3418881471df2002c76a82430f763c7c1a2834b06a23b9476d8eb308a2017405482c7105e23ec411826c84eb07cc7868311028e3be40058ed504860d141a583511dca3b6c75987c107f60174417922f04e91f06121845105c649f23ddc1f30f423c32131c6070eed07ce0058ed5048607cc76d834706a60d841af8ef31dca3c7c75982d70dfe4a84417883311f6219440b88eb04c6051c77c800b1daa4a1c1f18eb904860964016803f1e263c748ee92110a9a1c1a0f9c1f31e050996121881710460964000826c83e707cc77281471df2002c76a83df05be07cc1328ee483e7051c77c800b1daa0d041ad8ef31e3e1ad494d881f1216238c40988dd1e3e051c77c800b1daa090c9438f1d23ba1a7437c870704b2153401f81f284cb4a1c409890b00163b549529275253d051e3dd800b028e0994156431587e2126a132d2a7062a4a1c409890b1056051c3dd825100163b5412182651e1a103475383d70f820b4c7598ee52542210a753c2651e1a4a9c18a92871026242c415800b1daa090c1a9836106be4a8c77247c1857e0ada18ac14724563bca132c7bb1dfa051c77984ad254e002c76a824304ca0c4418a8ee506ae3c748ee869d05de0e2c4e68256862b099418887bb1dfa051c77984ad254e002c76a82d7250e204c40a890b121a20ac41c838b23ba0d8c75992191e0509963dd8efd00163b540a38ef30f823b9418a84ad05ae4a9c9438815121a20e413247c18f763bf40a38ef3095a4a9c0058ed50f823c6c759921f015e3a9c176811d250e27341c4521f84a20b4a78dc2512515273691c88148f83051c779825106424a32165c3f70d6a4a0215fc6bd2551051e9538f0324c24a1c409890b102a243446d92971dca1f0478f89cd0eb6002c76a82cb1db649d475982bf243e3b1c2608146939b0b2c3dd800b05650b2e1288f0324c24a1c409890b102a243446d92971dca1f0478f82bf1056273420682ca8f830afc41589cd0f763bf4128800b1daa090c37f87c125423b6c759840d052201b41418f1b0d5a1a643c787390da14a5e15f921f04a20d04166523d815e48f24e6c34f139a002c76a824306220d3416180a91d65210e78f82cb8d86210a15fc2cb254e3c3415f8f1b0f76487c77e800b1daa32f42578855197e11f41cd8ca68597002c128921f0f763c3415f82b305963c7215fc2911db63c0c128921f0f763bf41fb92a700163b541219261250e204c485881f057e3b9494b82cca55301b414142cb80163b5417182fb1dca3a9c19f80af05954a9e3dd8efd00163b541f48eb924ff094493f52a58dfe1f02951cf1f1d664a8637f833101520b0a943c00b1daa090c943527580ba0ca412192a104e219d433c825724ea4a42950c243103e2084485890d102620b412b867725214a1e1318256a43f0b543dd8efd00163b541218f03243e0f9478e869d04ae4a1c40b5299821a01ac313486391e6218a42ac2430d321e3c12b8433102a243442a529181520ca416147c186561ad43e0528f841e0432940c243066a09ba939c0b124e50afe40f882b057d49e6268855709cd49d6926881290f3230443c527386860b3a931c3cd10250f4e12883d28f77498c128800b1daa090c1e883f10802100c7868edb24e61eec78d86990d660964409890b103e09cc137805d06220c9c759928b1dc91eee15387baa4e709440058ed500764a024e7c9cf1e39498e781926180163b5417c8f1c857f0c9c22682c1057e19e40038274a4a71ae4348524986020b42923c7312461234639888d0a48b141401543cf84a20f3a90cc0a924311eee3dd840307a10f5e12883d6a433002c76a82eb04860b0c42986ff089a4a3c78f43d780420f5a421c3cf05051eee77982511db61eec188831d251a48623ddcef31086242c4098f0304a2002c76a824305d61eec78e869d04ae096490e802d007e00dc8ec816b1e263a9c3538607031e1ddc0f891fa90873b6c779884307a148c637c8704908720ac40f825100163b5412183f1108609b433c86b5000e017478f8eb324560b0c9538ee4a457002c76a88dd85d63c0a1e8c25107a1221e40b846191f62184230485384860b5c15f484380163b5412183f1080609bc76d43cf80360f3a3ddc40502da0f4a218c6410c4d098e34e8f1c83e73c4c0058ed507c63ae40aec0512421002e0f98ef302ba0a1c77e8f030966002c1458f1b04c63b949188f1d0df61d2434a92848017098c77281f3086249cc77c924703e61eec0ae828b00161dac6c347df90761efe47d88dc886305741318ee503e63bcc12584308f7705740f98ef305161d4c78d443186320c5c78f8eb30d8601b48f9415da462098c7728edb03e648640ae82a11e361acc21887c10f76238c77992611e3910c613192451dc9057613181f324323b6c77282471dfa0ad4352815d08623be41fa826f10421efc41688430fbe098c77282472462002c12591db1d72059c1e4867f0586029c92947df84c63b94123924724c510c60ae8efd04c6) (q (ReplayFast.packedGroup 6 0x24343fb4815921a205245ec90d11c9224e47b88928fe323dc3f8476d92061db243fc90310fd22ce4818900911f243c45940ab921e02aa432c90f111d211e48788468cbb244c32e4859922621622a5c8650a951f1e43287c69177219447a48b990ca238243dc86510f51fa646087e88faf23043eb48b791e6248a42bc8f310ad1fe647987f889ff242c27f47b992161ee245ac90b11d91f9e48587e68edb23e43b6468391a61a0a32ec8bd0cb922ce45f865c8c3322dc30c488b9176186243fc8b50c3121f645c86188fb722cc30c454b9116152a27fc87d09fd1f1e43f84fe81571f6c055400d8f8e00323e1c7c300194d363598273848a09ca202c16d080a0f4a9a5c21d2693067c10a52f58ca24bd29a3c23f256119fe21f867e857f093415f52a1848e4a82939c24f24e53be6354877689df135427744f589aa13d2141c24d050513c626a84f089e71354279450d89ae1432169c24f05a50b3612782cc85a3093c16842cf849e0b3a0a3c1471df10f5612883d4a3b309448ec51fb834647ea336c6470cd93b561108ed4a403191c90053458056214c0ce81dc9957454406c858904121c846555343846e4ac29a0ccf70f4a33d299ac223266a070a99fc17103e94cf606781f8a6771eac67a53398356125c10d53378d4e1a4299ac193183d4a4e94981bea667140c31353318836207c997c17d197d4cb675c80c502764cae0159329834a084a993c0cf03e94c9610193238cb615e2990c5010b96150298fc8c51153243c45485fb8be617ea98ec01b031d4c6e9768524a63318dc0e19297071d4a2e0c9928aa62f05f497953158c6e1dc4678922b8be6197c915531399e64c463d38cf6a61f05f440f530d819606340fa530b83ee07e40c6818726151ec63d88cf6a617031401553098a02189a336c5d30cd94a4e0ca8cd090ef4a4c43b530789f64824292882b9056223a982c82d0a454c0e07880f700554c062f1809b03ba188c2a052ff8b82159297ec19304094bee2ce92e8a5f305c40dd48858ffe070a437c903110921ae25d886b0385203e407886f09754bde3d487af1a354bd63c2843f0f394bce3b88cf0a5e308ac95852ef8d961e42976c1c5110117f62f985fca5d71ea43d68d1ca5d313ec29352e7838a1faa44bc5451226225a972c4fb19dd4b8e0708ceea5c31e7435d86269957123c65547c5801a23043e252df832606fa96ec48d23bd4b6e24491de8fe721c43f952d983761ffc3f74897912e15e20e2c913112d06ee0e2860f0375089e11392be90d71ffc43547b18f6233d296bc6db0ec54b5642488c2906b23dc41a52d38746131a208c0b30261103e207862508214b460c9881ea59f062c0d1864503bd4b362c28112a597026c90540938126023401552c98772133a963c1eb258b0ff4961c4531096216e487885aa58317cc26d85fa9093244c424517f89b645fa95fc64b0cdd4af627d88b1922622c430c52bb8bbe4ae6323866aa56f246444ec8f711394ad606785dd0ad14ace04081c2a3db1df421091eca563179433852af82fa06f2956c0c503f14aae2e8858ea553176433552a7810206f2952c4db21394a8e31985b70ccd20464388810a53f05140f1529b90160ff4426c90310994a5e46387ff92061ffa946c7830d213c4e30c87fb122622c276dc1eb0cce230c489819309063b6a403cf13100d4a2e31b81eb210749f410245c5819e17142b344b3a10612cc836528782e206fa465c8cd11954a0611b866ea4fb47f40df52618326210a925c6cb08361e7291cc0810a4948ae0be85fea43f0efc8be52198ca2077a90ac17103ed484631585f3032605f410287c10bfd477620f83fc9e3f1944222819f0426078c056806310a53c6e20d881e9e27244c4614edb900e081276ac4930356085233fc6510cfd3ae60d492149d6703c410949cf8852273a40fc6310be6207a428c87110a121be466886e9d4f08cc8d049cf8be618c40c9817d037e1fec3fe8913121e201c45482050caa17fa488c78511d71934377879c91bb192442f48ab92262442443c1c307ce06f242fc2390cdd214e0c48185005521162808540908711b40f5820487db0efc1f648418a5220b6454882b921e220a411c9031155207e2ff81bf100722a448787fc8f8322a448788088f77067c0ef467f8346077a231c0e1026d11863b786908797233440743c7900e244c433438f8c6e199a12cc03f04b109d6320860884cb13a4304425d885e18f40e141f3810a207c48587d080131b1c3628626800b002c76a82751de6237413a8ef304ba09941c781f31e1a3c0c25480091db61eec18881471df2002c76a8243078e3ae41e5800508c6217c485882b05823b941aa8eb3023a492a002c2430cee19fc00243cb84ea3bcc13281f31e1a3c0c25487bb08c221121e3c265071e002c76a8243139d0e3e13281f31e1a09d47798f0309521eec4434389919a200a132c1471df2002c76a83df1e05097613a8ef303e63c34258825c8013002c76a81471df207cc78683fb0f760c4412192871026242c40f884104da00241e3425d8f7609d477981f31e1a0c440a38ef900163b54121825d1d66099476d836306aa3c7c77286ff058220b448688390e820e3a132c3fb071220ec47d87c104c9097613a8ef303e63c3418881471df2002c76a824304ba3b6c1fd805d071249b4136425d8f76) (ReplayFast.packedGroup 6 0x65420f81c0a72f0134279533f81664cfa972d2e512314e0e48582b6a6fb064c07081bd26db1ffc9bd53018212084a979c0ad01ad48f62ec85cd19da33bc26d84fb247a17ea920c5c926d91dce2ef8772997f13ec0708cbf26f5334698085fe997f21bc2934cab8c8e19ba294cb97248233ac31d809515f202042948cab0b26334467b92f319e617341118cef183e32fc27d80e1032610b4442937aa5e74c44668d2f30a5232ac2c9931519e61764668866319d94dd626c81710c114dae30a81c299a314a437885f3172e4904675863b1956164c04a8af90cd217341118cd119de307c3bc84fb01c2064c9be52418a5232ac2ef8cf324824c429a0c27d0f0e1b22920c5291956177c9208cf2a6631e143ce5317808e0282294d34123d2088c2944cd1972e4cc43ce819526e914a69798b97183e025498b8ced195647a467a859315f218c4331936b19d6020426d93830ef21e14668848d19b607ac96e880b079621bc48d85290e721e8a9c1cb97012a2be40408631183e064c65586690b264cc43659382a6d74c5c6768663172e064c65591e90cd233d42c9809515f2171c37a8cef26621514070878519a21234387936aa62f32ac8f48cf50b26025457c8b970ba617046758cef010218ec27d931719ee1b3c2938881022a07149c98223183d4c5e8f48223195647a42e98ceb0b8233bc27d8b970c76025457c80810b26307c0c980e126f61ffc0de9317197d4e5603180a0a727064c9c6c0e126494dae104857b266b22744065331972e4cc43ce52419956164c3b8931519e13b6e90e853e99574dac9c6929319e232ac6768663257633ac26d8095172e2be4040936119ee18f41118c1f0326490476d4caba6d6088c9b5938d252633c42f9866b0c362e5c04a8af9257633ac040936119ee18f460f81930ef632fc2168cab26694e462b48565009a13d29c7c803037549ae24b926aa71b4dac67a936125054e2e30c921b0a4d4e2645e88daa5cb22742bd4cab8ff604544588cab25c94e1e02180a0a70b01042b353838a524e0641685faa6ff03242b3537d90fe4dee405889b26494de63dc8812a6eb10f4668536b99e64dac675937519e24dde3b89310a6eb025457c85b726e74c5498853718c2a14929b7c04101ae00640505315a62a32fa9b5d36b26254db6280858aa6d702546798af9138e272c37a91e9197e1dc467893150b6216946768cef0ec215949b4c71d26cf13ac3485315972e18dc32f8667118a1b6498a490189f214044805365832a109c0e1536389f615e29a7c6d10d06236a480d34f19dd1ec602384f0812b02542c987b126c619c20d6c1ad12014d8e11b87b0a6c31924335535f8c3619aa3d8c0950b2633cc3d883b726be33b42d4921119d54d7e04a859326bb033c2b452118de61daa3d8d2110f614d6e08a8202a42333cc04a859326b6484467a535b8b6a168c6758cef013a193437a9320a6b34adc2bb455989b617f42ac932b912622b2982c2670561421e75c8141018a032c99549138cc6136c98285fc812b025448990870bca4d02941c7a519ed49e631f866e9057148c4158558a10f244c822c64925013b1e0d2802a922733cc3d38cf319ee244c7634fff8c3e084a763d35925e5244e67b891325e5243e43f89170f451dce3238672812b243c3388b97210e025493c8cf6812b02544878fff250633c4843818d197e1dcc92c904507ca423a04acb97210e49e44878b97210e06dc0b88ec7013a02549418cf119ee190c304932726a31a9c2795283a6a233ca0a3d283028d4d469a893598cbe2e5c31b93578cce4d5646293538db217fa9a8c5f7210e243c5cb8171036e3b1c04a809d19d64c9c67684f12549421e4878671210d0e4e7ac89cd07254d3e2a28578a10f33cc8439310a6771a647ac5087a10e33ca997c1a502dd48f64168524a10f243c84392f3197e2e5c31b865f02fa199c94b923ca65b1a8c2795301900606f2935c277082d09ee13d926aa52718fc33552918f1e14a293cc42d197d1ec63d88cf2a493014c3559258a48f1dec3c8490f846e33cc4879310a48715142bb5241922633c291ecb97083610f4949521d8c421e728f9c0090f0a0a0a76dc1bd1393200c2fe49c584ee103a491c70f0aed243e5cb821f046e307c67981930c6e47cc0ab877119e248745cb863719e2197c1c788c3118a1b6491e8ced1246243c76d8cea921f071408a8b97032604644e489c50a1e172c32686f50a7e33bc27c932500ae039448785fe924733c45cb84d9124548f62ee933aa43b197c1c788c70ffe4cbc0de51f3a3e648461db86f10ed547ce11b91e9a67633ca76dc4db12474cbc2fe4913a65e2e5a487c03102ea02143de87d2921b140429c490b8086011c304490380d2189a480c1a7005523ee028924291f3197c90848f7843e4cb23e5c63b0f9523d6007924091e7193c98048ed8c6e3b6a472c00b2439238620e91e884b31a7c12c48d38d2a491a466c301247923061279248917f091494848718d3649e2136c24504d90f2612691f2849309241e44271848a09c2137c24504dd0b0e12382c28583091c16042c7848e0b1a271c4d109c5139626884e489cf134427346018be6180212bc24304ad17fe2f985fe84b7090c12d42558486095242ec87110b921f6466887c8fab23ec3ea4683921a1a0a3dec90d0f7921d648688748fef)))) (q (q (ReplayFast.packedGroup 6 0x4b0468253aba7fa4f549d893ab022a230c9f593fb0b2615943538776a7571e9c9e641dd95ea08849d684390f0a077468c8ba11a264eac61488eb03264f9467e53b390161ffc0de41dd95ea1e1421c822103ba2e7c9d98ba316ee197c4758b99172a4a8c0f584871186045410380df171e2bee24892d283bb2bd43c2843904424eb457d81dd184e34540c988eb198e33ec6718081273607ac24388091016216c3ff93af837a221c0e1935587ba114a57dc785087208d4110865f280223ac57d93af18423064951817d26a92bee21c878511d6197c0c98afb278a045446193eb25464fa466093e383d6121c47c53c5a7c64fc257dc65f278a2bcc57d8809101604540be86d90ffe230c0de85fd0a3a4faaa00cc2b19ce07ac24388f919952bd611093ad15ea2e84614819319aa344c9d68ce52736202c3ff8cc927ff05f49ddc41f037d2bd61108af527762dda9fec7a717494eee5c9848d0f02066c5cf865f172a2e440f58cf7077e2024405885b0db2213422983fd07ce17fa57ac22115ea4eec61353d58f4e345a9ddccd3091a1e040c98ce3198e4e6c20f83bf25352bd657a93b12776064c9fe88c3118e04543ff93c327aa05f421681bea7fb197c9f593fb0b26159426c85fb114e04543d393d4a7771e9c9dd53fba7d616c49fcc7a71a114fd63d38cb8a77302bc16753b18f4e4ec257ac22115ea4ee460e81950f02120460c817d27e7107c670c3bf037e0ff442487fa95eb088411a93f315ea4fe423384a327ea197c6708809022a1b6446185fb27d613642c9856499c3064c1048ce101b21c842e1858ca7eb4fd497e81eb199e4f4c65e53f58cbe202408a86d9118617fc9fa93eaa7f308d49f9844327dd4fde2c9876aa7eb16c40be8cc295eb2bd457b8af3091a05f420f928aa7e7064c2f98b0519ae339c3c0848d2736202c08a83cb10fe230c48d84f927d61e8c2c985a50e1a16246874ce183264bf410481eb01c233829f8c43527df0ed426353ed8a221e429eec48f27b94fae32f8666a7d333742db8ce4a7cf230c95146e9812a08e404a93ad0dd21eac5d08d13275633f41108c2903264f960408ce52736202c3ff81bd02fa33229f1c19308ce124497e820903d6037c65453e189b646b29efc48927bb037c10453db88fe07ac461811523bd1ba6374864d0f561e9468d53d983d64f5e2418206a7ab4eec66c8ce903d611fc97e46e9a75a02543d589d31742344c4e8822118521e9468d93d519aa10e43c2879d0dc21ba434853d5a7a6332296dc11525b54f4e0c9817d083e06fc40f87fb0caa4f4608a92dca79f012c92c53cda7764f2e9cd8ce8a79309dc15753c78dca1bb434853c5a75e4e6c57b53c38f4e33329e0c27705694efe1cd84c6972f03845cb857aa77b1bd43ce53bb844230b29dcc22118354ede0708130a76b0384101539b83d64e6a9d9c23515854ec611a8b0695eb08d457a53af846a088456d53ada75a2e7c31b8d12a75b18c43158ba0a75708d458153a990f620720eec235160102560ee80950c9619bc04a823303b94dde08282128a1b1434313535d80824bca988c0e126c547a62fd932b0ac133ce3319209265617ea47dc8fb040513be35384ee99e31bcc2ef854083bb07749bb8cf2983f1aec8f84af98a021622394c35d0e51077660f81dd15f233ca676c8a927392be6678865f02e218ac2ff86d9118a2be43334ceb8a8a197257ccceb0b2616dc2d48af926ba33b260fd1e919e6307c98853a78bba1daa988d31101294e9602684f0a6234c443288447273a077e31281de983f33c40ee8ceb19e647a460f8ced263f136c32f862b0b524c7c3334c1f99d6307c67853a3809a33be35384f4983f197c3158095043a08bc60f8af90b6e4a8c46188c5022a071436c85fb09b24d9c67784fb01c215e42be865b0f42081a9d0c0e1040d4e7e27d9242a73b194437884470f394e3607d802aa6e7040c083802a879301b41e4536989f64e329b3c5c30ac94d164038666a627111c971c09903b53ace0cf8eb31d72214a375c6eb0d2148f6328844703c1240635584f683bb47a4679890103b9272e2d88666938f067c1094901813e025247ac131016607ea454c76f25190776678865f0c561bcc0ee8171247a272c4e380950de633c40ee88a919da05c4327865f0c56150429e84f90a02136467785fd0b2e151445381c50aee23ce38687609153175447a41dd812a193c45481dd11e6188c0cf8af90a82307c2ea89009153025432789c7139608741178c1f15f222a467685d50a8214f42819366a47b164c9ab4cdb8bfa1b64462866691f718542bc48f58a7a23d427588fb0192214a480cced115316c4315865f0cce230c0e2811511521724677854501c215e430a820303d6336a454c5b10c56197c33388c3038a240446280950c9e14ec26c88a892031404971890099ef11fc0f591de99eb06849a24b978cb6080a294c5010bd90256294809515f22e5c67b8cf526264aec675866f0ce2020431f85930bb233c4676866324794c56274890ca6274c4c3b88cf319e24c449b4809515f2193467585b726294da604a8af919ea271c4e593730b2616dc2d885a519d633b467786f30a0214e49b4858899ef14a45cb86370c7a33cc8d08cf6a507018c05080d3008607d267accf50a5247a48d092829083136c33188410bf94e6e24392fca733) (q (ReplayFast.packedGroup 6 0x840c75183886a476422187a72422460ca1752118f4a387a8c1c481285a0efc83e4dd99bb237b47108c131d1a328c6b68481282d3766745942b1bb250d2841c3ed09953a2e6e48c63090e50da6ecc4812305302e32f92d097e7121c945490f890e243a47fc6351815144e2f98513114e22bc36c88b10f9e23fc0e085190f21243e3d38c5e92131e9c6e249078326420a1f6c3ed250612f42208443120e2424373877692132424021818f003602840fc814d0ed5241e379890712131d8c1b08ef90561241e90885e30baa1bcc14f8043031e00840fc80d706120d6c3b1457580a213da288c08126310fb6941849508ce110421a81710886106c1f685750cde19c431486470a22156648385590f022f3a2acc9070c261e042c98de31bb237bc6318de90ab2377c2ed8bf316691566331854512261d142ac4907920e24246f18dd91bde318c6f484fb0e1e064c2f9890e9213501c9cc89091b723a0c70e8e8b1d1d4e666d08e071cd6397c745c3bf1d1524262f989091b7e36cc3878e9589f6243a484c5f31212385c1df942307f924262c984fb111618643e78851113a4e641fe8081077e2cfc71185db0e1e490c7084907981e2f145e78bdf18122fdc2f99407077e13ec48383fc8a231dec28886018c0224243d28bcc921317cc48487a517e924263d28bc317ba2e2c603819b09f647b4483c851111518063d28c0c8a231dec8ec8511287218043d28e628c0350f40ca87a51c363a041df91ed09f6213c74a887c8a2305c43bd8511120d144e2f986010a2607043fd87cf116224249f645138a26147ca0754238be6212c42786d9071218040e0851310f914460b887a5032a17cca19851111fa212445884fb1b6247b470a4511832a17cca118db11c2a47b43c8884b109e1b6443e85110c01508ea118790a867367c9e98c84a84717cc27d87db11161b643e781c10a3e1802483c5f30f4a375c6308de109f6064c3ed888b10fa1b643e789070c02070428f8790a81f22c447e879097e702049be457587da4a0c24a8467088205c4221843508362fcc2ba87a7286e50d48c1d407077e1e048c183fca80f066c0ca8b8ca307213c1e587ab19ee32922bac41b0aea37b47488e2118263a1c1df8781032a3a2e38783fd281e1e8a2bacc0b0ef650bc3d28e8b1822328470f8e850be606540f591ed109e21341e5887d122e082c2ba87a2981718bc31e8c0aa2ff198c2ff4f138d761ae43134bf3888650b23e5d4470b150fb62209427031e006c0fc91830f96110c1f6942c8f9719bc3388647029a02821f6d183055601d422081f925061254233843523b205c4221841b280e033c066814d020202740ae86710b1613e4a2587cb17e650dca1983ed0ffa1eaca1143ed908e1b641f68e1d1cc3197c2ff43ed88ba0fb25f9d17f28611f2ea2587cb1cc21e9c5f9944118221b3c7884e61a8963982788c5ab108139862f987a728621dec9cc81951e251f2e3bd8f11289a1f2c7308e012516320a3e5c6cf0f221f2c2d585b51ce9513670d8e8b25163272788cbfb173e2fc460687011e21512ea2594490c6a18f431c8bf2a89718ac318862d17e5512660786371d19501e8c18441284e063c00d928301421404a0392050b7e511e1b28588a80f1104a13818f0036460c0508501088607e477c80212506035c25e8309280e0d6c2c8518388863be425e928323060d7c15886a10eed51163d28bc2a8871e9462954418f4a39ea8c1c441284e063c0148027250612f48c1872306c20ac4a1fc6a10d21460e8c18590a87b1e946db543b8f4a2db46068e1b1cc602041df8ebea8731e946f3532b8cc6157c99585fea86350bc6f651838882509c0c78029004e4a0c24a8311097a10d48ec81710886186c283866f0d221a4c35082b106a6460a8bfce211d1a346c7348e7d077e11748bf5183897a119c20d84a5061250b4a1887a7230650de6e48c6325162f3a8c1c3092866460ca1ac7ab1c45460e1df845d230550ce9d68d17185a4f4c5d25183a19244648a29183230e461416b87530dfe4a12a18d4331c4237b4a188d1aa86750bc3d28d191c3e50c622e83bf219245141779184a85f1e946f5542da85250aea1087ab1b7d50a66dd87a51b794a0e9419427809207e2941c4bd088210d4221818f00360084013802902d20b4c2519283042550966c487a51b0d508e6f7939918294a0e0fc94230eee033c34286a90d421a9c0888283056215942df9282a8471ddc34286a90d420a0c18482b111ee035a826d05706264132a10c7a70f4a36eaa0fc19523d950760ca81be8bfb136c2fe541b8326318aa0cc5cd0ce1505e3188781032a06fc3fd8115109222ac10483ff066e1e8aa0ac3a7061d504e10a81f9034a5046024818ea81f214448e540d8bb219c2a05c2390ce1502692b8838a80f0d6418454058a0217242a044ed89da063413a5403a57617649c854018dbe4fee3d193e98e1a1d8a488c43912214f9640393eaa7ab19343778538a79b004405053c58922131a9e0c62d0ab14ec61cd93c0a75702c40154d058216164257ac37f026d077604a823903b91ba62e687210ed107763748095275a088457a81dd275634645d08d131852346c2f981930ef633949cd84871012202c1e5887f123613e43d1870d076a4fc42488cb50e3234349d886631a0a170c3b353b18db216242e485c319fa) (ReplayFast.packedGroup 6 0x1ac428c80e90f8e207204ec31f063a426c7d482090b0a20346d7889d28ca1514a2f408f886a023c18884a2811f12fc233805b261a0ecc2208bc1086a35dc2218dbd0efa18f450c8a150836023c04e908702b502763be863d08360a7c15593ed122e5084a2e87a2811f0504078405b876611045e084351aee110c6de83ed046a0274233805b18a2023c07b83bc811f1df431e841b02c20a7c15593ed122e50843d1870d28b5016e04e823500b60ecc2218dbd086a11045e08a19142a0fb407d8161011e4c2a07dc4671aee06543be863d08360364104880910161ffc42681bf03860ffc1fe803100ea09a4189816702c60ef407d8daf0166285c50985f71b0a07ac0c080cf0fea369c3dc854501550ef650c8a152615027611a930d086a35dc50c8a1526063144244841b08822f0421a8d77088636f431e877d0766016c11a8311032a361467b880b0ffe21340e183ff00ea0c4c0b0816320ba02b4169405b876611045e084431b7a10d46bb805b046a058c04e907080b710d46bb848b261a0ecc08c8441178210d46bb8195088636f43be863d142e0fb420d946b097e3a4c838809d02c23af4056940f1b3a19041de84f900b6150429d829505421bcc274904b207e36ec6d3826b00661664a0943bd81b2065450c8a1510fe222c40587cf10a208240df83fd18a205c41de80f7042251b60b7802aa81f3a4c2908517281d027674981950efa18f403a82ab013a4d948398d9d0ff61454458546b846a41b2986c235261a0fb2a34cebd0a3e41baa33c317064a4192a32c5931b4e17742eb8dbb1b3a1c4c36784fb0afa226c4598790a8731254a1c546389164d62a30c049009a18229acc71909f615149ac87a281e3119c0ca8a19142a036407b80ff01e208446d7802b0e321e8c48b89190ffe213444e83fd077a05bc0b881c100ea058c2c9945f0afa151427d8da70bae3672a2fc5930af615e438984fb1b76178c6ce5303834a4c0aa2ec7190ba236baa2dc16105561da2a29c89d0c314c0e981821691ef02b408845118b6e14420afc15f02c2032c47b54178da6207e45c881c87db1104a0b8443103e0fb45e287a7178150a611a81f687db207ca0b844328a60fb4a145459a0ce41aca2bc44f20a90fb621a881f282e514c6bb83ed121e31442218d8508fe36f43be844111fe106c1da87770dce1aa49f6880b19ed515630f86230a7d514e22183ed103e1e9c21a8d7b1b72197c0ca86370836243c6c48c5508fe07ac8ef88091016045436c87ff1186070c9f585fb0b2601d426c851d1b4214f43798dbf0b5e16ec2d18dab165617146d9541389fe1f440425407809607f29f6c1950ffe21340e183ff00ea4c1278dc3b328a137a606681fc903f37a43d3881e9d17201c1c74de987da110c22084351d16303c6f481950836243c70e8c9f077e3c6a745c81f07da110c220843508363a2c5e78bdf077e243ca038b8d1e3711fc67b880b109a1e041fe4e8b883605f478d890f1d153c6e0ca817d0cbe3c6a40fd41707da110c22084350836207c6f68c131d1a05f4318890f19464fb471053a9a752138a6f2d11919370b5c8a2490988fe066ca0981eb109e0f2c105481fa82e0fb42208435103e2f2c4878b89287a2f6a40fd41707da110421a881f1212326c487c22103ed06960d28214921305f447f841b121e37940df87fb109207dc1108c5f18d624248f64de58322065462f82210429243e25f81f6903f1104a0b88ff088610d420d81ff032637940be881f037e19543fd8115121e4bf26f2cde5287a3862a28c2350995513e3d58c14a89b1b4c042944b8fae237aa23c5850bd951162a2857aa8871e9460854418f4a2dc2a0bc239282d50f6a099423a84633da678c64719e150ee0ca81931885506e0ca941a9d8f06a476349238b56151427d8922a87303f410b52c3877e11fc9619412a86f0f7c81254358e323ebaa19c49501fa08629c5c4fb2715509e2ed8670a84b01d429d54138336504aa11c3cb109d505e1f681f6a3d3198c26d91e8a82711fc8f653ed83d611fc93ec19b24fa477a98ec3bf26394e661ae82cea63b11f415d911a87db110422184a507da130c0f89283263a0c3c0ee82d12305243e484890f1d1637b2487c481091a31ba484c9090f4e12042468c6a9213243c48452db8f4e34fa8c1d18327324b6c88782f71ec94e6616b82ed05d63daa98ec55904c21dda96dc2df05c23de28c1d183217e3d4417290a8a307460c7a782f1215d4b4616b82ef05d644b2945c2df05c645728c1c2db05b23d526ecc169035d35d6007931c8ab3013c91f43ed888210d4221841b07da504c6ec866f0996186c3148647074e0ecc1da82a50736509c2ac4bab9756123c2428c56975730c42438d328c03122c240848d1865156694182cf0ce2504c8ec8171031e006c08681f901ae454430085590f9b1f346e484851a751f362458d4308fe3102300c72b0ef635d494586011756460c3d28c3f15da1f345c54bab8e561e945998d39179a1f3604087cc8c0318043d28dc68c032eac300943a97571e9463646018336144c5d584890c014a2e94592d123061e9470252d18f4a375a945c7a51909460e1df847f20f935d6a229425288650f40f58193037e144c3fd8d2525b635d2841cd2f1b0e0aec6654dd9a10611041cd841b086a110c0b883b507da460c6ec52838022))) (q (ReplayFast.packedGroup 6 0x9c2a07c0b105a5501646193eb8c564faa9f6c7d510754f9613893d18da64ede45c8828a6cb018c0875357806e09526ecc6510f3907260e48dd8a64f00e4271923301754c560198f58a61b14c492853038dfe0c641c69409058549ee02e9302817b0e3493d80bca6071acc863c31d071a49b41385007a00e40841f590c6a00f0f841ef9006a5df13ec2ce85789ce34bbc72a859d1ce1393e2d78e4e8b3f16642cf8e529c9f168c2da8e4ea5df165c2d48e5ca4ab1c742838588a3d3166c9db519f8c5a47a2468c69511a1467630686150cce201c102516781aa07ea8a7cf79217e0bec8ae5149859a0b4c057830ea223011c351853509e543068cf914f0e92467285ec41f1bd9426e0c58608a1330ee4a2847f7a1321fdc7b582e31ea91fde17487f6a1333e3487082e12259425e84b82e505ee42e284bcf7305be3d7a838d0cb089a42aa828c2e9236d3e8e09f81530b153c6e78d8fa322660b947c84fa385ce0bf47b64f1ba35244941748f849dd7444486082df22a93b0e7618eeb21ce0bcc86c4eeb85d60bbc8d44ec3a182459c17c91549d2f1d1434a87029d2718ac9ab4a23876a0fb42634a1f8f1e3dfa50bc7f3119d284e31593e491970f8c80a489f8b8219aa400cf4105be3cf23fbc2fb215d1f1e66683bf19d11f0e23f847d185d1ac61a282cc8caf34b415d8d848a8f36f471083bf1bd9146628c854722920b5c867454785ba0b8c85e4519a23a442c17790aa8a2b14542138421174d14565d4842d1a3d0f2636183c889ff1ae43c443c3878616c42dd8bfe87872b5c2d78ace80f714e4155853a80ef08840fc405b80be016c221844100ee1e9c5e2407780ee017c02d844300f607a63d38c5480f7017c02d844303d201ec3d38a2483d3017c02d84430f4e288203dc22100f503de38e876280f7110c02f805b00f6132c1da942a80f701ec221805f00b610d41f682690f0250ac24a8d31097a119c31b81e9165603dc3ba91e70dbe1d8c386871d0f4636cc48c891b01c6227446583bd8af60af6329866683d30fb425f81e884d7088426542698f4e35ea132c6f3280907a675c930a83cf17a40c0c76b0b0a1d8a0b0c04f00a6182207dc6df01f31b9c34840f18baa1daa03bc07700f7017c3d3805a80ef03ec25f80770766017c02d844308822f1431b841b086a07fca0d807b08ce4bf440587ff038601d41f68d7b01e205c408a88c30302164c0b08a21144a4c2c07c84a2830318dc3338661264e36aa07dcf1b00ed03c631b848d24f901ee22181eb1b1101de02f805b088611045e28637086a07fca0d8a1f144635ec1f685f708362cac07b80f101f64b7432a81e903ce199c98c88c700f601dc3ff87c3037e1fe40c040fb8c8218dc40581150ffe230c0df838f02e219841328daa81e32f140ff8eeb2632195407840f78b2616c42dd85b70b4a36ac6df8da11b661bcc320931480bf08e402f40f198aa2f146d08eeb0c76070c9e887fa8157203444e880b01c213ec43f86570af1018631e81be80bf49e41f6405b9b0a018402d8d2d0736132c1f680ab00b611045e084351aee06542218dbd0efa18f42fb841b090208846288cf703d649f440588110ffe213448e81c307fe0ff43d1807b00ee0f0c35a805e816b08a4a1c40ab964e018478d409d84f21b22030c05b1a5a11045e084351aee06542218dbd0efa18f41f685f70836119c24a8c511b0a33dc0f5880b102249f43ff884d123a070c1ff83fd0f4600c402c86b502ce017e13888210fee060202dc441178210d46bb8195088636f43be863d07da106c02d8b2700be01846ce864101560dfc6dd86f3016a1fec0df81c302e201d404e94051b5d02d62338849115603c204ec64108ce099404e8da70a8a02d448d884f01e30ffc18f87a2816b038c44f87190af502ae02f84bd097e0fb40308d9d0c82016c2208bc1086a35dc0ca84431b7a1df431e841b015623f43fd81bf038605c403a92ef164e0c4405a9077121e314406f8fa3022614042c28540816b41cc38687390ec636ea055c05f097a01846ce8467086a35dc2218dbd0efa22aca1086f327f5018602f84bd097e119c02d8b2708822f0421a8d77032a110c6de877d0c7a106c04093650ff6200442488ab0fe20ffc3d1831f066e3a4c75e813711620aac28a907280bf016c5938441178210d46bb8195088636f43be863d00be02ac74b80611b3a02049b28ec30ff60a9414982ab116241b4828909909f60c7c18e85151b5e426c7d48585212d0186055805f00b611045e084351aee110c6de877d0c7a286450a83ed083601840d28217042a13b40d4802b015a07e2030c50f1d2e2c9c1888195142e17dc62880df27be3ea440581130ffe213443f856f037e070c1ff83fd00c2059c03d826b09fe4952055c05f00b62c9c2208bc1086a35dc0ca84431b7a1df431e8a1714260fb42fb841b0442314406f93df1012202c3ff884d037e070c1fe817102ce020403d80771b3a060432082650fea369c3dc80b503d2151c05582bd1b0902762cd85a11b4e3674047c64104c9017e21a848b1aed016e21a8d7714322854986808f00b6122462882292605016e047805b261a0ecc2208bc1086a35dc0ca84431b7a1df431e8a171432285420d8235260641b474b8c51013a0ffc828884f050e0a5414983cb10fa410c84c8ec30412017c019869904b6) (q (ReplayFast.packedGroup 6 0x1664074820b266a1c4aabac48708f637e2803d00721a645d41f19028aae71b0c15a55718d161e24a86556f8d121a3437b556d8d0e1a2c37b556b9e261bdaa75c68b09ae53aaab4c4c9099e0e8c25145758d0a15d2ab3c00f01ad5596056956380c60432ab0c18b213608c422081db013e011ca85555f87da0eccaab555d87da0e9c267490180a62402aadc4f1274a01440fe555989b62f62aabc239099d5556056810caaa701340fd5551a6a2540aaa7c531121613caaa6c50508611586125824f060d15762ae86530ac1552e243848d1b892f2ea1e8bcaa287452c1f091428c3b1874aa4c61f08294cb6297932caa8f0ebc2675089a11240040db8eca834f103c20b81a707a95516180938caa871a9c02684f6aa83190413243ef908e0fba9c6c0af01ad03d607a938caa7f09f415a553d9012523aa9dc487091e34faa9cc72102021632a9bc6ab279d54d61d78766aa67120ca475531846a4b22a97c17d22fd54b61d784c6aa57037c1bb8134aa530e8c265499f8b92267aa93c5971c7d549610a8217015a06a2a91ca3d147e00aa294c53f0a5214f2a90c58d0b2214042f8551f8b522d5a9d8c435276123d60b881b711e9547622e82bb08a9546ea8d8427085a35e2a8dcbc308422f32a8cc42d1b754c662db80810cc24c62389c7132889545e00780110219545632385c71089544e2a280e104064cd42bc55118cc64c3a8fec187031a00aa12ec46d0326523c8fe825ca82307dca0881f8aa1f431494591149f8f3fac7da82df1f8d462e06381f8a23b4474899918b089e46a288ed50f225a112c88e550f88a211348c2550d89ae189aa85d351213533d630f8cf4aa1306740b741df8c3a077aa83c251049a10529c0c5410a761a8c27b45238be6198c447408ba702148a044c0890002022a4cfc72115f126764ce899f005554160d584970431537e30d8672a903173c33990c18c36162a2fec6630bf906a60d481690055150e2a190c0a58707ac9614f118c5a3c42843c151210d3ace10f8eb2908318b442049138c5a244a3bec63d0ef951be22194dea89311d4a3753df891e5202738ce4f1ce1167e2d1859e9d27197c749528b85ae4a2a5d5c8ff28911db60cd93de8c0318045d5454b8bea1db2269c4d30a9552ce35394b2839301940e45433845250ca12cc24304b1233612788cc90e300e44384cdb8c56197c66d55038c7e1822a80c233257d3ae610f8eb8a9ff08740fb54fd8b3a13ec2bb52ef846e485a3ddc21d0f751df63be84270f212bd60408af48967151497744a98966129c2549068a9f7465c7bf8557232153e6066830aa9ef08d41d984cea9eb44f48b582d9236d4ece11a84d521361a1c3bb86512852133c26483a1276607e40a581e3033e128aa79c231257d53c626a92fea9db135c34585cf29da162aa77c4d5019e15aa8e9d1d122d21cdc8e954ed82021c9c2c454eb8e4e1642a74c6870eed539e3d38994a993178ca6454e589aa135c327853ea9c7135c3cd87950c4d53861cb93c4a9bf0ed437882b4a9bb1bcc3b154db8bba532aa6cc3b5099d535e12987f705f2425a8cfc5ad233d53568a483089937326c86451eb8c9e135426b86f323d54e8624393a0a9a7455c7f28317224d53462e194caa99f164c9ea94cb299b53342cb85a91505533654a859d1501532e26a8564a137191484d54c989aa135c04d864f0a75531e3d794a6a98b13542b553e18b2a4f829eac4d509ae4f52a60c1eb142540863d59020a76711143c281a325ea47ec93f82970829461e32884d70f0a068c313517b888a4862509ca130409408634891870d2245ec50c87a5156e00a4118898914ae0f549d98a3b077e107c3b884431312286400b8029154e063c0be9020a7671a448bd8a570f4a2adc118898914321dc4553863102fa10e43c28221046a26e44ad819327364ecc0408a890c9a4ef28bdc69122f6461e3d68a76a2f71a4450c94c10d2200a41ea8a57002e530c3d28ab70e5e45ec25e9187147612444f9872721af1c44868d0d1298a435c1ef9198a98b0f6c1ec90e2a30f295c01283bf074e0b444e9845d22320aec1cd89f2a2f7005ca6184c90872111451d83bf002e00a4240917d21961dc41f5818f20494346868917b07ca461aa61c3a724b1530634887a5156e52fe22184cea97b29ac26d8a72a9770bbc17182fb2296447c7bf88c1815e2302a5cc5cf296f08dc338490d8b922432a5ac70d0d961d8aa59c60709e91bae37186eaa9631adc3484affa96232c406f8afea96303a40708af0a73302c49cc54af801e006406b54ad969238d42d68e2aa9571c7c34854a994ee529e3d38a7ea94b127c13b8414a947390c3d38e46a9431eac673549f9bf21e9c6fe549da93235b4a4dc7a51ad552663d387ab1add525e1b082b4a18f01748634905848a2412a4ac81f0da1524ea46825aa923498c136548f83d64bf2a46c7d71035522e2b887e701d952262438dc0a90f1bec1614d4f9a961e9c6a75485819a07e26a4cd4901c22c2aa41c6f90e0d520623d848d1a6951fe08d80b8a8fb046c02b8082a8f707943d15479823a49eaa3bc73d071551d6931945aa8e718cc714547188f611d42378c56a8df12342408c64a8d70164a28546587ee09ba139c05904e5095e9318256a8bf1cf4a2ec6af0da5516e02e833728a31ad41385439815a043aa09c05d0d66) (ReplayFast.packedGroup 6 0x4b7c47a841f155b52649df8dee91e74e6c40587ff1012216c31b8193090e1eac0f5808117b2070c0de96252be634746df88e588ba4d5236ecb972736202436c8637032607fc33281190482121c0f587a72bd202cc0f880c901aa034c16888e51bfe1754b0594cb09b213acb048aad2bda1a4474186dd01c2169447995dc9bff37fc67793669bff04544618dff0b6e2f645098e829bff399472f8de38b4a4faa472c119011e1dd492c8de30b864954a6891e70d22007454780a10b6e02044724de3a73620343f8880b0ffe18dc0c98dff0b6e02045ec81c3026236cc20d841f2c822bec6f14dffa7360454461880910b6121c0f58d011b42397c22e959708aa4b4416e90e09b8713a4276808f0c824dfc0b88187248a50940de4d818c261e8a5ecc5b701c258f25ebc64d0baa58e42304b978f4e1eac6c08bdf12ee25d45ee95ed0ee22f5c5ec80e10b4a4fac46181c5172e4df430a963a9b031eac0ff8665023209040c986371b02370c3b88dff1c36380445386372456361a700c7ab022a2e5c9ee8e151a824814afa962701b20d9410484c7091a10e46e34dff823207fc33282411b02064c31b8dc30dde0ed40784dc38f561e9c5308e230baa591c5cb95e12c16229cb148e1c9b0318dc0c987ab03fe199408c82412c9a593c6c08e052c96386c04093eb118e1ffc0de817d1b0d36063b795e901a613d49b38dff1b024fac70085111c25360631b819311862e5c6e18e1327a63602b27c7712c9b1eac3d38a611c46381c2889646a7931b8434853b189220e6c9e493b104f6011405040dd81b60372b25c5bb0b6e381290ec61b2439370e6ff8dc31c2639846c0564988722bea6ffc5a50b6e37fa6e1c193038a04549be936908ce4fc46e1564794be57b470b5645ab864e6c60456438f5e1eac5a5564181c2037c6b2563f8d861c9aadfc7ab1c7e3914a02c5a526fa50122bdce472b7e38ba101c0e1040615eab1ec4fb057958ee3d0857ca6fb1694b0f4efd883e302a730c17d1d2523d631b8193091e23d20a3c1471df923d638c80e91cc1144627d859d0c6e064c04080e1172e14449be87eb11e9144631b819301021444070865523fd4c962d280e10c664a8c27d88c3057a071499256398db61e0c3ce84c30ed558de378879c9eab0bd47aa56358f061e72b19c029002e063ab18c279056958be40393dc9f9f1b843ce4f2f9e5e049c7e7562d9ade1c3c6b2562b8f5639325cbc5a5022a0714b0f87a1172d58a626c9608877b1c642d283bcac4f48141a895f4ac4b1eac74455978c6e064c2d280e12b2e199c9adc7eb0caa4d6a730d5dd041105ee3158e6080ff01fc0bd81bcac471a9c2b25621803e009426b810d0b15587e0e2811501c24c8e10482070c2a4c8aac6c19304111086ac68bb908422f1ab0ec42d17c5586e35f8788ac33012cad35617890637027e6c37b01be3f32b0ac3810269584e2838690ac23073c15a560f8b4a389ab06d60d168216ec716560d8b6e16d45a5560b8baa1592b04c65f0bf5581e2dd85a51bc1565e2d29596ac0b01d40f056038de614e29f7c05b27dd580628386c8abff16fcaf055fd8e461a42afdc1711d2557e643a88da972f16945cb55f781c22e5c30a857ca7af07ac9eb55f58b7e2be29dfc491086a4efaaf9c0d50ad216fcaf355f1810204daaf7c66111d90af64068115113a230c15e8578abdb170c9b39255266d577e24195deabd71dd434855e98ad21754af3d5d103f5578e2d286610cce230c08a81c52bc5272e33089caabcb195433355e38a8a23ee07088faabc313a404781f10acd577e1bb82bb067957764068115113a230c1de53d781be4f5aaedc151029e1daaaeccdfb287a3652605c17d18155446216951081e703cc42955d783ca082aa93c5af2a4d058e0598162abab536c53d55d385c6416aae8c56b29670144a594d3388e634caaacc8bb105118269a8860891df22f44774bd5aab22f52ae7c807291d57360cd847304111066128824d0831058e0ad816301b2164c2bc44a7894e12b483555cb8952422a955c6a709ed040608087212555572627d85950a4920ae36785451055080e4508811040547fe0c991ff04050b1e19882c6ab8f158c9d255c5a44a04daac0d581040d5296a5284129a6711dc69955c383d64e82ae0c06d02194e7e2ca939eab7f13a484d55bd9aea4e1aaddc5c129bf537c2c455b98b8219caadbc0d503f1562626c9588ab6b1c843b155b38bc61daa5dbc425085610bc5db55b189f65672a44c48d291156be26d95aaab5b1514aca55ab8c5e198c2fd5553a136542c0c59552ab531e1c999559d81c21514ace55a786064e32ad1c0df2b45569644e9444ab4703845d755a18b9a4a4a3f0d22f0fc1567e27d8912912b09dc158455f8b6602dc44a855eab3b082499a9594ab37166c90440dd81ba1ee2accd1ad0aae3e22415c4fb1055565e0708134ab2b166c2bc55938b5a1514988559180ea0ac229dc6470a02171c29d524589ae4912ac7c5ad0271225609a87f31129563621684271ae5562e3f58136ab1305c4a8155878c7e5184aa855858dbe1d8aac1c0c70359157e2d980b70e02157aac0d225026918462a280e10b36544c10186112aff223c404557d8a8a148aabdc90500b207caabcc0e1040655de99a9444a9f303349dc529b876253e293ec19324fa477c1f0929a8e27))))) (q (q (q (ReplayFast.packedGroup 6 0x48ae11687a5245632da922c49b042948aea0681b4919b48ac46649d78462111426783a313ae132286bc19b298127562c98a12919b08c422284cf074e08c422284cf0ede07dc0c494c3099207e4466927f030a1944a8089d5248a3b540cf84950426078c09f80ad00c63d5447b809f055252cc44485650f06161496790210f5627c486b8a14a59f548c9678a5d14b21182967d2d708c227d49678a1aa5af27dc50e92cf857611741df9118a48b11142649245099d27561188445099e1dbc0fb81f909922754922c39b13af220c25149d58ca211141189501033e084c0f18063015a0aa4444878313aa40843d589d093ab27544eb8852a45708c45e4514f9d66243a7afc231086e4b3a7aac07725e6084a284c5890b1a14240864f5180ba0c7413842ed9ea23d5417582ed1f193d567a88f7d05ee453a7a8c2f905f60bbc7bc450d8a1a3d547a882fd229d3d561798f548a1b43147af82f121c10026004850c976f12945db91e087ff1e041ff51fb8442416a8f3c21f29090e661cc919da9561d8a70ac1c5022a23ea700c66119d52bd62dc8af49bff16dcaf84dcf8b624d143b64dc380b611226d6d41100ee0634a92422b81fe08aa3b9c2230ee515fe10482070c2a185c32d857f256e1e8a6a9c8c30c1d33461118214995f05f42724c03805e1a542ab8bd78a3e138a5e4c44329b12ebe08c960d1c5616e47244889888a3762441d1fb05524bd20dac77b0c7a32bc9588af10cde4aec31f8cad283232cc2d684db010232c42f986632b9213ec440888311621b642fe81b509f602040788525016622243e792f903e92aa63d28cb692d307ac236820680fb2ebc2bd81190f4e07fc03e823115522f5c0f587712be602544b48bd927d616ecb0692052bea121c06c870d040e20344088835123a577c3d18d4d0ef21e045f881a317912f663d58e4492d3170c5f792550d1200549b384f5133e25a25ebca430f562fbc6fd4bc9887e2f22554c23115512ebe03e8231175e230c08a8bd719ee2f6432888c710de15ec08c877117de2fc40d1843f25ea1b2c668960d180533463c2930898071eac0f58e451c5a121c315865f1d2646740b896050a4d2fc63d58dd297df5344af64bd994562e5e0d18785172d2f5e03e8231148629142bd87ab2bda37ea5e4d2052bea0d8c1b28416975f01f4118857b0f4e2aa653e8a7f2bda58aa2bdc57b00fa2aa42d285b70b761ebc1188df51c4e38fc37792f51b9e33dc408891d08fe1e043d1870d175d2e5e21f9506955301f4118857b15522e5c9f587af0ee238ea5cbc07d04622aa42bd88c3172e1ebc08a8cf71b9e1eac97a86f11c7d2e5e03e823115521ebc6fa4aad890e11ec6fa4aa980fa08c42bd80e10ee22aa49f58aad090e183c479898b0e1a2e5c5d787af2b7d2ebe2ea86ef0ec12e5e3d78e28955b1ebc6fb4aa99186587c3d08a848c1f0824103860f2bc92a160e281152bed263e23d948893172034aee889d0c1a15f22bdc07d04621e9c4c7898b0b4a15ea4c5c7a700fa08c43d78e408af71e9c118898b2b86230c9f588f30f5e15ea4c7c7af1bf9262e08a95c292d348142df962108c20074011810c8fbb06c403e46fd87da1122115c22b29011b7631596088bfb18b42fe43d7881a0d4c1eb82d28a2718ec28940ab8b4202aa32ec59526b114463c0946289bb16849b444d38c624f4a15ec63119a103c62ca930681b71f743ce408f81024eba03ecb9703d607fc3328119048212943d58487011e03c43b8807d01b63034315865f0332301c90295f50a0216fcaf980d90e1a0774103880d102220d448e95df0f462ecc3c096270f96134c5e64199890e07ac07085a50579036e047807d03fe199408c8241172e1eac0788771090e12949cd880d102220d448e8199240a57d428085bf2be6036438681dd2bbe1e8c3c080db27c634bc6bc96270f96134e21c84c6833306642d28e8127c636c20ccc193090e07ac50980db95562aa4326876f08861bd4946879c80fb2e5c3d5808f01e21dc424381eb0a9a14444c7898b181a2fd42f9862b0cbe16dc36e92a3233a284c46188c70c2e06640cb81151156197443787a3040e1bf406d84d3001a137403e85248a23121c3d581eb032618dc9cd88091016216c3ff85110b6e020450993af1b6d144673193e31b3d03c60ff8665023209040478b97094a1dc4af4876f0192035406981dd05a2144454285d50dde24449ea80f107a22f5c26083a312da25c498e8968950b121c0f584f526ce15942c98a850dba300c50993eb0336230c5e4811508724f5c57d8bae950b121c0f58bf117de18ac32f80e1057b4e848ce82bc8a23121c9cd8811123a14442ea86ef01e21d84261870d11d61de43d14511a7360454461880d0fe2202c3ff880910b618dc0c995e901a602cc3b78771090e07ac27a93670aca164c9f5952b150a020428893af1b592a165438a851aa61a441d194ab25ad23d638687a28dbb18cc0f58bd92741023e3d58b970f4e1b744ca8993182a57b4b228c09022a1694af488c327d607c4607808f17ee23ce3198bd88dbb07fc332811904822e5c24387ab0f4e4e6c4068115102220d4461891d0dba23cc747865f27d64a8c2d28e6b2c4a4814afa95f301b21c3468e87a32bbe1e0455648f38f561e9c55d939b10161ffc31b819311e639ac04795ff1b8605c4b128dbf0b26) (q (ReplayFast.packedGroup 6 0x335c6eb807703ee4cf457480b301a603245998467092a06a40408d3904260ddc15d80d9067a2464980819d0f450cf63368dd70fe220d4099833d0b42067638695bb1bc1031611080c5033a0852062c2211956125469c846711ba37bc3bd8dd7018a1974599822b1bc103164878dd7018a067630f95f6818b05c40498bcd010216b446e8def0c7a1dec1108a3d147e084c10a8467092a34e432e8de1020a04248fe8de709b617f442088ad243614943c786150a25024ea798deb119a4c1a046c651018a032c67a808d0126214c0ce921899eb33d40f153078f4e37ba980c48525bb1c643d1528b887a110c6e952338c9a1502915c5850e55103e128824d081d2f5e34b8bd6917f1ad437f832b2b7d19e61e6924d244e19e445f4d519aa216ac2ca8d629aa3355c2cc8d50a41744ac88183291fd13ff610e82129dcb09c49db86d09da711ec0c9959c9a6b44d428f8ee49a6700d47694cb989d2159265bc0d52bd132d604f920a99634dcc1ac81a4995b06849804ca9803a008c0884ca79892136c6274c57833e5232618c0ab0415305e1c0895e96db0334168447196da11c462b846b186111c6234847118652e3e91980c096df147c9934b6d88da34ca5a9cd3d186a11fc69a44998346067c24c4af18e221c6468741b5996a2bc45c7823303692bc665a81b50446305c0c9823715e22d4c04a8ca7085232a4236884308b2202c08a87ff10ce4acc25d8cad070e4aec65b4b6b8c7650725a9cb5311ba32e25a9c1b5168f08e43d480949553020412e41b5a57e2e3c0da866d195a18ec5548cb7284e19bc3388af10c92164c2e08081197232c436784fb25d2220408a81c52726305c91587b301292aa6a0681b5968e2aa495f81b5171d2aa68d08aa919712d1e8d08cb8967312c484548839106478c8da8731236d220e8dc91bd0e8e46fa0efc14f027e084a0edc1db25a24a2c88741dba17e438416e90ae83b334fc0ed8d6d098212f42338b391a6e124c4418c3d176207ac1d38cb503be4204a47880910b6114c69681d907b615648204b3983b635b469683bf07e20f4425e83a7196a11748ba841f119a2ec2472c171121d077e22e8d2c83b70ed4a4d41d9898212f40ec8bb103b6077c1548dd883b31304233841f1a6e0e9c2498cb5187a34fc22e81eb27363ff4404885b11c907360ec81cd0c4d2cbe18f871a964b13ec31e938b11161e3c3e792b29623067c10e82130206041c42994fe960308dc3394ae9845a01dc0fb8ad380924c1a4abc2210991254e24a9528898b125411084c487970f2c5808b6d16ca500c5a343cb96ca2d1c1e58b0112a6255c3c2939c92af24443c284390de24ec24a9c3cb16ca2d1c4a98ed515d1254e5888b0107962c9459c8b65168e120c0f5891116a6255c4a9876f165e2b4c0c9863b291e2024405885b0ffe4ebc03a946f04fa1a42597cb65168e07fc4eb4b0196de1e9c5b58b39165e2ba45b28b4729e62b4c243953d07962dbc3d38b6b16ca2d1c3d28b6d165e2ba459c848703d62c941f6885b16ca2d1c96e8b112a3a2c04b04c3af2aad4b765b28b4709220e8c11c84cc965f0f2c5b28ed5168d0f2e1e58b65168e2cbca798b6a965f2cbc3d38b6e965f2d944668b4687972ce4b048ae9165e11fc0f58ad3032a2c9420f83bf0f020ff442783cb25b958265b28b47044258245b588dd10be2dbc30f87a5042a084c5b6849528324f4ca08560996ca2d1c11087a70f562dbc5e48b6c96cb2d9403cc7a916de46843d6807916d958162e69360abff1924afbc2230cdd57c60d58cd0a80723743d58b6a96cb1ebc5b54b5d838e25560b4818e92a31764b11940280f3088c119823915d22d1caf88b3925762d4c569863b032625444aa81eb08da210c405880d10221ffc426889d0f522dbc9b085930bb217345928b5d16ca10a49cf84fb0a8a241c0e1857902f205cc03c80e901ca1f14413946b0f3e0ffc4458b2f087a3a62af8c239168e2ce422c8b24ab97106c267490b92165542254c17d083e4e3a253d5cb0952129c84055e5871620ec917945aa4e349c445f55e18aa2147427155df8c9619caa41c7350ae216f2225d4752116112c228905aa6d34da49bfc7a526fd51d6225844f20b9425ea3a825a9e9f1e9c5c647f78fee425c17e82e71e9d40be39b9482807b00f401d803f205d00f6804803d21b5242601a8909010920c605492a101da1fa441855dd8d32096a124c3f5049120ce41488332b7f09c400382c2a83b108ca0e559783360822959c63b2565549633085b1071d541e06a8076a9871c843b354c180c623da2adc8650db2156a7fdcffb20f3476483c548d843e084a762c54d0bee136caad8ec4a71f4e3c2fe417f82ce05faa44d3ed0a5217c2a40c5030a7d518e012801701ad5096011801501ad50863539396a7db193432485f0a7a7006c0108110a7431d542908b56a6d34da43d687af1d214dfe3d487a71c914da6b158e4aa6cf328c3d28ca0a6b34fb40444909a91a0962402cdbb1212387a33dca17026909261e6880504e619ec124535581620b3a99fc2252842016ca6c455b89b617f499f855aa63b479c1665309846e49e2983c1f12a4936b69a58221121e06946d652f980ae00bc08d8084a5af1a5435985210e8e1b4a967c697120a138c43a8820995f1a7c40a8875195e096a286c0b106b20b4a176c2ed0a19) (ReplayFast.packedGroup 6 0x28fc4058d170ffe47ec9495327892e089c224526787da12fc93c5219a6862c1a8fdc5e50bbe2c1c9598d00a147015c28f808528961b5a284c509022542866a687af1ad542262b1932ca0ff162c3964273a60e09cc99150638d464e5a830c6b300ba0ca4772427384e6378417382d51e8254dc846505f836e00c404350538d5e1b4c824c8d9079a0cac482503d8d661b4c9db92269e8b0b547a242738d36378416e82e7260e0b549918f4120d6012c14c829b053a0a148408ec12122413c01a851f00b21acc80083291f4e02b409f80d70a9a2f5c439887910f60f3446f87d904e61b542138086a0031acc28f80350d364b3c482870127a13fde16a92488493059c1244de1a60e378481e4f4b80b24d327a2c6a5279d3cfe359805d27c93cd62988deb9bba02826f0c2d518071564354923f279e00b402980451bc237ac90c829d050a0a646019063200242848fd90a32112414c12380a709a21acc02c80870fa20f343dc827302ce0fc4933907e98070ba47fb905f20c24164824851f180606dc02c8e9d90f61f640434de19e6a37847a68f491d3a0a7414282990d363d2c79f8f450a3e1acc02c81b7010e1f4c3ec88751172138c38086d29e833d0c7a38f4105ce3d32991d03d208e0b9c8205307a60e0be4ae95307a0c60b7c84952cbaa0217c2657c8db11be32bc3eb8086a5171acc77252199d960ba475d5205a40a40f417b905aa40b0b941709040a3f7428c28f90a09e873d0c83182e521253d0e17e82e920b53b6e28780a09bdf37bc76d906305b2424a76dc2f305ba416a6f7d05520ea0b9c8354deb9bd60bd417490549bd7418c16d90749bc33d0c7a682dd1e8119fe04c867e947f11b40f58a3e9bbb542c2784dc7869257026dcc2332bbd35ee44c8809264533b63268eda99af19343c2843d277932d63b8941083eb4e1c050804103e930c666b85fc962303f4a8246458102168409843ff9d8e189a0f0c781109a21fc1ff84f904ce1b220c5c18b0c8a078233fc6511bdd058e27d854502c64822327c19b0f021234618409ba69608740cf821308ce0364a808dc70cfe06240c2809b143228546d793731d6634b4593864f1b263b546bb87810e321e8c48c889d00b632d46ce891589f616842be464faa02026c50c8a151ba61eb46768dba8137378433f81850312371c10e819f04264d2c3d7809b0232193c48a8a051b164dcc3d387ab1b2e365437792f5093524569a584951daa377433f818b02e2119c3d388cd1b722c446bd87810f46379c48a464f94061254654409b8f5e3784a80821d033e026c49a8a03140e4b2c222933f1441026e6f0867f013628247598b1e81371ebc04d8b1d0f4e2334595409b8c9e19fc0cf821d2596026c75994e5140a543476a844509fd37766e38ddd1b8e37aa6f7c44703c537866e38de10f5e363c6f5c7a7119a36ca6f0c67f030a062410e819f04261ebc3d38de11bd6280c50293731a4537ae9a58495119a34c26f0cde10b3a13ec33f8171043a067c10980d90e3215f444c8de78db205ea6f0c67f03161ebc3d38d91119a36e2588c7191a6119fe48795010cfe2c446bccd791b252c4633f95011ba519fe10e867f26962c4424d4ddd8f5e363a588cddd140628145884ddd8f5e087433f95012696286450a8b111bb9371ea80934b043a067c109810b195a04146e38de1143228544298ddc9bc308740cf8213020a32b43d787a71bc2379c4668a03140a214a6f3ca251442214a6f0cdc7043a067c109810b26963776487849a9baf062ca7f4dc7aa02371c6eb87af1429375e6e3821d033e084c0828cad2a021ebc6e98a1910a619fa6e9c7af0f5236f26e3c21d2696124c0cf8213020a32b4a808a051406364c429867f1af31e9c6cb4d39843a067c223921899eb11cc23f8dfa99af229c0e2939e98c31bd49194c0b845a19ba103c48f040d2f369eb85b126892cce17a8f06878f12ec1e39260818b020495984b9026d024e0628deb01261ebc6e94a3f88520cf60be8906818b35e40628c610126374c23d833d1bce1ea467a433d8126374ca8089cf1799031611180931ba646843d48dee8127335c6f380c518c20cf459982351b8e07ac0498bcd147e37ac6bc88f91816119c20d84c899af335c67ac7711bdd335e51f87a71bd528fe19e8b33147b4c24aaf433d818a31840498bcd147a202c3ff8093179a0cf46f582391956375c46e8def018a31840c98a3e867b0cf423380c518c2024c5e681931b8e128c0f5939b0f4e04546f788c32a4a377467a8dd70ee2335c6f39607142533d62db93eb0ee2379a66bd5f506ca4812574cdff25660dccae54a3faa364aca19ec0c518c2024c5e684a5067a37bc46e8deb147e1f7494584c8947f0cf46f788dd1bd603146308093179a3774a9288c3022a28f69cd8dc6867b1e9c6f58239033b49e40ce41a9847249e2062ca3f147a03146d6419d87da1322062c0c51bd6024c5e681a91bba0cf45999525119e1fcc2d88221094a28f451f87a71bde243c03b80b30092067466b80c71d8e084c06c813506e64a2c267419d921e01dc024833d0352125469c8dc705aa0aec9c6819d23f50cf624a8d391b8e479c98e8cd71af20aec22e91fa8353125469c8dc72a0e335c15d822100ee0324167905b033b11746bc40c58442024c5e68a3d147e23746f7877b1b8e03146ee95070cda))) (q (ReplayFast.packedGroup 6 0x4a4c0ee8670998f18ec0408cbe983330ac61686cf18412e860c48cff240e343a574cc2b25763082038c20f022500260388008811718b426d859509f6022a4e8c8dd031327440c48791119a4b124e8d2f7012a4ec442394d925ee30623ddc5b1142506263c88189174206245748791108e1eec11895688f7706243c88847044a53620c4c09515d2335497b87911992107442389d113a606249a593ca8313194424e81890f7532ce5cf846095d31e44574809525ee1eb497a86f11a312e8646693b095d31e444238ba1119a2ba2614c4910999306604a8ba184621e42479c0e111e64df46a94b9f8f061b6c3ce4b95846a133a581c41f24f92bee11087c78746125426647918f22025497b8afb17421eb468c884719924cfc21487c7275a2e544758cfd1852339422c90812052087c6ba93871606020477d4b95a5ee332499f87790f0a33540ca934528392bee3c892c48f8f1dc497b4791894a2bec0ee877115f6088425281dd0f220fc48ff87c724ce33223e3c3f1172a107c3e34b958ee24f0a57dc79107e2211c26784c9173e2beca82839b0f56332c20f94a109460efc83c890e95f72bec423879107e22e84664841f267e33941df8ffa96ef379c4254afb908e2ba626783b527611e463c891fb15d21eac0498771094a526a3c8cae90f22211c76a8cc716ee1eac6168c2b0ee22444a988c19184e308456d93b70b6e3a4a209c3d508252ba63c88b9519a91e462528ae919aa1e443b881dd179234643c88847094a1dc40ee89d113a61324248876f099e07643c28afb0c9a4f243ce4afb9742064c67e83b31606037c9ee8af5a44a2bd23c8cd1b0ef62e8431e93b1094a211c57d81b5091e0ed426781dd19ca4e6c40588111166247498087a31a1a1c3465985d10ed21b2c3c8842d199132ce0da877b17424e6c408891d2602343440587ff1012216c0f5848f0c7a064c5818cc9085a4ebc95980752a8233f2574ccd324261e9c9fa8ae919d247fc3d38847273604544618b9f2a6247fc58387dd2a4a4fe25cfc84729b12ba625288470ee224440ee8b9f19f6064c671939b101620343ff87f115f64b2465983cb01be2ba29fad3b10ee21eac68a5213894a17dc0ee921327ea54163d58ba2a7eb211c2648467294207ac47c87ab1995484e42384a50bee0774a8291ff15f64fd4909953310121b6490a817aaa0b12942fb949b83ba2f22669d1fb0ee2334c0ff87ab0126129442385f703ba55a211dc23b259151be91d82589b9f19846e74bd7806a2f5aa11c01f005206bca86541b810213ec07185a1026e4b9c2be45d78bae15a2a01d0f71f960ca488740f189b603c2689c1eb120d30a66648ce5185228fc68953fd8086063a9f2c17d271d4f4646e8094a79730a465d8ce48313067c10e8213269606140c49373093549f62468781032a0efc93e53b782fa1dc46135397921e128a9c9c1d50396189a993c781250f066ca1183fca43f172457c51fba3f633528ffd3fd17413d5603b8f5523df01240fb51ed8f4a341a66fc7a519fd33763d28d14999f08e404a4cc78f4e30a265ec1912865306e0708a852b15200e40181c0972b3b546144af783d647fa423d1ed108e2bdc21a843d012a4bac5ca87a9183530762ec9292983757c46164b9595ee10d421e843b108e106c95d80950f522e94680819326862c1c95987fb022a4f2a57bc8472a022bda234c469243d2bde9438443012a211c32495f70ee2306c57b8c1916ee309c0ca863102fa50743fd8c1d10921e048f74af788364a1c2218095108e1dc457b4b918c6228fa57bc6492bee4a0460d93610f5a1e040cd8b911976338c57b8ce7172a4aec9548cdd19be02042544cbb8f02066c239932697232e446658af3197a331c95d85cd273618c466080ab1989306e65d8b9319a6306c3188a3f199d4c9e22c92c7877e4b1a943c847089206a437e48e18f523472423d287012a4bdc21e84470f5e025497b939719aa332499f8781032a33948f7884b108e2382943d1ed0836016c2218441086a4ec41da826b0f8e499e9938d1a8f8f47ec9fe81950c6e1e9c67487c7185a1e04240927ca4271e9c67451fb8f4e33628f6d1fb2726484c02d8441086a499c20d8467062247b468d8cd9174a18dc0ca878109461f1c94383fca3db0c44233841b09461e9c5d08cd519ca18f40ca91ed250f213c1c49287121d4ec69d88d1b0f5634729d8c7a50f4e3462909d3b12726484ca808448a4274ec404a939323f610ec204840b0f5202541888ccd174a484c68b817d0f5a347495d8d0127a24edc33853d18446127a9dbc7ad1a3a17342ec8d111a121c646185213a526484c27c85930f5a347495d85cd0bca34046888b0701021c64071857d06f64b9c09b53b1812a4e4c97b5397812a1ebc5d05393888610f48fd831109354e2e3308666a3f747ec221843d27164684111849ca71747ec21e841b0886111c04a92c519aa2e846649393267e4e2a9c9c77127594e2e3c08195037e4d163fd884923de339299fc17d0ee2344a962c7af012947ee8fd93f5036947ee8fd92c5267e4bdc04a533f80b610d424a87a7264f3354614943d19c94b16233841b1a36333497b8095088210d424a8ba519b230b43e38ce9283618dc3c0927d83d649f496251fba4ce02543d487ad1a3a4aec6809327185a5404666841b174a33a431d819324c2) (q (ReplayFast.packedGroup 6 0x2f24249849508ce243c57d8d37176206546b684270c7a1e040b88ce11a592bee4878171092612542338afb13f2065431b87810f4e4fcc69849f98f4e2ed2491c445099d18663788762845727e411484950456076430c87a50c9752fc6b6461993f2125411589f313e235ac1148eb92a624c2c1f641638b2a13ec2f9866309b61f6c458861910ca220444e8162845708a4a13921724f208ac3258493092a468460592f10c52248c0498d6f1ac6359c6ab8d5f032a1e042f984fb0fb61b64ad749238f4a34ec6ac8d611aca35a40ca878109f6248c2f994528c9727e43258229092a2ec48d092f1176a1e945d949f9845212541d984cf13f2110ca4c49f99d7208a426784950f4e27e2578c7a71a6119fe96d8d428c97067c114867f0c9611148bd93b31d65192e33f84950c9627ec8a7464b88821e9c325467f892a2bc4114867e95f71e9c69d464b833e08a424a8ffd2766192c4f88eb325c5192e325929f1b7127e65e483ed13f227ec9854af193f21e9c3d289f125e227d233fc19f0cfd2ba624b95f095b7020461641dd8f0a10f40ee4ac38f0a1bc421e879c93a3087c99e4847832a0efc8ee478d89b648e2288c0ff291907763249636836b0d441dd4189833e3ff203cc8470312199403c81dd0f521e9404a94f319922e642b785110bb24d1c561866f0c3e555c7aa83a30eba2ba40da811315fe50d2288c18903ba01e43d4809519ca337a0eec0790f520624667818900f2211c3d4809515e601e43d480950f4a2bc428881892a0219c43c692790a1e211c5828cdd1a1e0204aab85c109de077426d8ec519c60aa43c7909e8f1b01e40c48b9d0f4a17345d1451180f2062433288472a021e3428889d10f521dec3d280951746555c11c8afa8f1b06242c98ac30ce114460c480790cca211c3c68ac315b602543bd87a515e22c14aab851115f713241d184670cba06d2578c18924f2557a56dc7a900f12b0e03c8b4703111e3603c818911c22d1c3c648e1810218e40c98cbf0f1e33f23c6c18924f2020427d80790c721e2c561889b113a21bc48c85270a4a1e343678af115b6337447085f3012a21fc76a819501252bce1da955695b70624337861f19a2119c56d87a295e3062493c850f00f21e2c6138c1909b650346114ac389f601e40c48665108e2b0c3d487a5012a30acaab940d0746308c0da8719273d2b0e0c4866f0c3e01e43c5866519a2084c06c857d15b62bc40da849515852bc62b78af095b701e40c48665108e1ea438c809515f606d2561d2eb0129058eae4807502c5274603c818919a62e6c3d487a5199217645d1451183124ac4a068afc83bb47b403cc18900f2088c03c8189044e01e44e8818924f2345c5d281dd0f5a34749788cab281a2c1c6808d09010230b466641dd80f227445d28189012a2b0c68e8cc90cde187c6558d010a222c1c2c9808100f227440c4866f0c3e19944238ed519a2084caab8cd908ce125406c807706e61e040da80b303b914462c986650456176ca198d111a1206d42888ed519b12b0e03c89d103124aec6809219031219944238079012a1f1c0da89d1281a34242d68ed5283233642888d1093a357fc0c4460d83561e1493541dd8e2204cc3d188ab0fd501e60ee80790c1a2b0c615460d80f2062432492a92576308461193610ee2164c2f285cd184e2b6c612866309b618b42a284fb0bf633cc45388ad038a486caca811b2b9101e60c4864900f2183495489d1012a11ec3b88d031986273ca808b9a8c9f0384327460d80f21834561c7ad1725183666981890c92211c5d18d070326480444f866b19fe343c2c985db0c7613ec582808101c232fc9bd86cb0f3a1de4055887f0cb24ed203cc60d00f22e4c0c487ad208a2c1203cc60d03122e4c23d8cd3158634343b88079139e2bca561cac3174317949b04af58cb221fa306c77115ea0624324936110be02543d6860d173202040c493610c92217c04a87ad17322e8468a8ccb185b10a49f24ba18312192442f809508f64d842e68d0b139e33125ccc18917322e82306c1890c92217c04a847b26c2164c7698d1b2c3e18343fd8c2d19f6273c6604c2d8312192442f80950f5a4aec68a8ccb183710a40be92de97334aec2e68cf895eb062457a92bb27a206243d6950117452bd60c48af52a022e6257acaf5031219249b0950110be2e7404a85cd0f5a2e8a57ad5931142204457a8b9393a2025257ac0e10312192442387ad2b9a25a457a87850f3a1bc46734af5831254045c941dd831230b40ee8d1724f24a4c57a8d1d257617942e685d91a022c1c6888d0919aa346c6674af58312077468b92790f5a333a389c63b254d07760c485f71a3234743d6809529e62e940ee8cc9032618c465585931a021c4c68485db0b822c1c6888081197e1c3c3a98c1a8e27346468e81890bee1eb404a94f303ba32ac6808ba50cca211caab84c919d2119c0f58713160e2bd41cd81b48e271eb404a88470312555ca798ba503261994a5c83a11a221c4c0da4d198312346495d8d010c5a54045d28ce9147e333268dc4fb1da534666868b0703120254a80885f04722e9495d94190ce218a4a068d011a22164c684808109f6564c26d931a9a1b4d0c0c44cfd81c2168427d819326da4aca672c64710bd338e277908495eb064c06f8af504153356a808ba499a754040c44cc98312) (ReplayFast.packedGroup 6 0x8962598519044a461c20947c7813e1bd4a7244138d1e1a2c3438a3b12762a7c0df85a508ce005c01480250d16007c37891eb076a28bc479899d092a1cb43b14225888a12cc28c81bf002e00a4012801f082628ec49d85a5044a47ac10c8a2f133a121c47942258a32104c5514219804a007c112819f0f8e044410c460b8cc215142d281eb01c235ecaf1860b111d104e222802903461e142094aa38d1e1a2c3438a9fa042024a259c519011606fc54a84b2952f1dc44da4a95888a4eca259c68f0d161a1c54a8a770ee229cc347868b0d0e4084aea8a6b297a12cc45386dc89671dc453985f3038a12cc06c8c57134e07ac7004a9594d253244a7d02114f51466a80808b0a322374aff89a68a33022c0df851911ba25ec4a790451291253e3b88a730cc607ac30848518a8a07ac4c289290a462024ae146118326184228cc1eb011606fc4a780e110a229bc46e897b14f6064c2d393b5101a22743f892010a31253e428864911ba2a5c4a4485191ba29aa28cca6909f602042be8741026d0316408891d101a227438784871b0215f2045c1bf018a1464428808b153e2a544b98771129e26140c8884310122a94551897e954b07acabe4aa397462a863d68990953f06fc062851910a2022ca8081eb0ee2261467b88090f5a2644537957d12fd2a5e2ed866a952b5404045c51910a21ebc06281bf13122a54528854503d61a3c34586870cc6148c404902123ca570c5598a3b12b64bd4a6486cb01162a2254ac7af0a3221440f5846d037e2a645d88ab329b6256c07094c5299602cc06a85932b020e044e94a87a0422aca28cc7af018a06fc3d68a87043a461caff8a3b00520f4c0cf84a5002e1a1c9a58ffd093628641ac834d077e2a5454c94c501aa274c92c8518952b57fc0cf8ffd230e12949a5849b01fa256c1a683651566166c26a909b154e198c2a2819f1ffa036454b85791132156c54a4a9789f62a5654486ef0ec52a1eaff898890a31ebc4dc80c52a02259a3c8c1bf0b46533c4c840c58f5e0314aff8a510d1e1a1c34580c52bfe408455985f30c622a540df8a8909f611bc0d88017003e214451d8a8712b602842d08081152e125c00285e9298a03543c8845b1dfd2a5e4ad81bf004a1a2c00f89f30e5a044438c80e31d692a1e0df80250d16087c8f38b110f220b444f9872d05761c64832485188de06543c0888b10a22a1a54ac46f09aa135c32686ef183214fc51d8075032a108c3c081c30ff62124543c847143128fe3b88aaa93ab486cae449af8bbe4f522b3c7710ace2a6c51f8a968acf13543b889af1506536c0678aab13aa159a541c77112be0f2c51fd4cf142526be0df8025003e04642d280e111e615ec08793eb1f562a1c2ea8aaa929b165c9c540c5837e1ebc3d689af24c207ac404880b101a1ffc3f880c514a218c451f8a18818b1eb432493612502164c4a6895f0ee203145558a8b240255f454d494da57629bc54180c5129a15143b8852316c903160c980e101892a0e54087710a8a148c54349af937226f43b8904517464aec4da892f135e26ac56d899a94df192495445e38bc64f52306c43d0c1929463b88aa6941f020433f498381022a2a4a7c785184d06fe0df8a6f129e1ebc550494f941e260c0df8a6f09aa005c00f87ad0f522a8c5529343257646845d18771129e2a0c0508223152a294454f808108de136c78581dd09392e8e2ec94ca946702047524a0f941e06fc3d78a6e936308e46688077042612540a088f6837f26c454f81bf03522a820dfc1bf0f4e2a92507d501154126c60df85f729d106fe3b88a9f141e06fc5198c25136230ac0d1898314a207ac24388f9174530ae3b88a9f037e28cc3c28c27154230944d88a0f230e260c9f18a50984f1924a864c25837e3b545194c21a6963ff424a8110837f06fc5d1c8dd154106fe3b88a0f037e23344c141bf953e18ac332817d032a107c0df87ff118e30845d14c23a60e4c8a610c7ab299e2a8a60cc785035654325d8c68f0d0e1a2c8104ba584e63eb25d1ca9f27d62a825cec63325f52e6e37c869d0e0a48ec98a4b9984ee0eea33dc67b0ccd285e50b8dfe9727064c5a3c42d261d2c960c98cc6960f131c267814311cb083c1ac95628457158c6ee41d98442075611581d5092a23940ec8aff8f4e35aa472c8e50456075424a8771293235b2472c22b03aa12540ec8d6b1ace18ac3d38d6f092a075424980930f0227dc4fa8d4108ce243c0fc81711e3e34bc5d9819527e5192e0ca93ba83b31eac3d2822b092a0764325422b9956239411581d5092a1e946ab48e5892a08ac46e8d590c8e302a115caff0be607541158493092a2c1c0498b150f0223746b794f3176619c40ca8081084e164c4728d5f0b822c946b148e5810223944014b07892a124c3d28b070f022bfc31685f324f2075423391a129e6302c5da861f0ce206545a385c12c5a3a546b24b47845655747aa4b07a34234ea57fd27903aa12546b387a5234235a2401c62d100617f20eac1d5045a50640ea822d15fe084c582c61f10bd2bfe115849527a60754a80822d24f2504257ecebb1d7e113c7604afb815a559c47b467f89f6136c2a295c925da15e20eac221092a2f2433f8bc915f6067c7fe8dd70926243c03b8049030a02b477c94e90eee1a1434486a10f1200ac031806d00de189c0ea82b295f7)))) (q (q (ReplayFast.packedGroup 6 0xfe6332808b0d1e1a2c3438851132e022c4a08017004a007c5078a49130a270c16887af148a0fe44bb80a10102104c11082731d95104e0458941037e009400f810f134603842bd8ea887f306fc04589410b4a1354012801f088a104c84d8231021e268c52980e111e6197c8c38fa5264a0fe45144a0f8baa4f524e9c08b0cca1a3c345868710a1265e045868f0d0e199434594db10a3408452e420781d2081a3b4c7af14f510de0458a6083ab1794aef408b8d1e1a2c343808b0ed2075455f8a0f204107563b4808b037e265c0ea8437132a274c55b863709aa121c9cd81151186253454e94db2996582c4b1859311e62a4a21bc4d529e62adc4288aa3148210dc84d93b3155e258c32f862b03312a8ea798ab703d6135423f819b1426426c55741d58ed2022c0ea89c0950f066c50949d3932e08e43b4808b037e2d949a192bb281a2c44549497f847e49e2428c5a50b3a258ca648a928ed31da44cb8aa30f4e274c0df8a87131208e40d4940d268621444bf4a87932e2a8c5438aa5876a3082543c769032618f44cb8aa30f4e06fc3bd84872736204448e93010f4627cc38683a3150e256c05594dd15112a1e84c8491150d2a8e5518a0f932e022c0d494e893a7265ca79876903fe06fc012801f154a043c50787a701c2121ca79823109aa426c0f58025154e309c54c898505a22e944e94c2781c215142cd85231af52a964cb94f30ed24ecc21b87a7150d283e3d3895a8ed31da45528997141e30843d389b89843017caab4a0f876a265a3b4caa503ab265c11081bf004a1a2c4a9807705a61cb45078c212132479ca7b83b903aa01e43b482bb05421c64897911705d642ea612d12922260bac85a4c21a99654d4a314a0f8d16265c11089530e5a0094169807709aa283c610960b28c60ebc267830905421d8a610c997004a08844a982d3121e2d942f489850ab22e8e6118078941f283c03b4b65932e26c6110801f13612a964cb801f154608e455289b18cde19c430f89b0954b1e944de4aa38d1e1a2c3439021153f1e9c5594a0f802e009434383b329ee479c5b6805b24b201e422e81da936b063c4874997953e022c4da89970116283c95d87ad157d283e507899701162a8c3d48abe95471eb44cb4a0f932e2a8c55293431746022c50795010f522652507c08b037e283c3d48b1189f62a744b189c10b2a1e42507c63b011606fc11195f70ce249e430f8593042603643d48a9d12c6283c5574aa581162a7c5494aa3811626d454fc7a9132d2a1e51d943d143126d6a638ab6932f265c4a4808b136a29eca53934314ed28ce2ac9502932f265c53d89b581161e9453f4997811629fc0df94a90fb629a431c85a1136a269c4cb8223130a19bc53581f90c7e02cc53994bd19e526d62d088e12a0225ea4cbc09514d2046426a8017004a007c4d382230cde2e8c113863f14d6035c4bd80a1297a02dc519498589aa03542b547db89aa135c32385df2c051e460f581932a2515f6347868b0d0e253a2b9c64d08864ef22b3c36302211466845947520f9089608c81bf004a1a2c00f81d9092a038c38c872d02220a0c551411781c2169c062408f8c76023a045c02907aa146411280170ace286452885f7031e089428c898902fa18c40458a77022e04640df8025003e243c08789b903d6121c070833d1f3e0f647d04567837e045c112808b002e00a43b8818f0ace25ec4c2862b0cbe066448789668acf18dc08b82250052005c3b8818f037e1694045857314e6243c4da81eb090e570c0c980e12bc6587c06288c30acd15ce31b865f033215cc502890f133515ce2d28e608ab708d4a4243ada0422aaa08bc2250a32022c0df811714ee25ec4a48637075a269c2b98a2d032a1e044d38a77037e1a3c3458687043e53bc535902114f6178ca6685450cc21eac53d877114e617cc2f18a6909f6156c3ed457394ee18dc347868b0d0e06ac60c864d14d213ec2ce821f04262c4406c89e10e3240842be95d5038a29ac266c8c312990eb6112808b022e25ec28c879114ed045e08b83ad099a24bc0ec89310ae60e8c1354573899a146454f44cd888653da1d6c3ad0a3206fc347868b0d0e13344cb879112b615cc5418a9929b62a1a541c66314a115ce3c08193090e07ac52885f30c624e6c404880b1022223c43f891d0ae61e8a4cbc5190f2228ea266c4cd08720eb408b85190f22256c4f983a118511e460c9848703d607fc28c81bf0d1e1a2c343863725fa0454461894d2042159a266c3ad0326121c0f585190d1e1a2c343823512b6408454143ad822e0894494896b074202d44b384cd075a25ca266c481044a14644c481eb03361e443b88a1313090eb621c8491046a133208bcaa50d160c443968025037e089400f8b65022e08d438c8b65004a0c4416990651f5e0aec0749467132e0eb483b4b65845200a465a4aa596ca2a944974b658a32256c1128929090a07ac3d5819315052a9676a8225125212140df893b0f024c0448b884d108e24e2551cfd91fc20fd47dd4a9f8d1e1a2c343902112bd267603c87f7a9ae1fda209c19f082512ce8108a1c844b23341124413804a007c6104225844a12cc28c808b037e1a3c012868b0d0e007c4a48413134e067c7fe934b02220d341b290210c3229ea209ca770b4a13540f5819b08fe284c84d8a72844b022c11291871459) (q (ReplayFast.packedGroup 6 0xcee1fa833a8a331eac049444d908e4b54a92444b8a32112c683844d20ad34768c790d91a3a0fa493f902c9a3b463c86c83db22f934664f783d495471e04405884d108d217642e88ae88fb16242c5870d01b2575c3d1447188e22a8c68c847d0912319268cd61718b10b861708d1921620ba47ab4d1985f60b8c7b642e19f22439c17091329a2f18ec43787ff26d614920a2c35d00c616140a28d109a2b1a6c01c84e29a2302c40884d0f8eb61d742a04d0d8b0a17aa685c02f2af5342609f88f6975701ac94e48ff85ba048418b83f928120e323e1cbab11fe18ac3188c1289071f0c2418c429a0f112c83d4d03836e08f2241c47f0906347a055c0ab2769105e13e84169a030fa48654061885a01821d8c3b100f133fe18e90fc85030174359831d1dc9069e3488281034d33ee85783db223133e61948331220d0c1e183918300f133a618481db00f1339e2e0939099c70d649aa4cd586b23352670c35526a91ec629887b099bf0c941c6477f8efe4d3a669c31f19a5337639b86f90aae1c1a66cc31b28c93356107849e99a70fd435a826e8fcb21ec3f280c299a357e43694ccf8d663d42666c69919971acc3694cc9800e02e2663c31f28d5074e0e993fc950b147c5424cc5861201e2661c05d066609b2451c35900e116f627188a30b790b1609185510589330635a945b197f556438d4cbd8ae232eea2d88270fd203b265ac2d91f1932b66568cb51eca0b9c7bc4cb585fa0ba48874cad9efa4454172915c98af1abc0198521282e3d62616c06b021930ae3428726985316dc2dd8e54984f007c012810c974b18b496044098812102c3134ba19c5254446c54b6596ca16cc2d78b5496cb2d3c2dd8e5296a7083c260834d093d27ee307813493e736a46cf85ad165127be00d8021021927a6375936893cb0fa480a48a584b210dc8d842c38dfe0caca35925b05850b16520851d058a2294a4149e19f1e438c17d91be92d710f41e84931926245c43a2917292631ccc39c916e8af715ec5d089fa8af727844f9808b12d615ec2e189e90cc2174449885c913ca1dc44f784db2546231436c86dc8af727844f9857b16ca2d4c4b584d5299627a45d089fb0ee24f544f789e509b608d484e4ba193c21e9c4f94b6592d627844f994cb13d216a44f293d50f4e27ea5a9c931167225ac4f089f309aa1e9c4fd94cb0ee24f544f489ef13ca16c49524b39844225da4f0c96b13c227deb02808a93c327dc4b589fb16721ea44f04b39811617349a3822d12ed27de045941912d526d60408f1492d72ce45a989e111ba022c59c84d70d161c9c2c485c713ca26d44988b6512d6020400f8017014200944e1810d16a6278411689f70d0e27ec37b86cf1d912d9659c8b5329e627825a9c7ad13ed2ce65d889f69623147c78e437d86fa29ec4f0837f12910df61be89f706f6257a1bec37d070e24c2272c51f09c9159e05681410b0a01b42b34aaf8d2a1abc46993890da520c61988830954711c45a94a95825a4e82542c035259d1f6e01f87da950700bca3e48e581622392526c41d1975242e31f890a94831a6caf04a31896e2ce21fcc2dd07f128a63308a82941f01d469949dd843a32b24e9c13b2ac9270ea75808a936b53b404549b1a9e2022a4d7d4d101150ef607183bc8abf0e142af49978b36544a0afc21f02bd262e17c94ba80ff18c403f49858cc64f024bbd621011525ce31b92de91934adc48a460f8fd61fc408a88c90c1d24ce17688b1861e01e243bc4b1126521c634c803b282e0952428c6970aae21c43a488770e151f6e34f93a904b118ce24d81d9094511ce003800329223d6221bc69d1eb10fe618b80a9290d0f0e2cb8b66847b0f0c56a8c110b662ff2112c69d2629086610c831f063a3cca10ccf63064a3c920eac35d281d06fe1c5926d04dd058e11e81d48117058c04581bf0f4e295a0dfc225268608943ed821902c6022c0df9501149225042d088e112ed08960458a5d0f4a058a10cc163011608643d48a448433086404582251362295a112c7a702c5086604589a282c7086404589a3044a10dc0b1808b11ba2912112c43702c6089404587ad230e25dc52e877126c229bc4d78a530bca28045268a4915b62502112c43702c606fc00b8029004a007c11283f90f5a548a1fcca6f146226bc5178ba1127613ec769950112e508960b18437011606fc0cd847326c2089453789af0bca293452495b11281089604587ad14b9086621b95ff02c7022c52b81bf086e0fe410c822510a2022c332868f0d161a1c81087af14ba29142f183b904521dc45248a530c66133438c879f13ba32f40b1485181162932112c9d30116268c0df808b086e0fe410c85e3299a08942f18a4909f618cc526894d0afe230c4ee8115152a25dc0c9909908ce124497e8a290cb21e0445844cd8c664e7c0e284cc84330fe421b821913a6007c012810f10a2199404581bf09aa135c4c285e90c9a1bbc29f8075131603844d1498b93461dc42d28a5327d6230c4678a850fe61c3409b83730ec5261626a87710b4a4f544d180e11fe6293452984db1491086621b808b0ee2005c01482190f5e26d452242198116274c4288029230e0f4c5148219044b1ebc5224219a30e1114112821891e7193429f457f81d21c64247898b0afd214604589408af71ebc4f043f987f210da209c2212821) (ReplayFast.packedGroup 6 0x38c61a48598c863edc42c52fd82fa18c48bf437f994230f41bf8aeaa5f72e0c5c384db170122662a28898a5ef4bdc63d846f18d94bde23d84871bf531a69768c6908de31ca976c47b090e37ca975c1eb2afd4ade34a928a91f7020431d886f0ffe4ada44cc88f1012226447d427384e6424a85cd09321724102971cf7f25b7434c17d9196a5a34a349ce52cfa1c24b261ed9184a58f363426d8d8aa58b38b426d8e36a5830c9c88741e38e1e078a95bd3710e254ac6071917a882f1e1c20b52a985161d92953c70d0b214a96130807881ff022c07f8ec913854a7e776811b1f954a761ba8381162549f60e896109a6f34dc40d501ba03601e291cd23910192abe3988aae845701341154bcd8cc22f32597c6b5165d0b1601a82c489cb1a5c272424987ba0922682c4d71a0949ae019933a9a2b155c68a48e582862392520c035148142260269088a4cf11fc9634f5584423d52762c50f1d892c1e0588b06995f00ec657433d8c620cf2046c22f0119496e18e95e490a30bd442847918b361e4279fc6991e7d32c61278cb0964b16845925255885610bc5bd523b8ae20cdc6605239913a45ea912d249146548663d68c14a427590462080e3193147fe8bd92e70c8947ee21481ba922b1c6448a485982e21822235c46b022a2164455884327b2115430b83310f4545ee2a2917aa3db1c343b351eb8aae39f2682c6871a0947961d480789917135c64551dd8f0a10f4a52519d811617447b5517b8b2a4d8a8bac7ad1319453e3d68a58a287162c04551178f4212ea33fc62d0b2a19fa88acc5508522e32889c3ab29a943d625c918ea18b1d7c49950c38b9a530a682cebf1a0a022a85cc2fb1e8d42a61d5807881131b5ca258088921b1bbc48650a386e64fa284fc6ef0c9a243246bc47908de34fa38bc7150e2e235a84ec6c10e49329e6538c4aa10b17042c4507d849a092c1564ba988f211d45d4489789f6165444b491389f61654489507b8b8215a280dc3ab203541e68a48ce8a0ef45d487d83fb231d41968a5915507ee43da814c39500f104269bb81090055406e373876a90d70654211847510d540662d08e3a9ffb4b640984ffba9461ea43d78e8c922b038c48a41e38b3251120d0c1a103c53fceac993352b853f862e895389fb31e044234fc98bd619aa7ddc77b0cbb123c32e4e79aa4217b273bc1eb090e11f273ac5b90c7602040708e7516492326980871901c6232273ac7390b7213ec48a889b114221bc3f985270ea604da736c3970871394e166905a9ca301e47298e338576378221cc4392789382e3d587a71d1d376e1d784ca9b4b1b043964c8b8b22022a11dc44504752f663d78bd897f7158c18746fd9c661bf464582211cd91bf65fd86fd1cea1e9c4668e7897f7382c24381eb0dfa39d45fd863727361e9c0c98809101639e442d87ff109a39b411a83cb1b4a376c7dd808119ae39426d2ce0b0f02211c6d24e6d8dfa39d43d38e791cda2f2473b4fbba75e3692736c6fd0f5639d2719cfe11c65302e11186708dfb1bf46458fbb1c6639b460548e18b422382736c6fd19163eec71982391fb22fec37e8c8b1f7638cc7e48e7707720f2c95d8e51283219c4736859311c13f2637e8c8b1f7638cc3d28c0b91ba39e237ecfc90dfa1ea471946fd9fb21e9473b92f1045a3b54605861f0f161bf4b048f549fb3089ca798c8b1fb238ca7f0cfd919161ea43d78e792bfe39d27eccfbb0f5e39d27ddcfd917f61eb473b87a91cf219247dd866f26c24aec6ed82370b9a394421183cb19fa39b27ecc7a91d4e39e27e4d5ff1cf13eee7dd87a91cf13eee3d681dd1ced3d767dd8fc921be0bf47ae4fc985f20bec7c54fbb9f2a43b417b91ba9f6f05849c14f658ac64a4a754c21f01fe3d943118ea89efb3df47e4832921e93df618983171f6d3dce3d787a91ad935e66e98d789ecb03fc1094c25984a3d9416f8f729ecb3df486e4f2583b633121dccf2525363d946a983b89f5f00cc7d6c0590d6651326f2cfad07c637927d6d01d05ae40527d5c2df05d60fac8094fa5a25e0c947e04f779e723a840db8f769f3f00d4851483f8fbe0e4233bc7e9107d19d633a86770e353df661282d921853dce89482d722b13dae26b858901150ee679283b900f2076e0ed8f6b1ee60b6417990b89ee7431417390a89ed7076c96882f92a1d3d961dc8f2505b70b6c03c4f639ec63d947bb82f31f053d9617e82f122a53d8e8a58f7f05ea465a799d54b18be12046354f258ab608d46b481f89e3f093c75f82cc9e3b164c7304ba58cc62e925eac24f1d7e0b4a5e9cbd517a53b9634f90969d971d9c35b876a9d93135c754808a9d7f1c8404594aa9d4b3a94a9d848518793aeea7389889d731b7c3484cb59d7232d480d4eb9a28632d665a83e707ba451265ad01d07b24062656d2550d210b6e6568eb91d760b6c65a4ebb9d7244b41788f729d730bcc17a82dd1ed53ad618e90f09d5317442c54cb38ca232ca752d53b18d53a569b982169cab16ac26d855c9aef09a46bb4e53a6aa084a6f3cb3f0f4e2cea68fcde71a42120468f4de7890a122c6b84dd78f56361a6b4c0af05a1359e36d84609ab31dbc378919c9aa71aa49e74d019aa634048124d5387b60f748054cdb89b616a466d49858a8a26126a0c373025a04847974d3b8a5e52ca69bc7d7150534ce93c9501031d))) (q (ReplayFast.packedGroup 6 0x3b0214ad089052a4fa49fc8feb23624ff6a2d926304b14fe684493f58d3a205c12c843727e700f40f8908ca7d33b6487f8fb904b20c9440a8839071612e415590fa852b422414b8f011d5e0964192881510720e2c25c82951df537766748ddd29aa0d649f2c7a1235137766748933044a034416a93e30df21a749dd94d506220d6493684d91bba4f5640b843700024994a28526d8d3a49b240fc81f04b1377687f8ed90a6237749ca53c180c64b2e96580a0a7770d54a6a526da776205c12c84372346000443b926d28a1205e37c8816a77743fc9e090fca76f205c12c53ad81aa01e2112c933044a03549ea53a985aa4eea817c69d205d089611293ba939b4d14287851f27510afe28784f2844b0afc16a93b727c627349d691bf237246f4871869d044a04b429080331036207440a83931f5a1f5c45c8839096212e488380850da60e348d5919900aa1ab4188840705054eb616a93ad21c2437c86e8521155d4eb69f182d5275a46dc8dd85210d3249ac40f945ea60b0d54ae049cd857e0b549db8075260a27329dbd0bf22ba457c4988b9aa75350848ab49cd85aa0afc3b18933275227348de8fed21c649ac02b81210066206c84a87d702a20214287851f01a207c42f891b32aa24e924e6d3e3276e43847f591bb19be273493553b7a7c64edc86f8fb319be20e49dec8bd11a54ede9f18225102a20e466f93b6a75333a49d4910727630d54a0753a9a7c60b5415f893327524eb48dd869924d6207445c945f0a1e147ca1091b0a75324cc0a082bf0ec633a405790a706aa01b4086904127c633a49d482230442436419190a0a75b0b545cd4ec3abfe2dd215fcce9126602bc15f93b1277a01e4761915922ba457c39a86f924764eb47e54ec392660afc9d893bd00f201649f18737198e209c3eb93e505de1be486e923b1d863eca9f2d1b721c204b401980852787143c28e906323613b0e03c893319d23b0c9dc53bd92660b549e19159217e45749de915ea78701649f193c3237e46e4871812d0066089440d88790fae290404291b30a1e418a9e1ccc7063e20841e68815106e0e3409690dd044a46da9d8c933057e33a49d890bf22ba4f0c9ecc2d51ad14f262a89156a787457c8ac93bd8e6a2e6a9d8d3b127774f5449953b3825a04847f353b185aa4f8c49982bf276646fc8dc90e3220e1a74096803307260a549d853b392660afc67482d527c61af48538b9b22091af67b5824f0d7a50fa9d6cec3059d1cde8df82ef21c50afe15f873727a93b0e1ac87a11d8532fe35a8cbf28d5497637c93468e6f01648448ce905aa1cdc85f915f0066229440983cd28b651447e583352752455239bc2d524ba1d3416a925d0e6e4eb47f690e3063a4f1401989cd11494eb66638821079a205441b822519be3eca92ed1bf21c2331c019926311491cde16a873721b6438c34d86f924ca331a39bc2d519d200cc4528813102a0f3441c8cc70e6e4ea48d5473789620c6c1c542bfa7aa0b5415f925d21ee44148838737279149768448ce9052a497485f90e121c61cdc9de525da11200cc452881d0f9249748ab915d22be1a7c3999230a4bb4f8c01988a510321fe49d693bb1fb64f0c1eb8fd307b63e9c0bf849383e23e820bfc1b702fd0afe92e8ce9015e05049d990bf21c2438c8538737052a0d5403682bf21a6043425c84931a9a0c8c9d490d8a7670b5492e908919d200cc452881510724f6487b9105220e1cdc9d953d985aa050467480af0d7a0a541aa806d057e043424993d922ba457c3998b9aa7c71d343a091bea7b30df4674824f287d497692e93d59ad233a29e8c3e9279740d40f89092a79343dc8539105220e3ee411289cd19bd4f16090838ca7873f947e58fed1fc64f0612c89cd10ed4ece43b90fd27530d64a6a525d85aa1cbc92e90a7220a2e6c883525d85aa1cbc844829527524ef49d690790e5e0c4412c88151072497402b881d0f92206c3eb869f00664f041c6808322964ecc0db93b4a7831cbc0909231a2ba48c48af525d9fb649747e553bda17e436c87190d31f66048401a8cdf00ae20ec3ea8083036e40240f89040a7673e9c9d9906aa77704849d953b79fda2e6c7f553ad806646c48c891571fca1a7425c93aca76b07c480e53b384b2205441c869f0066337c1c993b1897246629d6c12107254ea667483552291124e24984c6a7430d449c8c75d24554df61a2937c817700bc08d80ba99a333445eb538b80ae048c07653838a42414a9bec3012771138e46c88db079a21d4138800109c54ddeafc945e8177516c3f080baa6e31aa475f536d86ca083c4e9536b8a5e49429b1c6990d66333446c88db079a205413880011eb14d5640e88b926891f6e2a887da8b6b16d4614c5b118510f0e1e18b60a69f0c4c35986d3117220ca0f3c14103ce17c29a3ccc72ab22cba66fc12119bd4d16398945ca67f4be4a2586d29a2b0bfc9394b8f85fe4e625b7c679102609623f2c039171e138a17ac03905ea155c3f28d148b6b16d42d7951e969f1a542ab8b6e8b6b2d842da8b4ea64b0294a3f525587ee4d3288ad25522294c8e3188c1aa63701040fd47298b0a1ca2985ce351c86136c7155269879a49a2983c22112a539be16a80d68b3f167c72d85ab1cdd2d7e2d58b5e9f6f2e0c2d68b8095a32b140748ad09a933edc6a480df01d22d127dbcae118ea) (q (ReplayFast.packedGroup 6 0x1b5c9f6850f0cde17c21c9cefb1fb6465c47f911e863712e43c7838b029220ec61087bf24be17c2112cfa506320c5c7f64149829236520a6d12b1e0a46ec47f8fe882771d8c9f1806d029a133c09d835f1756420425c822506363932112c4b90f1e08946a6431ba7da47cc3ce4225a2560c648de413b899e1d8c9f1813b146229ec015816b1a0e37ea0a6c06d03e204ec1af928e82771d8c9f184c7027646643d0918e827712e46ca813b0f1e052672693ed0f3a1e140498625083e48f45f5413ba37a1e848d340eda75203b41128eed126601e40a4876722b203548ae915f0e661be485f893302763f2c91d90f7029a0a5c8ad414da2ba457c34e890b22ae053446d9345052b143ca10414da2ba457c399869d117a48c209dc0410e6604ec39b915722221f6c8ad850f155d0526499822501da3bb4020915d22be1ccc37c90bf029a0a540a48fcb06361d8c8ad839300ce43dc19b8cc126c615bc28785ea87271a7479a92cb22ae143c9aa82588637422414b915727fa43da14ac69d0a9a158c383946f22ad052611280ed1dda018c499814d008245748af8733217e1a7479a915704b220743e4923081db4ea449993ad044a33a449980ed05aa4fcc9de814920820bbc84940ed852a1d9c9f18225126633a403c80ed21c23b44066804121c61be486e80af06363ecc092857124762d845b390a70aa2480c0338deb21b50c6e86e831b20223774438431ba1ba0d54438832321b2239482040ed852a1d9c9f1893301da0c6c1eb91bf23723fb41c9814921290e4e092869d16c215448d99111237a49ec8838293233212e41c9803b02ba40da1ebc29501da01e449980cd063624cc9f183d7086e46dc8828feb0d6a049486344379d6e1be434e8d5f0aea4444a068817086e000401d8493071a20ec41b922f116a514438d85711f7115d637c857521fe48ec7f24d5f8d3a205c12c8437235a00ec6b543d7863624cc02087671ed64f8c67480af049e019c01583d7236e3fac19286bd06a60a4c8fa91a9098e4bda1ebd3f522220f5c1928fe91abe10dc01d815d1f41357e40e88f18f92234a1ebc3d70d3a1af41a98817086e0004001803b11e24a54249838d052620dca458fda892704942498fa691e3469c7f49033096204940f893e88d7b357c58a859b0b5a358c9018d5687af1a748da8fe7064a4a541499192863724cc020876727c633a4057813b07ae46fc8dc86bd220e1cdc8d99111237a1f6c2879363063646ac47290948fb704ec020902e8e6f15443ed8b610a1e16dc9ca95011cf51af68dc930518160a4c8cc8b070d790f5e499804119d23dac09d876727c602bc1eb87372222404447891bb220a4d8c287902fa72a554c9d25011863e0c8c87e88e5209d23c634e86f922225034031813b015e093c40b8437000200ec6b5887106b24044087856f0e3623c445a922f106e514443b90fca023042c5698eab202240cc287936290e3558c4388d5e9ad7057481847378e6e46c412c8815107221dc8d488e391ca424a39bc7370aea43fc8d6831f24da0d64ab18871981635aa1ebc93302761d9c7b593e319d202bc14b9305181640bc19183d711c61a7c12c8575103a46dc8dd88b90a36517a1ebc293126633a4057813b260a093c020829700c600ac9db86af10e20f5c0ae932e90e301049a58ad3231e0284816850f07d221c29dbd1a711ca4242817c35521420a4c58348e3a35a0a4c58391910d7b12e45a58e370b6239222bac69d0df24eda076c29527c608947818f071e1215d47578325024a15c41c6883b106e48d43f384370002000c0764575844a24cc2ba813d1d8115d611293e3052a3c0c7838f0911c63b6403c87671ed624cc67486bd1e0a242c78080af260a0d54036824f01a200ac15b85751dfe06942588323044235322bac35500da093c1eb8407265e0a0c8fe85749ad72c542d88d6a9217146c3ed48e38d3a1be418f93d4903f1e3c8cc4295a75224cc9d682948e6f40bc47188e7079a48d412c843721fe0004190c31f28a10a569f1822512660a548df90e30e6e3c2434e8041029a207c7f693bb0ec646f41909107199e208440a890a8643019c79a91b304b2207440a88b910724fe4188832123564b2c28786d30dae1ab43c78283080e46629fcc38b09720a4c8cc53bba1120a5c8d9910704b20c7440a8839071612e41559198903f24cc11282951e12053467480410e6e01e487193e32776441c9fc93c10a1e14dc29891bd2366207c66653f9844a0a54784893319d202bc39b90e327c61d8c84491b3055609648cc8815097220e41c5831105a50a561128933052a05440a68ec0852b08946748933052a4fce03c938d00824ef676882ef1e0d0a569f1822505aa0a548708ed127e63ecc19293f921be1a5494a90d30526429ca2d93bd10414fe614b90a724b612e415590d2a7e70a5467494d51bbb0d643d090d8852b0b549f182251266377414a876327f23adc9f98feb220a46eca2d8f3f1042424c287881503e2508401e88a4a7e71a7440b890a9d6f0c7c1928fb89217096421b803b1d6e4fcc29893a50be2242c0f89278a81b1abc35a9102a7f324cc16a829527f23c1c7f591bb064a1a6494a8293232d50260eb9092a52b1abc3c784b9252a1f7c1c553f981a20b5434e881704b210dc01d93f31d6e019c79a53e989962d2a75bceb703e2) (ReplayFast.packedGroup 6 0x494475585eb236a46b47c491b70016147c17a450d8ec64f8c0fc82230f960a1c2868b4b0f522dd23e5c2db056a1f2c18586bb81624c122e5ce371c8a38b466d8e48843303b4151821901da0a845ca86bb0dca1bd437980ed04321a9412589f30b96022c34846bb81da0a8410c8b950d75228e75b9107063a3fb235dc13b04320464076828b0542494435d84b90d4a4f8c12588a30de21b8c53d8690914704ec10c811901da0a2c15092510d7612e436593e3114638dc71689f30b2607ec0b8936929724c2471f959f1c891aee35d8efa914708648ce87e181da1af635286bc8d773dfc7b1919929f643ec0178cc70fc2030a286c50d1d463c1c784892f1e023b6437c869b165e23bc66e421982760b6c9f180ed05160a8410c86f10dea494435d84c7099e30842f8893b0ade3aac4518f89236e46b4185855716c124ee92885f112762d845ab8b710b523e248db8557235924ee28688179d4604ac00546bba7c61aec3e5850d025a049c2b785eb1f111f2e5b08b4b097253ea35dcea31e0e3bec78084b90aae38da286c1271f1e3e3492e8f608617205c751811d1d5d086607682a105161a9409d82db27c6092c3e5830b1ed627cc2528c21098e133c0fd927f0ab21a4416a88e50d7608642c488a2861703b409d87cb05420b6c49d8c21098e143473c42db86160b6a4f9c6a50eee4a4c9b4493b81da04ec3e586a5049607ec027877726d218140c3893b240e022c9e3493baada17ac60f956b0b2201ac9d542f5824e0bd23e5c2a10d4a092c3b386f30dbe1bc43e58c21098e17a40fd85590d220c2c28684d70b2124be5998ea28e13186c2c8421984320e2c41d922f0e12205e09081271e59086610c8eb7024e3c223e5c767049607ec0fc804f0ab21a4418587770116322ca07950b0b9a042c12043698c62198c04080f0844b12c487a413b82762014076413b902e04ec076876327c6092c144829f0d520da461084cf098e08840f88231044a23c47b58a1d147e2acc78e8990844b1aa4144804b2b4e08940568063021e274c9ca85010f9614c413a8776844b08941b5890b95fe35ba1b4c6a9053e0a2402595a7049615d4478808b06fa3dac645836902164f0466b849c91e31184946879d0c361b222bac6a90eee4da49499279261a15d240bc13b054603b209dc0ed027620160668d528e6f08dc9b44493a332465c87d8fdb23261be491d4149a45e0c8209dc13b029203b20f3c06b021d052602595a703ce08941b593e302921d8c0a68b151aa60b5424993b3024239e47f68feb2a022abc0408bb28293012cad381e7044a0dac9f182a1072612e44028b151a9a133c11881f11766052476f8f0705ba1cda402c6a503ce322c35ec24b1d71079e02595a7015a035c16a86bd03ce124e76f8f071e123c1476c832b0df61abc478883283cf012c35e876309260364ad393e3102e308422083ed088610d404988e5025a20140f8815d0c0a22fc29481e6900b243c0fb84bf06d20dfc6528e7f1d22305471195ef1add0dfe3d3880506fd23965b887a716e922fe096908e902f012c05680d704c21af43b1849305aa4f8c40b8871087a1dc4aff890125ee12748d391ab2352201c8d14871aa02092c77c844924f24a4c0f895872a06135429593410d21205e12593690ee21e6c3ca89010a5252247b586910d92141c75591b5236e46e48d688078a3e2aba35ec2a10925189610782408927124c15a4609900e5492249d3e30096569c05680d705aa189424984cf03e208e412586090fb61f7c77c86bd04ea164c7558c1f0b111f7e37186f508c217c47b547db849613549e392508d7b09d42f89101236e46e489491ad0df60c7c35e47379dbe3c2476c8313071620ec41b922f0e0f493445f4609809602b406b8493099e07c411882390442569c16a86250d4a4f8c12586f30dbe1bc43488ef91d7600a4613860907aa0c449df8629071620ec91787070e12020449c8941125e2c0c49d47099e123bec76c8cd31ded1c1e5498a2f149226ac9618a088d7b1a6c94244938096569c06b82d5092618969f184b91df646648cb90fb223e1be418f86b5198e20cc9a383cd0f921c1441b87090d360e342cd9191265a464a249c6a527c6092c2498a7b0d221b9437192511df24da493c857583e2540a249c6a504961d9c36f86f10d22022ca6385cd14ed10de663831f24dd0fe60908ec087af3f8c0908efe827704ec076431b9dbe3c1c1fc8eae829304840db8fa08277012cad393e305160a1c3b1813b029205341c9831b00f216341eb8eab249214f21ebd4f500163f9c47f9128863712e43c7822505161d8c14393e305aa0c6c1c586bd07ae20ec13b8c21099e08c43df8093047a1b5c20f850f13e505269f180ad01ae0b540a48efb232a46648c99197223e1484096869506324d143ef838c82931d8c9f184b9029219c42678e49169638dc2d8831b2369052625c806d015a1d8c9f181f102921e3c18d83d7098e08841af810c87af2d2c71b8e4d0b624d84724431ba7c646dc8dc91290d2a0c6494a41499e0a46d481981b7025a2d2c1188ad682770a2c3b182870096569c9f1813b01ae02b40a6839309721e3c73c81490cde30849f68e4c829302b473c81f10472052209dc28b0ec60a1c02595a727c6092c16a80c702760534112839309721e3c18d838b03e220ec26787bf1c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44048d68697251537ae3a687532375377612082729adf01e43d7929c9ad71934a40829f173d358e8d191a90aae3e126a6cd4d235d357e1ae92cc9a9b3f9493d90fe9a0f3e1c08e8fe499db1aa49464cdd88862e5266dcec70425335618193b899a73b1c10d4cc1a1b23f8c8d391a921fa1a741404c178e5a17a43248b9e982308e40fc4317862e3f041898fb896db0c2c1ad829f098d2cce7f48fc11fd63ee437d8695269d2cbe583828706ce12fc1e04b07a92e131a18bc3171d69296e75783171dbd23be09681271f1122fe96693d304465042451c1d520fd13a645f8ec087f33ecc7e983e31f410fce0578b6c87830fe47d34245a4f208660f8958681db3afc4bb40c387e6030c90088a301d9030e1f98219018603b4122878b0a9a45748af86f90e6613a42eb88cd10e2456c34a86af078123569c486d089d31e2c2a6915d22be1be4399824b0ede2bfc34886ad0dc6456c34a83c18da24e2474b424587e6086406180ed22ba457c9b485d70a9a1be439983fb05420a1c02d843522b643dca0683d101261a5474b8245228a239c1e083bf14b623521fdc8e5094a092c8a584cf04620884477878f0f4e456c5598c1105464f1c77680811ccd0fce1fd8219018645748af86f90e6603b41f988dd208a19249b095f725ee4554274849d087a4cc24c1c29f1dd921c612586f505461bac776895f13062642274c6f505460a2c2f58eed21ee15bc65f8311066a127c8aa43f38f1645748af86f90e661dc448091570d360fcc438915b0d5e1b4446d88bd0e0a3a5c16a85571aa63de21f9c7711202455c3b7915f0e66092c57f8691251a1bac1f9829f050e1e6ca4086c90a0e13a21f9d14b0ede1bac478827d04f20f44049849b228a0fcc8aa4aff94f627363d78ab290e3110c37a8b9524a217c48ab91590aa216d473d44e98bce456473885511cf50fee10c80c301da13a48ad915f22ba0fec61086a9139a0a7c77c8eed10e248940fd82d502ba2abc518c51f22ad2736610950122b645748af873322961e3c7268c15085236fa1fdd15d22be1ccc9b489cd03f207ec35e84bf24fe0a1c21a9155228a43dc1fd8092939b45748af873326d21a54504910f0d7a0a7c1438eed21ee41244e646bda2962e5426784c70f1e2dd4118822108ce39fc7488e230b62305465286612b9e0e3a274c4e92a020864061915d22be1ccc07682a11842452c5188f790d7a39fc5ff842f1c6d28c606180ed051643dc1518eed22ba457c37c873300961f6c8ab869b1412443c195946b104222f43828a2f85aa48fa504c3031ad113a610c80c322be13a4076492f835a1052274c2a105460a2c77690f722ba1ccc2748f790d7a39fc3d38e7a8d7b155c2aa915726d64562274d14b09d245649b48b95099e07c41188d03203913a6025915d0df21ccc9b48b950bda569c2b7910f065632fa10cc6190ece086427440bb814a02ea274c4e9184203b4061915f0ece1d8c27486a522ba1be4399824b05421b7c37982a30516133c5ca8eed21ee08842f4856f197e0c4419b8fcb184e1a42274c0ed0ece13a42e6808b0d7a1d8a274c7630d4a092c36f869105eb531c53b87a9156d04ee842861b113d030e076813b05ea24bc27440bf817e000c061492f925e092c14f82a107da1f84a6281fb2bce1dd434886050c0e52022ebc0cf0bae579a4f9c10f03ce4a22497c92f04961f84a6281fb009e1dbc3b895e703f21e6c3ca869116ba4cca49dc237284d24be9b4920111471f84af344e9827603b412588a30fc2531427486a92bce1a443c1857289d31f84af386a90eee13a42b548ef9d2201f465248a3827603b43f088a32402579a451c13b01da0bd43f094c50496228c9b481fb0d521a443c1856b0f3a1934a5948a3827603b43f094c504961a9445186e30d21228e17a93688fc303546a94353982e29ea17ac767027608662e1808b0fc21d8a09dc0ed027608641a982f486df066c93343538ec60a7c1b78b9506a6124e11b81f886df0a7c14480450ec60b6c9f1824b09263084a8088a303f607e4354927f04461a44477836f093a1e1c9a086232949228e00f808b1ed6171c965436f914608941b78d4c91df02c40319395240e043a249c29f05121d8c16d93e304960d4c26384cf160e119c118822119161aa473c952111e2124c2868e912a323042286c8e50f4e39fc7448ca50c16388a1a9c29f0512092c0fd81f90d52073c9b487712c6623c217ac21902760b6c076850d05ea110c15a84c7099e2e5435483530496088435d8c8b0d2209f425142f58a1a04ec17a823503f11cde017808485eb143410c876302760b6c9f180ed184207ec354815d00ee2394185877701624c14302852905ea15bc49d450d843204ec9f180ed0a1a1cdc3b182db049607ec027877103f249fc0ae8b5d045e087c941963325ee118416991dd062209e424e91a71f0a3bfc8d490fd23461f2e2ab8a848e6f143410c876302761cdc0fc450d8a1a0864076824b0f9619343b78771120233b4a40945529c61a423e5c50d04321d8c09d82db27c603b4125925105ea1dbc3b881fb03f205c447795012bfe58cc3e58461251a0a1cb0048ef8ade4f8c49d85cb2a420a1c66a82248a1b03b4354850d04321d8c09d80ed04964da43239207011607ec348815d2901143610c8763027603b417a856f24a21d8c286936885eb) (q (ReplayFast.packedGroup 6 0xd8c9b095ff055a48ac24f92f7053e0c5c1eb8b1486cf0b6c0fc81fb05a649f494143638496012c6a980d5018e550c156829f0f3652241ff8627185a162a156cced1bb20ad432693ed272a162a0dcc275029a0fe46f58471184206fc47281b9055a0b6c0ea8b6c855b053413a83f91bd611c40df81b9277e024c61088e50d52092c504836306fe0d9c2338495055a1a443918d5301aa14346dd8ca11c3e4b0c748437f84ea05341fc84711bd630840df88e5037228241b18311094a1aa412580ad06ca131c13583ed1aa60b5406a838b288e20ec91782ad0d221ab439186bf0d82043c0f38055086209c4755910086c70d8c1448b2e837f50a411a94850ab106e60a6827507f237ac2388c2112161c9c36186ad0e5623940df82db062e02b418d84411842239406c922b0636016c21a829f012613a411081f106fe12fc3e6902d182a32947118eff03722c0a18dc2b5098e133c1079562837f12943548a09059a07540fd807706160b54af9815d053e1ddc68384c70bee128c47f83f1037e0c7418d4471829a09d41fc8deb26d211c423982db100a09d412586a9029a0fe46f588bf0d221b04238822526d211cc16d950109fe0d9c4a587e10ae9252e77c84490c7e10222bac275029a0fe46f58471044a4da423982db0aea0ad245fcabf10a31ea453d42258d52092c361828706c21a441128a7a89ff0d8c3f080ad26d2540435485750eee0ad493c92930c7e091422482230b0a079cad4872488e728240ea835b06ae07e40fd82230ab24bdc16a90fd234e3e14a3c8fe288e305349b4827507f237ac3548ce70e56481c23882db048a1dda238cce70e56481c92887270d8252e450482cd03aa0b4c0fc825f0b16006411192cb093e4bdc1858d6316c10fe6354824b0d6e0a8ca58872523e2135429d9021055b2a7c55f427599d241e41ad8275055a110c26342ad84ea1e2c4998ce91ad2034406a907906ae0d6c05781d5049e08340a682ad1bd63304aff8aff19a50ab635b86eb0dea1e64392801f09ae0ab4965858a84eb24cc6748d6901a20b5483c835706b602bc0ea824f029a09d434386a10d4e1dd46698deb055e0fb497b90d921fa469c8d48fe3234600fc2394275926633a46b480d101aa0b5483c831106ae0d6c0ea824f041a053423884a518424efc263826b09960f441f6805b088207c41fc84ff1bd60ac4472838b024a20ec91782750d221ab43918f510bda440213ac01f09aa09d405044ff8d6e52c427f91f10c82508a238c93301aa41e4674835726d211c43bb44738d3a3d649318cce88e349e4949863f03e2540c844954f05610536397814d02324ad4106824b0d52229440282db03f207ec16681d505a608bc0ae82d51d924a0c34894b10bee1ab43618d4d11fe431c18dcf2d1fd621447f4420d99d20fcc499414d829a57a465b81af9ad2354c674414d835e1dbc3b8820d049622940a682db03f60b4c01292d1250505360d7876f041a1bc43b5877112022294125872f1aa65864025831b11ba2334aae8a230442128c9668cd7158617a4314871d08c2007c2bd80a129a6296c0a6851f13562a244a58a81179a292218dc1af0ede08346a982d52c321bc43b5877112022294397831b0d861c7435f8d6b182e17a49ce843d053e57fc45f84a108e2053487e8fe307ae49ea18dc6f10ed6092c39784610e5a15ec0c085c9062e534c1448287029a0e4c52d851f097229a2106cce9126602bc5ea41af8e5e0c6c49982db03f207ec12586a9114a0b340ea82d304be057416a8019004200943bb8691213652c42fb86050d5a3b2c361871d0d7e1b04313820d094a01dc60881af07e24fc4233847311fe0c747968feb1fd221447f248ffa20a43fc7b08851220511ce0df88ff220a43fc7b085571ab9083610692bb0446028424f830b08e631042588cfe9883127c6a48b3715c2121c7f1447396161ea458b420d9af217a412094810356083414f8225293e353c242918f1ac658748f0431b863622946748473049e0d6c75f92d30eea0fb2452c24b26e111ce18d872101160c44674824f1ad20754057835b06ae3afc16a80d119a61a4c35086a70eea1dac39782af0562027c95d95010142112400d80551aea0fc41ea803d114a20ec1c584b121b243f48be902d2346090c7ac847302ce13449bc48a5a46a48bc452826d214d027e2f4850f013e0904820909126c6413a18dcd6f184241e4025831b247d2cce0f5957891ff1e9c6a18d611aca31043058b16863741e43548d6f16721dac252804b2c32092c39782d5018e3be4ab08f63011617a4396850f0c821ab436186bf0d820ffc31392cd035a2ccc18b86330716131c41d8837053e48bc9268f510636441447f90f09ec71dac83c86a904961cbc38e81810b921a44279801f0af6028418b8a5b29a60534143851f07263bde3c78a929673092c3ac82a129622ce42674d6fa0f235bc95d8eb9848a3be26b7d0790d525864125872f1d721a44a588ecb0d861c7435f86c10bd23bdc6b74f1d9ee6353a6b7cafb1ade0c5c6a74ef78a1e3ae4025824b05aa031c77c864108620ffc0f3831716663dcc6a44eb9a98e15ec53b837b12b5339e900872b185617049498ce69d6f033403c4cff99fe3f8a67ac4b119ea31ea75ad18121ba0f8c8184ced849633b43ce4cc19bd633a41ab835b06ba4bdc6604e97a36a) (ReplayFast.packedGroup 6 0x88c392872b25ee1b0c8aa90f706b60d94239910e84eb0d8c0df915b041a45743a29501184209d432493612bfe160497b84bf22aa33b4204849c84eb30841b181bf22b60834354915d0e8a09d41c988bf2bf908368ae874519d242fc106907906ba0d5c1b083111f9643dc2878f3e837f540413a86b70d4252c43928029240e47c4aff88dd0ee21e6425f963307aa32d43d68a0481db027c03d80c304ea03b43b585d904ea03b43b585cd0116456c9a192bb0e5e45741b086a9114a1a4436183930f161dc40df8366872749448ab915d18423ae47bc81f90aae088c24f8c6922a90d861b0907881db4d0c3ac86a12962302c07643638bd63aac8ac4361862254048ae869519d224cc85f835706ba09149d290f71f96455c359805d1e7e00fc138851f10423bb440a936f05aa3d6218dc6510c4d06fe34a8cd5279e443c16a91f911ce1efc36b86d10a1e1acc9d190f722ae0a2428f8eec813f027c1c981bf06c6030c03d83d722ba456c3a283610ee210e41e883ed012645141f9831a87af030c03d809f06c21a9435b839307f606fc13a8cdd204221c21c9c1bf06c6030c03d809f0726456c8ae86950e8a0c441b0878b04ea2bfc3b786910d5a1b0c36890f711b24a2c1e6805900ba09bc7768fcb053e0d948324393837e030c03d809f06c209d435b86a507ae1a420dfc09f06c606fc06143638726030c03d809f06c21cac3b887270d161adc36186bf0d820d9c402836287f708c449143f98aae1f921e7c6b30da10e4e061807b013e0f3c13a839305b61dbc3b88bd506ce00943618460872745748ad86950e5e0d843c5804b0ee248fc16a80d50726240447391570f7e1b5c368851f0d663bb414490f687eb017494543cf8de2027a1b0c78b22ba09d467490bf0d3a41e4188835706b60d7487b8fcb00ba0d841e7915b0d6e1dbc2308799098e0f5a1e7c74525150d8683c81bf84ea1c7c390808b08c1027e03d80c3013e06fa18dd14b07ea43da0dfd36906c20c6c1e782db037e0c448ae83f907e6456c87b87450d2a0fec14f8eed1aa6241416a80d5104222f41c943fb87f61af21e7c31122ba28241ab835b1ef207ec87b84c705420fb414f860722b63bb43e5915686370d849b4915d0e5606fc39386b70d861afc360915b0e8a242c4728471221e0b6ca0180ad079e2eac18d862707da10d4302939688e333540ea82cd1ef23f2caf9811b13061af21e7d155098e0c9c14390f686c324cc9b48ce920f20d6c26581f1203a42fc26393bf00b60f441f19144855b179c06785ee81f34a7c7bc409f80f6457406182ad0622027c07c915b0ed60d841f990f7079e42645ca95b30bba0d6c14f925125363bb48ab900100f10f3e04f80f906c20fcc87b915d22b61a543b583110e5e11c488782db079e03542b1807922ae4004776829f22961e3c263906106ca3f2a1e7c7210e5e17a428783cf08e740f47e54471813e1c84045871f04ea0d6caf58a2287e70a241438b06879f4efc98387210e3e0d94056810f03ce288c3c4954c86c3456c9df83110e5e33a449990bf06b60d5c1ae83f3098e132c87b82b11f96016c22081f100823cfc80e850f07c602841e7914481f31c84045871f04ea03e204fc72101161c7c188872f04ea1a4435086a90ed633a4499820d06b60d5c1ae80af1ad20ac416a80d101aa334c04f42ad80f6030c1b083b920f21aa459c82ad0e5a1ab43618470855b0ee483c86a916721dac8ad82750e3a17240c085c30d220ab4928857b2806455c14482871dda452c28f8ef686c301ec8ae8275018641e4354836122b61dac17a86910d5a1b0c38e847102324ad4ad9880524a23de416d81f922ae2f540ab80a3169e3bb2238d0f722b61dac83c84712bd232dc6a94471a2ba1a5483c86a90e5e17a428786d311b622f41c982d51e3e443c16d903d15f63f2a1c9d15d23f21c2c8878a091ef207ec2ab815d22ad0d863ac94b122b213544d794c727922a62156c691004a0b4a13ac24b049e33a20dcc24f08c10536477881680f7030c0dc877100f6233422184c7029a0b6c0fd835b044b4a0c169414d829a09d412581b900f6233422184cf044208946f584c7037e12943b8878b0d52012c6a980d52a860b541568311277e0d841c58093107a22dc3db83930d224a34676872327da11c21c9ca3f143a26441bfcefd13790ab639587270d161b0c35f86c10559089635b86eb0f2e1e4c39393bf284501ee13a81b9029a0dfc1c98deb044a01ec08c880505b607e40fd81d506b6087c2ac92f705aa3f8c87e927b234d01ee0a6827503720e4c6f5837f0ee21aa4125807b2a0219249b095ff08e60b6c6a980d52a8612fc348928d19da1b043918627053e51542f544bf947e297453d8a1d13222e444de407b829a09d40dc837f072637ac11283110ee21aa41258aff0d224a34360872300f60b6c0fc81fb03aa0d6c027927d16ba086c120407b95fe092c0258d5301aa031caa185ed08e210f43cd807b01260ffc7558cf5093a4692238c78b19da376415a864d01423aac02a8e9687271dc4354824b0d6e0a8415186eb0dea1c9400b923f2be60f5ca8093612c6607ec50490451a1a0e4c3a68feb1e0e465c09084b912910e4e1c984b914f50f5e8108afe86ff09d40dc8771029a1c9c34586b70d861afc3608deb06ce354c0668d5301aa2824025872b0ee2))) (q (ReplayFast.packedGroup 6 0x11823efc7c90aa21b8c01687270e061f7c3f4cab10f5e29e23f2c5b916c91546016809f062223042a881530be2143c1ca807901861d2c3f284730a1a1acc138882911724dfc36a47e58dea4da23e5c251012629e452c846914351f2601693688aa3027c01688c106220e741ca942528c601e4061874b0f921cfc23993690a1a15423e4c02d13d11d2e02c805d03724d7421c473f8e7e46dc3a291b48e7f1d2c3a891ba8e071c0c8dc8733236d1c0e39f874b237d154e01693690f32154a0c5c06d1a2100b60c5802d0e0617542b44703805a062caf346bd84ca03ea0c5c09f076a062a310d0e1215e1bec3814575865e09962608c22831700b404f818b0eba532c132824d0d860d2c2ba44eba43a3182199c1f11845099601680d501a648fc0168333013e062c3ae856509d632e4a65937d0eb6035403c80cf018618843bb8cd709360d9c13282a511d6154c45483f7095e28aa132c64d0f1603b43978c6107ea099403788f68c431d6c239875d01da143c397831106a2267c1a78ebf08720d9c1288f3f219242bc228893d149e169452a4333805a027c0c5875d29960e7c199824d0d8615d6af6872c866700b43f0809f03164df43ae802d01aa01e4076839f0eb6032406780d30e5e159467794b30ee207dc6bc8f1d06660a942a98363272a53fcab14363818610e41b1832913c90cce06184730d661434310833300b214845a986d306ce236419383cd215e40549a683e307e20f4488c418b805a035403c80c90a9a1cbc04f818b0ec2158c1cf8575050a0a3414786211ad21a4e23985bd0a1a147c5eb887911be1b4c36b86af103d15d601687e1013e0e7c016818b0ec2170c067857529820a9406a80791ad21a4c21c805d01851a4e06a80790e5e35a42a98473018608343c7850d251515d604f839f005a062c3b0856301aa01e4064854d0e5e18846b4849988e6030c2de850d0d66147c668418b813e0e7c15386df0dce0a44378802d01aa0aa42ba8d691e3a0cbc3bb8499031515d6016809f0ebe532c06a8079019e35a43488f1d065e3774128820d093608442ba84148c430b3c0dc45dda1c60b8c89745d98f1e4182238c06d1a110f5e2ec83d7236246cc5cd8f0087af096434f881d0f9217741eb91bb0a3e11c21ebc3d723f244ba2dec1af23610c6e2608f4080f701ec8d785211e0103ee18d86bc80f7146c28e8f04805b01ec01680fa87eb030c239850d08720ccc1fa45518f164a2a286c6950d324382239c47323750cce061843924160d8c19486991dbe048c2908fae805b00b4286832d860a354a18dc31b1f720c9c7e0431b86660cb4878402d876a00b20dcced11e0e0b8c76f402d805a0d841d586b081df0094008824f0ede1dc40dc928d25062d74360831a805b1d6c3ae872f26fa0eac1db839f00f2518ca57942501de0a3c361828d0e5a0a0c34884610aa61a4c35387751af200b405680d7002601241ea803d837e43241ee9008805b15bc07684390b16188c310803d01ae004c016804907aa154201ec02107aa52940c49283007a15460df90e121be436c76885510a36048c2de41bf87b60fa481140ef87560edca12946300f20e7c9be875b0eba030c07780ad15f6035c38e8013009211841ea81f71e3a35e45a98367064e42bc465911881df01e406180ed284a518c397843900ba1f2c78e876f0ee24a342308cad2a864e7435681bf1bba09c40ff88270fd203bc054912d0aa2449a077c0eb0b3603ba3e5c0c308720174905836306520ccc3598699225a0d9c24d849f07e206249a6882911721b4c96b850f26de3b7a3c4c62702d2072c0c7470b96a6126c5d581f70f0a49fc313879b08291af67f190fd065244921b1d0af214e0ca47d940fb80f603ec28683b506c514360fd83ab0ab10d8e14e8761060a054c142839f06c503ee03d83b501f50ce6a5780ad2aaa035c024890e81db03b48db40fb80f60eac1db839f00f20b343fb9463284a03ec3b08363051a0ce4230827d09360f441b3850d1a3d0ce61d58079051a154c1db87f7073e3c7419c8439015a035c02481f716a60d9c2578485293d0ce678e855306720d9c24d840d1af243441988cfa86730ce4196912e86c75094a3182cd0d3a3c7423083630f061b242838afa8d3b083419780ad16a647bc06b45dd9e0e3c244698f048bb3438487190df1da2201c86d43638ede322c10683630b0327c43d789de8aab163410685548aeb3dac31092530b1232a22aac9e313d627b49f089e68aa7434c4c591968a1b1e848684367a24a436417191a886c70d9c230427584ea46dc1b18f8c89ff3fac79682fb1f6513a686c91a9097f0bec7c240c381864412239d0df05c644aa238d1bf237643848968f07220a1a6482944399fd60fee7d982e31f810fce34c949524d50cbe1f9832f220e0c9c89743f3a24a46ac19590fc865f0cd419790f087af1be438288d30d3a437a1c9ccaf0da50d9e94686c90a06141c2f443638aa646c21b0c30d13390d5e8db90dd05f63e2213ad5990aaa15447c3420d841a441c87883311f7108361068cf906563fb2106d12f066e3f020dfcd5b161e16946ae41afa1b60b8c89340eda2520b8c86e40c3a14e0b8c878407b818601ec04f80ed037e4804af380d5035d06fe0df915b041a09d411b94850ab207da13ac1bf22b6457434a874504ea143c6728cab240e) (q (ReplayFast.packedGroup 6 0x10e4148828d0ac6015c23985bd006a147c5eb887b0fb2021c132827a865f027c035827f065b0a44106427b8aaa13240db827a86530eec148834b041909fe07d80d51ad201ac07d80d500f20324067802d013e09fc147834b03720eec1468555055a10e43ef823103e208842c081b717662b5c06f8b8a855b371c76a83c884ff01ac04f828f00d603ec04f827f01aa01e40dc854d0ee20a441468693243a158c91993a284ff03ec06a807903720ab4035824d019e153404f832905220a3434984d50ac61a9c238827f0d210ca607d80d500f206e419c82ad80d6093407d80d500f2033c2a6802d013e0eec148828d04f20d243498c8b266d0836198820c84f707c42c0420da3761ccc8de406b865a03ec06a8079019e034c0168d69214a030c1eb827b088623343b8806b08e60acc359820d0e7e1ce43a2856321c244b48df85bd0e5648ac268803f0b7e10e4050805d244e02a400d8d7510421ef41ea858102ce4612106c0d500f235a406184730d66143422182b30aaa1dc4466878b019e034c2a686d111b6205445e8621041a1c9c3c18573272a4e8c05085bd00aa35d401f928b06c6096a106c20d272a57d4a60420d8ede270c10689f511e101ae07d80d500f235a404f80cf005a0f5c196827b088615543b888cd0192034c37a82a90f261e5c1fa93a303721594156806b13860ca41e186ea80d7160c313806b1756255caaa4329938608344fa86ea84f7027c07d80d5005a0f5c03c8d6901860cb42a6827b08e61434359832f06521ce43a2856321c244b48df85bd185648ac01f8439244e208443a922d09cd0cbe07d80d51ad201e413d809f019e00b41eb832d0192034c485832f0e4e1a2c34686bf0d821af49d087c90aca180c1f693a30a660aca197c0d500f211cc06780c901a6083419784bd09820acc2aa81f72982018c3c795f5157e2aec429939484f7027c07d80cf01aa00b41eb8d69065a01e406480d305520a9c35081b90aaa0fd42a883290aa613ac8f8956d2ade307c35c87c90c3e126448781f72aaa08c4260827b065e0d9c28a87cc8aa70834611823103e21304110858106ce06dc4fc8ea48aa3027c196802d07ae242c07d80d500f235a42ba44eb8b7e1b940458ca90d211266ab586050eed0f5e19683398736027a196c0fb01aa01e404f802d019e0eec46080c3214a0c449b4854d065a158c2de84d106720f5c239850d0d661ce43a28a8521c244b48df81b9007e0d4415284390aaa017491380a910421ef440a816504b60f5496443d781f600b49b4876f0ee2027c06a80cf0776230403c80d30dea1b8c2a982a9055a40840dc83c3172e12640c4849d07ad12661a6810b07af0d9ca3883f714550f0e013818f0b0206dc3d58986867303ec04f802d26d2035406783bb11820cb42b1876f00f2030c188878b0a9a2bfc3f486eb08e6126428681b925160a9402e88f106a210e2196c76f0ee2035403c80c3019e0eec188878b299615949d18cd70dea11cc39f850d2516016402e81b908720a940da834d0f9623c207dc09f065a03ea198c7390e8a46fa07dc02d07ae03ecb1f83d7013e0f0c0a9802d06620e9c19c8e7887af027c1e18153005a0f5c07d43c381f60cc404f802d07861c2c1d9809f005a03ec19883c30aa20e9c148828d051e13ac03c94af1ad21a722a8c09f005a03ec19883c3074e0a3ca57847180f200b46b4855111c90f0e1cb834b067e0d241d080790e0603b421c847116e20f0c90185b488e3048c14781b8866303ec126802d013e4da4198815327da0a44146828f0f3a522436284d5266d0f5e1a583491cf10cc601693690f1603ec04f83d705220a3414784eb0e7e50841988119027e033403c8d69087216f42398f9f03710cc6016963f013e00b41dd830105221cfc850828d26d2487414784eb0662162423843318b1e3aac89491b906623f9a1ebc02d26d203ec126809f06963dac3b782790d2103ee04f83d7074e03ea385c7030e7e0fd635b872681f70fd407d83d7005a027c03c870b02960104aa280d708860aa406180ad0e9620149f68e790f3a1e0c393480588e61434221921d01861e2c39f858b25161cac10647dfa6fa308a385c09f0e16053c03c8d6918451c2ea31942501f60f5c22186eb05651a762f880ed0aa216d45b84581a02a402417190348aab447c8cb82e321a5154607681b9024610e461180ad0442043207dc3d7005a027c46080fb0652054c1cd85f10a1e0e9c03c942528c60ce406193c7087211cc28687450d6644b4913882911721e9436a43298e061cfc35b839b0e4d03ee04f88c107ae00b42a881530736242c1d380790672030c21c80fb065213047294551813e23042a8814f019a2e8a2a8c09f11820f5c01683f512160e9c19c869d0e561c9c360858a87eb027c1cd83d7805a027c2a883f502a60eec06380d1060200b42f8936919ae4fb437a809f0ee21dbc24d84f729120a943ce87830e4e0cbc1eb858120410fd604f802d0aaa1cfc9b4878b0e1604fc0a580cd00f235a41fa80ec8e17027c016855107760c0406880c70aaa1cfc9b4877115fe550c1eb872b0e4e141c34686bf0b161f243cd864d0e151f261ff92988e1737649ca82b287af027c01683bb05aa4da485083d7041a0cbc152921d0e15155604f802d0aa21f2437186f520c61f7c09f80cd1ad21dc44e187270aaa) (ReplayFast.packedGroup 6 0x2c9c59d863d03d6121c9cd802d120e20241f08b2e96db198432f86fc8c172db439f8c0915b2182c6004b4f8886110420d83ed086a016c0d4854710bb21749b34547976e139c5a794312a96151c99344e792ae1eac60a84e701252ede3d38b4f287a50c25d5d45720cd2e8e4ab8b4f969e387a226c7810899211e96a884697374f6ca924b9584c253525b6c7a717bd2d968ec81f6969f1e94710436f8f020dba551caa319ed278e36f88470ec621344f14b398f020efc9434b2f90b6115a21bc741086d10e621c850c961f140c28385ea93d727ac5934b078c8e4e0257fc6310bfd2aee86c83e322f9270e61389c29563350c7088dcf1b9121763d387ab194905ee42e817a95031a2c3938f6a94b716949f588c311562782489cc31296a244a2c0c5bb0b0129262d28e3e94471e9c59f41a5892a0692504c73122d927e63c1933292af1eac4ab49f58f4e36aa4f8c7a7165527b6332942a93d71eac59449e98b9214f24f3c71d08c1055e0ab853893cb1bbcad949e3922e23d24f0c78109164b720e3c6650f56071a4e4c7a71ba9240e3d38bec8b3316c4481455f8b32157a478c59b11e126ae39d93828f63011c79a4583aa9e1ec20afc53302bd10865db84208aeb15d42c147e582321f920dfc3e5037d2676017932487af1a549a2418b86aa062a1afc35f07ad263e3478d0493170c44728446b83d611aa4c3cfab1bc911a622c846890ef1d0443b49838216022c9b949578f4e388a4a5c7192835248e24e91608f9712042438c5e8e0711bc3e54217843e52343818216921718aca3949038cc202dc33d48ff8b6e16c4712459f8b3e024a2afc385016e03842a281350abe1fac32a8e14878f11b41e347c18f822e9244bc897111922de45b8ad691f72e2c5268bdc82ff00c40bf40f18c5a03c2478c0e12c3e1fac05b961491a718ec46948ef911a4822472d21917d9234e331817d09b6272460d482b8e0220aa465c6152565232647d87ef11830204ac7458fa6be163a45fc195261d22de59e8b2917222bb2454c7a51c5d222667e924b164921c67318b911c091d2ea38874a903f38b440bc7a91cd5201e3d28bdc900b1dec46447e9a62e4e12034c06922a1176e31892ae83eb0d341dd409d8e460272007c00f003e07d2007c1f50032003c00e806319b515b62ed856c88c7169c23147e19c8210b46c747df8b6616e471247cd8f9a2faa210c42123c11f36726842d1b291f2e243848518691f260a983ba818b07ac062820a8d731ae4570479798ee121c6fb474b931e1d2a3c9cbd1090e2dfa39fc73f171906960d28e948e97512462c473f890e2f7a39bc5b9010200141dd8ef28e17020462447038356126a368cbc318a64e6c6c346bd8c7a54ba078c66301e11ae62438b368d3b05f42894693824a04ac74d468d82523c9a339c2231ffe19ca2c0c5af168501ee03d85808c87031c0f8946c8c431e9c71744e5806a13922e5d2c51c8916f62cd85b11c79167e72695d918f5160e7388e671cf61654742416d82da0f4a106c20d214116068da8f030a3e46b22bace4f0b3d154e0f884ca8a67135c8a144e989d2590c3d68b4881f703ec3d487af1cf9006600c93cc81df03bc3d485328aa3004427a45338f5e2dca28ac8890ae602820a6c14d1dda3de409491588a1b510c609441d844207f21fac41d07e913ae00a8027031d13a6b218b7089cf18dc5814499abea043a238d2051e8d10e63d3944e883b1eac47243f5a8822dca1f9c0c910a607da106c7ad04190f5e09e806d041e55521e4c20f0d750c2e3b581450ec503e618580f887873fac16e8fc0878336f42138bc0875302047604363878241aa19cd12920a23e2218dc31b1e350cbe18892b6865b0c9c5a991a8863b1d748db43178d2a01743c7833725150ab68d48b5321250196032890284ff0c749378cce84f70c5ca0142758f1e0fca132c0590e6d0896321864d249d08363d58d4a838f38dc3d78e7a81f738d43d38e3881df2d3404fc7a7169101ae2f48760805b01ac04f802d055a03ea016c265044a01ac016809f01de071c14e873f041a0a7414d81fb04fe1cac1d495f304f5071e035809f072a09fa077c26500d60d8413a80ef038d09d60358361049e0894016809f068a0d0c1068c8b13d10996016936900d6027c1d3827f04c9089613a809f005a01ac1428361065a0cfc1128275013e00b4035828506c20cb419f824d0ede071c57f86c30d210cb619f9369074e0b32112c1fb0ee2233411243299dbe3c1c1748ea284eb09d407d806b013e0ab61d3827f8ab207ea13ac02d26d203ec125806b013e07e40fd829d0ee21dbc57f855924fe0a6c14c8171009e33b45ae928d072a0ea420a864d0ca2126c04995e724a2172c83b827b04ea10742118bba81f701ac04f836101f60d14077826484f70574a4440ef83f207ec07782d284cb01ac0169369282a027c03583610d6203ee035836101f609940e3c24f03f207ec3b8876f281e0b4c64581c684cb027c07d8395013e01ac1b083431916093c0fc81fb0ee21dbc16881c7a5061a449468651038e074497040fb80d600b49b4941501f601ac166836081f700b49b4806b06c2027c1cb834100f213a43d089e080d701ac3f080fa80d7027c035827f04ca4df41964265813e00b407d80d5019e01ac13f832900f203242a6832f051e0d2c15681b90e16)))) (q (q (ReplayFast.packedGroup 6 0x36f45b98e21156e2ad4651948f1012202c40686d9109a227497e8e8d0eea1a440d294e11fb237b20d2cecb0b26098c73e8d6d01be1b7c3b1870d0e3a511474340f780c2082408481872a8e0884a9684672c12098c07b94e1034a0c4c6378c9118c6113462a431384c60c4c6bb89f517363622189c63704c60c4c59c948e862718dc6e48ab11dfa1dd470e41a593e2288c57740f7841218dc03081870212551c110952d08ce582401683af04c614a4a6a824b0d52069407b89c11922315434895250dbe09f446188c70ec60ad445587ff0e1a01d43d18617110d03de31b8313291e203408a889d1186549454e8d610d220ef473986df01ed0c4e0c98e111a8658bca9241a595de2c5c59f896316c61a44330850d1d95018610481870212551c110952d08ce582416a863d00c253841e887a70ef6028c0d28c5118d6317c216941f032a0efc4278849109a45e41c488fd122e4acc3be8aaf0f4506960c381092c12551c11082090c7a0184a7082632a5a119c3d380a30ef60c44118802d075e1cbc16a84a5032606946bb8d8508ca0f0467b88631016204441e88b30ffe24741c5877d25661e8c5579152834b1dec1e8863d05aa10b40d2943d03d6523c51a8a39120e202c40883e1116624742a59179248e23443d141a583262edc3ba876c81472c9c5758b3116062cea030c209030e0424aa382212a5a119cb04802d075e098c29494d504961aa43d3831300c230f44dc8c8d0ef61a4476586df0b261d8c386871d0f46325448c80e32b490186016846729aa092c18986a90326110c408891d00c228643bd94010d21018623381930886202c3ff880910b653543548777049600b42168061256605c41f081fb014606942bd8d550d22103c32095a8834b07aca6a824b08ce037c22b884b184e3f42051ca571a7e069442580a2862718f45938aeb12b62c4c59d939b085a07ac4048b2f120e216c227817108ad08260c381092a8e0884118960904c60824a70831315b2304c5ef8c01171a2f3c330860b19ee267c08a93e717ed0c4e3d38bdb17822f2c5c442098212061cb04954704623aec11083af04c614a4a6a824b0d521ddc3488ecb0f0e164c36f87630e1a1c7436085e9086206441048c09176a304c2bf8b8c841308243d38bfd17b62e245998c0484131e9c56a4187841208e40c34209821250b4104839729c21114267885d046210e4189854709ce42f2131c0d522ce15ac353826286271e9c31e9211160650ba104d42d07ea00b4084949d12a2211c21c81870442270c42e819301be254c1d384c708ce082440587ff06261f0c1f383d90e26028e16a94d504961aa412f86910eee1e1c13e8415125e103c05181fb05b6181ca078fd51e523f5c34d83f88f87527406f84390f861dd4a6a824b0d221e1c13e8415081e07ec16d81710c0e503c4b9856b1fba3cac8f58fde86270fd4a4e885d01be50b4016840d24fe0f544f781fb12ae0f9c1f28f9d1f2e3e6418183131f35255e1fa949d10ba037c42549538212128c1d384c692a32544110818692a350b44238439085a18f4a4e83f5005a04244e1885d0326037c3d392111d4a110ca1e81eb15ee241c404942f00ea05c41f0885b074e41f422b484b87aa103401089ef05a63df47df445783f6103c22b94d50d521a443c3827d082a34647be48478462061a3e1c4390f864b7c0be8e0b1d191f9660e89508f973c4c348473f8ede1a446b382530ec61c742f4430f8a663b2c230416182c2518418745298212128ca9644c59852131228cd5c52b1908961d780d5061e15ac1128ac28a1b164c47644c58fca399c2d68e7a881f0344ac141a7881e069a0f1c0e103c5111608483970989110ea4781a504111106975948e87df1b8cb1a426b89ae135429c41a181220682130c64d13f1094e3c1864d1f9d061e1d38186834b34fc59d80df18d5061e26781098ab6110c11081f9231603440848445121e08843b8879b0f2a1dbca089633004e069466d83ff2c264f4a084c443121e05c411081f901a2462ca838ed5083604241d78ddb12a6119c0ae94d504a6092c150829f04c23be402d844100be1d8c302961b030e135cab8853f032209ac4c48a5714762adca0f83bf07de212a135c26b0f4e265454e9319152509ae3d38962830f1a4436083fe8213110c48782212a0e0fb422083a7035209ac24a83f50a32061c0fc80d12316057430294d504960a8414f85290be22a047638cdb02123aac005850d010239a43d28e668a33110c76a822107da016c1d381a916ca09ac0ec8495231600b44ab851905a653541df8287209a2eac4ab444388862d3c65b83af08820fb421a805b00be1dd439f884718d6328c5c489b71372317c3bd87cb13c61a42423cf4f0f4e31bc5778c9118c654943c08481108d1cfe02f805b086a110439f954b182e28dc7108aa31bd928de2208b4f086a016c02f83ed0eea1cfc60b954b075e1dec60d876d287a4e6c51b8a3b10221a4448e94008edb295452b8dc50d221b7c1cc87631a7e1c34a3d876c98371cfc02f805b086a2ceca1e8b30982f2f6c5e58c128e7f2d3c1f6877500b610d465b873f0c6e1e9c5118ab127362ce658181151bbe230ca924ab194be298455886910dbe0e62511c637166a2c0c511473f80b610d4220841b0f4e2f3c39f8b3917bd2ede70c8e0d1c4254446c24b2f96e6) (q (ReplayFast.packedGroup 6 0x22c26a8017003e322c90f80d9014229a404084db1bfe3b8c18c8f1887070a0c31b80d500521ebc4a489af14d6272c461811527362912141c0d50052028c045897b2c0a1ebc4c440d5814603540148aa112f509ae06f851881ab0e0c32495f701aa1354045838304d614ec01489c30506252453480810b7200142e089a703261354045853b14d218ec3b894bd148a3c049cd880b0ffe221c50242838f5a03564af84d501160e0c135853b151602040148a7b01aa0e542bd82832342088c9b089bd0b26037c23b8518872b4d841ca8a3f0116170454d84d50a762a2c04084db1e0212dc77844138a363c3a135c6490146022c00b801f0142171c37a826a878305f48fd438397622acc014876881ab0e0c343801701a90e0e014807928c626c41c1857d08b610e21c1d463136200b2084c977184e16443ae810881ab496406a410980c201e400b8687021100a6030802505a20e0c014819f80c201e46a981da80531dc405180290826067a1c1c771014658cc0fd419f87360ed44e140a3919a028c8c38383033e110c9224383a30e028c8d087710e960e0c1e087af14750f061c183c10f5e26e21e0c383078210e63d78a568783066c3c0808b09ae07ac5268e770b260f021c1c08b09ae269c5168a45088a066c3c085931ced028e10e823101450b8625b802c8147028c1c194c505c10e0e051808b09ae0094345801f021a25dc16985910e4e1d7416d42e18466022c1c182e10f8e17c4206c7210c310b868c380a3072a0b821e0ca1913fa2844543899a85c3005c012868700f24964168874b093a0b821c1c0a3002e1a1c2998f6b07820d741a881cf80f2042692c918281ab01e4012836105da042416740a38d0e028c06a801724b235a41c18079039e110c8c388cd0e961274845904305be41721c1c08b0ca2028c20681cf0886135484d9187046210e21a9c353070a0e0c4a444398116035403c94cb0b26170c21c8a0514321ed450e44398e9600b422f8444881b08ccadc40a3aa0210340e784430872322c06c8f6b0b26009400b80d7016600a400f80a3089a28640168939095612dc4fd444d80c22812206c1cf088610e47b58593004a005c06b806109aa426c05991871d4e1d2c222840d0059111653b89a7145a29cc86b8a44881b322c06c8f6b0b2612dc2068459026a295c30789a28887005c014868f1306062221ccea7039e022c21c85330e421f1c2f84439839e009400b80d70783018404585851b720f041b28721230e1d2c223918700520f4c21c87c7040d10e68d283f9a3120f648cd43c194321ebc502437d8f0228ea0e7c1cf002e0094343837d01aa0b3c03c83aba4b2076a1bec1cf135e035446683ba850715ec1be806100f20ddc1bc895e839f022c32884d5004a005c06b83c1121a540484d8061230e00a41e9868b003e0a0c2bd84470de20eac15782b50606060413d849b03121d2c1fc84a7039e10341bd8fcd196a028a206c93908b225021fcc94914ee269c5168a6b1216373a1e0c061230e270c24d934a877b0ef4619847b1a790ef6247847918c90ebe0ca93fe86271e040cd8e76861b0dcc189837e86130354186409583b60c2404a43ad8b4e168471643a78e661ce48e34397872e45a48b7873522e10e5e1cb87470e7645ca1cbca0922d50dfe8e987430e9e475a189c73d0eaa475215ec7410e9a475a138c27d0c3908f61738fb0844b089479182fd1f69089617c82f71e6107960f282f905ee3d320f2cf3d05fa411a0abc1570a7d0696902880108e104261a28343191501862ad8060814726644cd802a80c30424051954704420184051877102120ebc0d28e6d12222374466822529aa092c56186f10c521dac2c9873f0af6079455389891432256c4dc8a99151205f40c9866301020af20f2cb6d0cce230c46281150db2079413886dd047a329c500939b12dd09c637e8a97179a294a11ec6dd1cc22f4c9eb896683cb24a449c8e610795069603080a3021254b41d788dd0a5232dc0d28309114a18620d2c24f06b20d6c1878c8b0e7d028e1d380a30212088426740a3874e018446e80a303ca0dfc73689c30f0a233408484c70ede1a4412981a504fa55241f741a587aa103400d8013034907961d381e4840f13142da8b5516be2dc20f2c061014639b44e18771119a237408484c703ca13ac3b7869104a656f4371953e83cb00b48b3876f040e32d40df824b0d22094c2f881e5098a16d43ab8b70840f1dbc128840d07aa1a4400d801304a6069605086e30569028e1d3806111ba2334084820701460dfc0d28771062635d411e41a580c2237410380a306fe0b54252802d08ca218c41e8861245e04248b3831304a606942f880610f061ab4188810905aa12940fd80d10dc609e415a851500aa09c487c927722110c4e3b7831286ff28543d58a1a862712cc34840a3840e04242678061119a237405181f10ac21dc43b796331aea1a4411ec253270e0826371963081470f440168771037e1dbc8b380a30412092c1f783ad08c1028e314864d27da079411e84c50b6a028a104c76f04960fbc230902113222acc1bf8092840f042425184c683cb07941f383e122ed079681383d9205506fe80381bf07ce0f6480241a5898a16d45934187a602079410340f78ce232ac2f540618212098c0c383af2c1254b4aa384670442082403080f71cfa) (ReplayFast.packedGroup 6 0x28344b68a071a3624d200ac027002a0432116c22908ce068400e822d1486120424284871456277c4d281ab08321e1453e87a5073e29e2116c47908f611d423789db13422ba45134229942a007453a8a5503c31164016403d837e00f20edc7ad01190686125824f1e49043606a82231a65008e37882ae803b0074030807900461174086802c8047008c0ed84c103c2068452a87ab14b1078634491a124f21dda0edc06100f2093c12581da83bf0b9c86a41cf85ce433a011c0230343018403c824f04960ed40ed40238046296408687ab14a9043634488dd03521dda011c01d00c201e4127824b04a21174011810d03424324171911c8343043400e806100f211741258027002a114468e90d909860f8c0168d332059043600e806100f21174127824b004e00541289119215e0f6c1f1911f202a130c699802c80470074030807908ba093c12582512306008c8578553130d008e127824b0046114477582d721b1008e12582511935007600e808d0f5628543d288dd144100764ff806100f2093c125801d13b20e8c0ed401d877224d40308079049e008c00e831105760ddc0d08999021a037c1da8fbc8343018403c824f0496056e1108c2281ff243c00b8dad002e3b54319809b01fe50b40ad8ec700c2262a0adc771250503fe04d81088133462c03c408d8132314c05a8dbb01fe3654afb8649011903fe07f809918a602d46dd8a1b021308b493c8017045a19bc30f867100c200946d682132822421c24a8f550b824f4a04cc10901323652084c0b51b7608e40ad8bc3021202cc0fc415b816a53cc6dd4109816a36ec46e8dbf0c7a064c3bd823919ca19c493c8d9f0b2636dc2f981091652509ca5c8da91b62198c26d92bd11dd042605a8dbb047249e46db8ce51b3e19c40d888dd1b7e018408c808111c236c42e08da92ab6136c762936f1e9104060c9958d0a32202c25c88848133040405a80988203005c23d80b51b7608cc5e1819303fe286c368880b10221ea448e8dbf0c921dc43b784611b6e04042f9863107de1b8c20d843d01261e0447a81e08203005c50d87a9251a36fa07fc0b52a0236ea06ac22303ed02d605a87af1b2900a61178028816b02d446689ec816b2f0c06a80b518a6361c11a80ff0202106c0fb817117e504061d084ce81ff03540308079046a420c1668de0816b005c06a806100f2286c11480b51daa03cc9cb92ad03f24c74024933d1d8e421c91f8da90a22077c6d88597184903ce00b8dac81ab035462980171b0e08840308079143636b40fc81d91ad238ca06acbc301aa2ca46c3809319ee045446195251b521f7402d8d87012633dc406883508fe01841e884cf06e60e6c69782cd2106037c82c833b20ad03560ff8b290cca50b436887850ee204546db88c30cbe4a8c2b98d9e813336ec8d0808d8f5236fa045cde900f100a600b839d088e0264328808d26260684079815a803f005c12793aa802f007c014801714c22894045806100f2028e22e802c8117028c00fc029002e007c06a8abf0f5a29fa00bc017003e03543d28850802f1a3c345868720422a7c00b80a2803f007cad0808a804b088c0fc401f803e022c01294190b9a4d0c1118f6b0e4225da012c025014700a417a4025803e005e4d78017004a1a1c03083b901ae0b4403b80a30746073a051c08b09ae042200fc08b0146007c54d95f314ba01e407f802d08ba287207fca5d09aa022c2e2895f00522afc2e092012a0203546058a8b132229ec55489bc803f1a2c34786872042022c9038029002e007ca5c95010142035407f95f30b8201e41a987a51526258c39b899481ff00a454e87b314d5035604594b9002e009403082390ce2170407f40a38052022c00b868f004a1a2c343854d0146408490386f7297254043d680d500c208e407fc0d703f1035600b801f014200a426a8a7f14e629a44bd89490d9e136c4da40a38146022c5598aab240e2a2c26d86870d1600a437b8abf0c5e022c26a8017003e52e4a80895f014226442d680811e2a1e3cad588ad115e486c3e788cb0f19028e014868f0d161a1c33290210f4e2afa014c02901aa028c347868b0d0e253c06a80a3139a1a2c34780d50d0e4082014c017004a1a1c030807900520b441d54029876600a206ac0290116173c9b040a38116581411d80d50146135c0458029020215ec76480d901fe53bc1418a77134e29ac2478a290b523a2cac64283877200a211dc0a300520a0c4c4823b14ed0a0e06a80a309ae022c01481010af603fc2e884d529de0a0c8c3909b047612845168a6b297a16a48e08489134d0a0e01480a3077225ea06ac0a30052178c1dc8a68814700a42f180a30f5e2a22051c0a3094a135c0458029020215ec23c87af09ae022c0148101233a1c3407f85d109aa26244dc9187213653bc51d837d09422a9c54c819b0f4617cc26d862d1236470443e851701323c2a051c4d7011600a408080ff0f5e26e4a778a9914a2234c50c402981160354a6880d50706028c21c8a89072a2a64141802914ee294456d8a18887327dc06a439581460354045960512b5028e3d780a28707022c26a909e81470e0c141863701aa00a405180251292269c4c78771135e15ec5398a6b0b62272c52282d31186231c24288ab10de0e5438687a30c261e045168c190c9a1e345344395929218dc4e588cf0fe6))) (q (ReplayFast.packedGroup 6 0x11fe16a8ce088f30b545cc447785aa2bea23ac2d51ea906d616a81b488e332dc03c446d85aa4f3a166c2d505990e261c4807888cb0b54a124461abe601e222bd29b00f11116a42807888230b549c643bb85aa1ac2182d16700f10c0e16a939886030b549b742ff85aa476a168c2d524e50b3e16a923684bf097c03c42c9860601e2105c30500f103460688078840b0bfc03c41b3860201e20d5c2c900f1031e063807883530b541dd419d85aa0b420cac2d5059d05ee20d930e82eb06acad440f780be114407b817516962bb43d48ec282eb411411b8141194a1ea463d40f781ee2d2c3d48b75021254040ff88b682131dc41e540f7aa0241149408237284e4bbc98494b90c5219c40fc80b301ee39345f58e371c5a38fc722807f8ef601fa07bd55b0f5239fc7358e8f1d12033626d908d0b2607dc0fc8171019a054c4c2807905e641ba07ac0f50b19037621e83ee80ff165426d86630be603c4904888d11224af441181b30bf9017e2288061047219c42c98ce529e601e4084817b00fe2fd4702939b101a017c3f895570736355c1668f432a5501fe228817b0212018411c8671035253cc46e807900fe30347478e1b11c24e6c740880d0b82017c3f886fd2aae02dc1b988c080ff11440bd8109047219c42c994f311ba129407b8c150f6e2ae455e81930102247c711939b101620343ff87f10e2601fc0b8817501ba10440fe40f782f604240ca819d01ee064c5a3808c81ef28f40848195115653cc46e877b01ee082c0f5844481ef08e4337861b29e62374030854d01ee11140fc81f7090e01243d192f3254d06760e28115047219c42c994f30caa194c331819d17fe17049888c06833b08e40c9820508ce06720cac17b021208e433885930cde18a444087fb032a1954331820b0326020438992b30bf24a42105c17b021208e433786290ce253cc46e8bff0b82301c22288050c9e2ecc9df8092832b229c11c866f0c5248542ff417b821208e4338866f0c5233940d494f311ba28f456b8b7507962d5c3bd8193032a2d8459e81eb090e05ec45386bd011905ee08a88ab04161e8c06c870d02f506562f981930ef617045b38b3d09f621fc405939a821308e433885930cde18a467281a929e6237451e8015011a04245768b8b194a3274642877b085a05f42898615032a024c6368453191e170464b8805277e30fa229c6bd105a1e32051c06100f2028c0464451811a114403080790146387a228c08d1c92078470f444f88da203c4214309861201e221ac0d50e950fb687e8eff2346469c80091a885b30a641f6805b086a1a0416a9225005a0b64178923f00220b44025844f07c2404c1728f3885e30b542ac42d985aa489401682d905e20b5491f80110096013c168844f07c23cda227c44f1eea0b647b3444f85e20b94885444d889e113417882d91d3d113e22882f105ca113a228cf7705b23da40db8f36889f44340db9012889b3a841728edc888b201c5ef4443879a1c1a207c1b72926021a00bc017081d10e600b87ca834f005c0d3441f802e279a20cc0170c850fce00b83f287ff005c1ff4415802e336a1edc01719a50f1e00b8d668767005c65643ab802e32ca1d0c0171ab10e7600b928c81eb005c07a4399802e3b1a1cac01719610e2600b83988707005c569437d802e47f20d6c01703590dbe00b94b086af005c3754353802e4f1a19dc017210d0bd600b8eb285af005c42942bb802e1182157c0170d2100ae00b802a850749242b54141804a19bc338861f0282084a128c45d1745093612690ed05be44fa126c2f905ce42da10cc35704320be417e8f5a846b0be417e8f52845b58345d78b488453005c7638214843343ac17b8f9283cb300c61141c183ca42e20c1c061038100ee01d818281af035c01083d483830e6c166417b90be08e438480f6804f4cbc4c14023802e09842304015804e0074126824b045229f40e0817b134a00549a58189045a126c1a687ab14f2111c01141c1802a0074013821914e218ac1168a03045229f44bc84eb02fa28ac0ca841f14860efc125824d04a21e0424083fd204a1eac427849b14f20e24378839f2b22070210cc01d004e08a43b88a7c82f7009c00e822d045229f450180150432290c24381eb14560efc11a828302f6114a141c2351456066c521848703fe0efc127824b04a212743c0907107ca2ddc1fe423583fe28ac52183bf049e092c1288171046a0fac24e9070846b290c24381ff1456092c128849d1a020dba116c01d004e290c013801d045229f43c2824d04a208b44d281ab087a1052116c1eb090e009c00e822914fa2e5c3b88027003a25e400a8a0311f229c2114c7a7002904368f38078804f1ebc00ac01d004e08a4116810d140600544d2950112f2290c11a8945046e4c24a08423583d6064c9cd88091016216c3ff808f14ca4aec9038a79022e29b210cc77114e104361148015021a08d410c950112c9086610c87ad1375086610c87a9137d086695d89a9268624ac127824b14de46844d68adb06c208644d94235821a08a40d08373046a0a0c3d4823b14be29bcb029361208a292c52785df127a346c5234283aa0225d452687a912e207744c94235821a06841b98235229e08ee2148459078d08d6114950122e90436114810d0f522882086c0151332076c537960526c23a9c2ef85e51416) (q (ReplayFast.packedGroup 6 0x1386a8092bb26861f9418080190a1a06743fb44df8bee11d43d492bb26860254a8087e509de137c2708081070213f428c85ad09b602dc46088c90fde05c468b81fb096a0c0478045198fca312a27ec4df268602543d4847509c20e04040863b0fca2b6c22f8c9110d610ba270c63b0fca2bbc572864915ba05f456185fd15be22bc3e783ae89bf11d43d49343012a1f9426f8aef15ca58145738add02fa42a448944dfa5761f942fb84ef08ea18ec9a180950102137c62585ad09b62e9445688af24361f3c2928615038612d425c90a922ad137e23a80810f524d0c04a87e515b60f0400a8c910ff658143b783c7038a32241c48915187111d63d492bb26860254a8087e515c62e0463f89a9190e58143b88c81190631243188663085205f4633846f08b211d43b783c725fa4c3c1c488a70c2e30dc455930088eb198c1c084bb26a621a2217d343012a1f943248ac30ee2316c62e8adb188503c633f811d01e10da63d48e171c22346c70342ed8b9a42a480d8cc504960eca113c0d903d908562d6851881d3484c5b48aef01d22c5a0b0d5032b0e554492882ed02c107b62e690c10cd504ce040842f1ff9025609980950f5201fa099c7e501aa0094111866f0c3e084c06c8773257e003c33885930c52506493c809500fe02cc0b891a1026607b410a8b630bf22da210ac215180202041d48131096a4b620f6c7e50ee6088c8d09419004a02cc93c92bf0cde187c10980d9026617cc06a80490a2a19c42c9862902e21cbc72b8b59151a2a4472f86630a8a07b470342158bfa229c0e2917b181207be0408ec482670f2c6078e650dfa47fc74140958fca0184582847480ff0094059822323421dcc03f80951c5e1f9471c8227283249e45f68e4106d2391a04ac0950ef601fc01280b30ee6088c3f2866f044e506493c861f0c52162c5f386fd1c7638a41098215010213ec2a280d908ce15e444d88a1113a21bc3f989190a4e04cc3d186cb2145025631785f300fe03540128049016605c43b982230fca1cbc04a8e2514ce298c331866f283219c430f8e270b26084c2a280d90a2a37c40f6d17f19e64cac45384e109be071467595ad288a07b40f784fd0e2a1f144748704812b088c95f877b00fe0354012804902e21dcc11187e50cde19c4a0c861f0b26084c10a851508ce025471885e30bfa210445386cb11560e5685493fa812b088c337861f042a009410986710b2617dc06a8049016646843f2860b1be620146a38395069a3be404a460b8c5e17e626d8cf280ff0094059822323421dcc3f28b43169a2d0431c8227283249e45658b4500fe0f2a2f1ce2701022f921bdc37b1295170e69e80e31be9154e2a9872c829b012c022814c8b1740647144555a41a568c5bc41df8aaa077c85682f92245077e16f81de89bb17342ae858b016213742e185890a12186c58045c383aa162a2ddc0d104be22c22c5c55d0b9a19ac2c7861b0e3a228a26ec5cd18150bce17980050b861374756455d8b9a1c842ae858e86ff225422482b685e70dfc2dd42efa70e4c6c05042eb85d60bbc2c58ece85df0bbc1798ed085d73bd476b82eb1e0d173e11c94188b170be4776455f8a0e1b7c9a0455d8686430a163c6ff01520b1a0f9c05903e6331a289c5e7061913766a08692827719f44ce406980d21fa4050406980c601a209cc119032606c4726838509ba38bc73a8e41027238e409d889f0b82186c289858b272a0c0c0da80d3008a0c1a09cc5b901020e1438080b702721fb43f788650ffe39542ae87132b12391a26ed207240239042af8e3888c7118c3f58115038a13722e2c3cb1682136c5a145c3824a047c750437f82460dfa2ddcf2f025a1a322dacb37090a2c2a2d5c7030779168e2d58e2a871f0e3c94b83ae86db16d41b6458193061052116c5a30b0208b22d1c5a3169216cc22845a38b6216bc5a545818b76168cafa85811c6d168e2d18a49169516ee2288e352bea168a2d3c1cd0481057e07e815e8b47168c71e85a71691168e2dd85a3168916d6203836a8b2b0e944f2457daafa36ba2bdc7ad1b2515863d5808c86fb285c951416f82de00aa0c6c18d06fa105403783fe8ab718ac31b8bbe8ab300cc12a43978d2a332a1bfcd411e5e046c7bd430d872e0c343a4837e8aa71b7cab940a38d2e147c7d6405f8146017c5f58553012623ec046455380be2fac3d48c15087a017c5f587a9182a26343d784510c92152e3b7854787de0aba051c05f17d61ebc228822300be2fac3d491a11829017e5ee805f0cca028a189d3ad20f50b56037802a816b540405a41a388be11746fd40b5816a068c22887af26d21dc472241a388a202d43d78dfb26d200b40d182d508ba365216acdfb0126120416a8a790132135471b853318f607ac0cd84810f0218ac2f98cf71426202c2c9952710fe13e41894533a6920624a7f849b0873041c16b42d5845e08745a58c7b00fa066c0f587bb1c6d068e3288a7903464bd43b78438816b00b4466806108a2094405a428385aa1f2206bc2d501ad079616a828280f30b540f24017802e01e20b0c16100f1098e13180788a532e5403c451797f601e2030c06100f1145616a92f283eb0b540fa451385aa1cda20cc41900f1144616a94ae8a1b0b5491244eba22601e2273c2d51465135e16a8d5289ab56dc03c44c585aa4ee2259c2d519c5) (ReplayFast.packedGroup 6 0x2c8a15cc3a329e608e446e84cf099612446e1423f87da0aea0f2cdab0ee21bf20edc685057506963d7802882c710fc1d5402982c6005401481a503b31dbc1e38388805300540b180090ee200a437881a506f642a420c839d083e16ec3b5847109ee17a401183dd11d60a7ca2a41a5801200b422d8d8482c700246e94029834a076400a83b7005212940b18d78805308bc2528029088e127c25341d9876e07640d2801500121ebc6e9802d17823144378845b24c207ac3b893a706f620246da8da7083e15f20ecc0090f5e36120d2c7af26863614016845b021903fe03182ee81e718dc31a8bc481af113c06b9501174d035e0798d2d01ae2c240ed8d2312fe34ac11f94271a4e198c90b8d2509b618c4030934311ba52e40468d511a6220ac69440d781ae018407f84411a5903fe06b80611a4603fc004808c81ff035c03087ad1a45035e0f28c2f1a42113c0d282cd0232005404a80d5044603fc046838300920e140ec80d70352516207fc44f0fca07946178d21034a046400a809b0446034c0648ba7082a19b407f93951a4a348c22d83a883cb0794046838503b6348c22782b9240253cc6928ba70102064c2318d290b82502a15cc1db1a46113c0d281191a4e08e4a808ce524f22e9c692830103de34aa0f2c1db1a46113ca808ce511ba173c5d38d251a62238469441db889e00240ed41a5889e0ae40f28d230702069469380b702323de400481a885730794691845b1a4107960d28d27016e0b3411c81fd02e20b6c1b9950119ca49e45d38d251a56136c15c41a5859a04640798d2d0fca079418381a9059a08e40d2444f9a5a03ce2208015089e30bc0ec80f2889f00540ff856115e20ee43b88b091a5618ac32f89d7174e064c69081eb090e06645098d290b622fbc69344418f5e348a217c4b50059067e0cf82da830f07ac0c34419a15214a21eed1491e49028e01a80a285b30b6403043af8c620eba0bfc3dd02fd0f0600a80f287430054157436d849e0dba0a0c23702810ae62d688c8844f166c44c41c38ea64a52062c48701890426068841882030e7c1d040f18b36136c07881270242225c90440e9915a27544568893114e071426d86632b36046c8bd4009a6861ea40848009038604040749261167d03a63d4810908f600240e18101044e4d0c04a92bb16b21f945b18b6906d203a406c84fb0c76064c404880d1022216c44e939f0e1a1e7c445865916562cfc2148b030476116474c8b3506e6115415c836c86d348e4ac64227a6861f945b192bb16b256841e588d3165504060e18109001211ec3d492bb02020da4ad082271cca563440587ff264636821b4c7a903864aec0808a8f0fca395c084800908f6397c070859b1da623c42a2958d1af6184c1b4881103d624743d1852321521c3473287630eea07b636f82ae8203070c084800908f61ea43f2863b010207b41e08e7301c2168408043c18fca070c3d481ed00120204084847b2b421bf4113958d10161ffc1e08daa87db1c742af41ed8012020431d81c30212064c23d87a90b5a346c08080d903da36cc21492b30ff604549308e168387070c004810908f64d0c3f2877107960fb44e78b2087db1f949a192bb02120024b0281c30ee20f2c1f685f308f6198c2a2844126861dc41e589cf16350fb65a88b5b11a62c8a0e1d3610b265814004810908f64aec3f281c30ee21bf41f689cf1b450fb631880e12c3e04043fd8081264636620e1c109001211ec1f6842f002a1dc4040863b0c9258140c9876f055e2e7c20d81c30ff61ff408a86d924c22e94709442fac0a4aec3b88e59139e366a1f6d3610b260424004847b01c223c4ac6880d113a5114386837b802a0f1c176d0a90ec50026084847b0f524aeca8093430fca002456c8bf7180216b417688f11812173426e95a109de303c26d91ad226a0b9c8e642ed8f524d0ca80800915b24aec5fb87e5180204245ef8ff3181213741764009821211ec95d9343012a540425287e52c0a4d843b8859309de002400a83c70ede0e24089849f07da2b441bd8fee87db15547f88fef1fc62f4c25b81eb08b256042ab8bba80135814084847b2a024d0c3f2800912fa2494478898086f70f2c56784db159900263f293432a02042423d96050c920fb422f92bb0ee213bc04a84a50ede0aec1e3839d06f6002421743ed958e2eec4788bbc86f70dcc1c083750ec61c7c562400982124aec3f287712a022f4c3248b9f083613bcb02847b26860254252844f0976064443380090c4e11ac28582ef06f60fb2217d1a306f72b0c24e41098f524aec9a180952a021f9423a810915822e0c7db8b8d2c0a1dc45c28b8725f618b41bd80b719e50deea809343012a04244b287a9171a2dec95d87e50ee213bc97d84a516fa0f1c23784590ede0e2424f91a282131ea49a1809509be0dec0848aee86f7137c23a87a92686025421784e1193e26ccb0283c70ede324c1c4837b1875138604092bb26860254a8087e52b4209143ba877103f6005488a8c9119320abc0b881bb0ff6071436f917b0712484a217c47501021ea495d9343012a1f9421784e1048a1dc46488c6f016e116c75144e18702137c23a87a9268602543f28c9f0dfa581405b8c931182313c3f587f10852117c0e2886d222e4e7a217c38108ea020426f863b0f524d0c04a84e1193e10bc627845f10d5))))) (q (q (q (ReplayFast.packedGroup 6 0x50b2134c7ab18a1092622e8004842f08e4016417f842e405c8908ee1223609243fa817e837f00141ea81be849b0dd41bc8b4a834b1804100401d803a069211ed0e71f220bdc8d44235a32e0ba47bf42258a3e2f5c01a8e9c843f3c8478282e71dcd085e87e82e521e5085602794068403016c1b341e59f8e0fec17c81e481db03b410082e705f242d2100d13d05be43aa0f4cecd05ce3b5a0f2c23d1f8d06f67c982e5227906961f981f8833f067c7b882fd227d067e17382e51f2903ce07992e282bf45048df82df21dd04be126847281af035c7ae878f01e708d47c182f721a9035e7ae8a1f0f1e4b6a04dc22509fd01e601080131cdd01de960915480b7016c17382df21cd016e85882f92265001602d93ef0009016e04d805b000a01dc1d18f2500960014517806080ef01dc03c84a28137016c03b8079000a018416d83a30636035c2418c45091235c202dc00501360e8c02d8933000a4f64030405b800a01849ec80050136016c1d184c7000a026c1d1806106b61d8c37382ff03f5026e002807d859a018203bc00500fa4c1c030890f00ee0b340248a2f184501f6110800480f3001476a807900fa08e4002407d80f2026c002806100fa49e41668ef9012e001204dc005057201e60028079277e035a03cc00500fa026c030831100f23d7c77c82cd000a01e411880979846018203cc09701be0014030837700f204bc079859913e904be04b80df000a01841bb8da7178202dc0c993dd101a1fc4a9588c1025e166c6ce8075076a016c0af8dae80f3025c06f800500c20c4408c81a5002a01e203ec09b000a018404b8119034a0054b2480d701be23740de807997de57a41668113033e135c03c8fc700fa130401682e71d4a3f0a0dec09b012e001446e964901ae037c0308377122200543b88163037a07945e0848f1b3a020410a41e5800a018404b855b0b3106f60028061012e36646d382171775026e00281bd18a2026c5bd8231179207a20dec00500b62bca04dc09b03d1057e37989e91fee0ada04dc005012e244438580051daa025c03089112c92312406b83771296025c31b8005034a143c2db809b0f16057c10083a3260e50ec10f805b17921bc4263807d08ce0794a92931f1186231c08a87ff291e06f442c8d8283cb35fc0f58a1303c9087e00283a3081a3132100c0050402016c5e484c70442128a100c3b50009057e002809b012e018476a964901ae085c6268015047d026e04b800500c2026c100821701ae0e8c248815f0995085e0c9837701be0df49ad8dfe8403001476a81e88137001404d8201260e07a2100c09b0a1e025c0d8800500c204643d38c55044201dc6c48b65001e131457e409b84d206c46e180970b6e0014030809b01ae0e8c267815f812e069403e87a71b1236ac304939a81370ddc244826a800b069404d8d8b03b6364c0028d8f02be00543b88bef1b224c7c6c6409b834a00146c7815f002a427c37785c90c9a2114023877117de4aaa002c09b118622ac0e281a502be001406b8097122a362c66b89e11ae5026e0d281db1b26026c5dc863702be025c00a89cb1b1a1dc45f78d911bc6363a04dc00501ae025c0d2809b188e037c1008d8d03b6364c0af8119002a058c03e8bef093e4f7c0898fa8840306940af82010ee23642100c1a503b6364c0af800501ae025c00a862b0136311c6e781631ae5076e0d287e51b1a057c3248005012e046404a960526c23a9c6238d492576363c2c98bb91b16064c27d863b11124dec4cb877915e9057e04b81a51b2e057c6c981db1b1e0804623950125762ee44708d8a83b706940028201188e127c0ed4201834a057c6c981a5012e046403f41db800a035c0d2815f1b26123c2e687e51b1a025c94992bb1b22362c27792c70b5a47020afc6651af1001604b8119034a057c6c987e5012a54046c68c4725762ee46c580810b5a00146c784fb0f2235f2002d2bb2a021734390800501fe163a0afc665019635e2080d3d91e49032e00a8100812f069400a81db0752025c62380cb074a057c10f833b03f1032e0d283a9012e311c0ed801525e2364c754821f13a204340fc8d8f1b1a032c19d84c50b2e085c517813f1849025e1d483b91af206941d483b91b2607fc0ed80150402363c2e88771256a025c6c88d8d1b1613bc96385a91fc2035c247849f238108060d283a90772364c0ed87711b2217cc31592b51b1a113c6c5894d099a230c3cf81c5257a3804100917a889f06941d483b91b26076c95a8d8d0b2e16542bf80d6812f1bbc326877117de4c8484f809725550ee69a181da87530ee40edc1db15ba02540ed8add034a2c74030801504424c1c1d4801b0042004c994811100ee2fbc28a43a9834a2c740ed8add0442026ca088b270ee227c20edc1a5163a0ea458c878103b62c9c3f292bb16422c7c15c85cf01ae197459141db802a113c59087a716561dc41e5931f163e076c0d28b1d002a0e742b9445580c24f64499444f834a2c7400a8bef16462c6c1d48b190f02061c4f880d7078e1dbc1d184419d7e1d8a1d4c1a5163a01841d48b212bd24f6426b843f876a3c921d4c1a5163a0ea459381ff087e2b1c4eb89f0887f0ea459381a5163a10fc58f891113e110fe1d48b270c6e19842d48667118604549cd8b1a8753069458e87e525762c8458f82b911ba173c06b8b2b1f76) (q (ReplayFast.packedGroup 6 0x1a8409c41dd8ac6013420841a5887a0ea2073c1a5002a1dc48d0936103ba06741668011015e1dbc15d8a2f073a24cc2098159067e0d5c36480e70a060bf20eec649002a077406ec76f01ba0aba0eec34f2bfe07748d081f109ae0eb20eed5ff069e077415e417f85ca05fa0eec2db0c921e140cb8360834b06940ee848386c211ee17881fa83bb00543b782af0db60f1c16641a5802a1dbc15786db078e57fc3b7846d03ba0d3c25084c503490ce63f2934300f10bf61b0819d0aa215aa0dec339037a0bf41738f6e87630ec43b543ef87de189a23ac1d11bb1104e9ec83bb126502460488f0d2382147c8e2409181223c2c29091c281231474209401d81220072239c775055d11be259806088d745748dd873d237d118e036955488c31d1c3aa915c889f07dc0b5941088831b042838512820f1a5c083410b9752042a04fc22f013d10d62d785a2881b235c6a584851bf1100e1ad83da87fb240c5f443ef8b0e086a046c00501190d9635b872485ab4cbc1ed82d507fd0c36186902707d64332186c3e107be403201ec03d011908fe08089328423020402f410b975a12145e841078a3e1acc11f86d4820702c4056830681fb1dbc3cc8015078e1dc41ac836507de03f40858103020e125c10883d11e4a0b6c02580230056493c2f7932f061a15940b884510aea3a4c5ec43fb87963c921f7c43d09390f2e26b82da878f0e7c22041ef8ca2111c1f741398c92151a066c72f26d21e94066950111c9033639793690f4a06c406687ad1c72480449d88a9001a02040078c7d027239d42308e40801f24ec90080d5004a088c00793ad019206741e540cd8f5a1cbc9b487a50362033400683c718fa088c93c8cab1c8e22a400781ee819b1cbc9b487a50a9a08dc97794b9261219c4aad88a91c82033472343c787fa196c39793690f4a0fec72092071152020431d81931bfa121c9cd88091016216c3ff93af078d0ff639793690f4a0fec72092071152064c2a683fd1bfa4e6c404880b0a461ffc723871302e21cbc9b4824503f50ff60f58dfc87f716cc0c980e1018a37f21fad20125fe170494993a287e74eb490095d106090f2e17881b8878f1e943d68d96875b127421a820086fb0eb471f85b91c4d08ce03a9480813f2d34119809e86e3012c28a415f82be0cf417382f9217507a6200840306e103be07d837d01dd06e60dc81e905f20b7c77443bf9c4a166c71343b9895600b21dacf850f423e3a1d4c785074b19243ce43a3a20a44b47f5906123750af624e82bc86fb166c2d885bd0f523a1a1bcc6211c550dd61c1874a86cf2fbc6fa433d8bba057a18dc7e500590af63a58f1a847b08f415e82fd05f23d5a15ec4bf21b10ae647f94ac84d716dcb07423584d608d417482fd223d08d67b482e7046909ae8918f8305ca465a11fc51f11b6237c43a87d717ae02dc13241e1a3762a148d841db9fea3fa41738fc483b31554006419b8472132201ec03d200d065e14c826a82f30a8c15c40eb92621d4c15e40e7961e1b22072c14f242d01fe0fc838303ed00a6031802a801b0c6c006807f0f5e13a401481e1167501fe18d800d09d203bc4a2807f02c60c6c03f894501ca08744e3934b0936040c29940e586362cb403f8b1d001a251427480ef15c22cdc0cd848d0f020efc67b880b109a0ff420d83aa80ff0c6c00680ef0ee20c6c5658b1d079605f40068b490cbe2bfc453811500fe2b849cd8b3680ff0c6c5658b1d079605f40068b490cbe13a457f88af0f9e22b490d88a711560714077876f00fe18dc4a189450e5e1e2c17f82af078e1ab45cf8253243a2d041d78b2d01ca4d0411f860d0e1a2d145858b370b3a53f427d8549173a4c0429286970efd039603a827d04e20ad415982cf215101fe18d8acb163a0f2c0be800d1692197c4a284e901de2bfc4538849005a01fc0ec8b370b6a10f47ec8b2c80ff2c7422e8b36801b0c6c03f866501ee1eb4072831b0cca01fc07b87ad163a003432495f70cca01fc07b87ad06362b8400689450ee20f2c3248b370d7207ac19e841b0a9501fe004831b0fca2d0c4a1872f001a1e2c33282ff26c24aec3b887b70b2617345a083cb0b8a247c4908b450c5a2e9467985f30fce229c45681c5243645ec9cf95c900ae02943cf8719005e1ef4075819725790036332831b00fe03dc004800d01cb5404565407f86361eb43d28b4c801b0c6c0ed8009063601fc5708193169a1dec95d8b41085a003434e83ca801b10b418d807f15c2064c31e877b25762d043f28b4312860bfc94995a10b262d1459b86b909f615141b481eb2736039c0728907101620340b98179116621fc44e800d248e17d42bb86cd0e2d0cee22a8f2486370cec46e802d00c20c6c1da837486370c6c19d88dd005a0d9c030837593d6117459e87ab16750d9e46e80610de200143b8845d07962b2459d93f71cc10cee19d83f5069f08e403081f903ee4f641788c2286772a94030802d0676092459d433b805a01843d38b3f08ba2caa18dc0612a0223341fa802d000a11746f342ff85fe19943d7894700c200b449b845d127d0bfe4ac831b12c2192417f95f712590bfe4ac82ff128e0c6c4b08ea7124e1dc41e5893f172224da18dc2ff0f52251a17fc95911ba258455287a512b90bde260834f03510ae614f879c856f4eb42b5426b853a1e72128c02d04a2) (ReplayFast.packedGroup 6 0x517c8dd405581ae4414021823f00a9040e0158043281e3c9206bc02b00864ec47924055808624cc8ae803b21c2331c93181e8808700ac081836100aa0b4402140558d6a1abc02a404382063e3401d90e1008646ec14882a7220a465c06b8821102a4d5c12c83e9236234ec81a40d7a32e00ac06b90e082d74d448d8404380863c1c870926b10260f34015870d02d6062c882416b920a0cd415641038206010c783803b00564384386816b03d206cc409912d0886441414891bb0d5e062e1469197066209d20b5c41305fe06a401687e50b9a11da081c02b069a4f92057c563009a1452021c02b054a465c00f808d00860aa48dd40438e1a0cc201dc03b1e0e010c152803b1e0e010c1b6802b236e00ec783804322ba24cc3a18f25055643848dd80410206104c18f9409272a143c0ce936280ab109c8dd4043808646ec01d8f070056465c00f91b7011a1d0c154915c808700ac01d8f07232e007c8db873b0119007e03190e1259e0fa400a9035008605ac00f802906c100fe8cb90e104b24cec12a91b123760fa429a842480774384019803b22ba00fc057829100aa44148cb818b048609520c5d0e10056204c1e680d785960ab2057d1b70e1a46ec441869918ad015601d82a722b900fe01d915d236e00ac01f82d121c20a448828033225a0d840418055054e465a041c32b28d6209c3eb86ff00b2021c04185a10b7232fa01fc03b22ba438401991b700561c348dd88830d321abc29086d311b62054aee803f225a0d844d59105051a4f448cb403f85fe104c1a18761035100ee03a91b700561c3420983731e4a00ec8dd8765152a0ac457c818a807700ec01583731e4a00fc23f9104807f0dcc49990e1236e04b401981f30a1e14748d886a3009a0eb427a403b86e624cc79291b70e8604b401582ef236e1d0c09683730e1a0d5401d832323520d7c849403ba36e104c58a87650de64eb49e18b0c805743847f580d700764574792832500563c1c01f91b70ae21d0c9ec8cdf107620dc91a88b50cea4c5201fcfeb007600ac78390e101ae3c94057819d007d01560db93ca807f45740f4881510721d0466f402b8076457406b90e103860a4c015805500ce44141908821102a00fc0208f25015e104c18d8e6e8057070c06b804100763c940578feb22ba0684386802b0ec61cbc14b82ab005a44148cb83390972496a149c03b0e1a1d9c0e1c03b22ba3fac3868413038646dc09285710e8616345b341c381ae00ec7f5915d064a438419f8297052646ec8cb86990202070a19fc0d700763c94057915d1fd64384882805d0642208440a819d007f09648d885630a62508201dc0d71fd600ec783803f036644b4950882f245e0a3c1c8403f8e1a00ec78380d71fd600fc14782a9236e220c882923b0dfe4f64896403f80763c1c06b8feb21c2104c15482a523760a3c8cb8699220a0cfc03c85110f6246c401f909707aa4b3a19fcfeb220a465c06b90e10ac646c401f909704870fa4967927f206900ee03a8feb01ae43847838173024646dc01d81b3225a4a84417923503d349ac8dd908904b246c201dc0d71e0e3fac09d8173212607c481a8123236e43840198057082607a48dd803b0d321abc0d4872f005a540411187e5257617340ec942101020e4c8d841e9854e0a448449197220a46c41f48ee4807743847f580d71e0e05cc091909327b207c481a91b70066015c8dd869903d20a348cb81b707d2096c20788190a1e147c3fc91b1007617dcae341e9a1c246ec34c8f0700663fac38691050566425c1f1918503d20f420b9c413001904ee01682392125035e7f590e11f1a24cc1b0842301ae05cc783813b182200b209dc75f0826090c0d48291220a516c09d88208487015c08d8037014a104c19f9105066e516c2b788270fae021428785eb0a9a02ea0b9c9330552035e0b991b123761abc87086991f1a0d84499841301ae3c1c08d80570a3e4be448487d10fb20f3445c82ff28b61b4c882872f067e06a206bc933051e43848dd8f8d006e24cc386910528b62084414881511724cec15290e123761a6406b8331079d05ce8dd8933091205cc1528f0682e724cc0b987d1079a516c12142ff869e00b20b9c4131f1a046c17f90e100ae1a644998a83091e40d40b98243851a44120b9c037014a090ca2d9097104205cc3de448fa1c23e3408d8057006e125a244d0e123761a647c680371266465c2448f070236015c24790350922125e2468084892343848cb8f8d006e1f4c40a95dd24fe4b3a247c03707d206dc69b95dc891b143ca594489a32e4384298828f220a425c1f48425a96640d2211cfeb1f1a02948db811f084a3c1c211828f220910967f591b71f1a047c0528425237646dc7f58423084f0a4488244258d321abc39d8521267d0cde02e83371975108e02e833719790e46a2d91048113024c2908089084a109c9ac83908113022436b8423107d12160f890348827424c1e1c2370059052602f8429011902f618f80bd071a001c0a4883a875b4a4c016436d852644121abc5e50059028e8dd80a31fee46c2186c50f0a3e13cc8d842efa20a0c7c9348cc68287018c0a182ee85fb0c3475a40f58aea03d410342e587863f2a15ec6b309c61b4a014c041015a00a206dc78501b5074e3b5876720360db20d2c1d70891063e0c781d300a223ca09cc43d034a))) (q (ReplayFast.packedGroup 6 0x424c00091bf26fa44b42098029236e1d74017926b1026207433c88b91fd633342878d0c805f00048df9093003a3c1c01491b70eba000c8828413035206d41888feb1e7e143c04085f10057540402f4029800246fc9be912d0006441420981230a423fac5a991a9064e241441488b9199a43841b8820a803b424c0018001237e0074397875b005a1f94152829b2376465c3c791bb220a1acc0208001237e4df4896841321c21a641d18b530a2a00bc8d4401da12600048df937d00064414209801d05ee0a940da829b055246a48cb8feb21c246ec25783f70d321e3c66183a3104a00a442b843307a24b3a00ec001237e4df4896820b003a46dc15290e1232e00e48d484af00560fdc7f582a9003e21548dd403996a63fac15491bb0d321d442ec402fa32e4384193802b07ee3fac137801f04ad00ae8709197048649d2014c0db019900761058001237e4df48968413003a3fac87082a50cf249d48cb881307d2096481a91b10a6252ca00ec06306a2161447b4003800246fc1478f07000600743ae828500523fac08d8f8d212600048df828f1e0e1d7414280291fd6015c8708291237649ac40d87d7051a465c9d680d103e240d482f850f0a3e05aa014c6c30ace1ca41b0401d800600048df828f1e0e0d2c20991b70252048c7c68feb2126118c1af828d2152465c20993ad03e24d2c1118d032069000e09d8001237e0a3c783834b082606a43ae91b7005a04a40918f8d1fd6424c1118462800300ac0018001050a0072000c00300560a14000841322ba00e4014832506320c8c1268feb225a11bc8d44029807200a48db915d0e86000c015870d082600bc01d4039805247b2017c029236e1d0c001802b05120a1c14582771e0e465c04491ba800744140018173003b45740008029236e00ac3868413025604940968381029a3e347f58f07212602b41b88063054600743b2822d1b72088c24c939480070004015802f00063c1c01491b7053a478c051402f80063c1c01491b7005604a40918f8d1fd6424c0f88d15206a0a648968031232e06dc0414003853600aa000c029236e00ac0018f8d000204ac09480a722b90006015802f1e0e035c015802f1e0e0a6c0018f8d005246dc8ae8743063e0e3441d8839245e19f41908001199100be0018f8d005246dc015802f00724414021915d0e8607cc05e850f0a3a153402ad2512361010e0158205008644b201cc02b00720a148ae40398072000c01491b700561c3420983730e860b6c35d835500760c8c8d4820f212500ee9548b148073000c7c68029236e00ac7f580a50ae2047c19b910505123c1c02b8831225a08148ae8743064a4f1433b938a800700ac105915d059244b418c86ff005246dc3a180031e0e00e48dd86af053e0a248cb9105011a110c419883711b222ec1c6947723ee10ac2d086d680730a8c01540038056082c8ae82c9225a0c6401491b70e8604b4981838d0006001c41d88370faa110c04291050a420a2c8dd402980561c34209805522ba00e4783909302e6049c0908f8d1fd602b401d9105050e0a2c014806d232e46ec23591a9095a1abc191806f059251dc89688370dfe493445a871b058215bc88e811104ee0f42037c02b0076441414591bb00723c1c02a915d02e604847f581271f1a104c1b880af0a9a46c45eb86970a3e4dda01dc0391e0e01548ae8173024e3e340908feb0056104c18f803b06e202bc2a68f4503c100ee02a915d00723c1c21b80391e0e01548ae817302423fac849803b041e00ac0938f8d059244b437f831f015a04ec2098387197e15bc24e943903ce01bc05c86690c4e12e42059196817302b410781e70c4a10ec0f893ad241e17a201dc05522ba00e47838cc7079a20dc43b91a880530d7c1e482da803b0184022824b005202b41b8801d2bea4d949e98495044208a200ed3950462007201cc02b0176104c022803900764e5201cc0550e1a00ac151846b237602e488280bb22ba00e489683190dfe0b6c209850f0a6246c434b82bd269e15341b840bb80aa00e401580bb01af0a2488240bb9fd644b437f802b0d6a0f2c9384039805602e4882829f007102e6144802a807300ac05c82c91f1a01548ae80bb104219f406b8feb023a029401c40d780aa00ac05c80bb079a20dc8ae831f232e1c3447191a9095a0e2c151846a8177457435a919719b2516c8d488e31fd502e60158045145d01560158055014f0a6c7834055a12601d401580a7050a44141028413042e0a748dd80b92362077402986ab1f1a0154928830d0a5602ec0d480bf99e200b202ac02b014e081420980b9236207747c68217050a44142a680bf0686015205fc413063606a205dc3110686342c08d8fea817300ac05382050826085c14e91bb050a441435a86970a3e02e42a68bd7150a21e418888df03521cbc36940b98056029c1028413053a46ec14c9197050a4414b0c8f8d0f1e041a053c02b225a0a6414d829d050a465c78391bb220a0164195804328d6209c3eb80a72362147c82f82f12069029e7fb802a80ab02ec7f54039807200aa021c02b04160b0c0538f8c807302e405f80390a9a4c348d8403baa0200b2015c413005600ec0218f251266424c02a8f0727b2018c08183592352035c88286b522ba43849d687b123621a7c12c8813103a0f3445c8cd9232e075c0a1850f0a6e) (q (ReplayFast.packedGroup 6 0x13bc8e2916323821d4c17085ca80e700c49b48771002a1dbc15781ef1d6e01bc8f2807280f300c471687ab1c5501de01893690ee2017400a876f055e07bc75b806f23ca1b8c3c185e700aa01ce16982da80df4a0c0fd4067a4fe07ea032d18907be439202ec031005a017422f804280bb00c4022c0450085016e018877100b62f64030805d0dba1b644628065263e38b2032c031086a4faa030c031038d017601887ab0b95016e01887951bf2189c0188e350ee2390c7158ba5114e04543318451086a4c2c277841b008600b40c8840500b6072c9878be880b7016c2f8903907c2463202dc031021a022c63c822f27362fa2025c031008601143b8804a808b00c4022802c809700c43ca80150f3214040118405009603440639543002e0ffc29f849d0e96013e0bc81c90051012e280804b272607340fe404b8a0207ec0b4818e808b01940d1403d8b3e00c601e806100624f64608403d807a01bc0308f250986308a01ec031047201bc04b807d2aae0d040cd40398162142201bcf6509cd00ce7f687391fd100c60188033005900c6018833a8067018426b8061006e00c416c84cf046200cc5178011009e28bc0ce8045089900ce5e0845d17b500c601b806100620a6c0c1802d05b228bc1cd82850096013c10a841d09820b3c02e817f1eda3e0479d83e70cad00c60168031121e00dc00a806103f64f64a1481f7006601e426184c1037e016c1288ea51e661dbc1ce81a680630054030803d006207e49ec803304a20aec3b888cd282205a403c802302a603b401c8574806301841cf8067098a001401b802d24fe00c40ef84bd07823a9402d4067873e01841668360807b07c40c18360806f019c0c1806100de056c030806f06c20ccc037803b00c200b41b0806703ee50a426184c100f2077c0df820107aa00dc01e8269090e375a037c06100db28bc025804f03f5019e03083fb00c24f6423d845480bb3a944e28f32807f00fc89c82df21d100fe17c82e7216500ee01d80cf06c100ee019830900ba00ec02e803f00660c24016845f00cb11743d58df880bb3c9401f8033002a0c2402e87e517de0e7c016845f08ba0d9c0068df90b8634f42d281e50e3203b49d0815e80bb0c241b08f25007e00cc05a805f034600b4332920101ce0fd407b800f0852077c15281b90102207a007d20100be1f3471f8e2d19fa02040078c7a80ab141c04e40438086023201fc08d006600fc021c7ab0af6023201fc08d00660c2401dc0e7019900e62838fa280670d3c00a830906c23c9401680330982130c11081f10402077c21f825105761e0c3b78037011a09a43d5953b034e552a01bc3e707ca403c17390028067308c184403187b20f940e790aa805300a455d902c805f427403940298052402c1f090ca80530faca1b401f80ee43da00ec01b01420b5ca8440079ec20ba48784003803242a414d8301032a0d82000c173005a001c001915d000246fc2099501003a3fac090811d1e0e424c7c680410cd207c400f872f0eb21f9495d91bb02c20c049d280a12362019c0328697220a0a0413f878b0f1e12c4b0d9197081646a200fc01f003a3fac84980070cd25404001915d023a3e340908f070082001c00091bf08261c941b286ad0d861afc8dd910500ca333c3a980a11052143c29888b923621a5c369401f803e00048df800322ba00747f5811d1f1a424c111800702423c1c09d95010342104c39085c1240e1c8c18082af254a3c941ad91a90576033497b401f800246fc001915d003a3fac08e8f8d2126001c33481211e0e0104a808413003e173490380a100ca1afc393401f803a3fac8498223027600048df84131a920024395401d803a088c849401d800e00048df85850006104c9668d5f1e4a0b6c05690930cd227cc35f88a50e49001e09d800322ba00048df8413236e04ac092812d1f1a3fac7839093015a4db48d4802d0446274c9b2835d0e423c9415191bb08c24bda001c13b000e3c1c15480032375001e00091bf005e3fac1a8801d1f1a04a49c891b6800700bc7f58001237e4e840178feb00064414014801d1f1a46dc8498b5323520a6c87080372676204c40d83cd0fc60a948cb801f24aa001c04685b3018100be014801d1f1a000c882805d02363c1c14d8001237e3e348708361006e0d1415482a52376465c01f8813079a49549a68315235100a600e8f8d000246fc20980291e0e0a6c1b08303068a3fac0d4811f063900a600e8f8d000246fc2098129023646dc7f5875d036900760019105000246fc209937d225a424c00e8f0700b200a48cb802f00660a7402591bb00721acc28a8feb03e2489c81a8827006206dc3eb80870a1e147c02a40338826424c00e8f07005200bc0019105232e00048df90e1056600cc3ad82f7036a46a47f583f70246330c8db8821211220548d8869f0086096a017c003220a465c02c8001237e4df4896820b21c200bc8dd803b1fd62d4c8d4832707ee09b441088150ab2010e1f4848480772dbc09191b1211246da014c2a7003a3c1c209829921c200cc8498001237e4df48968003220a46ec017803900f200a40f8872f206a06a4188890510422054aee83e307aa461201cc01d1e0e000c8828001237e104c2a6831b035206d41888feb03c2048c2b191b6805f49ac40983cd0cf224141968fea8053000c882801d1e0e) (ReplayFast.packedGroup 6 0x4b60188df2825700c45e84127806237e2092c0311b21047e018849e823b00c424d4111806234f2085c03118f904260188c78820f00c463d410580623162081c03118ed03f60188c6481bb00c461a40db8062311a06bc03116fd033e018849c819b00c472640c58062392a060c0311c8902f60188dfa817700c46e840b98fca02e495d925100aa0e7c05385cd053619cc04840b9814e17343b540a78d4a029c38e824b055d029e2e6829d0ecd02961cf86e8812300c424f85ab012100e601c858c81471f946dc83008117022c2b4808b0baa52cc0fd409d83421dac1b7876681173fdc080839f098a00ea044c0cb0ee202240fd928305a642a416d4089802a0eac3cc879503f211d40fd407d83aa100c16940778cda0152039d2f1012901be01880cc80ab01543d680a500de01543d48e6b234201da037c06f0112015403e8237011a0e1c58f406f80aa01bc039807680df01bc04e8055011601f4004877110e1027602a809d011201541c38077014308dc006408980aa022402a80a100de028c64240a180aa0294050805500161eb404b823b0119029602a80a3801201da050c7ad1c09027603b8097801200aa045c05500fa01bc00488168113088c03b407d80ee0152039c0550012088c3d68c8480df1eb402ac03100aa38a403e80730ee2188202ac0311b1600c4532807d00e6002c31080551682020c0658d4500de39845f04083806209ac5f788fe80df00c403e80730c42002c0418a6502c601e469c82f51b9601bc52d8b40810700c46f8803100fa002c6388055168201cc5328621090e1dc4714890b280a01bc5f78e25179a032c6a24055806201f40418d8b1be200b422e8eb700aa07ea041c03106f201f601880890c9201f49408b4080fb00c404480831c4a022c037950117c201f46388193077e025c6a280cb0116020c08c80890c923f2204bc0e127ba1c64abb40898062020c712808b00de1514a808be100fa31c40c98e2f012e2d041df80890ef638b46f881eb030e18441018d450cc61c341cf8e290eea56141d04097806254045f080831c4a01f46388e2f03264c245d0408b806201f46388a651be207ac243808b1c5a022404b87810272372a04bc03100fa31c46f881eb01063894a808be1273620245328487011638b404487711c52148c31885f309de52e45a087df1022247440581930f4621fc38687110e8213e46a2859101b2560405b854f205204e4491408b806254045f0807d18e2064cb0285cd1c5e19ac3bd861b08f9022601888a8810700c404187e51c5a00c42e093610199020e018893b168201f4638806f01c21f941be950117c238b40c980c51be101f6aff8031028202540668e2c80f306244ee94ff020a0b5a03bc7af00e7380c0188e2b005a11646ce406f8062389c0378e5b00121eb472e406f80621ebc713406780620904354824b1df219040ba82ae80cb00c4354824103e24da4854826305b60e843bb81d307da18140ba85e880c33c042ab8ea280bb031c0d5830680b7005415d4055a08a002c1bd84450ee21dbc22b822f25062f52025c1b7276a41aa022c1650bee40740bb8167228a3be41e9800502725222021c193256500be02c8224804f4594777851f22c1002e01893690016017400a84d5060a1dc415b94b300a22d74011400b8016009c3d68450804f1ebc005c031008a00c401393690ee22f64018800b26d219340138061002a1dbc15786e104a6140c025952727d63a4c46281710db21b7426c85390bda055c04540278062002c53a8e3526d2009c02a821d17d200bc3b7819100850156018802700164da453a804503ee07e402480990ede0e64021c261055d009e0188c79004e2fa40c9800b26d238d4017c03114ea1dbc3b88e4300860abc331817b04a5009e018936914ea1dbc0f782ae803700c463c8b9317d1002e0188043002a01749b4802d0ede0abc03382070be2006c005854b2442187c20b83d1004e40a41fc8031041a10342458bf0804f00c400a93690ede0abc005801b0a96187c20b80670be2081c910807909d207bc3718771008601f43a5821b01fe08240a380810215002e018801b00ce17c4103936900ba00543b782af0dc61e0c3b88043005a1e6c21e896b001603440638027032e01f43a5838305a9009e01882fd06ea0192005c03126d21e6c02e80150ede0abc0f787830ee201bc005819720520b4c1b0400b80624da43b8806700ba00543b782af03de07ecade879b003617c410384e90dc601f41dc807900b61b1c158800b0882084200dc03100ce17c410384e926d2017400a876f055e07bc37187830ee2010c039801b087a25ac24d902904f2015401381fb03f256f431282f2804f00c4814801501a2031c1cc802703e203f41094027818e03441cc902905fa07dc013829f05920424017836a803700c49b4805d002a1dbc15780670be2081c0f786e30ee2010c016854b0c52004c1e8849b20520824ade8cb505c2006c228805f0126391471b8661071d006e2a1874d07ce40ea009c27d0c3a49fc1ea81fb0036004c05082b304160ad2039c03103de1dc400a8241093a113c06e843d04e1019e018805d002a4da43b782af021a3adc039827900ee127406e843d00ce187203bc03100ba00549b4876f055e1e0c371877100ee01cc02a857504f24794086807d0e9610f406d407d8062)))) (q (q (ReplayFast.packedGroup 6 0x7c145823f027a003401c80af0ac6077417281210481007e12b8def04ae095412c825b1fee456c87b800102a2095411f813d01f2455c107900100aa0c4413d801f06e216fc038425b84aa3d1407c42598002054412a823f027a003407c812105ca02bc7a2803884af4f6407c4255820203e2128c5d3005908fe11f80f91e8a094209ec13d296e00b20a8ceed05ba3b7a09ec357005a03e40a891a10cca046409e404b8096452a129d1270a3a44a207cc02d092603e2128cff700f50936977802c848b24ec01640f9801a03e416d80b18162067201cc03900020b749ec8ede8483000417582dd2c323b7a01cc385007200b4120824324020154040802a8487046428885152a02012402f80d5010250e49038054848300e40168121070a0e0403d83631fca3fa4334851f00aa4804a8a853f030e05cc27c95010446017c0838791017900e60908381023201ec18d8511005a00642ef9501012a01541229439010200e47f284db02bd06f61888221063600b400c85df012a05bc23b8055037a3aba115cec12122147c846420f9dda28c48ad41d9a256147c89341d7a57200b20e8c361053208d20cfc02d02274d0c089416f803200240f3411380321f940b7841b2a02025495d8055022649441594113873e044c006816f0e5e01ec0c4875d0002067c0d2808103b206f67f4851f1fc9069678283171d5d05be1cf872f0ebe1d6c016800100324d0c0528ed91e123c0c37c923b1d5e025408940a5a6861d7c94987e5073e1bcc02a84ef001a020400c9501012a07640898fe70a3a3f92013c02d0016001422f90a9005a002c0028459077210bc1708027229a029408e80cb00cd0296016800b000a117c22c80670ede0224013878511d6032c17083b9085e45340de8015023e083c1878151002a4eb415783ed0bd1019e3d487af1c41009e01381bd00ce07440d3800b005a001422f81f10111019e013802d001600141dc82e1002a019c0d380a507a2033c8a383e1203d019e223800b0de2032c0338027037a00b4002845f002a0694952825f01121dc43cd83d106f60c14aed80c709ee04741ce816f03560e641f741a58016032c1ee4067804e06f400581a501960a7c1ee4027837a00b4005800508be0ee4170843d004e07ec75b806703ae0a7c0d58cc507ba0aac185933880cf07ec75b82630876019c77c877707ba1a841144067801600543ba8473013a07b413e83ed0562019c2f4402784c600540f8815d11624a94150829f1df20abc3b186050d825204204802700a906f60fc81bd005a002c002845f0e5e0ee421782e1045600b422f90a9001508ae1f8906920da1004203906720960f7c81f82a105920a7c839905520ea3af437d869524ca3d2a0dec02d0016001422f872f085e0b840de90a920d20a7c150828720e6412c12081a703f20b2482a90750ed61bec34a870511ce1efc1cb850f045651a2120c2e1005a002c002845f215206f42179069050e412c15090730d661cbc3c580890592415483a86fb0d2a235438241bd805a002c002845f05c242a481f83eb07be3fe48ec90668347416c0f8901482df1bd447994550a0a05ba0cfcf092366147c8de41899db243fc28f910280f714f403d805482ff068c046413d80de03da05cc64700a9029e95c8054814b08749a5818929fe07e40568439023900e60bf808102ad006600c800d014a00e4051855d0279028e792814b06c1006600c8091a576015200cc1190a1e02442ae8039014a540400c819509d5024601c80a50b9a3c941b080a3215100e6053855d027a025405c80552b4217343f2803909de024209ec23729f207e201cc039014e1574052875b07b902e601c95a1014a17343f285010c8e14ec9c08d0f009a24ca01cc5cd007208dca6f4039814e15742e680950071029e2e69293014a0d842e687e5014e4e940268501160d029e2e6866b0c36302c29d8055014a3c941cf80910eb61622052c13d012a540405c80a70b9a1f9494980a5240e2404a8b8055272a024209ec13d014e17341d8413d8172067c0de813d283106f60cf80b9014e17341db8240833f02e405385cd0fca0dc4120829b2a2a173405380b90fca0dc41208299053600349b0805524a201ec3b08241171e06f411a819f0b5a12d43c7818e84831d9418182da806300c415c400f8062003a0d1c0310345069601881a4847300c4206409f8062027a118c03107f903be01880ee845f00c47fd422d8062170a114c03106fd089601885a6844300c4141421b80621c0a10bc0310779085601889c8842300c448541f5806207d2106c0310e9508260188792840f00c43e6420580621082101c0310fc107ce018879681f700c407d41ef8062353a0f4c03125ed079e0188d4883c300c478e41d580624bb20e9c0312615073e018949e839b00c423c41cb80622ab20e3c0312ae9070e0188a78837f00c44d241b5806229f20d9c03114e906a601881a8835700c412041a7806211220cdc0311c61065e0188d8c832300c4639418f806238e20c5c0311b99061e0188e36830700c471a417f80622d0a0bdc0311c8105de0188e3a82eb00c46c74173806238fa0b5c03117c905a60188df482cf00c463a4163806238f20b0c0311bed057e0188be682b700c4721415780622f8a0a6c03117d9051e0188bc6828700c46fe4141806235f209dc0311b81) (q (ReplayFast.packedGroup 6 0x198c31785ff114e1b6445588c500b208c4a92801b0ef601fc233839480b3002c3ba822f03ee05c423880fb0cc600dc31785ff114e22ac0fc804901320614afd877b00b204240e3839480b301fc03c858108ce058c96e81ee806f03140da8057006e07dc0b880590eea3a4c1174059836a002c02b803703f20e2402c405780161a840f640378016073c01b847101f6031433081b500ae07ec06380d100b20e7c1c487630eea1aa4390822f198a05ec315807d0332042a02cc00b039e00dc0f7841901a2031c08c81b5001611c41578777215206d4062800b0ec61dac38e86c10d7e17a40bd84310afe0e6408540578016073c01b8119000a06d4062847101f605c40ae8e93045e426c3ba814d071218dca9288c70ffe192c10a806509d500de005847101f6031433081b5001a0edc75b8445021a22c404f86a903da00dc1c481e0807316c4330867a806f042c476814c806b05547a040339a6a0b9c58891cc805f3c8428e91ce803f148428d8f1705ce3b8a003c21b042d000600086a9000211b40034001800e00cc00f802f00020d2c148807b0eba0882000c01f000e00bc9be8035000203b40a986a1006d000600f8007005e4df401a81b9006600040d7851d00aa09cc0a786ed006f007c003802f0eb61adc0198037005a4bfc392403788ca0dba01ac007006601ec00f8153037a00bc9be8001037204bc0619001035d00be01793d9000d00be01780070066007c00081b9067a0b8c016803504a6029a01ac0010e6600b40a9800d006a01542ef85d30442090c0008733005a540402f81e500ae068c0db80bf03be0a9c097403582a6003404081d90ebe00aa017c0070066007c76890db21c642bc26880350dfe091c000869b005e00dc01c80ed04420a4418880c300b21ad4a28882124ae1a0c03081e501520b1c3de83c502ca0f5486440618066436c017801f000e3b4401c80ed006e054c0fa87a1040100e601b800114820b144398fb3079a04fc14881a901860c44a35403780021d7c86e82c50a3a00b47d9805501ca0112017c03321b6000434d90af1da2001c00f807b025e147c398805520a6429c1eb88d9249a00e40a98221039a0d241a3809303ca080424082c6800f00bc01b8033000e283c00f800106c20184043807b0432290428e887b0fb2029405680af0136015c04240ad86860a440d48f610232016404240a58002290443d87d90a3a0bec094829104ca429a043c007005e00dc00f8087015a0d8400681a902360d0c04d4087803e044c0038361005e007c07981a8805f001c01b8033000200bc8628f5d005a177c02a851f00c33e1c17d90da805f007c01b803300f602940164007805a00bc019806100f6001c0878037003e048402a85e1001a06a4188834301e6021c08d80b71fca2a147dc4121805e0184003801f006e00cc0908f87024600340d4811b06863f92091c03300f6007c0ac822a824301840178007006e147c019807b003e3e2c043811382b207e2043c00d0352046c1a18fe8805f00cc030807b021e00dc00f802d0bca177c0068055053202040c4819f29f64654017919080c30a7400f4007803e0a7401980010226043c0038037003e01ec03081d1033e400418880870351044e7c382e9224d043e142801e810f05641394061a2560ba47c540378652007c751800105f63b4414e8f0500021d14016801f1d460bec76882851db200cc780869b00c20a6477d81130f1e0f3c46c83cd006e06a42b690451cfd00de188834328263aba019c01f0002021c01b802d00663a8c19482fb1da20a1414c829d1db23bec782811303520d141a18f090e620692019c02d006e007c04380010066043c1b0828505320a7400382351f16044c0d48311120a20a445c8695143e1d141e7410f806600b401b801f010e03cc0d4808b0032029408786470bbe15046d28760821f4d4407cc011032903ce1a08345076900ce0168037003e021c006800105f604a408d80f9021e0a1414c80f3022606a41a18fb900b200ca087c2d1013503ce7ed80f323260d0c02981a90116177c9a8403384ce00b400f80870002044c0d48311068a0d0c7d9829d00663fa43c792b681f3021c00082e9005a00dc00f8361050a0a6414e8007046a44ac02c81130f1e1d1419781a8815f048c0948f2c806f03e402a8037010e02bc0458563005a4f6400681b901da02042dc802a81f302bc2b181d6806f02bc0169201006e493a057cff7003e01340438411001a06e428a81e5024603b49a880af06220004996812f0d2a143c02b8745017e0cf41a580c31e7e40f485740bf862200041eb87a111b208041e6834728a2030a057c52b003e021c05f81a8815b05640e04087810e013402883c303f9021e043824d048a13c2043c01f0786021c0a981f8810f0f0c914802c80e31dc4037404b8a7e0152022c0ad0fca006404a8511021d00e62ef802c803f03e409e823f04aa007c145803900e2083c02a804b008a0944b0c404b807203e412a801f051601c41078055047e04f41288370808b00e40388255003e0a2c1078055047e094401c910f05ca02a47768057027a00341b1824700e203e412a801f051608fc0d081f1008a03e401c8eed00ae01c48ab803504aa007c145820f010e0a1c02540459dda455c01a84d122b61f443e987b910ea011427240719fee095201cc0f904aa) (ReplayFast.packedGroup 6 0x10e33180f08083000c131403f800613aa01ec003011100ee297805480731b8402a40298a5a0152013c50300a9006e31d8452801f003c00bc01b01ed003e010802700be064c0148017000a02f40f481eb291e202442d800f0ee2030401b81872afa05cc9038055011e023201bc00307e5003e00b8005000600dc189800e806f07a4013805f002e02f4a47880903d600dc00288a7030e00e4060957d02e6481c5d28054807307a408c802700be005c05e948f10222474066877b0f461c3401481931012216c0f5800503861dd494982af011a00f45879341011e0d4c02a403780be04549cd80bc80531fec08a8029016a017a014c017004e02f40f4948e802f009c002950100be07a401d8037000a00d401380052a02017c930880b0ffe00dc00a866501ee0464001808d04c600bc991823b008600e41b980550eea4a4c31f82af09da481c58795a90dca005c0d6934103f61cac0b8805d037600a41194037804e00140f495010126033c01b805f00771ea471187711c36273c04640398f523a3a01bc0370119009e0138005006a023463681070126033c01bc3d108d100d600a81388067177c02a40318ba60152016c9010ee200a6014815d03f500a601480030042069c48092510c821aac12582af002e56a2014c7db24a21aac480824b055e140c02986410ee200b4010802902ba0ad413c827d0d8a1b0c102824b00061d8c07583d1023a023465a81fb018e0ffc300803d096e463a017c149040d00b60ae8003041607ea014c04725561a9c301858325260012010d5010009000e010806d00060402010c00300da24ca008c6df078d000e010800300220d82013cca50f52041a010c011059a0d041cf8003047a0014001802501ce01bc0f4401188f6000e9ec80030022008401d829d0536009c02a80291fee00ba010c003002203b40108029053600b402a9251005f00cc0004003800a000c017950102a6039c00182a905360104152803b025e077c180851500de1e3c65585c703ca088c911402f8002039c037817e8007054c1cf875f000a4aec3f28095008a54040b780552842001c08f80031d62076c28f8fee805344ec8e882e72369008614e80ec803f4d8400240118022007c01087e50052015400685b90b265404017806902fe0002017c02900aa004400685b9003e00843f2859326c2168474487a902e5008600f802900aa004400685b90b6e164c228808b0ac9007e002859326c200a402a8011001a16842d695010ce2088c00f801917f2066c6448e731552382200fd5010b264d840148055002200342d685b9030e39fc02f8c8f0102097470740118bae00a402a80110042494414e801f029600d2010c05506c2028c00081b90a3a14840979063007d007e000801f043e00bc28e82e7226d00461dd85d7076e00a40ce824f0b26004401080f5046e4ab2013cff7004d00b614e8ff70a7900a600285932571009e14d829d0a79008e2e38054803b0024002401b8cca0012009c11906e60e7c0f3813680171ffc68b93750375001600d8013000a002c1db80cb1d6e131426b8f248027002c00d8005076e022416d8933019603e451740058036002c0068015000a032c0138771005a0224059876f275a031c06882af2a861e0c36d802316da00a40418211006e00741ff879b00621944009811c8063005400683db2696036407f867b06e61d8c0c08552803b00dc00d800b000a032c01680890ede00541578771275a550c36d80290f06034406380310c4e1e6c32881ab282242a41bd844f003a107c2a940378036002c00280cb005a02243b78015055e1dc49d695430db600a428386c100d500c600d802d00161dbc00a82af0f06022406887710c3e188c5cf822503ee4e4c4aa40298f06034406380150c9a0984a408017073205b40e48179023a180401440238036002c016876f002a0abc36d878301121dc49d695430196001411c8023023e00c432682612902005c0b6804e8063002c00d80cb005a008c08f878b0e5e009c3db8921117a00543b8815b047202249d68183018e1dbc16982af0db6550c059800d00aa074c8cf91c322621a548fc4023804e002c00d80150ee2056c0168089275a060c06880c7016600341cc802300aa074c018862d19e6058c20f837a805b002c002802d08ba006c3b8802701960034166812702c2120c002845d02220ddc31580b3006e04b401c931f01b208b49208054806f00ec0698a2e8037006c016800b006e09240e74037803600b422d80668037009c00d85930016406c2c9800b08e2027407d83b7001a03bc2d881b30765006e013800b039e00dc00d800d1d6e111408681fb013e05c411887a7000a18f42168109038e344a00dc03700b2015c005803700b2006c15781cf0f4e1dec23880fb0712078403081630e3a0bb2030c5450e324c0407192e48037002c0e7803700b2006c3d3847101f61a843ba86a9045e17cc33180610462087408481c703d6089c0b1806503c20f7406f93d706e62024ac086d9111e153cad54065873e56d2030c00b08e203ec3ba822f0cc6001435486a1023206c421681ab117e02ec854841920361d8c6628229028a4ce202cc7a70365006e02b800b03ee49fc04c81cf00360abc1c482d300b2047c225405983ee01fc08e87870eee18140c6401b83ee05c401b800b08e203ec3ba8005045e))) (q (ReplayFast.packedGroup 5 0xe92008c01f003a003c00280312a0200340ab8ff30035003e00480050062540400c800f005a006c0fd81eb039600740b8816b0c76080c483400f800a00a400c8016801300140148019001200440078017803a059a008c01f0012001400c801d0335003e0028031001200440f8802f2a06540400c801b039600740b581770f82523a004c01103e20014018802f2a0602cca80800d0b42003c0708009002e564c04088a110221fcc09a804302be25a400d4009803e003400780e1000a00c42d080b32a020754b0f87eb0c8a00240ab400f803e02cc00280310052003c019801d032100ce316800d0b4217e2007c01d001d00be00f8294801f003c00881f1000a00c4014810300064a4c0209502802f564c97391e8802300140fb800f000603448d09279006254040068ef90eee35d400b86a1009e08a2007c003001d0036002802f001a011a000c011000100c60488000801b0034000401380260002016c03d000100a60398000802f00fc0004007802e00140198001006200b400380291265001e81480068053013403892aa800f001400b80292bee00cc000803b00a2047c00383a70091014600b80050066008c3954049a3921d148e540178d4e12340fd804d002d01060168517052a24ca016c02d003f0104024801e80231dd400882ae8093000c9d6856b0d4e014c303848d00a200a4024405380060c12024c015055e1ddc2a580270f061e2200cc0190001011e3388004806f1d8c000402f81420012015c00500130024015401b805e1eb400d402f8036007600e80008037006c09d802f004b00d4002401b806e006c03980048037011c07e83f1041a00140238037005e00943f2801900360244096816901c20da2023c01d006f00ac01b802f00a603f201bc005005e006c00087ad005e4d8401281ff07e2083401b8771025a05840238169004602042548140808f03840f193352b2d00be0028047028600bc0378000805f00940398019012203f40b488e1005d011e002806f00120002017c00d014219c2012c021004900ae3d68000804b00140128097025500963d6812a803702848d04017a75a0afa007d0a9000300140158001002e003c11180d5004a57dc60595ff24f205c4059861f0172164c109808101b204c409987ed0fde3a3c36c87ff0bfa2dac73f809309aa2ba405880471bdd00060028001030e003c06a81712a02017c111808d002e012404095ff24f2033401780c1003618544014049817219ba000c00f004a035402495010446070c00b84d5019205fc20a800100c6013c03b4053abfe0012027c1191db5011e08c81a8801b1794006401b8b5a006a022c62d01d1) (q (ReplayFast.packedGroup 4 0x17cc331822702d6008c00181470f82477a001c02500150006002800b00364d843b880110142088c009800101b6001c0118003006a0832003c00d02fa02049c7801f0952106c36583a90209000e00680110446000406d93610ee2004c050800f02ce007400187fb038a22ac6c0924280070ebc01a810480034d8400180070ee2004c00a8649002202840c9939b1012202c00086d90ffe005c011800902ea01d42ed4017974a0032009c0110142088c08181f3024a064c9cd81eb1012202c000885b0ffe05dc0478022802300148d0800a801b003400295ff00150036002802b0042003401380170026002c01580350032134c00840278ee2002a004c0090096009c02d4001822e000200fcf110001007638780008033007c0cb4017803e1bf2009c01f0321004600f818a801f16cc000400d803e055a005c06f000100263508039055d000600e801f000a00c4a8080110052035c31d800d0102064400785a10032002408580170c7e000497486cb0f1e002c44d87ef273e004c38680368003007c00280290062003c008950101ae18ec00b800d037e064444081c52562000406e4017803e064400681030cc6136c02285fa801300240164011803e0014018800f09f6003400e80110c76064c67e8b2511c2106c365801b03d61e44055818f0ef2) (ReplayFast.packedGroup 0 0xac010800d0022006c00080050446028410480d703d6002c9b0877102be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41424 : (runProg 6 (evenMask 217) (s41424,get4 s41424 0) p41424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 Z2320 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u117 := (R u126 (R u125 (R u109 Z3139 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 Z3141 109) 125) 126)
  have good : Claims4 f s41424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R (R Z7184 u16 16) u118 118),(R u1 Z3 1)⟩,⟨Z735,(R (R Z4428 u90 90) u93 93),Z735,Z735⟩,⟨Z1387,Z5033,Z1387,Z1387⟩,⟨(R Z2179 u58 58),(R Z5719 u93 93),(R Z2179 u58 58),(R Z2179 u58 58)⟩⟩,⟨⟨Z159,Z3652,(R (R Z7353 u16 16) u94 94),Z159⟩,⟨Z980,Z4592,Z980,Z980⟩,⟨(R u63 Z1585 63),Z5278,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2500 49),Z5839,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z336,Z3860,(R Z7533 u94 94),Z336⟩,⟨Z1124,Z4807,Z1124,Z1124⟩,⟨(R u107 Z1815 107),Z5478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2750,(R Z6849 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z484 u14 14),Z4094,(R Z7699 u94 94),(R Z484 u14 14)⟩,⟨Z1215,Z4928,Z1215,Z1215⟩,⟨Z2028,(R (R Z5601 u90 90) u93 93),Z2028,Z2028⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6993,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z7238,(R u65 Z28 65)⟩,⟨(R u78 Z806 78),(R Z4458 u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1417,Z5213,Z1417,Z1417⟩,⟨(R u107 Z2238 107),(R Z5744 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z189,Z3688,(R (R Z7379 u16 16) u118 118),Z189⟩,⟨(R u84 Z1030 84),Z4656,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1623 u127 127),Z5303,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6719,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z359,Z3888,Z7589,Z359⟩,⟨Z1156,(R Z4830 u90 90),Z1156,Z1156⟩,⟨Z1856,(R (R Z5510 u90 90) u93 93),Z1856,Z1856⟩,⟨Z2823,(R Z6874 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u107 Z547 107),(R Z4210 u93 93),(R Z7759 u118 118),(R u107 Z547 107)⟩,⟨Z1235,Z4961,Z1235,Z1235⟩,⟨Z2056,(R Z5622 u90 90),Z2056,Z2056⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7044 u94 94),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R (R Z7298 u16 16) u94 94),(R u65 Z62 65)⟩,⟨Z828,Z4504,Z828,Z828⟩,⟨(R u84 Z1456 84),Z5232,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2270 107),Z5771,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3756,Z7426,(R Z272 u14 14)⟩,⟨Z1064,Z4734,Z1064,Z1064⟩,⟨Z1659,(R Z5434 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2613 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,(R Z4008 u93 93),(R Z7627 u118 118),Z383⟩,⟨Z1176,Z4859,Z1176,Z1176⟩,⟨Z1888,(R Z5538 u93 93),Z1888,Z1888⟩,⟨(R u64 Z2849 64),(R Z6919 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z589,Z4244,Z7797,Z589⟩,⟨Z1258,(R Z4986 u90 90),Z1258,Z1258⟩,⟨Z2077,(R Z5653 u93 93),Z2077,Z2077⟩,⟨Z3322,(R Z7098 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R Z7327 u16 16),(R u1 Z104 1)⟩,⟨(R u84 Z922 84),(R Z4544 u93 93),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1540 u14 14),Z5254,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2331 45),Z5802,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3800,(R (R Z7457 u94 94) u118 118),Z309⟩,⟨Z1101,Z4774,Z1101,Z1101⟩,⟨Z1749,(R Z5457 u93 93),Z1749,Z1749⟩,⟨Z2662,Z6810,Z2662,Z2662⟩⟩,⟨⟨Z404,Z4039,Z7660,Z404⟩,⟨Z1192,Z4879,Z1192,Z1192⟩,⟨Z1969,Z5563,Z1969,Z1969⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6950 u94 94),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z615,Z4384,Z615,Z615⟩,⟨Z1313,Z5012,Z1313,Z1313⟩,⟨Z2093,Z5689,Z2093,Z2093⟩,⟨Z3375,Z7134,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7193 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z749 u16 16) u47 47),(R Z4436 u90 90),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1392,Z5039,Z1392,Z1392⟩,⟨(R (R Z2203 u105 105) u110 110),(R Z5725 u93 93),(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩⟩,⟨⟨(R Z166 u20 20),Z3660,(R (R Z7358 u16 16) u118 118),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),Z4604,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1589,Z5285,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z5847,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z3864,(R Z7553 u118 118),Z344⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z4813 u90 90),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u107 Z1828 107),Z5485,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2758 u62 62),(R Z6853 u94 94),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u78 Z496 78),Z4104,Z7706,(R u78 Z496 78)⟩,⟨(R Z1222 u20 20),Z4932,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R Z5605 u90 90) u93 93),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R (R Z3047 u121 121) u127 127),(R Z7003 u94 94),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7248 u94 94),(R u65 Z32 65)⟩,⟨Z811,(R Z4472 u93 93),Z811,Z811⟩,⟨Z1425,Z5217,Z1425,Z1425⟩,⟨Z2242,Z5755,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z206 1),Z3708,Z7411,(R u1 Z206 1)⟩,⟨(R u84 Z1034 84),Z4678,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1627,(R Z5420 u93 93),Z1627,Z1627⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6732 u16 16),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z366,Z3976,(R Z7599 u94 94),Z366⟩,⟨Z1160,(R Z4834 u90 90),Z1160,Z1160⟩,⟨Z1863,(R Z5514 u90 90),Z1863,Z1863⟩,⟨(R Z2836 u117 117),Z6890,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u107 Z556 107),Z4218,(R (R Z7772 u94 94) u118 118),(R u107 Z556 107)⟩,⟨(R u84 Z1239 84),Z4967,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2060,(R Z5628 u90 90),Z2060,Z2060⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7060 u16 16),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z7307 u16 16),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4520 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1462 u90 90),(R Z5238 u90 90),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2274 107),Z5779,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u78 Z282 78),Z3761,(R Z7435 u94 94),(R u78 Z282 78)⟩,⟨Z1071,(R Z4740 u93 93),Z1071,Z1071⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5438 u90 90),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2626,(R Z6774 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z390,Z4012,(R Z7639 u118 118),Z390⟩,⟨Z1180,Z4863,Z1180,Z1180⟩,⟨(R u45 Z1904 45),Z5544,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2853,(R Z6925 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z593,Z4331,Z7809,Z593⟩,⟨Z1278,Z4995,Z1278,Z1278⟩,⟨Z2081,(R Z5660 u93 93),Z2081,Z2081⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R Z7333 u16 16),(R u65 Z118 65)⟩,⟨Z953,Z4556,Z953,Z953⟩,⟨Z1573,(R Z5260 u93 93),Z1573,Z1573⟩,⟨Z2479,Z5808,Z2479,Z2479⟩⟩,⟨⟨Z320,Z3816,(R Z7470 u118 118),Z320⟩,⟨Z1105,Z4778,Z1105,Z1105⟩,⟨Z1768,(R Z5461 u93 93),Z1768,Z1768⟩,⟨Z2668,(R Z6814 u118 118),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z434 65),Z4066,Z7673,(R u65 Z434 65)⟩,⟨Z1196,Z4886,Z1196,Z1196⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),Z5574,(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨(R Z2891 u128 128),Z6961,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4392,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1321,Z5016,Z1321,Z1321⟩,⟨Z2097,Z5695,Z2097,Z2097⟩,⟨Z3388,(R Z7140 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7206 u94 94),(R u65 Z20 65)⟩,⟨Z767,(R Z4448 u90 90),Z767,Z767⟩,⟨Z1408,Z5047,Z1408,Z1408⟩,⟨(R u43 Z2216 43),(R Z5729 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3674,(R (R Z7365 u16 16) u94 94),(R u84 Z175 84)⟩,⟨(R u84 Z1022 84),Z4611,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1603,Z5289,Z1603,Z1603⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),Z5863,(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨Z349,Z3880,Z7570,Z349⟩,⟨Z1148,Z4820,Z1148,Z1148⟩,⟨Z1840,Z5491,Z1840,Z1840⟩,⟨(R u63 Z2796 63),Z6860,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z512,Z4108,(R Z7734 u94 94),Z512⟩,⟨(R Z1226 u20 20),(R Z4953 u90 90),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z5611 u90 90),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R Z3076 u58 58),(R Z7012 u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R Z7259 u94 94),(R u1 Z37 1)⟩,⟨(R u78 Z815 78),Z4484,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1434 u20 20),Z5223,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2246 43),Z5761,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7415,(R u65 Z232 65)⟩,⟨(R u84 Z1038 84),Z4694,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u64 Z1634 64),Z5424,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2578 49),Z6740,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3996,Z7605,(R Z375 u16 16)⟩,⟨Z1164,Z4844,Z1164,Z1164⟩,⟨Z1876,(R Z5518 u90 90),Z1876,Z1876⟩,⟨Z2841,(R Z6897 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4228,(R (R Z7778 u94 94) u118 118),Z565⟩,⟨Z1243,Z4974,Z1243,Z1243⟩,⟨Z2064,(R Z5634 u90 90),Z2064,Z2064⟩,⟨(R u64 Z3281 64),Z7069,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z7312 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4528 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,(R Z5242 u90 90),Z1477,Z1477⟩,⟨(R u107 Z2278 107),Z5790,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3765,Z7441,(R u78 Z290 78)⟩,⟨(R (R Z1093 u93 93) u117 117),Z4744,(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5444,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2650 u20 20),(R Z6784 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z394,Z4025,Z7647,Z394⟩,⟨Z1184,Z4869,Z1184,Z1184⟩,⟨Z1955,Z5552,Z1955,Z1955⟩,⟨(R u64 Z2857 64),Z6934,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z603,Z4350,(R Z7833 u118 118),Z603⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),(R Z5002 u93 93),(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨Z2085,Z5667,Z2085,Z2085⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7337 u16 16),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z4566,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1577,Z5268,Z1577,Z1577⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),Z5819,(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z328,Z3821,(R Z7492 u94 94),Z328⟩,⟨Z1109,Z4799,Z1109,Z1109⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u84 Z2672 84),Z6822,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z459,Z4074,Z7679,Z459⟩,⟨Z1200,Z4894,Z1200,Z1200⟩,⟨Z2006,(R (R Z5587 u90 90) u93 93),Z2006,Z2006⟩,⟨(R u126 (R u122 Z2984 122) 126),Z6966,(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R u78 Z708 78),Z4402,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨Z2101,(R Z5708 u93 93),Z2101,Z2101⟩,⟨Z3395,(R Z7148 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7227,(R u65 Z24 65)⟩,⟨(R Z775 u111 111),(R Z4452 u90 90),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1412,(R Z5209 u90 90),Z1412,Z1412⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5738 u93 93),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨(R u84 Z184 84),Z3682,(R Z7372 u16 16),(R u84 Z184 84)⟩,⟨(R u84 Z1026 84),Z4632,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1619 u93 93),Z5295,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2526 49),(R Z6533 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3884,(R Z7579 u94 94),Z353⟩,⟨Z1152,(R Z4826 u90 90),Z1152,Z1152⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u63 Z2807 63),Z6866,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4202 u90 90),(R Z7738 u94 94),(R u43 Z530 43)⟩,⟨Z1231,Z4957,Z1231,Z1231⟩,⟨Z2052,(R Z5617 u90 90),Z2052,Z2052⟩,⟨(R u122 Z3093 122),Z7039,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7272,(R u1 Z42 1)⟩,⟨(R u78 Z819 78),Z4495,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1446,Z5227,Z1446,Z1446⟩,⟨(R u43 Z2250 43),Z5765,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R Z268 u14 14),Z3722,(R Z7419 u118 118),(R Z268 u14 14)⟩,⟨Z1042,Z4709,Z1042,Z1042⟩,⟨(R u64 Z1643 64),Z5428,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2603 113),Z6758,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4000 u90 90),(R Z7614 u118 118),(R Z379 u16 16)⟩,⟨Z1168,(R Z4853 u93 93),Z1168,Z1168⟩,⟨Z1884,Z5528,Z1884,Z1884⟩,⟨(R u64 Z2845 64),Z6905,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z580,Z4236,(R Z7784 u94 94),Z580⟩,⟨Z1247,(R Z4981 u90 90),Z1247,Z1247⟩,⟨Z2068,(R Z5640 u90 90),Z2068,Z2068⟩,⟨Z3317,(R Z7086 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7322 u16 16),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),(R Z4538 u93 93),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1520,Z5248,Z1520,Z1520⟩,⟨(R u45 Z2308 45),Z5796,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z300,Z3793,(R Z7453 u94 94),Z300⟩,⟨Z1097,Z4748,Z1097,Z1097⟩,⟨Z1731,Z5451,Z1731,Z1731⟩,⟨(R Z2654 u20 20),(R Z6797 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z399,Z4031,(R Z7654 u94 94),Z399⟩,⟨Z1188,Z4873,Z1188,Z1188⟩,⟨Z1964,Z5556,Z1964,Z1964⟩,⟨Z2872,Z6939,Z2872,Z2872⟩⟩,⟨⟨Z610,(R Z4370 u90 90),Z610,Z610⟩,⟨Z1308,(R Z5006 u93 93),Z1308,Z1308⟩,⟨Z2089,Z5677,Z2089,Z2089⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z150,Z3639,(R Z7343 u16 16),Z150⟩,⟨(R u84 Z969 84),Z4574,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u63 Z1581 63),Z5272,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2495 49),Z5825,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z332,Z3837,Z7506,Z332⟩,⟨Z1113,Z4803,Z1113,Z1113⟩,⟨Z1784,Z5474,Z1784,Z1784⟩,⟨(R u49 Z2682 49),Z6833,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z473,Z4082,(R Z7693 u118 118),Z473⟩,⟨Z1205,Z4923,Z1205,Z1205⟩,⟨(R Z2018 u47 47),(R Z5594 u90 90),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2999,(R Z6973 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4410,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1366,Z5029,Z1366,Z1366⟩,⟨Z2173,(R Z5712 u93 93),Z2173,Z2173⟩,⟨Z3417,(R Z7176 u16 16),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,Z7189,(R u1 Z4 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4430 u90 90),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1388,Z5036,Z1388,Z1388⟩,⟨(R u122 Z2195 122),(R Z5720 u93 93),(R u122 Z2195 122),(R u122 Z2195 122)⟩⟩,⟨⟨(R Z162 u20 20),Z3653,(R Z7354 u16 16),(R Z162 u20 20)⟩,⟨Z988,Z4596,Z988,Z988⟩,⟨Z1586,Z5279,Z1586,Z1586⟩,⟨(R u49 Z2505 49),Z5840,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3861,(R Z7534 u94 94),Z340⟩,⟨Z1127,Z4808,Z1127,Z1127⟩,⟨(R u107 Z1818 107),Z5482,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2755 u62 62),(R Z6850 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z485 u14 14),Z4096,(R Z7700 u94 94),(R Z485 u14 14)⟩,⟨Z1216,Z4929,Z1216,Z1216⟩,⟨Z2029,(R (R Z5602 u90 90) u93 93),Z2029,Z2029⟩,⟨(R u107 Z3033 107),(R Z6997 u118 118),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7239 u94 94),(R u65 Z29 65)⟩,⟨(R u78 Z807 78),(R Z4459 u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1419,Z5214,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R Z5747 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z194,Z3690,(R (R Z7388 u16 16) u118 118),Z194⟩,⟨(R u84 Z1031 84),Z4660,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1624 u93 93) u127 127),Z5304,(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨(R u113 Z2551 113),(R Z6722 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3890,(R Z7593 u118 118),Z360⟩,⟨Z1157,(R Z4831 u90 90),Z1157,Z1157⟩,⟨Z1858,(R Z5511 u90 90),Z1858,Z1858⟩,⟨Z2832,Z6886,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z548 107),(R Z4212 u93 93),(R Z7769 u94 94),(R u107 Z548 107)⟩,⟨Z1236,Z4962,Z1236,Z1236⟩,⟨Z2057,(R Z5625 u90 90),Z2057,Z2057⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7056 u16 16),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R Z7299 u16 16),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4514 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u84 Z1457 84),(R Z5235 u90 90),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2271 107),Z5774,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3758,Z7428,(R Z273 u14 14)⟩,⟨Z1065,Z4736,Z1065,Z1065⟩,⟨Z1668,(R Z5435 u90 90),Z1668,Z1668⟩,⟨(R u113 Z2614 113),(R Z6771 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z384,Z4009,Z7633,Z384⟩,⟨Z1177,Z4860,Z1177,Z1177⟩,⟨Z1889,(R Z5539 u93 93),Z1889,Z1889⟩,⟨Z2850,(R Z6920 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R Z590 u16 16),(R Z4328 u93 93),Z7798,(R Z590 u16 16)⟩,⟨Z1266,(R Z4987 u90 90),Z1266,Z1266⟩,⟨Z2078,(R Z5654 u93 93),Z2078,Z2078⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R (R Z7328 u16 16) u118 118),(R u65 Z115 65)⟩,⟨(R u84 Z925 84),Z4553,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1541 u62 62),Z5255,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2334 45),Z5803,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z310,Z3810,(R Z7458 u94 94),Z310⟩,⟨Z1102,Z4775,Z1102,Z1102⟩,⟨Z1754,(R Z5458 u93 93),Z1754,Z1754⟩,⟨(R u84 Z2663 84),Z6811,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z405,Z4040,Z7661,Z405⟩,⟨Z1193,Z4880,Z1193,Z1193⟩,⟨Z1982,Z5568,Z1982,Z1982⟩,⟨(R (R Z2888 u118 118) u128 128),Z6956,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z616,Z4386,Z616,Z616⟩,⟨Z1315,Z5013,Z1315,Z1315⟩,⟨Z2094,Z5690,Z2094,Z2094⟩,⟨Z3378,(R Z7137 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,Z7194,(R u1 Z11 1)⟩,⟨(R Z750 u47 47),(R Z4438 u90 90),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R u43 Z2210 43),(R Z5726 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R Z167 u20 20),Z3670,(R (R Z7362 u16 16) u94 94),(R Z167 u20 20)⟩,⟨(R u84 Z1019 84),Z4608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u63 Z1590 63),Z5286,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2513 113),Z5853,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z346,Z3866,Z7567,Z346⟩,⟨(R (R Z1145 u94 94) u118 118),Z4816,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u107 Z1830 107),Z5488,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2760 u62 62),Z6856,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u78 Z498 78),Z4105,(R Z7708 u118 118),(R u78 Z498 78)⟩,⟨(R Z1223 u20 20),Z4933,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5608 u90 90),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z3052,(R Z7004 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7251,(R u65 Z34 65)⟩,⟨Z812,Z4474,Z812,Z812⟩,⟨Z1426,Z5218,Z1426,Z1426⟩,⟨(R u43 Z2243 43),Z5756,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z218,Z3710,Z7412,Z218⟩,⟨(R u84 Z1035 84),Z4680,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u64 Z1629 64),Z5421,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z369,Z3982,(R Z7600 u94 94),Z369⟩,⟨Z1161,(R Z4835 u90 90),Z1161,Z1161⟩,⟨Z1864,(R Z5515 u90 90),Z1864,Z1864⟩,⟨(R (R Z2837 u117 117) u127 127),Z6891,(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R Z7773 u94 94),(R u107 Z557 107)⟩,⟨(R u84 Z1240 84),(R Z4968 u93 93),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2061,(R Z5629 u90 90),Z2061,Z2061⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z7062 u16 16),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R Z7308 u16 16),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4522 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,(R Z5239 u90 90),Z1467,Z1467⟩,⟨(R u107 Z2275 107),Z5780,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u78 Z284 78),Z3762,Z7436,(R u78 Z284 78)⟩,⟨(R Z1089 u93 93),Z4741,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5439 u90 90),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2628,(R (R Z6775 u16 16) u118 118),Z2628,Z2628⟩⟩,⟨⟨Z391,Z4016,(R Z7643 u94 94),Z391⟩,⟨Z1181,Z4864,Z1181,Z1181⟩,⟨Z1913,Z5546,Z1913,Z1913⟩,⟨(R u64 Z2854 64),(R Z6927 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z594,Z4332,(R Z7812 u118 118),Z594⟩,⟨Z1279,Z4997,Z1279,Z1279⟩,⟨Z2082,Z5663,Z2082,Z2082⟩,⟨Z3335,(R Z7109 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R (R Z7334 u16 16) u94 94),(R u65 Z125 65)⟩,⟨Z954,Z4560,Z954,Z954⟩,⟨Z1574,(R Z5263 u93 93),Z1574,Z1574⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z5811,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z321,Z3817,(R Z7475 u118 118),Z321⟩,⟨Z1106,Z4779,Z1106,Z1106⟩,⟨Z1769,Z5464,Z1769,Z1769⟩,⟨(R u84 Z2669 84),Z6815,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4068,(R Z7674 u118 118),(R u65 Z440 65)⟩,⟨Z1197,Z4889,Z1197,Z1197⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),Z5577,(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z6962 u94 94),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4394,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1324,Z5017,Z1324,Z1324⟩,⟨Z2098,Z5698,Z2098,Z2098⟩,⟨Z3392,(R (R Z7141 u94 94) u118 118),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7215,(R u65 Z21 65)⟩,⟨(R (R Z772 u77 77) u111 111),(R Z4449 u90 90),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1409,Z5048,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R Z5732 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3675,(R (R (R Z7366 u16 16) u94 94) u118 118),Z178⟩,⟨(R u84 Z1023 84),Z4612,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1604,Z5292,Z1604,Z1604⟩,⟨Z2522,(R Z6245 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z350,Z3881,Z7572,Z350⟩,⟨Z1149,Z4821,Z1149,Z1149⟩,⟨Z1841,Z5494,Z1841,Z1841⟩,⟨Z2797,Z6863,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z519 43),Z4110,(R Z7735 u94 94),(R u43 Z519 43)⟩,⟨(R Z1227 u20 20),Z4954,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2049,(R Z5612 u90 90),Z2049,Z2049⟩,⟨(R u122 Z3080 122),(R Z7023 u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z7260 u94 94),(R u1 Z38 1)⟩,⟨(R u78 Z816 78),Z4488,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1435 u20 20),(R Z5224 u93 93),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u43 Z2247 43),Z5762,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z247,Z3718,Z7416,Z247⟩,⟨(R u84 Z1039 84),Z4696,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1636,Z5425,Z1636,Z1636⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z376,(R Z3997 u90 90),(R Z7608 u118 118),Z376⟩,⟨Z1165,Z4845,Z1165,Z1165⟩,⟨Z1878,(R Z5521 u93 93),Z1878,Z1878⟩,⟨(R u64 Z2842 64),Z6898,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z567,Z4230,(R Z7779 u94 94),Z567⟩,⟨(R u84 Z1244 84),Z4975,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2065,(R Z5635 u90 90),Z2065,Z2065⟩,⟨(R u64 Z3282 64),(R Z7073 u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R (R Z7316 u16 16) u118 118),(R u65 Z71 65)⟩,⟨Z883,(R Z4532 u93 93),Z883,Z883⟩,⟨(R Z1489 u61 61),(R Z5243 u90 90),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u45 Z2299 45),Z5791,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u78 Z291 78),Z3767,(R Z7444 u94 94),(R u78 Z291 78)⟩,⟨(R (R Z1094 u93 93) u117 117),Z4745,(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5448,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2651 u20 20),Z6786,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z395,Z4026,(R Z7648 u118 118),Z395⟩,⟨Z1185,Z4870,Z1185,Z1185⟩,⟨Z1956,Z5553,Z1956,Z1956⟩,⟨(R u64 Z2858 64),Z6936,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z605,Z4352,Z7834,Z605⟩,⟨(R (R Z1304 u90 90) u121 121),(R Z5003 u93 93),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨Z2086,Z5668,Z2086,Z2086⟩,⟨Z3352,(R Z7119 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7338 u16 16),Z139⟩,⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1578,Z5269,Z1578,Z1578⟩,⟨(R (R Z2486 u111 111) u128 128),Z5820,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z329,Z3823,Z7493,Z329⟩,⟨Z1110,(R Z4800 u90 90),Z1110,Z1110⟩,⟨Z1780,Z5468,Z1780,Z1780⟩,⟨(R u84 Z2673 84),Z6823,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z462,Z4076,(R Z7682 u118 118),Z462⟩,⟨Z1201,Z4895,Z1201,Z1201⟩,⟨Z2008,(R Z5588 u90 90),Z2008,Z2008⟩,⟨(R u122 Z2986 122),(R Z6967 u118 118),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),Z4404,(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1361,Z5024,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5709 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3399,Z7152,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7228,(R u65 Z25 65)⟩,⟨(R (R Z776 u77 77) u111 111),(R Z4454 u90 90),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u107 Z2228 107),(R Z5739 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z185,Z3683,(R Z7374 u16 16),Z185⟩,⟨(R u84 Z1027 84),Z4636,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1620 u93 93) u127 127),Z5298,(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨(R u49 Z2528 49),Z6713,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z3885,Z7580,Z354⟩,⟨Z1153,(R (R Z4827 u90 90) u93 93),Z1153,Z1153⟩,⟨Z1849,Z5500,Z1849,Z1849⟩,⟨Z2810,Z6869,Z2810,Z2810⟩⟩,⟨⟨(R u43 Z531 43),(R Z4204 u90 90),Z7742,(R u43 Z531 43)⟩,⟨(R u84 Z1232 84),Z4958,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2053,(R Z5618 u90 90),Z2053,Z2053⟩,⟨(R u122 Z3094 122),Z7040,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7279 u118 118),(R u1 Z43 1)⟩,⟨Z820,Z4496,Z820,Z820⟩,⟨(R u84 Z1447 84),Z5229,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2251 43),Z5768,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z269 u14 14),Z3724,Z7420,(R Z269 u14 14)⟩,⟨Z1044,Z4710,Z1044,Z1044⟩,⟨(R Z1646 u16 16),(R Z5431 u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2604 113),(R Z6766 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z4004,Z7618,Z380⟩,⟨Z1169,(R Z4854 u93 93),Z1169,Z1169⟩,⟨Z1885,Z5529,Z1885,Z1885⟩,⟨Z2846,Z6909,Z2846,Z2846⟩⟩,⟨⟨(R Z586 u16 16),Z4238,(R (R Z7787 u94 94) u118 118),(R Z586 u16 16)⟩,⟨Z1251,(R Z4983 u90 90),Z1251,Z1251⟩,⟨Z2069,(R Z5643 u90 90),Z2069,Z2069⟩,⟨Z3318,Z7092,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R Z7323 u16 16) u94 94),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),(R Z4539 u93 93),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1521,Z5250,Z1521,Z1521⟩,⟨(R u45 Z2310 45),Z5797,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z302,Z3794,(R Z7454 u94 94),Z302⟩,⟨Z1098,Z4769,Z1098,Z1098⟩,⟨Z1742,(R Z5454 u93 93),Z1742,Z1742⟩,⟨Z2659,Z6800,Z2659,Z2659⟩⟩,⟨⟨Z400,Z4032,(R Z7655 u94 94),Z400⟩,⟨Z1189,Z4876,Z1189,Z1189⟩,⟨Z1965,Z5559,Z1965,Z1965⟩,⟨Z2873,Z6940,Z2873,Z2873⟩⟩,⟨⟨Z612,(R Z4378 u93 93),Z612,Z612⟩,⟨Z1309,(R Z5007 u93 93),Z1309,Z1309⟩,⟨Z2090,Z5681,Z2090,Z2090⟩,⟨Z3363,(R Z7128 u94 94),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z152,Z3641,(R (R Z7344 u16 16) u94 94),Z152⟩,⟨(R u84 Z970 84),Z4576,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u63 Z1582 63),Z5273,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2496 49),Z5828,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z3854,(R Z7522 u94 94),Z333⟩,⟨Z1114,Z4804,Z1114,Z1114⟩,⟨(R u43 Z1789 43),Z5475,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R Z6839 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z4084,Z7694,Z474⟩,⟨Z1209,(R Z4924 u90 90),Z1209,Z1209⟩,⟨(R Z2020 u47 47),(R Z5595 u90 90),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6976,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4412,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1371,Z5030,Z1371,Z1371⟩,⟨(R Z2176 u58 58),(R Z5713 u93 93),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3432,(R Z7178 u16 16),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,Z7191,(R u1 Z5 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4432 u90 90),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1389,Z5037,Z1389,Z1389⟩,⟨(R u122 Z2197 122),(R Z5721 u93 93),(R u122 Z2197 122),(R u122 Z2197 122)⟩⟩,⟨⟨(R Z164 u20 20),Z3654,(R Z7355 u16 16),(R Z164 u20 20)⟩,⟨(R u84 Z1016 84),Z4598,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u63 Z1587 63),Z5281,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2506 113),Z5843,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z341,Z3862,(R (R Z7535 u94 94) u118 118),Z341⟩,⟨Z1133,Z4809,Z1133,Z1133⟩,⟨(R u107 Z1819 107),Z5483,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2756 u62 62),(R Z6851 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4100,(R (R Z7701 u94 94) u118 118),(R u78 Z486 78)⟩,⟨Z1217,Z4930,Z1217,Z1217⟩,⟨Z2032,(R (R Z5603 u90 90) u93 93),Z2032,Z2032⟩,⟨(R u107 Z3035 107),(R Z7001 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7240,(R u65 Z30 65)⟩,⟨Z809,(R Z4460 u90 90),Z809,Z809⟩,⟨Z1420,Z5215,Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z5753,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,Z7398,(R u1 Z195 1)⟩,⟨(R u84 Z1032 84),Z4664,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1625,Z5307,Z1625,Z1625⟩,⟨(R u113 Z2552 113),Z6724,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3974,(R Z7597 u94 94),Z363⟩,⟨Z1158,(R Z4832 u90 90),Z1158,Z1158⟩,⟨Z1859,(R Z5512 u90 90),Z1859,Z1859⟩,⟨(R (R Z2834 u117 117) u127 127),Z6887,(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4214,(R Z7770 u94 94),(R u107 Z551 107)⟩,⟨Z1237,Z4963,Z1237,Z1237⟩,⟨Z2058,(R Z5626 u90 90),Z2058,Z2058⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7058 u16 16),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R Z7301 u16 16),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4516 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1458,(R (R Z5236 u90 90) u93 93),Z1458,Z1458⟩,⟨(R u107 Z2272 107),Z5775,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u78 Z275 78),Z3759,(R Z7430 u118 118),(R u78 Z275 78)⟩,⟨Z1067,Z4737,Z1067,Z1067⟩,⟨(R Z1672 u94 94),(R Z5436 u90 90),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2616 113),(R Z6772 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z4010,(R Z7634 u94 94),Z386⟩,⟨Z1178,Z4861,Z1178,Z1178⟩,⟨(R u45 Z1892 45),Z5542,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u64 Z2851 64),(R Z6922 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4329,Z7803,(R Z591 u16 16)⟩,⟨Z1273,(R Z4988 u90 90),Z1273,Z1273⟩,⟨Z2079,(R Z5658 u93 93),Z2079,Z2079⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7329 u16 16),(R u65 Z116 65)⟩,⟨(R Z934 u90 90),Z4554,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5258 u93 93),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨Z2435,Z5804,Z2435,Z2435⟩⟩,⟨⟨Z315,Z3811,Z7462,Z315⟩,⟨Z1103,Z4776,Z1103,Z1103⟩,⟨Z1755,(R Z5459 u93 93),Z1755,Z1755⟩,⟨(R u84 Z2664 84),Z6812,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z406,Z4054,Z7662,Z406⟩,⟨Z1194,Z4883,Z1194,Z1194⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),Z5569,(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R Z2889 u118 118),Z6959,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z617,Z4388,Z617,Z617⟩,⟨Z1318,Z5014,Z1318,Z1318⟩,⟨Z2095,Z5693,Z2095,Z2095⟩,⟨Z3380,(R Z7138 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7196,(R u1 Z18 1)⟩,⟨Z756,(R Z4442 u90 90),Z756,Z756⟩,⟨Z1397,Z5043,Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R Z5727 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z172,Z3671,(R (R Z7363 u16 16) u94 94),Z172⟩,⟨(R u84 Z1020 84),Z4609,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u63 Z1591 63),Z5287,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2514 113),Z5854,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z347,Z3868,Z7568,Z347⟩,⟨(R (R Z1146 u94 94) u118 118),Z4817,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z503 78),Z4106,Z7712,(R u78 Z503 78)⟩,⟨(R Z1224 u20 20),Z4934,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z5609 u90 90),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u64 Z3057 64),(R (R Z7005 u94 94) u118 118),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7257 u94 94),Z35⟩,⟨Z813,Z4476,Z813,Z813⟩,⟨Z1429,Z5219,Z1429,Z1429⟩,⟨(R u43 Z2244 43),Z5757,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,Z7413,(R u65 Z221 65)⟩,⟨(R u84 Z1036 84),Z4682,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1630,Z5422,Z1630,Z1630⟩,⟨Z2575,Z6736,Z2575,Z2575⟩⟩,⟨⟨Z372,Z3983,(R (R Z7601 u94 94) u118 118),Z372⟩,⟨Z1162,Z4839,Z1162,Z1162⟩,⟨Z1874,(R Z5516 u90 90),Z1874,Z1874⟩,⟨(R (R Z2839 u117 117) u127 127),(R Z6892 u94 94),(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4222,(R Z7776 u94 94),(R u107 Z558 107)⟩,⟨Z1241,Z4969,Z1241,Z1241⟩,⟨Z2062,(R Z5632 u90 90),Z2062,Z2062⟩,⟨(R u64 (R u63 Z3273 63) 64),(R (R Z7064 u16 16) u118 118),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7309 u16 16),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4524 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,(R Z5240 u90 90),Z1468,Z1468⟩,⟨(R u107 Z2276 107),Z5783,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3763,Z7438,(R u78 Z287 78)⟩,⟨(R (R Z1090 u93 93) u117 117),Z4742,(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨(R Z1676 u128 128),(R Z5440 u90 90),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2642,Z6780,Z2642,Z2642⟩⟩,⟨⟨Z392,Z4020,Z7644,Z392⟩,⟨Z1182,Z4865,Z1182,Z1182⟩,⟨Z1943,Z5547,Z1943,Z1943⟩,⟨(R u64 Z2855 64),(R (R Z6928 u16 16) u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z597,Z4337,(R Z7819 u118 118),Z597⟩,⟨Z1280,Z4998,Z1280,Z1280⟩,⟨Z2083,Z5664,Z2083,Z2083⟩,⟨Z3337,Z7110,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7335 u16 16),(R u65 Z126 65)⟩,⟨(R Z957 u20 20),Z4562,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1575,(R Z5264 u93 93),Z1575,Z1575⟩,⟨(R (R Z2483 u110 110) u111 111),Z5817,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨Z323,Z3818,(R Z7479 u118 118),Z323⟩,⟨Z1107,Z4780,Z1107,Z1107⟩,⟨Z1772,Z5465,Z1772,Z1772⟩,⟨(R u84 Z2670 84),(R Z6820 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4070 u90 90),Z7675,(R u65 Z446 65)⟩,⟨Z1198,Z4890,Z1198,Z1198⟩,⟨(R (R Z1995 u110 110) u118 118),Z5578,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R (R Z2916 u58 58) u61 61),Z6963,(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨(R u45 Z637 45),Z4398,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1330 u58 58),Z5018,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2099,Z5699,Z2099,Z2099⟩,⟨Z3393,(R Z7142 u94 94),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7218 u94 94),(R u65 Z22 65)⟩,⟨(R (R Z773 u77 77) u111 111),(R Z4450 u90 90),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1410,Z5051,Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z5734 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3679,(R (R Z7367 u16 16) u94 94),(R u84 Z179 84)⟩,⟨(R u84 Z1024 84),Z4624,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z6249 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z351,Z3882,(R Z7574 u118 118),Z351⟩,⟨Z1150,Z4822,Z1150,Z1150⟩,⟨Z1843,Z5495,Z1843,Z1843⟩,⟨(R u63 Z2801 63),Z6864,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u43 Z522 43),Z4112,(R Z7736 u94 94),(R u43 Z522 43)⟩,⟨(R u84 Z1228 84),(R Z4955 u93 93),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2050,(R Z5613 u90 90),Z2050,Z2050⟩,⟨(R u122 Z3082 122),(R Z7027 u118 118),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R (R Z7261 u94 94) u118 118),(R u1 Z39 1)⟩,⟨(R u78 Z817 78),Z4493,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u84 Z1444 84),Z5225,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2248 43),Z5763,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z251,Z3719,Z7417,Z251⟩,⟨(R u84 Z1040 84),Z4698,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u64 Z1638 64),Z5426,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2588 49),Z6745,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z3998 u90 90),Z7612,(R Z377 u16 16)⟩,⟨Z1166,Z4846,Z1166,Z1166⟩,⟨Z1879,Z5522,Z1879,Z1879⟩,⟨Z2843,(R Z6901 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z568,Z4232,(R Z7782 u94 94),Z568⟩,⟨(R u84 Z1245 84),Z4976,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2066,(R Z5638 u90 90),Z2066,Z2066⟩,⟨(R u64 Z3284 64),(R Z7078 u118 118),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7320 u16 16),Z88⟩,⟨(R Z904 u20 20),(R Z4534 u93 93),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1490 u61 61),(R Z5244 u90 90),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u45 Z2301 45),Z5792,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3769,(R Z7449 u118 118),(R u78 Z293 78)⟩,⟨Z1095,Z4746,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5449,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2652 u20 20),Z6787,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z396,Z4027,(R Z7652 u94 94),Z396⟩,⟨Z1186,Z4871,Z1186,Z1186⟩,⟨Z1959,Z5554,Z1959,Z1959⟩,⟨Z2859,(R Z6937 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z607,Z4354,(R Z7837 u118 118),Z607⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),(R Z5004 u93 93),(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨Z2087,Z5669,Z2087,Z2087⟩,⟨Z3353,Z7121,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7339 u16 16) u118 118),Z141⟩,⟨Z962,Z4570,Z962,Z962⟩,⟨(R u63 Z1579 63),Z5270,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2490 49),Z5823,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3825,Z7502,Z330⟩,⟨Z1111,Z4801,Z1111,Z1111⟩,⟨Z1781,Z5469,Z1781,Z1781⟩,⟨(R u84 Z2674 84),(R Z6825 u118 118),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z463,(R Z4078 u93 93),(R Z7688 u94 94),Z463⟩,⟨Z1203,Z4898,Z1203,Z1203⟩,⟨Z2015,(R Z5589 u90 90),Z2015,Z2015⟩,⟨(R u126 (R u122 Z2989 122) 126),Z6971,(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4406,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1362,Z5025,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5710 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3412,(R Z7163 u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7229 u94 94),(R u65 Z26 65)⟩,⟨(R u78 Z804 78),(R Z4456 u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1414,(R Z5211 u93 93),Z1414,Z1414⟩,⟨(R u107 Z2229 107),(R Z5740 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3684,(R Z7377 u16 16),(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),Z4640,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1621 u93 93) u127 127),Z5299,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u49 Z2529 49),(R Z6715 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3886,(R Z7584 u118 118),Z356⟩,⟨Z1154,(R Z4828 u90 90),Z1154,Z1154⟩,⟨Z1850,Z5503,Z1850,Z1850⟩,⟨Z2819,(R Z6870 u118 118),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z542 107),Z4206,Z7754,(R u107 Z542 107)⟩,⟨(R u84 Z1233 84),Z4959,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2054,(R Z5620 u90 90),Z2054,Z2054⟩,⟨(R Z3103 u128 128),Z7041,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R Z7294 u16 16),(R u1 Z44 1)⟩,⟨Z821,Z4498,Z821,Z821⟩,⟨(R u84 Z1448 84),Z5230,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2252 43),Z5769,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z270,Z3733,Z7423,Z270⟩,⟨Z1056,Z4711,Z1056,Z1056⟩,⟨Z1656,(R (R Z5432 u90 90) u93 93),Z1656,Z1656⟩,⟨(R u113 Z2605 113),(R Z6767 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z381,(R Z4006 u93 93),(R Z7619 u118 118),Z381⟩,⟨Z1172,(R Z4855 u93 93),Z1172,Z1172⟩,⟨Z1886,(R Z5532 u93 93),Z1886,Z1886⟩,⟨Z2847,(R Z6917 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z7788 u94 94),(R Z587 u16 16)⟩,⟨Z1254,(R Z4984 u90 90),Z1254,Z1254⟩,⟨Z2072,(R Z5644 u90 90),Z2072,Z2072⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R Z7324 u16 16),(R u1 Z100 1)⟩,⟨Z908,(R Z4540 u93 93),Z908,Z908⟩,⟨Z1524,Z5252,Z1524,Z1524⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z5798,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z305,Z3795,(R Z7455 u94 94),Z305⟩,⟨Z1099,(R Z4771 u90 90),Z1099,Z1099⟩,⟨Z1746,(R Z5455 u93 93),Z1746,Z1746⟩,⟨Z2660,Z6806,Z2660,Z2660⟩⟩,⟨⟨Z402,Z4035,(R (R Z7656 u94 94) u118 118),Z402⟩,⟨Z1190,Z4877,Z1190,Z1190⟩,⟨Z1966,Z5561,Z1966,Z1966⟩,⟨Z2876,Z6941,Z2876,Z2876⟩⟩,⟨⟨Z613,(R Z4380 u93 93),Z613,Z613⟩,⟨Z1310,(R Z5008 u93 93),Z1310,Z1310⟩,⟨Z2091,Z5683,Z2091,Z2091⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z154,Z3642,(R Z7345 u16 16),Z154⟩,⟨(R u84 Z971 84),Z4578,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1583,Z5274,Z1583,Z1583⟩,⟨(R u49 Z2497 49),Z5829,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z334,Z3858,(R Z7531 u94 94),Z334⟩,⟨Z1115,Z4805,Z1115,Z1115⟩,⟨(R u43 Z1802 43),Z5476,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2693 49),Z6842,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z475,Z4090,(R Z7697 u94 94),Z475⟩,⟨Z1210,(R Z4926 u93 93),Z1210,Z1210⟩,⟨(R Z2021 u47 47),(R (R Z5598 u90 90) u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u43 Z3009 43),(R Z6978 u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4424 u90 90),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1383,Z5031,Z1383,Z1383⟩,⟨Z2177,(R Z5714 u93 93),Z2177,Z2177⟩,⟨Z3433,(R (R Z7179 u16 16) u94 94),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7192,(R u1 Z8 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4434 u90 90),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1391,Z5038,Z1391,Z1391⟩,⟨(R u122 Z2201 122),(R Z5722 u93 93),(R u122 Z2201 122),(R u122 Z2201 122)⟩⟩,⟨⟨(R Z165 u20 20),Z3656,(R Z7356 u16 16),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4600,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u63 Z1588 63),Z5282,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2509 113),Z5844,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z343,Z3863,(R Z7536 u94 94),Z343⟩,⟨(R Z1142 u94 94),Z4810,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1827 107),Z5484,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2757,(R (R Z6852 u94 94) u118 118),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z4102,(R Z7702 u94 94),(R u78 Z492 78)⟩,⟨Z1221,Z4931,Z1221,Z1221⟩,⟨Z2041,(R (R Z5604 u90 90) u93 93),Z2041,Z2041⟩,⟨(R u107 Z3045 107),(R Z7002 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7242,(R u65 Z31 65)⟩,⟨Z810,(R Z4470 u93 93),Z810,Z810⟩,⟨Z1423,Z5216,Z1423,Z1423⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5754,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,(R Z7402 u94 94),(R u1 Z200 1)⟩,⟨(R u84 Z1033 84),Z4676,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1626,(R Z5418 u90 90),Z1626,Z1626⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6725,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z365,Z3975,(R Z7598 u94 94),Z365⟩,⟨Z1159,(R Z4833 u90 90),Z1159,Z1159⟩,⟨Z1862,(R Z5513 u90 90),Z1862,Z1862⟩,⟨(R (R Z2835 u117 117) u127 127),Z6889,(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R Z7771 u94 94),(R u107 Z554 107)⟩,⟨(R u84 Z1238 84),(R Z4966 u90 90),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2059,(R Z5627 u90 90),Z2059,Z2059⟩,⟨(R u64 (R u63 Z3270 63) 64),(R (R Z7059 u16 16) u94 94),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R (R Z7303 u16 16) u118 118),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4518 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u84 Z1459 84),(R Z5237 u90 90),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2273 107),Z5776,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u78 Z281 78),Z3760,Z7434,(R u78 Z281 78)⟩,⟨Z1068,(R Z4738 u90 90),Z1068,Z1068⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5437 u90 90),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z387,Z4011,Z7635,Z387⟩,⟨Z1179,Z4862,Z1179,Z1179⟩,⟨(R u45 Z1899 45),Z5543,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2852,(R (R Z6923 u16 16) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z592,Z4330,(R Z7808 u118 118),Z592⟩,⟨Z1275,Z4992,Z1275,Z1275⟩,⟨Z2080,(R Z5659 u93 93),Z2080,Z2080⟩,⟨Z3327,(R Z7103 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7332 u16 16),(R u65 Z117 65)⟩,⟨Z936,Z4555,Z936,Z936⟩,⟨Z1572,(R Z5259 u93 93),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u47 47),Z5807,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z318,Z3813,(R Z7464 u118 118),Z318⟩,⟨Z1104,Z4777,Z1104,Z1104⟩,⟨Z1756,(R Z5460 u93 93),Z1756,Z1756⟩,⟨(R u84 Z2667 84),Z6813,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R Z7663 u118 118),(R u1 Z414 1)⟩,⟨Z1195,Z4885,Z1195,Z1195⟩,⟨(R (R Z1991 u101 101) u110 110),Z5573,(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R (R Z2890 u118 118) u128 128),Z6960,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4390,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1319,Z5015,Z1319,Z1319⟩,⟨Z2096,Z5694,Z2096,Z2096⟩,⟨Z3382,(R Z7139 u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7198 u118 118),(R u65 Z19 65)⟩,⟨Z758,(R Z4444 u90 90),Z758,Z758⟩,⟨Z1407,Z5044,Z1407,Z1407⟩,⟨(R u43 Z2214 43),(R Z5728 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u84 Z173 84),Z3672,(R (R Z7364 u16 16) u94 94),(R u84 Z173 84)⟩,⟨(R u84 Z1021 84),Z4610,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u63 Z1592 63),Z5288,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2520 113),Z5857,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z348,Z3875,(R Z7569 u94 94),Z348⟩,⟨(R (R Z1147 u94 94) u118 118),Z4818,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1837,Z5490,Z1837,Z1837⟩,⟨(R u63 Z2795 63),Z6858,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4107,(R Z7733 u94 94),(R Z509 u90 90)⟩,⟨Z1225,Z4952,Z1225,Z1225⟩,⟨(R Z2047 u111 111),(R Z5610 u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z3070 64),(R Z7006 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R Z7258 u94 94),(R u1 Z36 1)⟩,⟨(R u78 Z814 78),Z4480,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1432,(R Z5222 u90 90),Z1432,Z1432⟩,⟨(R u43 Z2245 43),Z5758,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R Z7414 u94 94),(R u65 Z226 65)⟩,⟨(R u84 Z1037 84),Z4684,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u64 Z1632 64),Z5423,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2576 49),(R Z6739 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3984,(R Z7602 u94 94),(R Z374 u16 16)⟩,⟨Z1163,Z4843,Z1163,Z1163⟩,⟨Z1875,(R Z5517 u90 90),Z1875,Z1875⟩,⟨Z2840,Z6895,Z2840,Z2840⟩⟩,⟨⟨Z559,Z4224,(R Z7777 u94 94),Z559⟩,⟨Z1242,Z4972,Z1242,Z1242⟩,⟨Z2063,(R Z5633 u90 90),Z2063,Z2063⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7065 u16 16),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R (R Z7311 u16 16) u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4526 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,(R Z5241 u90 90),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z5789,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3764,(R Z7440 u118 118),(R u78 Z288 78)⟩,⟨(R Z1091 u117 117),Z4743,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5443 u93 93),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2645,Z6781,Z2645,Z2645⟩⟩,⟨⟨Z393,Z4024,Z7646,Z393⟩,⟨Z1183,Z4868,Z1183,Z1183⟩,⟨Z1950,Z5548,Z1950,Z1950⟩,⟨Z2856,Z6933,Z2856,Z2856⟩⟩,⟨⟨Z602,Z4338,(R Z7823 u118 118),Z602⟩,⟨(R (R Z1301 u90 90) u93 93),Z4999,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2084,Z5665,Z2084,Z2084⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R Z7336 u16 16),(R u65 Z127 65)⟩,⟨(R Z958 u20 20),Z4564,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u63 Z1576 63),(R Z5265 u93 93),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z5818,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z326,Z3820,(R Z7483 u118 118),Z326⟩,⟨Z1108,Z4781,Z1108,Z1108⟩,⟨Z1778,Z5466,Z1778,Z1778⟩,⟨Z2671,Z6821,Z2671,Z2671⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z4072 u90 90),(R Z7678 u118 118),(R (R Z455 u77 77) u105 105)⟩,⟨Z1199,Z4891,Z1199,Z1199⟩,⟨Z1996,Z5581,Z1996,Z1996⟩,⟨(R u126 (R u122 Z2983 122) 126),Z6965,(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4400,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1331 u58 58),Z5022,(R Z1331 u58 58),(R Z1331 u58 58)⟩,⟨Z2100,Z5702,Z2100,Z2100⟩,⟨Z3394,Z7145,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7219,(R u65 Z23 65)⟩,⟨(R (R Z774 u77 77) u111 111),(R Z4451 u90 90),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R Z5735 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z180,Z3680,(R Z7371 u16 16),Z180⟩,⟨(R u84 Z1025 84),Z4628,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1615,Z5294,Z1615,Z1615⟩,⟨(R u49 Z2525 49),(R Z6261 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z352,Z3883,Z7575,Z352⟩,⟨Z1151,Z4823,Z1151,Z1151⟩,⟨Z1844,Z5496,Z1844,Z1844⟩,⟨(R u63 Z2804 63),(R Z6865 u118 118),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u43 Z525 43),Z4196,(R (R Z7737 u94 94) u118 118),(R u43 Z525 43)⟩,⟨Z1229,Z4956,Z1229,Z1229⟩,⟨Z2051,(R Z5614 u90 90),Z2051,Z2051⟩,⟨(R u122 Z3092 122),Z7038,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7262 u94 94),(R u1 Z41 1)⟩,⟨(R u78 Z818 78),Z4494,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1445,Z5226,Z1445,Z1445⟩,⟨(R u43 Z2249 43),Z5764,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z263,Z3721,Z7418,Z263⟩,⟨(R u84 Z1041 84),Z4700,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u64 Z1640 64),Z5427,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2602 113),(R Z6755 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3999 u90 90),Z7613,(R Z378 u16 16)⟩,⟨Z1167,(R Z4849 u93 93),Z1167,Z1167⟩,⟨Z1882,Z5527,Z1882,Z1882⟩,⟨Z2844,Z6904,Z2844,Z2844⟩⟩,⟨⟨Z579,Z4234,(R (R Z7783 u94 94) u118 118),Z579⟩,⟨(R u84 Z1246 84),(R Z4979 u90 90),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2067,(R Z5639 u90 90),Z2067,Z2067⟩,⟨(R u64 (R Z3290 u62 62) 64),Z7085,(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R Z7321 u16 16),(R u1 Z89 1)⟩,⟨(R Z905 u20 20),(R Z4536 u93 93),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1492 u61 61),(R Z5247 u93 93),(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R u45 Z2306 45),Z5793,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3774,Z7450,Z296⟩,⟨Z1096,Z4747,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5450,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2653 u20 20),(R Z6789 u118 118),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z397,Z4028,(R Z7653 u94 94),Z397⟩,⟨Z1187,Z4872,Z1187,Z1187⟩,⟨Z1962,Z5555,Z1962,Z1962⟩,⟨(R u64 Z2860 64),Z6938,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z608,Z4356,(R Z7843 u118 118),Z608⟩,⟨(R (R Z1306 u93 93) u121 121),(R Z5005 u93 93),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨Z2088,Z5676,Z2088,Z2088⟩,⟨Z3357,(R Z7124 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7340 u16 16),Z146⟩,⟨(R u84 Z967 84),Z4572,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,Z5271,Z1580,Z1580⟩,⟨(R u49 Z2491 49),Z5824,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3830,(R Z7503 u94 94),Z331⟩,⟨Z1112,(R Z4802 u93 93),Z1112,Z1112⟩,⟨Z1782,Z5470,Z1782,Z1782⟩,⟨Z2675,(R Z6830 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z469,(R Z4080 u93 93),Z7691,Z469⟩,⟨Z1204,Z4922,Z1204,Z1204⟩,⟨(R Z2017 u47 47),(R Z5593 u90 90),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),Z6972,(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4408,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1365,Z5026,Z1365,Z1365⟩,⟨Z2155,(R Z5711 u93 93),Z2155,Z2155⟩,⟨Z3413,(R Z7175 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7230,(R u65 Z27 65)⟩,⟨(R u78 Z805 78),(R Z4457 u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1416,Z5212,Z1416,Z1416⟩,⟨(R u107 Z2230 107),(R Z5743 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3686,(R Z7378 u16 16),(R u84 Z187 84)⟩,⟨(R u84 Z1029 84),Z4652,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1622 u93 93) u127 127),Z5300,(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨(R u49 Z2532 49),Z6718,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3887,(R Z7588 u94 94),Z357⟩,⟨Z1155,(R Z4829 u90 90),Z1155,Z1155⟩,⟨Z1853,(R Z5509 u90 90),Z1853,Z1853⟩,⟨Z2820,Z6871,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z545 107),Z4208,(R Z7755 u118 118),(R u107 Z545 107)⟩,⟨(R u84 Z1234 84),Z4960,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2055,(R Z5621 u90 90),Z2055,Z2055⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7042,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R Z7295 u16 16),(R u1 Z45 1)⟩,⟨Z823,Z4500,Z823,Z823⟩,⟨Z1449,Z5231,Z1449,Z1449⟩,⟨(R u107 Z2269 107),Z5770,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z271 u14 14),Z3735,(R Z7425 u94 94),(R Z271 u14 14)⟩,⟨Z1063,Z4712,Z1063,Z1063⟩,⟨Z1657,(R Z5433 u90 90),Z1657,Z1657⟩,⟨(R u113 Z2612 113),(R Z6768 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z382,(R Z4007 u93 93),(R Z7623 u118 118),Z382⟩,⟨Z1175,(R Z4856 u93 93),Z1175,Z1175⟩,⟨Z1887,(R Z5537 u93 93),Z1887,Z1887⟩,⟨(R u64 Z2848 64),(R Z6918 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4242,(R (R Z7791 u94 94) u118 118),(R Z588 u16 16)⟩,⟨Z1255,(R Z4985 u90 90),Z1255,Z1255⟩,⟨Z2076,(R Z5647 u90 90),Z2076,Z2076⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R Z7325 u16 16),(R u1 Z101 1)⟩,⟨(R u84 Z921 84),(R Z4542 u93 93),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1530,Z5253,Z1530,Z1530⟩,⟨(R u45 Z2330 45),Z5799,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,Z3799,(R Z7456 u94 94),Z308⟩,⟨Z1100,Z4772,Z1100,Z1100⟩,⟨Z1748,(R Z5456 u93 93),Z1748,Z1748⟩,⟨(R u84 Z2661 84),(R Z6809 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z403,Z4036,(R Z7657 u94 94),Z403⟩,⟨Z1191,Z4878,Z1191,Z1191⟩,⟨Z1967,Z5562,Z1967,Z1967⟩,⟨Z2885,(R Z6942 u118 118),Z2885,Z2885⟩⟩,⟨⟨Z614,Z4382,Z614,Z614⟩,⟨Z1312,(R Z5009 u93 93),Z1312,Z1312⟩,⟨Z2092,Z5684,Z2092,Z2092⟩,⟨Z3373,(R Z7133 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3651,(R (R Z7349 u16 16) u118 118),Z156⟩,⟨(R u84 Z972 84),Z4580,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1584,Z5277,Z1584,Z1584⟩,⟨(R u49 Z2499 49),Z5832,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z335,Z3859,(R Z7532 u94 94),Z335⟩,⟨Z1122,Z4806,Z1122,Z1122⟩,⟨Z1807,Z5477,Z1807,Z1807⟩,⟨(R u49 Z2694 49),(R Z6848 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z480 u14 14),Z4092,(R Z7698 u94 94),(R Z480 u14 14)⟩,⟨Z1211,Z4927,Z1211,Z1211⟩,⟨(R Z2022 u47 47),(R (R Z5600 u90 90) u93 93),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6992 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z724,(R (R Z4426 u90 90) u93 93),Z724,Z724⟩,⟨Z1385,Z5032,Z1385,Z1385⟩,⟨(R Z2178 u58 58),(R Z5718 u93 93),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3434,(R Z7182 u16 16),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41424 ok41424)
