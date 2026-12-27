import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s37211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 13086916684) (lf 15637717129) (lf 15637717129)) (node (lf 125357547602052) (lf 864791189114060854) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438291535) (lf 1153035863748902932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731369638) (lf 819738700165857304) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071971074416623758) (lf 113262180925518) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395719213236274) (lf 1153024869840420902) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1243006692703223812) (lf 107212987596830) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104703966975552176150) (lf 7379517371482252951582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 9372026963314640552008) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 8707746012778725933118) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777399822) (lf 100066497888310) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 109963646435400) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 13087014996) (lf 12550774955) (lf 12550774955)) (node (lf 57729259986953) (lf 100062001201206) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 140749435043890) (lf 16040943823) (lf 16040943823))) (node (node (lf 5167489035) (lf 3506559) (lf 5167489035) (lf 5167489035)) (node (lf 132504104607917) (lf 1144016570135068696) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223437) (lf 139650460008572) (lf 6510223437) (lf 6510223437)) (node (lf 16712114419) (lf 1153024870511509552) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691241495) (lf 13087752364) (lf 3691241495) (lf 3691241495)) (node (lf 1405189058262908952) (lf 102265185599518) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876645) (lf 1117024657037197388) (lf 876645) (lf 876645)) (lf 140754603131118)) (node (node (lf 319523) (lf 13087752268) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 105564660006976) (lf 12819292319) (lf 12819292319)) (node (lf 136905372803303) (lf 8707800026287440527368) (lf 136905372803303) (lf 136905372803303)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1117024662070427760) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 1080963974449463350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454063665) (lf 936856485370658884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 864774695835664408) (lf 13892706443) (lf 13892706443)) (node (lf 12416606357) (lf 83571205832728) (lf 12416606357) (lf 12416606357)) (node (lf 12544308436063486623764) (lf 105559559405632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130743) (lf 7231970454783723536440) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573011789929414664) (lf 136350985551907) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622809) (lf 9371846796239801221150) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 1117024657037197396) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 11611185285) (lf 12483584124) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 113261241073742) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742763) (lf 7674692288364302270476) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 11879637135) (lf 9371657641756916432920) (lf 11879637135) (lf 11879637135)) (node (lf 12248998395249496195084) (lf 109963645812808) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057856689) (lf 7674611236765148987428) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023080049508360) (lf 94568940027934) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 846777896962130068) (lf 9372062965723380514840) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1777753) (lf 1080973869248512072) (lf 1777753) (lf 1777753)) (node (lf 13872496542763149099064) (lf 8560145037491505184828) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 900819985864613942) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559227) (lf 1080950780309930014) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 6493884492663606050824) (lf 15638241477) (lf 15638241477)) (lf 3375377)) (node (node (lf 15503515783) (lf 1080971125838446656) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 131952939073648) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144652) (lf 7674638246268285353998) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211583)))) (node (node (node (node (lf 155655) (lf 3375437) (lf 155655) (lf 155655)) (node (lf 15637880969) (lf 136352529055820) (lf 15637880969) (lf 15637880969)) (node (lf 4899528711) (lf 9150449851752004452406) (lf 4899528711) (lf 4899528711)) (node (lf 13503584177088541540430) (lf 936839992696242214) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1071961176328683662) (lf 8855256894083166552088) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 136351925076052) (lf 53331750412365) (lf 53331750412365)) (node (lf 135256306770098) (lf 7674638261661448142890) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 10268876947) (lf 1116999920575774750) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 8855256897381701435422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 113255335444556) (lf 614427) (lf 614427)) (node (lf 1711436586065756268) (lf 1153035866970128452) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 1144014371850010678) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575607) (lf 12483657824) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 13087244372) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 1144014369366573110) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 936849888300892216) (lf 17114718415) (lf 17114718415))) (node (node (lf 11610988677) (lf 711652306357305368) (lf 11610988677) (lf 11610988677)) (node (lf 1378164161762451490) (lf 864774697781821464) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 7583965257) (lf 8855337980866691924032) (lf 7583965257) (lf 7583965257)) (node (lf 8121147507) (lf 1153029268558086192) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 107215270019136) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 864777995511398430) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 1144050653250650188) (lf 942187) (lf 942187)) (lf 140204243271870)) (node (node (lf 1368227) (lf 13087752276) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751548574) (lf 109962706190408) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638257865) (lf 1153051256106614792) (lf 15638257865) (lf 15638257865)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 136352529088632) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 900825491073204288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577312604388730732592) (lf 140750643003460) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13892837519) (lf 927848735823216664) (lf 13892837519) (lf 13892837519)) (node (lf 12013838485) (lf 83569326850072) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 1080969471202164800) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 1153025970560024632) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560971784) (lf 11543740451) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 86869740716062) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 139646433460308) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 1324087979878400006) (lf 139650460311678) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 141300197695649) (lf 113261241401422) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 1153029266142167052) (lf 16040960235) (lf 16040960235)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 16040468623) (lf 900814493675225112) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 1144024268998164552) (lf 1695823) (lf 1695823)) (node (lf 141303419314385) (lf 1153022670682914852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 1098981675520786580) (lf 864785697058848798) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 5973385241) (lf 927851482723237960) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283577) (lf 7674728343549600366652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805747853) (lf 927848737836482614) (lf 10805747853) (lf 10805747853)) (node (lf 1548475) (lf 102266796605494) (lf 1548475) (lf 1548475)) (node (lf 15906676901) (lf 7674485120582419595272) (lf 15906676901) (lf 15906676901)) (lf 3195157)) (node (node (lf 15637733541) (lf 1144019869408149568) (lf 15637733541) (lf 15637733541)) (node (lf 55531042054213) (lf 139649520484476) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080994218402152620) (lf 1153024868229808142) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 139651063988300) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217785703672605851654) (lf 7600959378354602573878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 828759099197292592) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 1450157) (lf 900822190256619544) (lf 1450157) (lf 1450157)) (node (lf 5436465225) (lf 136351925076064) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 1153035865225297962) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253525) (lf 1144021518340046878) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651826838) (lf 864793393640243230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 131948912214092) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 9003074071839315427408) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 105565599064128) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114341567) (lf 139650460385406) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642341) (lf 7674692286165279014920) (lf 66528037642341) (lf 66528037642341)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 131948912312387) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485861384) (lf 1080963973643927606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946257) (lf 855787294031331388) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301723147) (lf 94568201084952) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 900803493995544600) (lf 12282388627) (lf 12282388627)) (node (lf 16107839694) (lf 1080969471202000960) (lf 16107839694) (lf 16107839694)) (node (lf 8523800691) (lf 1153035865627951152) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 113262785298510) (lf 10671546503) (lf 10671546503)) (node (lf 12416639129) (lf 864777998195752990) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 1117005965339394126) (lf 1990885) (lf 1990885)) (lf 141303956250817)) (node (node (lf 160535408844834) (lf 13087752288) (lf 160535408844834) (lf 160535408844834)) (node (lf 35738356228145) (lf 1144024268058640456) (lf 35738356228145) (lf 35738356228145)) (node (lf 16712016101) (lf 140748226920460) (lf 16712016101) (lf 16712016101)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 6715326495137909162008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 105565599301696) (lf 7181295691) (lf 7181295691)) (node (lf 132507192107185) (lf 1098992669026058320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435940877) (lf 107212585041944) (lf 5435940877) (lf 5435940877)) (node (lf 12685090965) (lf 1143997876692221976) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038938879508502) (lf 9150666030031676768320) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528440295481) (lf 8707908139066776682552) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88520954912905) (lf 139649520484387) (lf 88520954912905) (lf 88520954912905)) (node (lf 103366643826858) (lf 1080950779504394270) (lf 103366643826858) (lf 103366643826858)) (node (lf 7047258149) (lf 136347764326496) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 10847144912192639614982) (lf 105558217064483) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545760) (lf 136350985551956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 1153055654421626892) (lf 1941613) (lf 1941613)) (lf 3277113))) (node (node (node (lf 1677795333) (lf 3506547) (lf 1677795333) (lf 1677795333)) (node (lf 12819193999) (lf 94568201322520) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 131953878499404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014896) (lf 8560145024297365651492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812127763) (lf 102265185132574) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 94568603877406) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1117002666804412488) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 1153035866433257532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548449) (lf 107214598307894) (lf 1548449) (lf 1548449)) (node (lf 12953559213) (lf 927841590339813430) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041038983332) (lf 828750301493657608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375385)) (node (node (lf 12416508041) (lf 109962102308936) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 927843790034157622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957302001836) (lf 846764700808478740) (lf 131957302001836) (lf 131957302001836)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 163834346430498) (lf 1117005970372755534) (lf 163834346430498) (lf 163834346430498)) (node (lf 13893165191) (lf 9150485880549023481910) (lf 13893165191) (lf 13893165191)) (node (lf 17114734831) (lf 1044931881311469616) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 1974449) (lf 102264782716952) (lf 1974449) (lf 1974449)) (node (lf 53331750395977) (lf 131953878597744) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329300565) (lf 1153022671488221232) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080579607) (lf 107214598930486) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 102265185271838) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457315920) (lf 131948912312396) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 1153055660864077932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677910169) (lf 109964250529864) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551866551) (lf 105564659679296) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282160193960349040712) (lf 7674701293364533772296) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 10939760736) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 1116992771199860790) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856716849) (lf 1098981673909780540) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43432789794827) (lf 102265521373208) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 9371846792941266337816) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 927847082797678656) (lf 942163) (lf 942163)) (node (lf 7986798647) (lf 1153052358302613552) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 11544060000) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 900806793335734302) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 131948912312404) (lf 1892547) (lf 1892547)) (lf 141304291786944)) (node (node (lf 1417381) (lf 131954483085424) (lf 1417381) (lf 1417381)) (node (lf 1441187619047669808) (lf 131952938975308) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175145161) (lf 6789194529629104635916) (lf 16175145161) (lf 16175145161)) (lf 3227955))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 12819243179) (lf 711652309645639704) (lf 12819243179) (lf 12819243179)) (node (lf 44535388872717) (lf 1144019870951653440) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 1099008062188847212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288440841) (lf 89620399226904) (lf 3288440841) (lf 3288440841)) (node (lf 16443187349) (lf 1143997876692320280) (lf 16443187349) (lf 16443187349)) (node (lf 2023623) (lf 9372062987713613070400) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 9003083065844430651448) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 102266796531766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 173731159212093) (lf 1116979577060327454) (lf 173731159212093) (lf 173731159212093)) (node (lf 7852564517) (lf 9372063014101892137072) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 12282290311) (lf 107215269298240) (lf 12282290311) (lf 12282290311)) (node (lf 1597507) (lf 136350985551968) (lf 1597507) (lf 1597507)) (node (lf 68727060930661) (lf 1098966279539032078) (lf 68727060930661) (lf 68727060930661)) (lf 3244349))) (node (node (node (lf 10268778631) (lf 3277173) (lf 10268778631) (lf 10268778631)) (node (lf 16040583335) (lf 1144008873553674264) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967695) (lf 113262180597838) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 1153035864822644772) (lf 1990771) (lf 1990771))) (node (node (lf 97866602414227) (lf 878307491057238046) (lf 97866602414227) (lf 97866602414227)) (node (lf 65425170161715) (lf 94568604205086) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 1117002666804510792) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302006923448) (lf 1153051259596275772) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302559) (lf 1116992771199516707) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 1116992774689718326) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047274535) (lf 936836692550746120) (lf 7047274535) (lf 7047274535)) (lf 3490073)) (node (node (lf 11879620745) (lf 109964250021960) (lf 11879620745) (lf 11879620745)) (node (lf 125357748953282) (lf 1116994974384062518) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826572574823) (lf 1153018271562596372) (lf 69826572574823) (lf 69826572574823)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 10939531340) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 13503584177088541573222) (lf 801730904363253796) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 1071953479747289230) (lf 7600878297068635340824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130855776862350) (lf 1144027567533047886) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577896691) (lf 8707745999584586399782) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981044251920580612) (lf 89620801650718) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 819741998700740638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 1117002667073142856) (lf 1007699) (lf 1007699)) (node (lf 8523833459) (lf 1153035866567475262) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960982613777367054) (lf 100063880175670) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 12483657804) (lf 12953575611) (lf 12953575611)) (node (lf 16577798375) (lf 7231871349203642138632) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 131952334995540) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1080963973643862070) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 846777895753318456) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5167489029) (lf 3539327) (lf 5167489029) (lf 5167489029)) (node (lf 16174817457) (lf 864774696439644184) (lf 16174817457) (lf 16174817457)) (node (lf 7583965261) (lf 900825483691229248) (lf 7583965261) (lf 7583965261)) (node (lf 16712114405) (lf 7674701315354766327856) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691175943) (lf 105564659515427) (lf 3691175943) (lf 3691175943)) (node (lf 12953526455) (lf 1144016570537721886) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 131949717749836) (lf 942181) (lf 942181)) (lf 140754603131070)) (node (node (lf 352291) (lf 113262785413198) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 1144019870012129344) (lf 17114325175) (lf 17114325175)) (node (lf 16175145191) (lf 8781587002582412951560) (lf 16175145191) (lf 16175145191)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 131954482577520) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9372026953419035902006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13577312605488510992464) (lf 1044942876427747396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671480967) (lf 878307490654584856) (lf 10671480967) (lf 10671480967)) (node (lf 16443187379) (lf 1143997876692156440) (lf 16443187379) (lf 16443187379)) (node (lf 729159) (lf 1080969471202066496) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 7674692312553558081592) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 136350985904248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16711688377) (lf 86867056361502) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 131949717749844) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 15369347237) (lf 12483264579) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 113261241172046) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255299691) (lf 8707709956493916209164) (lf 8255299691) (lf 8255299691)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 16040468647) (lf 819749700382408728) (lf 16040468647) (lf 16040468647)) (node (lf 12249124497688531386380) (lf 1080973874214862920) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347153) (lf 6936768495413189017636) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023082331226124) (lf 94568603738142) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1098981675520901284) (lf 1143997876692549656) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6510288981) (lf 927851480038883400) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300021) (lf 8707718990081450033212) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 2080595987) (lf 900827140072210486) (lf 2080595987) (lf 2080595987)) (node (lf 106115557187757) (lf 9372026940224896368670) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241445) (lf 7674476113383164837896) (lf 15638241445) (lf 15638241445)) (lf 3457297)) (node (node (lf 11879637157) (lf 1116999922857476160) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 1144046258291196016) (lf 1630403) (lf 1630403)) (node (lf 132507057873069) (lf 1153018271159943182) (lf 132507057873069) (lf 132507057873069)) (lf 3244351)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 828759099600830600) (lf 10939760716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6912860231) (lf 864791192335286326) (lf 6912860231) (lf 6912860231)) (node (lf 13503584176538450182222) (lf 140748629737510) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 819738703387082776) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 12483264596) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 7674692304856976687146) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 89620801880094) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 9150404802561591132190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 113256140750924) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756220) (lf 1153051260133146692) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 87971601760398) (lf 1144021519950659638) (lf 87971601760398) (lf 87971601760398)) (node (lf 106115691372703) (lf 131953878990960) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266164902) (lf 1153018270757289992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498123) (lf 139651063988308) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485877828) (lf 927841585239539766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9372026984762366017742) (lf 1062950677867495480) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 94567463469188) (lf 711652308504789016) (lf 94567463469188) (lf 94567463469188)) (node (lf 11289920813158002606098) (lf 8855301930079440338968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7584096337) (lf 9371846814931498893376) (lf 7584096337) (lf 7584096337)) (node (lf 8523817079) (lf 8560226095687728234544) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282175639) (lf 109964250415176) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 864777996316704798) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 139646433460300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358969585)) (node (node (lf 1400995) (lf 12483035171) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 109962706288712) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 1152999579327774732) (lf 136905372803301) (lf 136905372803301)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1144050657881211000) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 105565599137856) (lf 5302231115) (lf 5302231115)) (node (lf 132507192107241) (lf 1044949473497514064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927828394254614662) (lf 107212584943640) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138213) (lf 1080947480969510936) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 1116998268757999680) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 7674728341350577111096) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 11544060028) (lf 88520954929301) (lf 88520954929301)) (node (lf 855787295844221098) (lf 1144001175227039774) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7315726437) (lf 1117024657037197408) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 1324114369164140578) (lf 139650460008515) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 141300197630113) (lf 1144027566593523790) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726059) (lf 8707800028486463782924) (lf 15906726059) (lf 15906726059)) (lf 3178809))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819194023) (lf 94568201158680) (lf 12819194023) (lf 12819194023)) (node (lf 61028331806735) (lf 113262180548684) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789224625) (lf 7674692301558441803812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 819741998096760862) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 900814494077878302) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 9371873840927309676616) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185305) (lf 8707746011679214305340) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894357) (lf 107214598209590) (lf 12684894357) (lf 12684894357)) (node (lf 12685107373) (lf 864791195556511798) (lf 12685107373) (lf 12685107373)) (node (lf 16443547845) (lf 1152999579059339272) (lf 16443547845) (lf 16443547845)) (lf 3227925)) (node (node (lf 12416589991) (lf 1144021520621748288) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692805) (lf 864793395250855990) (lf 46734143692805) (lf 46734143692805)) (node (lf 1080994218402152620) (lf 8707800029585975410702) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230536) (lf 113262784577614) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893181639) (lf 900819986669961270) (lf 13893181639) (lf 13893181639)) (node (lf 140203907735783) (lf 846773497706807344) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 12953460909) (lf 102264782553112) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 12483264608) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 7674674293757002055728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876933) (lf 100067101294627) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 900822190659272734) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 136347495596108) (lf 1040479) (lf 1040479)) (node (lf 69827243663423) (lf 1153051260938453072) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 104464276177038) (lf 107215270133824) (lf 104464276177038) (lf 104464276177038)) (node (lf 140200686117023) (lf 900825490133680192) (lf 140200686117023) (lf 140200686117023)) (node (lf 66528037642313) (lf 8707709954294892953608) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 131954482479200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 100063880314934) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946225) (lf 882808891795603516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080497671) (lf 107213927677976) (lf 2080497671) (lf 2080497671)) (node (lf 16308953267) (lf 900803494800850968) (lf 16308953267) (lf 16308953267)) (node (lf 131955422773448) (lf 1116998268757835840) (lf 131955422773448) (lf 131955422773448)) (node (lf 7986896951) (lf 8707908134668730171440) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282224791) (lf 11544059988) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 9371810767442782191646) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 113258019946574) (lf 1876163) (lf 1876163)) (lf 141304291852528)) (node (node (lf 1315106069256880132) (lf 131953878499363) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738222010417) (lf 113261241024588) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241481) (lf 6936714439023520940044) (lf 15638241481) (lf 15638241481)) (lf 3326257))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 837756402310299672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1080969476168351808) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419363561) (lf 140751448309840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288457225) (lf 1080953530968047640) (lf 3288457225) (lf 3288457225)) (node (lf 16443220153) (lf 1080947480969609240) (lf 16443220153) (lf 16443220153)) (node (lf 1777863) (lf 1080969472007602240) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 1153049060304551992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094446217) (lf 139649520787582) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454634) (lf 86869740781598) (lf 104466155454634) (lf 104466155454634)) (node (lf 7315693637) (lf 1144050653250650208) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 1499303) (lf 105564055633984) (lf 1499303) (lf 1499303)) (node (lf 9445602264933595480224) (lf 11543740500) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68727060930667) (lf 792721504877281294) (lf 68727060930667) (lf 68727060930667)) (lf 3326265))) (node (node (node (lf 40133852209157) (lf 3178869) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040583339) (lf 1080958478770372632) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 136351925076044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8892402629997261095088) (lf 7674728330355460833316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3422740499) (lf 107214867251230) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930775) (lf 94568603975710) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973286937) (lf 109959484964936) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 8707908141265799938108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684796045) (lf 1080963973643681827) (lf 12684796045) (lf 12684796045)) (node (lf 1548461) (lf 100067101540406) (lf 1548461) (lf 1548461)) (node (lf 7449944167) (lf 846764700003172360) (lf 7449944167) (lf 7449944167)) (lf 3408153)) (node (node (lf 15637880999) (lf 109964249792584) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 102266795884598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 113262784905294) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8486430125394151096454) (lf 900819989354315830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 1062946279820984368) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 1080966175351767064) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 1144046259230720112) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724918087124272316500) (lf 7010609521500759752752) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 12483657763) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 102265185370142) (lf 66524816023577) (lf 66524816023577)) (node (lf 193520556818520) (lf 136347495694412) (lf 193520556818520) (lf 193520556818520)) (lf 14093884494345342271550)) (node (node (lf 12953329817) (lf 12482871331) (lf 12953329817) (lf 12953329817)) (node (lf 12819325087) (lf 105564659777600) (lf 12819325087) (lf 12819325087)) (node (lf 13282196222757368004680) (lf 7674728314962298044424) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 13087244384) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 100063880413238) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722695761) (lf 140750106132540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789794823) (lf 102264782479384) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061901273685835922) (lf 83568521478168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 8855365002464456196160) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 1153055656837546032) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301653) (lf 11543511107) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711688377) (lf 8855337962174994251806) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 136347495694420) (lf 1990891) (lf 1990891)) (lf 1157564758855909568)) (node (node (lf 15369347237) (lf 136351925428344) (lf 15369347237) (lf 15369347237)) (node (lf 1441187618913452080) (lf 136350985551948) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16712016073) (lf 7674638245168773726220) (lf 16712016073) (lf 16712016073)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 11879669903) (lf 711652310450946072) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162573) (lf 109963645648968) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507191877809) (lf 140753327358060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435924489) (lf 107212585271320) (lf 5435924489) (lf 5435924489)) (node (lf 12684927125) (lf 1080947481775046680) (lf 12684927125) (lf 12684927125)) (node (lf 1630359) (lf 1144019866925105216) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466033208) (lf 1153052358839484472) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969714099905612644488) (lf 107214867447862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 173731159212093) (lf 86869740879902) (lf 173731159212093) (lf 173731159212093)) (node (lf 6778560549) (lf 1144046255204171888) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 15503646887) (lf 105564055797824) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 11543740512) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 140748226936846) (lf 68727060930637) (lf 68727060930637)) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040386703) (lf 837769596450029592) (lf 16040386703) (lf 16040386703)) (node (lf 130855844044998) (lf 113262180696142) (lf 130855844044998) (lf 130855844044998)) (node (lf 7986913395) (lf 7674638259462424887334) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1144008873956327454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711884953) (lf 109959485063240) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 1153052359107919932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870927) (lf 1116992771199623222) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823350956063) (lf 100067101868086) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449927751) (lf 1062937482117349384) (lf 7449927751) (lf 7449927751)) (lf 3522841)) (node (node (lf 15637815461) (lf 1144024269602144328) (lf 15637815461) (lf 15637815461)) (node (lf 109964384813188) (lf 102266796212278) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856897103) (lf 8707709960891962720276) (lf 62129856897103) (lf 62129856897103)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 13087014988) (lf 15637881009) (lf 15637881009)) (node (lf 5302198343) (lf 864791190456238134) (lf 5302198343) (lf 5302198343)) (node (lf 13503521126143666995278) (lf 936838893184614436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13490135177) (lf 3506553) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731369614) (lf 819738700702728216) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 12483035220) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1153029267886997542) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678253408274) (lf 107212987695134) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 93696104730988573316399126) (lf 819741999237611550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 679963) (lf 9372062992111659581512) (lf 679963) (lf 679963)) (node (lf 8523833451) (lf 8707800059272789360708) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 107214598537270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405471) (lf 113262181318734) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638257863) (lf 7674593206973476683784) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 131954482479188) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1116992771199696950) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 855785095008075832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1207006482449645572) (lf 13087014947) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 7600959383852160712768) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355885498596) (lf 8707718983484380266544) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893331) (lf 105564660326464) (lf 10268893331) (lf 10268893331)) (node (lf 1515703) (lf 7379562407478526738462) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 1144046255204073548) (lf 876647) (lf 876647)) (lf 140754603065534)) (node (node (lf 417827) (lf 12482936867) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 109962706124872) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835915977) (lf 9002947931467330224136) (lf 136904835915977) (lf 136904835915977)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1144046255204073539) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 9372062982216054931510) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13577312605488510795824) (lf 1062957274937262148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955783) (lf 900827138058944536) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685041829) (lf 927825092565123096) (lf 12685041829) (lf 12685041829)) (node (lf 974937) (lf 1116998268757901376) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 8707709980683172020280) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252196339615170568) (lf 136350985551939) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 86867861667870) (lf 16711622809) (lf 16711622809)) (node (lf 1597603) (lf 1144046255204073556) (lf 1597603) (lf 1597603)) (lf 3227907)) (node (node (lf 15369281669) (lf 13087752316) (lf 15369281669) (lf 15369281669)) (node (lf 141300197728417) (lf 1080977171810222158) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449960491) (lf 1153024868095590412) (lf 7449960491) (lf 7449960491)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (node (lf 12819243151) (lf 102266125352984) (lf 12819243151) (lf 12819243151)) (node (lf 12249124496039062568972) (lf 1117002671233892424) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347121) (lf 7674638258362913259556) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023082331226120) (lf 107213927727134) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1098981675520901268) (lf 819749700785061918) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5973385289) (lf 927851480844189768) (lf 5973385289) (lf 5973385289)) (node (lf 141303956283625) (lf 8781505966376422457404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080595979) (lf 100066497495094) (lf 2080595979) (lf 2080595979)) (node (lf 12953559227) (lf 9372062969021915398174) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 1152998479547695112) (lf 16443613413) (lf 16443613413)) (lf 3522833)) (node (node (lf 12416508069) (lf 107215269625920) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 136350985584760) (lf 1613893) (lf 1613893)) (node (lf 132507057823917) (lf 7674692289463813898254) (lf 132507057823917) (lf 132507057823917)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 1044936280432230564) (lf 13087244364) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302181895) (lf 9371810780636921724982) (lf 5302181895) (lf 5302181895)) (node (lf 140203907735787) (lf 936842191719497770) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 7583834161) (lf 9371765728147973521432) (lf 7583834161) (lf 7583834161)) (node (lf 5436465229) (lf 139650460008532) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867123) (lf 8707709972986590625834) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220755) (lf 107212987924510) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 819742001921966110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844098957338) (lf 1080977167783411788) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065690684) (lf 1153055658179723332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 104464343359638) (lf 105565599039523) (lf 104464343359638) (lf 104464343359638)) (node (lf 140200686117047) (lf 136351925502072) (lf 140200686117047) (lf 140200686117047)) (node (lf 1908841) (lf 7674647250169005228040) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 131948912312355) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 9371873831031705026614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1974385) (lf 1098979474886524984) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 878288798956634136) (lf 1171471) (lf 1171471)) (node (lf 1378164161560985618) (lf 864774699660869656) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132505178595529) (lf 105558754033728) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147495) (lf 8707800048277673082928) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546515) (lf 13087637580) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719513) (lf 8855301933377975222302) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 113258019848270) (lf 1892581) (lf 1892581)) (lf 141304358969537)) (node (node (lf 1466531) (lf 12483584096) (lf 1466531) (lf 1466531)) (node (lf 35738356260921) (lf 1117002670294368328) (lf 35738356260921) (lf 35738356260921)) (node (lf 16175145189) (lf 6493920523659648335884) (lf 16175145189) (lf 16175145189)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 139651063988348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 927847088837476416) (lf 7181279307) (lf 7181279307)) (node (lf 141303419363565) (lf 1062963872007028816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1006739465) (lf 83569326448664) (lf 1006739465) (lf 1006739465)) (node (lf 16443138197) (lf 1116976278525345816) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 105561438552128) (lf 581655) (lf 581655)) (node (lf 9372063017957968363702) (lf 1153029269094957112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88520954929289) (lf 11543740483) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466222637234) (lf 927828392979054622) (lf 104466222637234) (lf 104466222637234)) (node (lf 7852597349) (lf 131949717749856) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 1324114368157466630) (lf 139651064479870) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7121298999747529801888) (lf 11543511124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943787) (lf 1153035863212032012) (lf 16040943787) (lf 16040943787)) (lf 3211577))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 927836091439497240) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 12482936908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419117745) (lf 8707709969688055742500) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812111379) (lf 878301993499017246) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930803) (lf 94568603811870) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 109957605916744) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185273) (lf 1153029269363392572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319061) (lf 100062001020963) (lf 1319061) (lf 1319061)) (node (lf 12953559213) (lf 900819992575541302) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813)) (lf 3277077)) (node (node (lf 11879637129) (lf 109964249628744) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 900822192269885494) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957302050988) (lf 8781587005880947834894) (lf 131957302050988) (lf 131957302050988)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 1044936280432214152) (lf 113262784675918) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503794375) (lf 900819987475267638) (lf 15503794375) (lf 15503794375)) (node (lf 16175194343) (lf 855780696961564720) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3506557) (lf 2885902347) (lf 2885902347)) (node (lf 16174686381) (lf 927843788020891672) (lf 16174686381) (lf 16174686381)) (node (lf 6510223439) (lf 139650460008544) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 8707691961886615994416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220741) (lf 100067102187574) (lf 1220741) (lf 1220741)) (node (lf 35737953558553) (lf 102265185206302) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 8322187340) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 1153052360450097232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829785) (lf 109963645616163) (lf 10805829785) (lf 10805829785)) (node (lf 12819325111) (lf 105564659613760) (lf 12819325111) (lf 12819325111)) (node (lf 108807751488355205487820872) (lf 1153024867827154952) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 136350381572192) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 1144014369366638646) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856913489) (lf 936852087324147772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723143) (lf 878301993096364056) (lf 5301723143) (lf 5301723143)) (node (lf 12550824083) (lf 8855337958876459368472) (lf 12550824083) (lf 12550824083)) (node (lf 16107839688) (lf 105561438388288) (lf 16107839688) (lf 16107839688)) (node (lf 8523800679) (lf 1153049059767681072) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159239) (lf 13087637588) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 7600959365160463040542) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 1144027563506270286) (lf 1876131) (lf 1876131)) (lf 1157564758855909568)) (node (node (lf 1315106069256880132) (lf 131953878917232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1441187619047702584) (lf 11543412812) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803273) (lf 7674584201973245181964) (lf 136905372803273) (lf 136905372803273)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 7084261376612771282968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1116998273187381312) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 1062977066146562152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435940873) (lf 1080971123154092056) (lf 5435940873) (lf 5435940873)) (node (lf 12416491669) (lf 1116976278525444120) (lf 12416491669) (lf 12416491669)) (node (lf 2023641) (lf 9372026958916594040896) (lf 2023641) (lf 2023641)) (node (lf 66528305946681) (lf 8781713129760258621496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715631349897) (lf 139649520484419) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 1144001175227105310) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 139646433460320) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 1368199) (lf 107215269232704) (lf 1368199) (lf 1368199)) (node (lf 9445602264933327044768) (lf 139649520484436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129722712141) (lf 882793497424855054) (lf 62129722712141) (lf 62129722712141)) (lf 3178813))) (node (node (node (lf 4899151881) (lf 3195253) (lf 4899151881) (lf 4899151881)) (node (lf 16040419471) (lf 1116987275789402136) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 12483264588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464106941382832) (lf 1153029267752779812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10134659219) (lf 864777994168983582) (lf 10134659219) (lf 10134659219)) (node (lf 65425170178103) (lf 1080958479173025822) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120901657) (lf 1144024264971288648) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 1153049060572987452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220749) (lf 1080963977066709046) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 100067101638710) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 855771899257929736) (lf 7986815079) (lf 7986815079)) (lf 3424537)) (node (node (lf 15637733513) (lf 1080973874818842696) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 102266795982902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826572574827) (lf 140748226986004) (lf 69826572574827) (lf 69826572574827)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 1342130965958639626) (lf 1144027568137027662) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 140203773485263) (lf 1071953479075741744) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 93468018966667) (lf 3441023) (lf 93468018966667) (lf 93468018966667)) (node (lf 12953460909) (lf 1116994972370796568) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 136351925108856) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781798484) (lf 7674692308155511570480) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563219) (lf 12483657891) (lf 2080563219) (lf 2080563219)) (node (lf 1405158271937331224) (lf 1080966175754420254) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 193520556818512) (lf 8322285644) (lf 193520556818512) (lf 193520556818512)) (lf 115457101795695841518534718)) (node (node (lf 105563922088088) (lf 12483584076) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114325179) (lf 1080969475228827712) (lf 17114325179) (lf 17114325179)) (node (lf 13282196226605860044872) (lf 1153029265873731592) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 139648916504672) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 1144014369366736950) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722695729) (lf 936853186835775550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480971) (lf 107214867202072) (lf 10671480971) (lf 10671480971)) (node (lf 12685090995) (lf 83569326784536) (lf 12685090995) (lf 12685090995)) (node (lf 12544308436063486623812) (lf 927847084676726848) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114800375) (lf 1153024870645727282) (lf 17114800375) (lf 17114800375))) (node (node (lf 31337759285257) (lf 13087637600) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 9150485867354883948574) (lf 1515673) (lf 1515673)) (node (lf 1925315) (lf 8322285652) (lf 1925315) (lf 1925315)) (lf 141303889133760)) (node (node (lf 1351813) (lf 136352529596536) (lf 1351813) (lf 1351813)) (node (lf 106115691389089) (lf 11543740492) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925227) (lf 1153018271025725452) (lf 1925227) (lf 1925227)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 16040468651) (lf 8855148807692109463576) (lf 16040468651) (lf 16040468651)) (node (lf 59928551661581) (lf 927851486883987528) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 140753461575790) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436219405) (lf 1144021517937393688) (lf 5436219405) (lf 5436219405)) (node (lf 16443220133) (lf 9372026936926361485336) (lf 16443220133) (lf 16443220133)) (node (lf 2023575) (lf 109956800544840) (lf 2023575) (lf 2023575)) (node (lf 113643491687329514818043960) (lf 1153055657374416952) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161576596) (lf 878307492667850806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 21207416893) (lf 1144001175227203614) (lf 21207416893) (lf 21207416893)) (node (lf 15906709733) (lf 140750105501756) (lf 15906709733) (lf 15906709733)) (lf 3293453)) (node (node (lf 12282290311) (lf 107215269396544) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 139649520484448) (lf 581699) (lf 581699)) (node (lf 68726792429645) (lf 6789140487533087719438) (lf 68726792429645) (lf 68726792429645)) (lf 3326269))) (node (node (node (lf 13490004103) (lf 3375481) (lf 13490004103) (lf 13490004103)) (node (lf 16040583311) (lf 7084369463003828371480) (lf 16040583311) (lf 16040583311)) (node (lf 114363102445710) (lf 1080977172749746254) (lf 114363102445710) (lf 114363102445710)) (node (lf 7852679219) (lf 7674692302657953431590) (lf 7852679219) (lf 7852679219))) (node (node (lf 46730922074131) (lf 107212987531294) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 837769596852682782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006106264) (lf 1144024264971386952) (lf 136354006106264) (lf 136354006106264)) (node (lf 8523849851) (lf 1153055657642852412) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960965571011592206) (lf 1116999922186387510) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 1144014372453990454) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449927719) (lf 1098966279136378888) (lf 7449927719) (lf 7449927719)) (lf 3244315)) (node (node (lf 12416491657) (lf 113262784528460) (lf 12416491657) (lf 12416491657)) (node (lf 1026930679425286276) (lf 1144016572148334646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574799) (lf 1153024868632461332) (lf 69826572574799) (lf 69826572574799)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 131954482479180) (lf 15637815433) (lf 15637815433)) (node (lf 6912811079) (lf 8855301946572114755638) (lf 6912811079) (lf 6912811079)) (node (lf 13503584177088541573198) (lf 140748495519780) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731336846) (lf 819738701508034584) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523156041) (lf 131953878499412) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 9003074048749571244070) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243039678052057092) (lf 1080971123556745246) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 819742000042917918) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 1144024264971616328) (lf 1007691) (lf 1007691)) (node (lf 68727329366077) (lf 9002947964452679057476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357582479) (lf 1144014369366392867) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117051) (lf 12483657812) (lf 140200686117051) (lf 140200686117051)) (node (lf 16040911047) (lf 7674611221371986198536) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 136352529055828) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 100063880249398) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 882806692772347960) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988683) (lf 13087244323) (lf 11610988683) (lf 11610988683)) (node (lf 1378131176212152338) (lf 864774696976515096) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 6510223433) (lf 900825485033406528) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7674728336952530599984) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 105564659540032) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 864777994974527518) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 136347764326476) (lf 942183) (lf 942183)) (lf 1153061708850118846)) (node (node (lf 1351843) (lf 12483584084) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 927851485944463432) (lf 17114325151) (lf 17114325151)) (node (lf 16712016103) (lf 1153035862943596552) (lf 16712016103) (lf 16712016103)) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 1144046259834699888) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 1144014369366966326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577312605488242360368) (lf 1071964474192019524) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892706439) (lf 107212584878104) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 927825094444171288) (lf 16443220147) (lf 16443220147)) (node (lf 729111) (lf 1144019866924777536) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 1153024871048380472) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 136352529481848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648939) (lf 1080950779504328734) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 136347764326484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 1368103) (lf 139650460008483) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1117005968829251662) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181262891) (lf 7674728317161321299980) (lf 7181262891) (lf 7181262891)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 16040583345) (lf 864785696656195608) (lf 16040583345) (lf 16040583345)) (node (lf 12249124497688531337228) (lf 109963646042184) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057660081) (lf 7010591500505180471332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331209736) (lf 819741997224189982) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1098981675118133396) (lf 102266125402142) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120901717) (lf 9150512912042392404040) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283609) (lf 1153025970828460092) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1270031589404983306) (lf 107214598144054) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12685107373) (lf 1144001175227432990) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 720654014831771656) (lf 15906676933) (lf 15906676933)) (lf 3178773)) (node (node (lf 11208532105) (lf 1144019866924613667) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 1144050656337707128) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957302051044) (lf 8707709957593427836942) (lf 131957302051044) (lf 131957302051044)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 1044931881714614408) (lf 139648916504652) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6912794631) (lf 900819986133090358) (lf 6912794631) (lf 6912794631)) (node (lf 132507192090831) (lf 140748898172970) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 167133284139057) (lf 864793393237590040) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750412361) (lf 131953878499424) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306159701) (lf 1153024870108856362) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 1144003926154002462) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 6443139148) (lf 794719) (lf 794719)) (node (lf 1711436585663037500) (lf 1153049061915164752) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 104464343359630) (lf 105565599850560) (lf 104464343359630) (lf 104464343359630)) (node (lf 12953575583) (lf 12483657852) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642343) (lf 7674674271766769500168) (lf 66528037642343) (lf 66528037642343)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 131952334995552) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 100062001266742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856946281) (lf 140749837697080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080497675) (lf 94568200822808) (lf 2080497675) (lf 2080497675)) (node (lf 12550856883) (lf 7600959361861928157208) (lf 12550856883) (lf 12550856883)) (node (lf 14027440328) (lf 105559559340096) (lf 14027440328) (lf 14027440328)) (node (lf 8121147447) (lf 9002947953457562779696) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 113261241024547) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 9150449838557864919070) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 1080977167783559246) (lf 1925349) (lf 1925349)) (lf 141304358904001)) (node (node (lf 160531180961796) (lf 12483035203) (lf 160531180961796) (lf 160531180961796)) (node (lf 35738356260913) (lf 109962706518088) (lf 35738356260913) (lf 35738356260913)) (node (lf 136904835899593) (lf 936836692819181580) (lf 136904835899593) (lf 136904835899593)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 774706007527112728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 105565599203392) (lf 5167996939) (lf 5167996939)) (node (lf 132507192107217) (lf 1071971071261786192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457229) (lf 83569326710808) (lf 3288457229) (lf 3288457229)) (node (lf 12685090981) (lf 83571205898264) (lf 12685090981) (lf 12685090981)) (node (lf 974871) (lf 1144019866924875840) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 1153035866164822072) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349911) (lf 13087637628) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466222637226) (lf 86867861733406) (lf 104466222637226) (lf 104466222637226)) (node (lf 7047258181) (lf 1144046255204073568) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 900827140743299136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545776) (lf 131952938975316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857723322538) (lf 1153051256375050252) (lf 130857723322538) (lf 130857723322538)) (lf 3227961))) (node (node (node (lf 1677795335) (lf 3391859) (lf 1677795335) (lf 1677795335)) (node (lf 16040419495) (lf 94568201224216) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 12483035212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464107210014928) (lf 1153024869706203172) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3422724115) (lf 102265184870430) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 927836091842150430) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 1080973869248577608) (lf 6510288921) (lf 6510288921)) (node (lf 141303956054201) (lf 8707800054874742849596) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319053) (lf 100062001127478) (lf 1319053) (lf 1319053)) (node (lf 1581245) (lf 100067101474870) (lf 1581245) (lf 1581245)) (node (lf 15369543845) (lf 792721504474628104) (lf 15369543845) (lf 15369543845)) (lf 3293461)) (node (node (lf 15637815463) (lf 109964249694280) (lf 15637815463) (lf 15637815463)) (node (lf 46734412128261) (lf 102266795819062) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307833233580) (lf 1153035863346249742) (lf 130307833233580) (lf 130307833233580)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 163830118498314) (lf 1080977173353726030) (lf 163830118498314) (lf 163830118498314)) (node (lf 15503843527) (lf 8855337975369133785142) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735759) (lf 936845490254381104) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 1581233) (lf 102264782618648) (lf 1581233) (lf 1581233)) (node (lf 7583965263) (lf 1117024661466447984) (lf 7583965263) (lf 7583965263)) (node (lf 66528306045013) (lf 9002839867066505691184) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237015) (lf 100067101401142) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 927843788423544862) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457315920) (lf 139646433132620) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 1153052362060709992) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329823) (lf 109963645616195) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 927847087897952320) (lf 105015911309471) (lf 105015911309471)) (node (lf 13282196226605860044900) (lf 7231979435594699227144) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 136352529055840) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 1080963973644025910) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913457) (lf 1062952876890751036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301854223) (lf 102264782217240) (lf 5301854223) (lf 5301854223)) (node (lf 16308986035) (lf 900803496679899160) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 1144019866924712000) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 1153051258790969392) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 11543511075) (lf 1253401) (lf 1253401)) (node (lf 1581241) (lf 900806792530427934) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 1117005965608026190) (lf 1925351) (lf 1925351)) (lf 141304291852480)) (node (node (lf 1315106069256880132) (lf 131953878499395) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1441187619047702576) (lf 11543511116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712081641) (lf 1153014972490792972) (lf 16712081641) (lf 16712081641)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 11879669927) (lf 711652309108768792) (lf 11879669927) (lf 11879669927)) (node (lf 59928820162629) (lf 105565599531072) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419363537) (lf 140753058922600) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436219407) (lf 1116999920173121560) (lf 5436219407) (lf 5436219407)) (node (lf 16443187365) (lf 83571205996568) (lf 16443187365) (lf 16443187365)) (node (lf 1777815) (lf 1116998269026631744) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 1153051259327840312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119307817394313) (lf 139651064365182) (lf 119307817394313) (lf 119307817394313)) (node (lf 21206925373) (lf 1080950779504492574) (lf 21206925373) (lf 21206925373)) (node (lf 7852564549) (lf 1117024657305698416) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 1892519) (lf 927848738507571264) (lf 1892519) (lf 1892519)) (node (lf 9445602263833815416992) (lf 131952938975328) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792478797) (lf 936836692953399310) (lf 68726792478797) (lf 68726792478797)) (lf 3195197))) (node (node (node (lf 9740205143286557491204) (lf 3228021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819161231) (lf 94568201551896) (lf 12819161231) (lf 12819161231)) (node (lf 114912858267791) (lf 139650460008524) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818463007429755056) (lf 8707800041680603316260) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 1116987276192055326) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 1080973869248675912) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 8781713131959281877052) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103364831641740) (lf 1080971125167358006) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356211743) (lf 1080963977670688822) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274567) (lf 882793497022201864) (lf 7047274567) (lf 7047274567)) (lf 3473689)) (node (node (lf 12416589989) (lf 1117002671837872200) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 1080966177365033014) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929871) (lf 7674638249566820237332) (lf 62129856929871) (lf 62129856929871)) (lf 3260741)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 10939531348) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729259987013) (lf 100061195894838) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718443) (lf 140749300826160) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 102264782946328) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1144050657277231224) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936103172250566740) (lf 8707709976285125509168) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080563207) (lf 12483657795) (lf 2080563207) (lf 2080563207)) (node (lf 1405189058732695606) (lf 1116994972773449758) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 843877) (lf 139646433230924) (lf 843877) (lf 843877)) (lf 141304358887615)) (node (node (lf 303139) (lf 12482871363) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 1116998272247857216) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282196226605860028488) (lf 8560226073697495678984) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884139) (lf 139651063988320) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 9150666024534118629430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722499121) (lf 140750240350270) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124955787) (lf 864774695634100248) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416606373) (lf 1080947480969445400) (lf 12416606373) (lf 12416606373)) (node (lf 12544182333624451366932) (lf 9371873836529263165504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 1153055656971763762) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 131954482970736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2039993) (lf 900806795214782494) (lf 2039993) (lf 2039993)) (node (lf 1925283) (lf 139646433230932) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 1876133) (lf 12483264547) (lf 1876133) (lf 1876133)) (node (lf 141300197744825) (lf 139649520484428) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 7674674273965792755724) (lf 7449976939) (lf 7449976939)) (lf 3326259))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 12819243175) (lf 711652312329994264) (lf 12819243175) (lf 12819243175)) (node (lf 12249124497688531386436) (lf 109963645714504) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057856721) (lf 140753864228980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219401) (lf 94568603475998) (lf 5436219401) (lf 5436219401)) (node (lf 16443023509) (lf 1116976278794076184) (lf 16443023509) (lf 16443023509)) (node (lf 135254427353238) (lf 109957605851208) (lf 135254427353238) (lf 135254427353238)) (node (lf 13872496543862660726840) (lf 7674701321951836094524) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822186296669536392) (lf 900819985864507427) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 173731159212093) (lf 9150666011339979096094) (lf 173731159212093) (lf 173731159212093)) (node (lf 16443580645) (lf 140750105600060) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 15503646887) (lf 1080969474624847936) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1117024660526923888) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 6936768483318561112078) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162431))) (node (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (node (lf 855780697633505422) (lf 7379517368183718068248) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130855844044942) (lf 1117005969768775758) (lf 130855844044942) (lf 130855844044942)) (node (lf 7986896947) (lf 8707709970787567370278) (lf 7986896947) (lf 7986896947))) (node (node (lf 46730922074117) (lf 927848736225869854) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1080973870054113352) (lf 778315) (lf 778315)) (node (lf 8389615731) (lf 7674728344649111994430) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960982613777399830) (lf 100063880069155) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1432213955031851062) (lf 105565599924288) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 6912794663) (lf 140748226887688) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 15637880997) (lf 10939433036) (lf 15637880997) (lf 15637880997)) (node (lf 1026930679425286276) (lf 7379562420672666271798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 7674728321559367811092) (lf 69826438324303) (lf 69826438324303)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p37211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e843a08f918faa3e427b1c5c91ec53e460e78f911b113e8e7d18d989f7702242c08d871f73068c10b42d5811216046c381a305aa1d1e3cb87430f46085a16ac0891ee216046c28d870346072c7af82ef05ee35a46c78d9904fa368c2e2821b0f4a1d1c3dc82d49ee316046c28d870346149429385790436367c3d187a503fe1d0c3a38d8f0f2e1ee41778f7103913ec644c887c9f531e947c58f5e9f3f17146d14f618e0e3682155c2ab1eea072239fc73f002116060e78d891f62363c2c083b3076236446cc82db05ba0b146b68da51b1a03bc33e81a51ec2361417782ab0f6e1d0c3cb8f9f03953d867d88d8f039e36242c083b104d636622c0c5811b323ea40d085811b323ec46c781cf1b1209cc1388d691f6a1e543a087ab051e18b47dd8f248b033ec46c785810e821e547b08f959f5a36127b0cf611f2a06e47df81e91b3e073c7dc8d889f7f074c5bb4f9583d2367c7b081bf03723ec46c781cf1b120bb46c682c5059636446d28f951b4218f43838be09f7309bc31b8da29ec3073c6c48f610b021d043ca8fb90c5a0dd40df81bd03723ec46c781cf1b12069c1198fad051e36143d781e903aa074c13787471b3e19cc4248fbf05da36341658da50a9a3d8a7dfc91916d6008c1b08fbd856a0d327dccfb11b1e073c2e585cd1b4619cc0f48d8503420bc42be81ca8b03073c6c487ab0b0218b414745819f7e06fc0dc8fb1039e36240d38fbd173a24a47dd8da11e4a18f42e68d9f046616042a382b703d20dd46c78d8505e23ee45b54fbf839e36247b0c09901363d827dec7ab039e36247dd8fbd0b9a3c941474fbd8faa06e40d3823306c20d5c6c84fbb837e06e47bc4fb98d8a0c2a7dbc1a105de0aa27dacfad00aa36647cf81cc9f633ec47d0476b8ed621ec3ec4fb3831235e27d8cfb105ab07946c281a105ae0b546d28d6d0cfa03bc1564fb183ca36140ff8d9f0af21edc3a187971f5f06840e581cd05ee01546cc82711ad13e7e2be8f9e9f5b068417881cb039215f402a8da304ea35a27d5c5730c6e165a7b1c5e91b4e18b4326865d1b46367c3698f629f5309ac6c24fa78ece3e9644487b49f470ebc1ab477b828e1d563aa877a9f430afc6c64f9f84e6368a7cec5bf0ae6177c295884f111220e20fbcd6303ee36423fac7f50e8e3e6e3ec835680d301a426f4f999ede366a3fbc7f710be21e27cbc2791b313e562e585ee8be309c42f84f9391161eb27c8c3b306ad215e13e8d688ea71d4c42b4f8f91121e527c6c64d1b4d3e2e3a38798908714ac3a988429f13170410c4f878f2a22243d54f85826a0c427c1c7971f03222c3d14f77858a36420e7c1e3039d1d2e3a587b490eb03bc153474b8e821f541ab42df8e961eea0fbc08f06ae085c7bd87d4839f073c6d28d8503420b7c6b681f71b1e07ec1658d9f1b1a15e407782ef054e1edc3a1879703951f2e3328da68eb322243e541cf9b0a073c3ac81fb1b3d1d663ac8f771b1a07dc6c782f11b320b146c881a10af221d43838da11b4e15a433285e90b7a172c6c382651ad2024c7af8f7f8f2e1d0c3d1821a90eb07dc6c786d30a9a15e443a859b05be35b420e8f7d0eb22f4a7bec4bb1b360ffe1f0804b0ade0ffa43ac1f71b1e1b4c2a682df1ada211c3a188750d3e12ec6cd83f587c2012c2b78400839f36140d082df1ada07dc6c781fb1b3e15343698579039e12ec6cd83e1009615bc1ff841d0b363df442241cf9b0a07ec6cf857903ee363c369854d05be35b41fa8d9b07c2012c2b781cf0b3610741ff41cf8342211442387410e861e543b481cf00023dfa1fac1fb1b3e15e40fb8d8f0da615340d082df1ada00dc1fa862d0b2e211442387410e861e543b481cf1eff002408343f585be35b401b81fb1b3e15e43ac81f71b1e1b4c0d08f7d07b615343f8884510e60fd42cb869f0bb617b46d0476f8342072a3a7c74f0edd3df63a0879503953dee44487a09ef3172c2f44f7783ee363c17781a10cfa0b7c6b680ef05561edc3a1879703f6367c2bc81ca85bf07dc6c781e303f60b2416f8d851b3e36346d281a10af20bbc33e81cb05523dd63cb888b0f6d3dce6b181691af13dc600482aa8eb31d646cd856f03823dba3aec8290eb93dbe1f084008eb3090c6b182351b0e023c1228da10b82068c22e8033043a1e843a087589edb1d6c7b5c87b0fe93da64298f6790f61e327b2c555006a06da3acc759014920f63a3883d0a553d8e2b985969ec3358c2f8c0cf1ad117b62f6852f0be13d7e0d1805503993d761f38d9a9eb722643bf4f039d9e3bc41d68f029eb301442bc81cc9eaf0dcc0e0811505d13d56342855f0d49201e1dc888111061fa2224c869100d073e2bc81ce8887112426984429ea70f842b584009ea313e40af4f4f905a167e44888168b3b167c28f859c9e9b22444164f4b986e176c61d4f49889611827a3c3a71919132626784c90e2d3d1620984809e871b243948f4184ea0d3a79fc77f11321dc279ec71702c31e1441a88a082b3058426b81589e7715cc2e28604837706ec2d9820c9e73136426a8f37810a111279ac4f506321b6a799c19503193cc61bb8f289e5f137426a808502220cf40af4f2d8a1e138c28d4f2b89421472794c12102fd3c9e25084609e4b368c6d086331b113c8e28784ab1e3d3c8628784a11e3f13bc28b4f1d8346086278dc19f0365) (ReplayFast.packedGroup 6 0x13dc2dd86f6860f067c0e542bd84ae09646c28fad1b3108760078d81033e08720b9c52503a1002e0078d8110a6002a012c1731b21002e0128da1001e36041618da50ab2002c0cf81b70f1a21ec3ec82bd1b0e0d1c2008d90857b1e2444487a1004a36840078d81048f067c7c4423f9ef61e2210ec849060e085a0dac8290ff10096005823f004a091c11c8249069e361c6b18873001e3604018819f0f4a21ec3c682c30439009601285cb047e003c6c0819f04ae097412d8d851b4635a42be80550f9617ac2a485671b3600e40da81cd01133e3c3c44025811200946c3800b047e0af41a786590f1222243d08873801e36040cf82670df73e7c10c4659847e1bec1028d9e843b36942ac81b6811319640448d87047e003c6c0819f0bda19843288d9f1b46171410e87a510f61e3437d8853806a0b046b646fb801e07946c046599b0e19640558d628cb3003c6c0823f033e00c404785ed0cc219446cf8da30aa2196233cc78d10f63dc232cc5c510e60872183c0931b4609a46b4416b9ada05ac6bc40158af2166a005c00f1b020b0c6d28559058235b401a82bd1b2208fc0d6819f036e1e2444487950f421964005801505760bac1838d850cf2361c04c8f7d0b9a096c6d18d690afa1a7602a81d08cf3086410b8525000e074200ac00f1b02067c2ac8035036e1e3c42f876d01d2041c25d8d9b001e36040cf8559006a06dc3c6887b0fb200542b38da108031c1c1ae40158976366c01080150801002e0058d6283d7098c12b8da31092361a005c2c11ada19640078d81033e0b0c6d28559006a06dc3c7885f0eda08fc0d6820503d60c946cf8d850576005401080e9020e12ec6cd8579001e36040cf8559006a06dc3c5888b108e10041fd8567083a36842cd85990d1e002a32cc23f058235b415e8d9105863694298853b0a8219e41028d9f03d636146d3869d1b42003c6c0819f0ab200d40db878d10f6214c32c82910bd51a760078d81033e156401a81b70af21e3c42f88790f16222c42387070d3a12ec6cd86fb0016358c02384009efb08dc119400b801e36040cf8035036e1e3443d85790eb61e2444488390f2a3df400580070a5617540524f7d8af2003c6c0819f03991bee2cc841d07f119660078d810ab218b432c86650df53dde3178f9c9ee31f641ae46fb9b46368438386fa9ec30f6c25d83f290e71e9443d878d036d215e2e2874104311d6604985808e831e9443d878d036108fe11f81f30eb2361c3a0878911121e843a1c743012635a413d8da31093171478e47599b3e362411f826f04d6368c6cc8637057a36443a083af0f163e4c1474743801e16046c0423f847e22243c48741801e36042f882c31b491a6e2b2800f1b02009401c8f988be3067c2ac81b0847f36140d6800f1b02067c16082bd058635b46c88da50d3608fc3798d8686bf368c2be85c51ee108fe0078d81033e364401a81af0f1a21ec4298559047e17342e58f610e8108fe0078d81033e36246c88035035e1e2c44587ad06be358c0678d69013608cc2f8825504ea36646d183af051e18dc6cf855d047d0d7e0078d81033e362401a81af0f1a21ec3ec88530ab2026411982411b421c1c3a082731b320ebc1af47419b42368c79286fb8b7e177a2f8c5f11b111a6e0078d81033e36246b68035035e1e3443d87d91b0a1bcc34d8d868bd308842f446f38f421e5410c82170a4a001c0e6469b86923e8a2c0c19f042d08fe13882331b3208fc6c883af051e0b7631685e68557067c0d741f7806207960cf8551036d01260248f52839f09ec6b4400f837216046c3800f0b8236842b485c51b4616f47c685e8801f003c1558d90801f07dc0f28d8f03d2367c16e8da50da60b146c6800f0ae6368c0e78f9685b71bcc26a86fa839f07dc0f28d8f0b02361c0d181cf1b120ec41768219063e1d643d0400f855636441628d8d03ee07a46cf85811b0e068c16d82dd1ada369433e854d0d361d043d088390436003c295469b83ee07946c781e91b3e1b4c2a6884510e6166c34d841d1ef90b5643d8848855706fc0e78d8903ee07946c783b303d2367c2c08d87034608643d087410f560a3c31686370c7a368c6d081ff8b9217a20fbc1f7057e36140fb81ff1b3e15e42c08d870346363415587a30e861e5c0e58f5f05ee35a46cc88571b1a36142c08d870346073c0fb81ff1b3e15e415587a30e861e5c0e582f71b323d7c6b481cd009a216c16a8d8904fa368c31b860508d23ecc065417382e635b2155cd8503ee07fc6cf85790b020aac6c3485784fa3e7a155c1a30432085c2948007001a07347ba82ac83ef16046c28d870346363c15581f71b1a0bbc0e587970e861e8c3db8fb70a5208620fbc1b91b1e0b542c08d870346215c16281bd015607da7b8c1a30f2a1e840e68f63800e086a42bc1cf1b120ecc7bb42ab8372149c2c08d851b0e068c42b8f631b220b1416d8d8d1ada3dc4077800705553d8e29285811b0e068c10c81cf1b1e215c10985631b0a15f46d185250a3e16046c381a30f461d0c3cb81c9000e3dc46c682cb1ec6369242bc5811b1e14946c2857d1b460bc46cc8d8703463e443a087a10436024c42b4f919b1e36141778d8d058a3e446c84f63839e36241d985811b0e068c10c87a10e821f5442283591ec63d8216acfbb05aa3e827ddc2d51b1a363c1628d911f76)) (q (ReplayFast.packedGroup 6 0xd7a6b6c4fb04e51d0e28987429ad30abc1ca834c8a4713a425b85228f931fbc3e44d639e5a21ce1da8857906620d43f5485387022066157834c902f13dc2da86f89007049409480228f771bf479687a10f6f20ac3dac899112d1eb63608133055e0ca418647a78a261adc1bc87168f4720ac79647a18a261adc1be87168f3708bc2a34799872e1e56099818c8f1b13bc28d47858e2e1de644b88990fce0ed23a3c37b0a2a1d0e0d98529111e1314448882d0a351d0635b83790a510426087810900451bee20984468de70af4385469d9122223a34dc891100519fe44188188bd312dc27184c10b033d3c79645298a261bf40d987170a4f223c448889a8a4713040a1851f902e22443b9435f82fe133c38b4307873a1c8a17bc6bd0e5a0b661c3872285a7049c0ae42d18e16146c15ecf4d111d0a2635e85a10a8e1834390427382560572123c2af061908ce41a878484371b6c10cc833106a22120f5c3b50efe073e44c87e6839704ac364830c83671bf438541af824e0632079c0390365009618d84f5028d00263648722800b00146c4800b1b1a003c6c0819f001236140d7878911121e843da8025055a00340778581039e35b2012c0051b12003c6c080f31b3e06bc3c5888b0f5a1e2444488590f6a1e840048d85039636640058d8d033e14a429382191b0e09bc1368da31ad218dc30180cf051e0de46b183af10ea00920e7cd8704da35a40678f7281e700246c280f303e6363a0b5c2250a8d03ce0e58d99000a36240b58d91075e16340058d8d001e36040cf82ed035e1e243c5888911161ed43e682a910ea0a9c18e831f0cfe19f407984f50dae05040dbc88502e720d43bc416b839636640058d8d001e36040cf81731b1e0bb40d7878911121ed443a816a8013003c6c0800b1b1a072c6cc82f7033e06bc3c488890f2a1ed40e48009054d05ce0058d8d001e36040cf82d11ada00d407782d31b4a156433e81b7055a3e943c44005801636340028da50cfa003c6c08559033e07ac6c381731b0a09841198d690126087c3d2887b0f1a1ee40e7417383d6361c0058d8d000a369433e800f1b02072c6cc819f05ee0aa43dd885f0f361e9c0b98d6904d2368c2e2857d043505ce049805502e6087a0f5c00b1b1a00146d2867d001e36040e58d99033e096c12b825d1ad236146d182f700aa15f41548f7503a100160078d81048e00142a485550aa236846cf866103d6087611c8f7883d7091c00281cb1b32002c6c6800f1b02361c1398d6904c2361410e82f70f4a21ec291819f03d509ce0e58273001e360412380050aa2367c05681ef051109ce12380050a3e072c6cc800b1b1a003c6c0819f04ba098c1348d871b0a35a417b805501263dfc0e84247839636640058d8d001e36040cf85250466361417b82471b4609741348d871ad20154049874703a1091e0078d81033e08cc6c28525001636340e58d9905ee17146c3825b1ad201540e8879711161edc29482a88467095c1318f9f1b0d00160e58d9900163634002823305ee36141318da30ae607bc6cf4233801e36040cf82331b46097413182691b0e36146b480550126087c3d2887b0f320722119c527001636340078d81033e15f46c2825704c2361c6b48093043e1e9443d81eb8f720aa2002c2331b42003c6c081eb11161e2c3d187b7048e361c0058d8d0396366412b8d8505ee003c6c0819f054e00140db41eb8f2e08cc6d0800f1b0209cc6c781eb006a0b646b64273801e36040cf82bd1b0e1d047c442338d3607ae0058d8d001e36040e58d99033e06dc3c488890f2a1e8410c81eb1b0e361412d82f70d3a35a210dcf6303a1073e0db80050559072e0078d81033e072c6c2826b04f209dc6c38da31ad221cc3fc41cb8396361c0078d81035e14843c48d69111209f41af41cb801636341398da30afa3ebc7b887948017003c6c0819f0016363c0d7878911121e5410d8d85039636640e78d8704e23ed46b441cb843636140d7878911121e843ca800b1b1e003c6c0819f05e23eb40e581c91b0e14947b1421b843636640d7878911121e840078d81033e09ac13c827710a6361a10dc1af0f1222243d0800f1b02215c6c4819f0466358c0678d6904f609b46d18d870b8a086a119c8571b12002c6c783b1035e1e243c5888911161e843d6828f04661d0c6c34233860e215c0d6826f1e4a172c04c824104650c1e0e78d87035e1e2444487950016363c37d8d991f2a073c6c3826f10ae36240e78d87035e1e2c44587ad0016363c37d8d9907620a3c3168da31e4a18dc2e58d9f0aba17a210bc2f10afa0c1a0e7c00f1b02067c7be81af0f1222243d086f3042e361404981ce9efb003c6c0819f1b46171410c88738f4a21ec3c681ae8df7003c6c0819f0692361c0d7878911121e8437d800f1b02361c0d787891112067c13c86f31b09215e0078d81033e21cc6c388571b0a3dc4379485790e6361c0078d81033e07bc6cf855104c6215c6d1421b811e086a7b8c8890f1206ba439c1af0f1222243ca887290f313ec35e86f690e7002c15e8d8e90a7368c6b487f98b8a1f2a0d7c00f1b02067c0d7452180aa067c29081cd0a3e14940d8823f0f9514860cf87950f2e222444587890f4606c429087ca835f06c42f881af0aaa369434d8da08fb7217c3ed47cb8126086a32cc76d10be1e3a200c6c1068f) (q (ReplayFast.packedGroup 6 0x3e52428c50f1f7d03ce2ad80f28f9706843e5484d834a21d2420c1a31f1120d60cf8f64830314540c041c983420722154c1a505510ab60d282ac854f069415341cd834207320e8c1a103a1087e0d1821e87e30f6c1f843f387b60fca0d8c19f036111be288846e898312dc26044bd896e12f228ec50f0a391c5e2898716830b14540c2417d8a2a05f20c1c51503051c6628987188e2b144c38a471d8a261c7223ac51108e911ce288847288db144423644718a2211c23fec8350ff91d1643d87448f9f21ec3e74801911620023f9c88b0fe51f5e44587d68ed3222c3b4478b91161e2a41fc88b10a12036434880c8ec721a43b144d191061342413c8831101209644888248fff22443ff480b9122202a3f2c899104d143644c850c8ea31f943a8483b8fca2182414c7e510991fee3f287fa882320a4208475790521d5a3e8c85f0fa11db642f876c90472224411473f91121cfa41cc88910b11f7e44487de8d0321c4340482790da1a02412c86f0d0114ae41f852a904720e42954821908214aa400c83b0a551436412850c8fff209c28644d1904213423fec82309a110463ff84108efb1ff42084751900210420b3c77d02cd00463a880108e931d2400847458e8a004228bc50f0a2d422e090817f8a2a05fa844c4ef0a33143c28c5087832a06ba38dc5130e353cd63578f349e631454798503b89f640ea817c4ad205d3e4e0cb8f929adb0cd46b647f983461fe2200c33308010fe61f083f887f70f841fd43fd87c20ff220dc3e308350aee0d682baa02b0e5c80a4d85832e3612842c6c30d11420e0118109024a056a840c4f70b6a1bda83fc1330742064a83ec45d172941ee1d29014a0f3104c3148482a0eb41d45bf507786ea3de283ac4b706d20abc172868b209212f2827d04f028541ce1598546a0e30f9c2164d8d9b1a1c82837c49f0bb63c4a836c17d0a1211ba835c5db1cb541a6225845ea0cf2dac08d906589de3c7e28781471f5e3c7a831c4ef1e5a1dee3bd8836a0c33fac36d505f8d2a2e6282ec36916fd416e08d8302a0b3104c26f50578d161bda82ac15d02b2137403686f70b1a10c2829c6fd174541461f28440a09f046c5b5480f906a203a40ec81d1129413634582da8d3710147a4842d0d36202a825c6bd0e560c1a824c3e717293ede1a0812b1f6d411e095815ea08b1af41a082898dea1be43508288a087049c7ec451b8a1e146a820c1cb16d540fe447870a9f63145408c817e839f073c1dc48119f622042402c883100904fe7d7813ea05f186c817503d8dbe21f444bc8990a26225c38b50318c3240c23dcc87b0f7136066c084c7098a3cf281dc6c1066a1be281cc34105b540de35786dea06b0e940045033813e118a818c3a70e4940be0648f44897f12dc25f48658c9222044418864a05b02dc5cb502b8d7a1bd2814c7bd0e9b0044414874c83970e640e5478d8a2a1e32813c11902853ca628a837d1e51409625b80fb0981408e35386af09be04ac5b54f9588263e5240ec83510391fbe07387658fde1d920a4c899102104fe0a484c7027d408641b87ed0775219e4348866a03f135c26e86f483970abc0e5501d9c7e0ebc71d501b8fce0ee2805c4ad1e8907ae28a81ea83970c9c0e5488fa016223a80cc3991e86405279ec5131e79403627a900ca02f3fd436d47858a261e1280ac1330325404e364839900124046394900f8c321cf27edc50f0dfa3f6a806c143036e1b6a805c89110fd4026157900786960c2e12b8309861213741854fcf9f9e1b5a79ecf3d02fd40161c0900386ca2062800c4b70d2a13027ffc39900113ff609583271f993fee0e783b69ff30abc19382e49fef18bc3844ff58b3e21fa168c50f09da0b427f9c0e705163fc61c883cc9fdf12dc1f384bc8f8322643e04fed90fe1b6a7f5c7b510f93fa6202881f9132207c2684fe78d861b1c2a34fe590ae0ee27f1c50b0f411fb63f787ec9fc3227c409c86910253f7e03a814682c314541be81609fbb0ce40ac4fdb8e2e1edc28d4fd9873e06327ebc38106ca0f3228bc4eb094a145a7eac395048d1e6e1ca834d069e0ae43cd4fd3894e01d40024fd182660e840c64fcf899610ba7e6c11102b93f2e36086f49f931bf43d04fc7899a05027e2c07502813f0e064818e9f830f9c72041618dfa05847944fbf89d6129c28c4fbb89ba3dc61c2818c906703240c9477f8fce1fac44c88350efe20cc7b8817e8f1b1e3408c883702fe1e1e3f787869f6f0abc360839506193ed617f87c591061f127d9c1431f5f20bc3bac8830ee93eb62ed8f189f471afc35d854686bf22641af416182c21e820f5c1eb02fd3e8617f839b1f3f0a941a64f9d8fd620d4419851a8ef30de43bc87a6839f073c44b487790f621da799c12707363cca7ccc39b03193e5e1cd81ae9f2b185c23d4f93872606326c3cd870efd3e461cf87289f1b143c3f3882b111a0edc28e863f0e19385671283b31c293dfe41a88329e7f3cfc0a14f7d874e3de630c8726851316ac1444f738be6191a6cfc6bd0e56367a7b8c4c70a353d8e1ce8f4d8c521ca2792c3130df1369630f8da38c4a151a6d0c6a10d46151a6cfc6190e41363635086a31b193666157834a9b1f0cec1e84d8d8c1a184c2a34d8989f605726c0c5131b01361e44c882a86bf144c1af4d8587161e526c0c51b105622641afc77f112e) (ReplayFast.packedGroup 6 0x19c27a9c6c10df103b65cc8ba114ce03b45c9807509022e6c24284ef0a3220dc3b2882f100a20b42cf843b0cae18b44938923172a12bc87283e7097e10c421684bd01fa03fc2018409080e1a642418f530b2d4486050873e81db12042428a67173613bc28c882f104e067421d8657174203b45cf8737211a2dac86bc6c9074a1ca2076c48102e22e845338b9b09de067421d866d0cd22494494833f01da1aec35f856f09ba0dd40c98b7f069e09b4117820d037e151a826c4cb0db503b6240843b172a12b45cb844b173612dc2428a6709de146441b8765105a1a742cf882b0292067428786690c5a249c49184f70e560cfc5d186f70dfa1a2c28684c1097a1c24076803707ca117405a806d088a136c86b40b581c2039c05a80b1051e1ec63a687b09133299c27487750cfe226482684c0a23f017404351118dfa1aac888511d8232446e05b886ea2330e9c391509f913a046c268505f8e461c841ba85f3030611c482cc8130f05414e36086bd16d62e8c37e90d0a04b1a2c812443b833a299c5cd84ef173a12042428ba10a3220bc3ba84b1172a17b425a85db2232414c0648da9087a10ec82c8b9f21c643ac5b550599736067453384ef0902121483386f909ba427c2b750538bb62e6c53384ef0902121428c882f104e414c27b8b9f17324294846813d16d60c9476b50539736176c53384ef0902121428c882f104e20b434e819d22362e7c7ca905f1e6a41643848b6b0d92414a88dc06d173644345cc5119890212c40ce873d0e721af45bf86291f21445e37e8714a22b133c36d5113a21e1112888c5fd0e29443619f85bb221a443e26c86f8a21b299c2778481090a1464416859f067e16ec16d88750889442e19f86f8a2130e8484a51078d8a0acc34451058a0e1c52881c50b0e2d4406116834ea1ff3d6c3da8fe39fc63ca241fc5bf0a9616642f0883f108d43f64098470a1f71bf43558714a1f31e847f58f34836f438c0db9036a157142c38447558eaa228a097c12f215543de87181b71e69414627484b7023214543578f3510fa21fc40f859f0806414425e50f58bb21c22868c37d21a21e82879c6fd0d9e299c2748119105620b441787b50d3a1dd47e4814716d6100418f868b0f9a1c2c878c7d706ad43be01d80ab0032021a876c4ef0b2610c421784cd0996050425d86d6a1d740545bf50e98d561c5a81bc319206d435e33980ad21ad436e209847ca1af434c0c94481833a299c5cd84ef1742435c5ca8481173e436c5c98b9921cb0f9c86650db94ce2e845cd84ef094214644178827173e3e542dc8b9914ce13bc2508519106e1d944178827105a1a7434a908d219a2dac1f290e10886064c03680ad01c21174387870906aa1bf45d1901916fd12065cd8ba121ae06742408b988adf1a9c35e90e4890316dc3678a6709de2e542508519106e1d944178805105a167c316892712460cfc2b78b9300ea0f9c25f84bd086210b407e80ff0d161a64204840705b6165c2408f53908a02b439f80a101c115be5ca84a1067e16dc53384ef0a3220dc3b2882d0b3e20ac0a484f7111201b40418f5321a6064c05680e5051615bc21f86738806104c86d456f8b6e3dbc2b3856f0ce609ec10650e785b61bdc39586a721cb3f6c5d14f5389ee136c26e843f1ea61bda43ac68b10e9438e08d8319028d3e56099905f1f29419e53383130666419a870c375074a2e8c86fc6ab1fb54376202846e890312dc28c882f10561ed4287872b17461bf424090d30326045c09984d10d6e2daa82bc801108d222627b8889088e0f9426c90570979435e5cd8ba1173a12ac5ca85ed0bb63c4c39e873921ae2e6286dd0a9172d435e35e8b9b173a12ac5ca85db14ce13bc28c882d0d3a167c4158149033a0cfc86d85bb09ee435c37b80ad030e1a2c26f90590e12100c5cb850708dd436e5ca8a67172601d41f380051e0a436602083faa1af1af42dd84f70dee1a2c25e83e5087e2dfc26d839f0325435634a8fcf8b263f3a869c39b16fd21d61f284bc826b04d443a50d1914208cc0c15099864a4262867c82b0a35433634a90cb9e5a3d3e7a784bca19320ac7ad817ca18f167c416851aa18b203440d50c3815a11c2860c4bf0b3e20b428c506b974241ac5ca50bf825a008a835cb9d0bda1cf483550bd86ea42ee35590b98dfa1c5a85bc5db0c8942d627b85bb21673d0c22250b1972a2e845ce85ed0bb635ea857c06d028142b62c686f6a1570ac407c4ff59fea12f27f6c4e90d2a1304291859f099e3fb2854c44b08dd429e284846ea14b1a54851c5191e9e1302850c12d01f1427e1ba8192801f1d34410400b8016003c171509986ea426284ec6df0842207a84dc56107f942667c48b7e8a3f147c0a0509783a60a1a84ac1d306213e160ec8f84a0ab415436b50938bb6190a848c1d30425423e39f8766a11b1a5479a506d8432146282ac4cb0855413e2c986e0a08b3d6c7dfc82b0a313e76225846c9f2b3cd45b54f8983a63d9615783089e87136437b4f2b86ea3f6a44cca6706260ccc827489186ea222e0e98308911316ec2214883882610fa440c68b0e11120620184cb080a1c545cb85f30901018e03184de90f71a2c2e8870890eb04bc011487189f64152144c72b051121be288906c90db143c795486989f64112430c50f1f391dfe287877e90bf0e547a14859895a)))) (q (q (ReplayFast.packedGroup 6 0x3f24574431d899e0c721f5c0b5032a2e6c5cc84e30ce62e4c79684a7174215bc5cf8695219a0fac85284b70a1e2ba4820841f016a04dc5bf831d905e209c41586db103e048408e831d02021da43e65041905e209c36b8b7fa0822dfa824c72b0d7a1be2144c6bd051115be5cd8b990ce62e4c43890e7016a065457484e30ade02d427d8f2d105a167c492892905122e8c3dd907516d5410605a86ab0d5e41045d14b9d8d7a1c82438d0e1173619cc5c98b9d094a2e6427180b51742145c417882710e22e7c2c98695214a435437080fb00da0c4c0ac4871973a2e6c5cc86731726145c4178805105a167c87084a509c6412405a84bf097a03ec345834110e144ce15c8688a263134c26d815ea25f1adc85c50e1816a0444870512d8b62151a7b9c0ad01a63dcc24150e1816a06545748b9b0ce62e4c5ce84a517322e84870807f172a17b425a83fb2257176c1f38f04a1ab201441390d4a1c32e6c5ce8ba10ce62e4c2528b9909c61464416880b10563d6c05a8b95096a43942ed83e7000a2e7c233845f12460334284811702f9248e27d834502bd19ce05a8b9b1246021433950db85c23d54174456f8d821af42b78b6b06fa2e8a858d0e1097d40b64098830a04713342374ff589123e72339c0b517322e843398111016a13e42718ff5090a436c5cf912b0a313fd605a84f902b6136c27184470b6a2e7c34a80b509f205640ad831309b6408c22086db07ca3fd25cbc111216119ce05a84f909c606545748b9509421464415882f0292209c869912b173e1a5486683e50ce6110422284ad0b1a2e5c36b80b70896132c2374673882640b4339512b905a167c05a85b5068221d2870c3e50889420e387870906aa141c231809f02ed249e094908292472e6c5cc8b9d095643845cf84e30a3220bc413882d0d3a02d427c892712462e8439e8695219a2e542f685db07da3c4c384870f09621bfc380841306ae408c3ec86d70b1e20f2894c5fd224f11cc23884cd224714240be50e1816a02145cd8b9d0956138c28c882d0b3e02d427c85bb224612f41f290e1088a449620984b0a24702d43458341224943865ce8ba1172a176c2f68b9b09c612ac28c882d0b3e434c8708f12a1e70f9425f50ed8f6a052437e85fd0e2a132c23950e7868202d2870cb9b09c602d487086e90dca21d643a8f50a1c302d41a09122a1b71a5427180b50a32429441780fb104e056c0ac84db0626408c36d50d3822202d2858c34102b14266030820ca0fb1364241505d80ea43b2829c3a503193e5680b84c094cf1d342c7882091333ecc28c4889808e0ff240ec81d0e1102d605a8b9b09422e5205aca67016a13a45cc47d3812e02aa05ac0b5173103b64028430816b2e8444c80b517261f4c57480ed17361464416859f20f902d644487d315d203b45338b9b0a3220b441b859f0eca130407d80fd01fe417405a40ed81da1a2c34a8b9f0b6e0cfc8298b9b21ce1bdc1ba84dd03191f4e5cd8a67111204643e9851f01fe03f407d8519105a20dc2cf8765097a41747ca80b58c5a03b4493892302ee027c05a80e1172e02b484bc4ad21b53e568248b928fa7299c08c862d0d161a5434c9097173e2e4c2db833f05b61cac5cd8ba30a3241943dd882f063e2dac40287750fa642647e388291fb61ad42cb488981da299c036807517262e6c28c882f104e222457490b1173e42347ca8b6b21c20632858c5b90a3220b42cf80ed067e434a444ca6700ea2e4c84b8889173e16e40368519219a4294415882f07ca04f47ad8149104e110c36d84ad099644745cb488994ce01d45c985b900da13dc19f8b9b0a3220ac41681490b3e12f444483e5095a11145cb8b95016e19ca84bc5b90d161a545cf84f708020cfc37b8b9b16d61af43dd8ba28a3f147c260506b8c52425a44cc89901da41aa833c8050859226644c8b9d174203b45338b9b0a32419c416882f1016167c34e88050eea42c457490f30d16448c5c98fc70b1a4494829c4d720a53f1e218842f09763f1a891c4f70b764492879c4c120ba03ec89150b194ce2e8428c882f0eea22648338b9d01da04640a080fb21e641740bb90ef2161449616d86f70d7a1ce2879c82d0d3a202c07684f70b7643cc5d186bd0dee1a2c82e912382ee2e5404f910d8bb6442e23185070e1122665cd8ba101da299c28c882f104e22645cf873d214a423409e8b6b21d70c94717489994ce1464416859f0d3a202c4158f5b173a01d45c9806d01da16ec19f889915d2434e43a9053a1a6063243ac4f709b6137422288750ded22665338075172616ec27b807100de046444c806d016e03345cb8b950826176c22283e508cd2266493892320a605f437b850b02c60594345870b06ae12063ed874881db2e840768b98887713340a340ed94ce22645c984f301da2e7c5cd90e5172903b65338899172613cc076843b090212142db8b9b0a320cfc41682db0b3e1a2c83ecfef1729226621d84811736299c2778485172a14644178827105a1a744158149095a2e5c225819d0b7203b45d08b9911322e7c846869516d643ac81a80ad174611c437e85f32245226621d848117322e845cd8a6709de121428c88370eca20b434e859f105e12b45cb85b901da18b4493892309ee226419f910d221603f407f82db00da1af434580b5174612f437e907d0e11448e38482990ba2) (ReplayFast.packedGroup 6 0xf147528f4d21e6453c89b8f011b0544de37e86ab0e121b5c31787149e0302d41b7838d1e0143ce796882d10563d6c20e80b51d063ec41b790b186ea450a7a6c6c122a93a9619b868b0d2a3a947e5914e9d4b1a543458f2d105e1dd489c83370c5a04641b7905121e50f1600580b5078a0f0c7528f01816a065c40c8ae69d4b02d41e183cb078a3cb4416869d0b3e202c4158f5b0956002c89c8337083a18b408c8ea50e661b2485884bd09820f6c01b80fd1d0605f405b9137125f3c047a6892ea26f02b405b906b1765448e05b912308e142c608c8f2d105e1dd4345869522a642c489b8140a2a71a2c08c8f2d105e1dd40a1913781f60b941578b8c9d4b0464796882d0d3a167c405882b1eb612ac20e80b50e5a0bc425e84c122820f6c01b80fd22a50bc63458400801702d489c8337001644dc49b893b16ea065c08d8af305e2457c7528bd8a2bf02d40cb8af305e210748aa86bd17ba3f248a0889a85e31a2c34a82f117b11d563aa8146a26f002c05a9139066e1074796882d105e209c89b8d97211a453c82891411b06456e35e91558b761be289bcf2d105a1a742cf880b10563d6c255800b016a44e419b811922aa44dc25e84c107b600dc07e915f22b33cb4416859f098203f425e803707b6046441788270d3a202c4158f5b095642348ac513786de0464796882f0eea18b4345869521e7456c858814101f612ec17485ed17760fd42ed8f0aa16312ac796882b1eb605248798119105a167c858858d226d456e3458f2d105e1dd40a180fb09760ba41fa8ecca2ab4144796882d0b3e130407e84bd006e0f6c20e882b1eb6450408c869d101612ac2dd86f90d7a454a828c68b05e316ec16d400ba27202d41e583c3001624dc49d8b75032e046c57982f117ba1cb45ec86951d4b0c6487b85231e6a01b403880fd10fa21fc8288f5b10161a742428f01176d0bc631686fd1f920df40b090d11136142440585ed176e128c2ed8463019e3a92005c0b522720cdc20e8f2d095620ac4168f5b00160bc48aa8d97063245046c1872d229d455620e859f098204ec07e84bd006e0f6c34e880b228245548ad915f922645767808b6ea2b7167c260813b01fa12f401b83db0d3a202c18c91599282455e7808bbaa2ab130407e84bd006e0f6c05a872d22a725448a8cbbf1e03176c38787090a16141c0be846306ae022c059848085e33cb44178827016a0f0c1e5862d05e21ccc7808d97211a453e0cb8af69e033cb4416859f097a0f944178775104e20ac0a48f5b095604640a3806d1e022de437086db0b1a132c222911d08262dc2780cf2d105e1dd408c814700da20b42cf84bd07ca20c44338827105605247ad84ab083a423487984450b1a16cc78086a50d061ca42f986430bb62eea780ce9701a63b060be8e838a1644fa178cf2d105e1dd441581491eb620b425580b5083a1cb42dd82f12282360a6cbc19715c9360e0cb8afa85e3167c25e83e5083a04648a0814700da11142018413223a2f2a005cf2d10561ed428784b7016a44e419b868b0d2a1a4434c8ec100162de44898917063e1cb42dd81970f9a2df437b8ae50dfa1a9c08c881f0e2a15ec2fa880080171a543458f2d105e1dd4416859f105605247ad84ab07860f1489c833702363c040cb8af721e63a0c2c69137028203ec25d82e9040207a400584351b2e0bc46c1513789563cb44158f5b1062219c416880b1776176c89b86489d07046c34a868b0c5a42c40a080fb09760ba40de81bf1ede11140f385ed1d062eea858c06d027a42c2879c403082644745e34f0182361a2c796882f0eea20b42cf83c3078a44e419b872d0b761bdc35d86bf21e6050407d84bb05ca0ba40de81bf1e0206b48a6c3c3078a065c472854715ce452e117834e9e0318b43dd8f6f216a079c2f68bbf1d07176c78082f11d05452605b80e0a28f02dc5e550f380da04f487990b49d831a6434886950d163cb44188867105e1dd4416880b0956143c1e583c5096e451c5bc819702362bdc0a18147097645242c68ec10e0e192406c846717753b0676084351d85452641787750236050c07d82e9037e06f40a3806d105605247ad9145099644745e384131ede11128a3c82f0eea20ac3da83cb078a107439685bb0dee1a9c8a28b7d1226245c37e8715032e17f42fa85f915ca200408c8147103e01bc3be5145905e1dd441587c10236050c0a380fb00da0b9410982a5038e0c028a1c297079d450637e913f8d3a167c25e84c10e161c2401b83570bb617643ec8f6b07e144f635e872d0df144ee1c483cea27344e453784ef179944e627484e314e144de06c80d32246118a89ac7fb0f2537e675484bb1bf1439e2db82daa1c3188c30e8546a1a7159c1fe50c7816e4372862c4bd218a119a407c80f114141d60908fc90d6e134444e5023a04605f2820c83d0fb140e67bf851a97470cf40ac4ba1816e375a5cfc8270db52e6e209847a9733141c2314b9580f204a44914b9389aa13740ad4b7f808e0fea5b5c4dd02b92ba62028f9c925313ec2db83450df102d686980b4924b138c24c83e7218121c62db90388ce7431c260456f83260fae05e80c3004502d61f588710ce62e4c5cd8b9909c62e845ca849907ce1464415882d0f6a167c05a84bc8513101488d40b5816a24944948695173e13ec6b6834102ba2dac14481271746)) (q (ReplayFast.packedGroup 6 0x209c4028775175a20b434e882b0f6a1a5489b8bb1071a3d6c08c8e8302fa002405680b7079641ac5d34bad895641720dbcbad17522dcc03a8593036d2eb6796882f104e20143ba84ab175a41745d74bad8956209c8468b6d00ea43521e2c0b5032e002c89c83c514de293c53a8f2d10563d6c3da8f0114f23f8c577ca63200a2992371c22d0a47077401143c5816a0f143718523104b40145c34523816a065c796882d105e167c4028775095620948a78aeb065e1b0403a8523097a0f9c5764825816a18b44128733171a2506191836f22bd2096796882d105e1dd408c84ab100a1a7417580b5065e1b044128b91170225045c74825816a0e041978f888dc702d40cb84ab1e4620ac416882f1eb61ed445788050eea45041a186e315f2360c47088df11c6365c57586fd02361adc03a87170e2a418c0a0836f06ea0bb42fc85f501f60a5c1e783e90d16148c17486bb0d7e06fc8a643e9896e1a742cf84bd0e1620941f48945a0820d5a371cf2310561b8c4a1cb69125f1ed47ad8fe317211b8e08c80b51e4620ac45784ab068612dc4178775105a1a7440587b51eb6143c1b2892f0d4e207c1ee86e316f6244c5be8b6d0dfa01d4203871520c605042fa80ff01fa457434886990a561f4418f46e38d7e1aec08c83431fc62ec44a9895700ea0a5c1c18141079e03ec37182e9037e452c2a3492f82323c8c4178775100a20b434e880b10561ed47ad84ab125e3f8c5bd8b6d12831bf403a90630a461c2c1ab87d90f9e0c7a497c11917622fa44aa895100ea050407f80fd22a2148e34590ad1f8d0f1605a83c517ca2f448a78947128625044a28bad09563c8c08c8075105620b441790631eb60524405869d0eea0c4c5c6828902820d941c3834f178e03ec07f80fd0c5208bc3948fe7037e0ba43459156878b065c2558f23105620bc7ad8149100a1af439683430dea1be42c683c511c223945758075085e169c2028da115de187439043c58232157c17b86bd0e5a2e04490891d05121a845c290e10e41002e00584f709ae135489c80b5066e0f145388bcd17b62f640cb8af30a462dd448bc3892129148e08c86951276107418c8f3521ee148c43e887f00e203f47418f5b10161a7476081611f6202dc06a8bdd06ea24bc5db43c5816a44e419b800b09ee10741e2891714de29dc53c8a751e5a1a5437e8f4c922f44e400580b5066e0f140cb84f709ae135448b8fcb1b46091c5c34da39e4620bc413882d0d3a20ac3da80b5032e368c31684f70e6602d41238b8f0d2a43ca123c4d709aa091a7e5cb8d048f0e041234f4da27e20b248bc0b51e4620ac416882f1eb61ed434e8827228222bc48b8da395f2360c34a9136922f3c8c417882710561ed47ad8917211a22c67f18be8915f3f2c5bc43c5816a065c27b84d709aa10746d18a6f14ee293c53a8f4d116222bc1e28a629b4702d426b84d51b463d361c690949b4702d427b8da316e62f44791882f104e3cd4345836f2279368e05a819709ee3cb441788271e9a368c34591591e6a45b28acc0b517ca453c8ac8b789e9b3cb44178827016a2e347a68af9211a365a7a6cf2d105e209c48b908d171d368e05a84f709aa0d941c387230796368c7a6916d922e365a7a6cf4d1e59245e08c84ab1e5a20b434e880b10563d6c5bd8913122e1a5486690a5006e03f48ae4da389aa0e1c3948365069e17340d5834d128e0adc0b682e9037e368a794cf3521f221f42858f5b1e5145ae3e387c5046645a644e8fe2a2cf074c1065165837e08322d4c5a90b66151a3a8c751002145065ea8b731fc62bc2828c1d504153f2e3da8f5b17ce3f8c8a7431d87ea0ba2005c0b5066e002c537819715e22f34791882f104e20ac3da913906de3f2c18e8b87055e41441c09006a0a30abc1b783c306990c765e98a6f16e63f2479a8bd5063a2f427e5c36f179a3c8c41587b517a61a2c7e5905117a244f45b9914117aa456e37e86ab21621c5a8a0c38d22853f2e345836f032e2bc45e68f2317a60f2c1e18fcb16e620645c3502b85ca0abc5c34fcb90561ed47e48f4d17aa1cb45e8400b816a44e419b800b14ee2f6c796882f104e20ac3da8f5b06de3f2c815914110a62e3a8a0c19715f22dec79a8fe317ca456c5f4502b86de065c57c83c3228240ac5bd51419e6a3f8c5f2872d17d13f2e1b78bdb1e5a065c57c868b1f962dec8a08b8f22bf0e041579007a00e0f3a8a0c3c306de40ae40c8b8e9f9720ac3da8f5b1fc62fa47e5902b17ca44f614b8f4c9f970f2c3968be51e9b20bc41383190d5e40dc2c69144863b16ec89e400b816a44e419b841d001629c40cb8f2d149e20b47a68a63063a3f2c8a08009871a00227e5c68b0d2a3f2c53a431d883a02d40cb8a4f1e9a298c796882d0b3e143c25b83cb0786457c74184bd09820c748a0d14114f10c7601b882b1eb602d43968a7522ca05f4266831ca2cb02b405b906b14d9458e3148286a2c320840da83f0a2bf1a2c34a840114e93d3645888af016a1eec53c83c514ea3c0617b8a64878b0484796882f104e20ac7ad882d0a1e12dc34a90cd0d5e3b0436b881f016e02cc2a7858f0efa44fc37f87011001002e05a833700160f141b78f0107123d341e7515384d211ea7a6c29701693c0605a83c3016a3a961b7881917110f1600580b522720cdc796882b105a20bc3da869d104e) (q (ReplayFast.packedGroup 6 0x8a42a347c98f92228a8a0c4e7227f1a547ca4fb58d6e3ed444e513d882612b4223513989561472895c37721e721841da4d8386120b2410544098b6a0cec6c182db09b21a8c2238409087d43863a985e0a1970cbc3608d82912f225c41550918d2a1b6a835c4f70b6a10fa82ec6bd0e4540ae1959142a00f17cc3924fcb852e4242780c09b00453b062ab800e9d4b03242414011908601bc0084e9b852e45121c5c38b06c20c8c80a82af061209b41a54da38bb6118a6cbc5bb09691fc641187f092871b247bc4917a0b211ca46fc68b104e3cd2457cf2d104b43fc41547738942129c5d2440980823dba004d139001202d446f8773115e10245378a7114ee29d453c86950dfa0b44532835510a5102605a8409016a065c4128d9715cd209605a8825016a245c8028b8e922f12dc08c850f016a3cb4415882d105e1a7441389170d2a43346cb89431721365e80280b492871aac0d9881f0dae0d5c2a7857712852f862b686a4922f40145c648af8ee602d40cb88af14de29c453b8a4f14c61eec53c48af8ee6237c05a8197115e2f345ed8af316ea2f745ec86fd0d2a43e2457c77311be02d40cb91390012245c5788af91b2e046c45749178ee6237c89c8009122e2f4c5e88b7317aa1abc7524917823202d448b8be116f62fa45f283190d5e0df48b59063060601b403a8299038e2ebc2dc833704252f8608c88af896e143c05a8f2d105620b441787b5115e1a744138695219a42345be86ab0dfa1c540d9881f0dae15ec1ab854f1287107c471c59905aa1f623b9c8df016a00243b980b50d920e34471894294d30cac15183ce92870e341b788191715238e3978f788ee71dcc539872f128629923b9c1970ee62bcc5788af9229e23846cb4773a272145408c88e314d22f345ed8b7517562f6436ec4b706321abc03a8695028e1dc43b98173103e167c44284bd083e1b72534c8e3023244e45348bd117522f845b94a698232245c5778a69175e2dec5f28be1894e01d418c906494d329a45f048e3a272238c5eb8aef1711238e4718bcf15de2e1a471c91715de2e3c3978be1090a125415185b911c619d25f0c519105e209c5c6908d16d12bbe3978943870e24be30c8724922f2f845bb8bdf11c3423410c8f2c91bf02d40cb800911be29bc5388a7714e6293c3988f0114f21eec531832f125e299246fc0b5001244e447088df122e0cbc4a1873105360e245774bad8e620cbc4974af5906e1d940724943a00a2e2a48bc0b5032e2bd476080b51d3602d40cb8917175a1cc442883431056368c4a1492f86ca363246fc0b50012237c4974d838e62205a46fc6c1065e401446f8731171524be47080b5032e44e4004892f15eb2bcc57c8d971b062bd435b8fdb0e620dd4573829b06ca3d3619d83ce925f238489c892f1d832f4c5e68b7317aa1adc752c37d1fb524be47080b5227200244978e9b97ae2e24741c73106ca0cec6c6492f89ee002405a89170e6216d449784850676205c16d84d90d1610fc1f290ca925f16d405a873109ee0d0c28c881705b620ac416883709b21a2c2cf869d0eca12f41f28445087e01b42568e83125e368e05a83651b453a0e5bd8b7d16e22dbc37e80b70e1211740704da3816a363614c8ba787060f3a48bcbe317c21eec5bb48e38c2e2e12470c0b50e5a1af40cb800911c6245c47088e515ea0d0c2db8d8d05b5245e05a82f7122e2e1a577c36f079d245e05a82f7122e29a65c084a71711245e05a82f70e5a1af45c08b891e5a20ac7ad814914d1238e39682f70d7a0cec46fc81717150fa66c38f2c801716c416d4009801202d489c8a71179a2f6c0058bab032e2bcc1f4840916e913f61578733200d10261c48ea487d3046428a84a900ea12dc49d8937016a22c45ec84fd17ba3f2437e816120ea0df444d889d02c60594204869d100a1dd45c4836f02820e0c07f8745052e1f641ab81b30e1a0fa474d48b18d2a43da27ec2f717110fa631e8fc68013002c00484fd016a065c1f48a6f14ee293c57787bb1e0229e21f4c0b50016002427e83e9065e135c26a891687d302d40cb800b001213f41f48f2310563d6c3da91410dcf0bdc5c343e9816a065c005800909fa13542879139096e3cb4415882d105e1ed434e88050eea2e9c2558bad00ea1b9c57c88df11c6365c6c1811b0dfa1adc831881f1fb61c5420382ed0bea0fa434886991f8e208c31787d50f9b0d5c38646e7816a002c00484d509fa2e9c796882b12863cb44158f5b0f6a02d4005800909aa13f45d387cd07061b9a3e6c8b116f51b9e05a83652272002c00484d509fa2e9c0cb8bad00ea3cb441787750232050407d906309560d0c6d19143016a0d9400584fd0d9e18b437382e9063e06fc0de87cd07fa1f5c25a8b6f06ae0f9c7744da386ca065c5d684ab068618b43dd8297079e1b9c17481bf037a0ff425a85ed22562efa5d6caeb16da2ebc3dd8bb0974f1cb41c8872294d304641448b85078b0e443148726836f13740c94009801644e405a83c5001229a45378a770b263cb434a882b105a20bc3da869d104e44dc36b8a790d5e298c532838d2005002605a8197001644e40db800915e22ea42558f23023201d42c9882f104e20143ba832b085e050426580fb06de1b5c345902a801302d489c800b036e065c796882f104e20143ba8bad175e2bac05a8f2d105e) (ReplayFast.packedGroup 6 0x4abe0548373255b04540bb52ab864a06e410552a987c6137a759c6690cc63aca493c4d7124d4a9e12c8257062103e615a812501f12dae26a8b6a80d704a403547ff835a06a418746e18ac23dba183c39d20220c1a295c4b70ffd0b7e16f852a8db31b6426286e0a54b186c5cd481d89ce207284ac3a30d9204ac1989094a5470ba4170868505754a86060848291d323a447680229217242c486802280f704a403d815aa53f02145d1529d8736063a294c6ab06f614a294dc4ed0a3220b494cc69d10161a5485280fb21054a5e1f3891681eb04c407a8022828b046c35784f5104e1dd43e29037028a0c0c2c6806d038e06e41074feb8d563faa87bc4f521ed439627590e4a1a3048486848698e5621a2827c4eb209d498619b926083c306a40f0521d86f248728e9c36d23a5438e2a881b0959b161456650cd89c6433281bc4f5206d1f9627a90e2897312e43f2468189721a023bec3dd0ef94a5637e87a6848f0c8c123529387324a1a829c13320a503ce0cf80f2a183138c8605289824e4a22842c2b7210946be2fe91af0e314a4637e837b1b01129628b84a5251f20c44338648a51b0a8c945c72f079d4a260cc8f70a50f0da440c42d3832a0b4a942c2e905c21a14352528388964792940c3e309f61af426f4e159c2a0eb41d78e10a4ff1cc41eb527d929e49ee49685db127d49e619c83cc9adb04446b652778d2a3c6293ac89b0d3a1c22407c48b101d49ce1ba83cca4e30db41eb481d8d2a2072937c11102ed49b61f083e309f21112935c293227549a6267817ea4cf0a8c1eb50c5893a4312932c4f907c20f8c2dc8f36a2f71224225917b23f541ae1f083e320d5498e27d83e30d8204ac26f526183720a7410a525f93aa0f9c4ec525d942227ec1f38a2aa4b70c6c8d8525986ce06e417152578e562e7292ad1e30e41207640e84c0a16f128c85b4883895a220a929c3670442093c165834aa25b169c89650a589da4292928d0450305493e05b81828f1b142c3c6524d83360022925cb7b23722f6a00cc013003202aa924c0470c2b159c7b746118c2a18442a3524783a60c3a7e6c3391f99491603680e6a48706b40d58350a3eb1adc8fa4f5983423d62920c26b06a148fe43083b88cb31964080523da0423cb20e4c67d0559022604481c8a47720e442252398eae1e428eec7d51ef621023dcc44b0dfa4772154c7d90f720aa20f0c53903c2008a91bc2c902d2093291ac06100ba0a0a919c0a92463029c01145238446148a917c16b049d07463d2857d00aa3e2c0e8522d8b82087a15fc2bf069948ae2df85e0a45318dc14752278112483a912c5a72447075c106522186f60de457e521f8222067290ec37d1621486e0289204a433024c10f521782aa067290ac5c5043d469e2a886370ae6469c0d852138c6e48462b98598a41f0154902520d85421cca905cf7b1091482602a81cca40f3e2c0e652058afa0732901c32522cd48067c187f8a3ff107425751fd80aa15e40e64f818f2e3e0442051fb89c614628fcc8290f3d47de11f821ea3eb04841be916b06090bf627d86f885f70bf426782faa3e700ac78d51f18aaa47b47b485e0a3df15cc2a891a723db00c478d51eb886e0ffa8f4c19b02ed479e05b8495208a06028f2c405091e11ba8f1c5c90bcd02fe05f809ca16713dc8595149891a4522862c4e521891bc62ae85650de14786275848f0a31477e27585189eef152c7bb4d878986133428c8d8702fd477624985fd23b61c5426284cb0a3240b423651db913e22844098f7f08da130c28c51d98b621bda21cc0410ac210e41fe51d790ce20c28eac2e9239f03dc15d5143866e450a1acd1cf06b1474e19b91d1853a0f3a8e7c7d91ece3c6a851c4e3214547363b28836a397033c06e904502f941b683686dea3930a5c1ea51c7894212ac55f51c589da146a89ec5b92279470e24f8518818b031405f8022a38301b48d151bf89de129c03a85191f5e438a425c84b0b3146f625791bb8cee11e433851b989da2096412851aa36f00a47d881830a0a05940b1804f09a2041c1ee908ea36b06840d28300a2f745ec41651b38c521c928d8c4f5028546be283846c901f112c2fe8463101e1c528bfc0d31bd140a6110824e9fd71bf436d8feb0e29368e81482ac9043128c6d14501894e45fa208d1a31f25014e280844b089a207c410805308211fc62318467089a1fc41f951ad89de146a8d5ceb101b237328d4cf1b234f16648d2c8290f25468e26b84db08890fa61f4908aa34315ac222519f815a071c141519d84ea064a8cdc6b71fb5466635b82fea32f138c8bb51958152008a89ad13507e1464e0968f70a32304b40c6421b8436146a8c7c47909614636244918b889611c28c4c221069542fe09890bea30f0a742f65185871e06427f4c5111fd1245e34a8916a2af0d8c8ab501787ce245e80b84bc830b245c0c2518387221c9a862c3e721893cfe0908f3f2115460635786ab188d16162768584a2ff01d483247b78f6e14622c2c4e709ea2b222c1c5850b06137a8bed17d08f92b3656684ef1a7545f613e847aa2f7202c2315179834603ca44bc8970a3145de7d98f20a2eb046c0a1517387ce12fa830c6fd20c21c5a8b8c6ab0d5e30d28b7d06d0db545b635586af1519457635586af187945660498fb8a2af0e0c8a8c221069d453e14e8254a29b))))) (q (q (q (ReplayFast.packedGroup 6 0x3614096841115a630dc67b84f50632361461b86af1a9a4a5c69c47ef8d56310a208c7ef08222b2c8df8cee8fdf13b46c287ef11a63d3c34a91bf15b5234e6c287ef19fe238455a47ef89da1fbc34a8c40825b04b45698d391b0a30dc357831911a64b946a648d39b0a30dc357831906de13d45178a33032e05dc6a68695122e3cd41f2887d0f6a234c6a686cf0e66353c85d837507a60a4c5eb48d3832e0e4c7c99191031e135c26d84dd0262025c3948023231e234a096d197025a104407d84ed159648c618c811b22ed10466c28c30825b465c0968d85159630c41b7811b06321a2c0cb86cf09423c84832882f00da209c19b903705d238bc2c683f508221cca8cbc12d0d2a48c407d92f315b60c6408d9196a5e7361462052efa5de0632918c36f025a1a546c2819718822b6c18c811b0d16465c25d831d866e0c74713412d9b0a04b491852ef831e025c07a5231959648c4618412d9b0a04b456d8c4124633cd44428f7f1e41234e01d844089fb25d44bb8022825b13b46c281970a36433441683e50b3e400407d84fd026204b4276851b105e209c1b7817709da4bbc3578f350dae234c46a858d234629cc01d9230a5df25d44bb8b77255e48c227ec82f104e20ac3da8d85032e06347c983752176310c79a8adc848f091c27e8cd2a5bb0abc6295125888a449422144fd89fa091c6648b2d0d9e1cf496e8c0725de33546618b3b026e4bc637e84ed0a1e146c86682d1105a0fbc2cf8ff32002058c1ab876b8ed60402977cfff18a54b761238b3b19924b7427692e199523d3c66152dd848e2cec27e824719922cb40908cc3096e13e435784ed0a1e146c866882b105e0f9440f882708061b5c2c68f3689fb091c5558cd3048e332427e8b3b8d2a330a3d8c373016913f6790882f105613f460388270f6a2cec3d88cd4967713b435590bb0db6314c1ba83131f111ec69498c5289fb2384661424789fa1ec41238b3b16ad3f760cd81111fb92cee276819b16a21a547a792b316753f06364838d02560cb40cd8a5d02b11fbe6188f4f182d091e0cd86cf02220dbc19c91e902b22dac3f7812b1ffa13e41238b7f14ba0e3439984b51f8234e467b849d22bf0f9c7844a5d879a07b418847ef86de04448f4819b06721b3c52e873307ae0a2c3f78c371a9e3f2469c889b09ce1a542cf84bd07ce4a7c67b47ef82220564036809f09da146c41b84a10fdd297696a8a5d191d3fce34e859f09ce1a5425e92dd0a553d3e24c83e71e9e146252ec4ed06de04448f4819b06720564036809f0a3620dc3b284a11fe51ec63d88a5d22be4b8458452ed8d56086a970cb5709fa1b3c19192e10e662d8c355836f09ea42c47ed52e1a5262c728afcb5714ba13f44708b508f631ec4970832306de1b3c976873322be323a976d293191d4bae23f8483082612d2974c56525cf478c39452e195a613f461b83190d5e046427a8a2d0a2a4b846a7837d0dfa3f243d090f9113a228434a8775046646dc3f252e581f6450469c52e1991e0e1c1b7834d056e30dc1c3834d054a0d3c18c86af023213d45178a331a721a5445892971e6a01b467b887d0f820cdc18081c7052e08bc2d48212a5b71ed485d515b908e16623d8c7b109fa0c8c1b784ed0d9e146c415882d105e1ed42cf877525b603ec8008acb0232050403692e10e66456c6a252e186460e3414b8d8383a6360a96dc36f25b64b84367873325c62a6a970d29315354656191836f053a06e47c282e1049e453c158809923294b6e276851b10561ed4191836f0d9e4b8439992e319361aac968837525b60f42971c32322bd4b86191836f0d9e0e3494992db17164b7e14e83cca5bb114c38452db8646002414e81b9259f436c90147b189fa13b428d882f0eea12843d880fb214a2b2c6188e9b8632409a3d8c33706de13b428d882f104e1ec45658c310d5e0c6479a90370d1625ce2c68e9a8f6312841b784ed0a3620dc3b290cd07de4b3c3d88a73256e2a6a3d8d0cd07b6429436788e101fa25cc5bb81b9250a0ba486d856524c2453c036809f01ce038414780b3015e1ec2967c4ed0a3620ac3da86cf0e664b3c4708c430d5642c496844fd9a9a2d8427e8adb25b6066c6a18d4d06de3ff427c8cff255a12641f384b51c814b6e62091b91ab6326496ac38706ca0d3c0cd811106722dac1e6825d0e5113f66a68f21105620bc3e088270eea4b5462084fd1931458e0e9829722c513f6191836f0d9e4a4c1c084fca5ab046435783192372356c64c8365070e0d341528301038e0a5c19b92d4a5b3128428c52d7834e0b827e0cc8718c612647e04fcb86563f2a96ac4f5028e1b7c036858d04254b4e1ba92d18f1a1c5a967cad315ba46e454452cda04e4b2e7d791aca55b2dfc95683faa5930ddc5fe5221a4422c8a962c80110b5219643286de9e7f3d6c3da92c4910f0ddc08c831b21ee3cd443e88871eb61fb479f41eb86f607ac285878482e7046418d87c70f8205cc11987e7004a3cfe0c180d3077105160dc811b0d5e209c3e281451e6a0bfc07d868b054a0b9a3d0c11b02863cfc3b8850b0f6a1e82963c5db0e1d4b161bd92c3a1d2142c7d852c181c61d8495fcf5b0f6a060428590e8a57b0e547b252bb89ea0c6c36f52b988ba3a9a8a3d14715f5223e4478708a56f0e7495852b58d5e1aac60652b382224a7a958c36b22a1) (ReplayFast.packedGroup 6 0x2b145ad8a5b25e643dc0368075167216e49308af2958b29a409c812d22d24bfc5778ad915ae0a6c1c186fd21a202b405b8ac50c360a141108a708ed70d5c01b876aa5ff4bfc5778365024235541be93010f014bfe57792fea6030cdc97d52ffa5fe0d946c6c3371b194bfe18c836502421abc97f837d1f9222743e292fb05fe0efc7cf52ffa2ae2f7297ec5650d494bde0dc8bdca2d34bdc64947818f0245a297dc3190d5e209c3e28f3505fe1a2c15282e4a5ef4bdc54c52f98832120a97bd121192a1bf487c92f58d2a32121dec3bd1c754bce34a8b4ea5a70884142522f950e401454c4a69827204b4969836f064640144d889ad05460e240e98a6906120acc5c481b9240616b42d1865d245d4b4e9698bf49f970c4c4d889ad054616e41c492031f96074c0df81bd00fa0c2401182b30c220a0404d8286a5a7455c5ba48e385d206e45ba48ab818e008a454c5310575091e338861b095d04e609c812d11c64b4c27684a10a32297c4178827105a1a7441587b51efe22ac454836f0d5e4bcc36d86d70626293c0dc82e1054a091c53086fd03660d5c38a87090d021f642b985dd0bae20f2123ca4f054220bc41386db0626091c52952f38d2a2962978c3870e494b963da8fc88ed312dc26084bd103e03bc1f7805b0afe04043b4877c91c74b4c4718a9f25b713b4577882515c5238e96992db11c64b7634a8a9691c74b6c969836f09da238c86787b51f922a82471c4ed0a361abc276882f104e238c36d52dba5a613b4577851b10561ed47e4915714f14b4e790882f104e40dc79a84ed0d5e0dbc18c858d0d160a6c19b914485630ac410a52cf80ea306a945c07517d9428e96d888ca13b0d6c54b5029882a162a4c3c72f1ffd234e1c6928a827304e409646d18bc6151a16cd26103720ac684c808685130e447bc4139851204e45829005163104e616c828905621b448028a5309da146c417882710561aac25b850f162624944698139027a4272368cb0125a62942158c2b112862d049698a60856313b45808f4f0d2a2c32144c2d90da2261c1b790290d5613b4367851b10562a5c4d38bf318be26a47ad81490f6a0464250832305124b4463c83750546074c30d8309050e0ac406080c7004606f49675029930e0dbc8028c1309422a1403a811920ca0c4c1518383079a30cc37e90a32051261e1b78987200a465e4a18c8c930f13b428d882f0eea304c61a8a8500ea04640a388e38626465a368c6d1130e0b644718a9f25a6319a368c98705b21b44471d0e511c51b4680287110da24b4c60d498785b2261c96e894325ca2a849698d06a5cb439463452dda2424b724c3c98706462bbc96e498786de40144c392dd25c31cbc1c383d0930f261c96ecc1d151a4b4e03a88d2930f091c150800885b30b64191836f130e0e24952c29b0799494e1c483cc8a470a1c29182849c5338a41c08b209c530dbc40c8b20985b16e455ac1b92405238e276851b0d2a43341f688e2930f0a6c004832303a616e40dc820c91c720bc413882d0d3a20ac3da86ab0dfa06cc36b871506ae15cc4714943871a1cbc4a146d1951a2a2c1adc69525e10b66250835b130e1aac26586a709da146441581491eb60b648b68b0f223a30b419b85b9095a392c3688e2885b30dbc39782d924a62da24c3c4ed0a3220ac3da835b06de261c5428b0505460cdc8cb83cd25a630d24c3c41d2242261c5458ab516190f4e14d83d2956b13b428c882b0f6a0dbc55a529b866e0f3255acc4725a20a8c19b9272930f1a5494d85dd156a43341ed90a50d2a12dc4c3435b86b61aac1b7800924a70a8436792a5066e06e45fe928505d217941c19252a54b0e4439791d286b712841ad50578e02415a1adc36f0d9e0d6c151833717e600240dc8221250a17941275029854613b428d882d0d3a1c2400485d1037240a28cbc391251944861b7839116770cdc946435b86de2cec25b84ed0a3620bc3ba8827105a202c415841d0a1e0d6c36d86df0d2e1a3c5458b0d12fe260c08c902720ca134425d80ff01fa01bc2bb859900a62114890846086b710741b7831306b6428e3458e6385d206e40044ca9895a4a921adca8b09da146c416859f097a0fb41f790a3105e209c36b84b70a1e04ec26885770b32211c414878b0fae1ecc78d835b00120a840dc828f1cc52cee25b84ed0a3620bc413841d0d2a429486686db07b60fb40048b3b054232a44c38a7a99530c4c3978391079d2cee276851b105e209c34a86db062643341f683db096e00241508247130e2ad652892f11519261e276851b105e209c36b86db105a1a74287813b09a215dc2cc8845108e1f5c1ab82d103661bfc38089871045091e3978387079d04b6123812d156a3324276819519a62cec95992e0956b04440938f930d9e1ccc0ca812703160dbc19c8fdd23d20f5c01d8097074b0a74055412d848e04b46648aab074a32a403a8cc311a713b424c8519105e1dd44028f4f07ce3f1c21686d3099a41921d2c247025a332455583a5180e330c4708cd28823027c79343a5848e04b466484ed0a3620b42cf83a501f6330c8008cd2874b091c0968cc3048e04b466986cf048e04b439e8695026633242768aab0a36433441783e50942209c05a837308221b6c36c86a7099e1aac2c6906519aa01b41d287270886463c0c94411862606e496e82e0825b)) (q (ReplayFast.packedGroup 6 0x494e0cd9252a59f37cc64a5237847217b2901c19b079a05648f492cf069d0fee1fd83f907fe01042b08214a3ab0f9c54b4f2980ea35fa09cc33702713b568b5837d05fd38ae36d887d1eb61ed48818fb09afb3e140434ba7827a35f209cc139174e0a4c5ed4ba782720eac0bc835b06de2f6c649862d0d9e38ac5d34e97a3aa0b8a715d2b70e65287e158807d0429207656b8d551e5230ea1e1cc9506fa2fd21e0c1b904990d261a4824e827338ac1e0836f0d2a288450f8ac90d160f0c09c85db0c5a0eac36783371daa3a5c19b836f201220746174ed5822a04341b785ed053a49640dc913f246e089c2e580230bce157476a513f87ae0f341c387329c570f041b7868b078604e41d592031c563a5e0b48e969c570f0c09c83c10d161a54901833706de176c31686cf1c5644fc5e6829d2461480e19b836f0c5a1b3c2f68d83053a06e417191cf246248dc2e585e70aba480a918c3d7079a0e34399509b886a426a8c3c297174d453e27390009db30cdc8ca4e97801239660dc914e87830f0c0b683c30272176c31680fb0782461c72c86cf0c5a1ccc19b858506e20a741e6838d070e1c7c89f8e971db218dc36c887f0b3e40046425187866e0dbc1eb91871e310f0619b81390bb618b4367916906de4b448ca838d070e44fc76b83c124614b4636787331cb5465614b83cc9cb317b472c50a38072156c1f981b50f223c6a84ec5370bcd04e61d58179027140261c090091fad426614992529f97135426b830c9cc707541074df38dfa3f2a616cc2d1c551fbe35787ee985b37cc09e8d7a87870cdc1e18e6318593a5612285ec9cc70dbc1d58e628a3f06e417443c3866e1b3c28f91690d160eac0bc835b0bb60f0c14b8ed706de0f3c5d390a287871b3c1b7851f22d230b41d583c30796002474a834d069e06b41658f55056a089c94282550a6602a40118ed5a1324982768c62909613a561d5851f02f20d6c61686cf06de0f2c00491690bb606e486d824f041a074c137913f1d2a3b4431b8ed4985b0cdc1d5817906b6176c28f8c2d06de4272616c51f0d9e1ccc616919506ca0e1c0bb834f079a026411b80ab008a0ba28cac51f075605e41ad85db0d9e1ccc61692d11532396434a8a1f144238ac18c8c2f179a0e343649194a5a317b41b881771f123fc2616c6cf0a3e1ccc1d5817906b6176c1b7817722d248bc9688387069a0d3c1e68f55046e28e412e803b0e5213548928c2ca5a31b3c8b4868b052e48c2967c03b24eb08dc51c4c2d896a30b2918c5db079a428c715522f8ad6465e0238f6ea2d3360c97e50a386ea428c1c6913f95320c645fa50a3a27e142c38490a3192944fe89f888d0e121bf464a513f9eb61ed47d890bb15b13b6e74c8edb0c6e3b4a84ec3d702ee3e2472d4fcba4ea42ea7c4c2490bd9360e298853b0bcd30b62518e4c903b0c64715451f875605e4316813885b3139c2788cec827304b409c835b05b2147c52f851f09da03ec91880fb161a2d4c4928b3f053630b457c451f8a3e03ec40e84ed01f648c240ec4a1214a296228fc0fb103a401428f481d81f6207458c4a698b1a224e03692608a3f207458242d994b60b645ad83190d5e03ec8a08b4e85b32d6c5838a5b09ea03ec1b7811506462d3c80086950b3e21fc57982a111a62d7435586d70b1a30b416c435b827203ec096835b0a3e1b8c44992db14d12b168dc8ae294d304b409c835b0a3e224c07d86e3153d23662448518912703ec37188d915de46e444948d981f61b8c54b881d89424292371c1211e420c647d791b08a3f0d6c09c812d0a3e2b5c096813906b6147c07d84f506321b8c577867f1aa91b8e1ad812d0272324c28fc0fb0a3e2a645778ad91f92226c2cf858520022b2228fc1210d5e03ec18c91410a3e46c43ba878115de34fa33fc37d0f41147e35780fb06324504642435b827204b428f867f06b62a2c33f80fb09424294542435b825a04e428f867f103a0d6c191838106ca043408a82af06960c2446d88d90dc50d6e191835a930f223c36d435b825a261c1c08365021a0454157834b061206ac1ad88cb0dc528e604c80aa930f261c07d889389424294568481d8cfe2a7c33f8943213a2a8233fc4ed01f60464790882b105e1ed43ba902702820c4c036867f06ca224c40e8a390d564b441ba829b259e16e410a82c9069928e61b28a39070e311a51cd28d188d224e33f811909da03ec790882f0eea0504036882d0b3e400440e8075182616e49308b72903b3c8427680fb105e1dd4813831307023e2233fc67f17f6046427680fb1e4220bc3ba814100da409c189882b0f6a20744a18ca08cff13b407d8f21105a167c8008bf31e4213b407d8119105e1dd40a0806d204e0c4c41587b50cfe207635592d106ea0a6c6c1467f9e4220b42cf84ed01f640048cb451fa45e04e4096851f15de04b409c851f021a045433f8c3b06ca0c8c157838106960c2451d8a390dc519fe09c812d022a043428f836509ea03ec5348ac50cfe30bc157838106963f2c184467f8dfa1aac08c84f50a2a12dc34a9001103a20542cf867f0bba175c3da881f10fe224c38a857b0dae06cc1ab87d90faa0b5441c8599080a18127e5c1ab14421b8a562c8531879147e649810d023213d407d8bf5190a1a547f6851f1f9601d46304a6986260c8c8ae913f185d04e6096813914d2) (q (ReplayFast.packedGroup 6 0x30ae2d4876b026e493c8ae8887173e04441b486d50f0b355434a8d3e8dab1e1418b86d5187625b44b78529185d1e163458c2b0dfa4c3c34a87851136228c617870710161fb40b090d10772142406780d708c530ae61d81211daa0a9417381b917b52e7e3b5924f0b522e7c61e83172342139c69f4b9f8ed6493c44385a909f22e7c18b8c3b1be64c240428f4b227a30aa5cfc76b249e16a45cf83550222468427386cf10322f328d0c88722ba13e440386db010a44f48d053218d163fe608883691ff1493e99185a8a0b302dc2259058900f221c8ae86db100e209c1468c370f02353a8d0c87d1eb6468461e8d350242493a8d0c82710fa1e0495f80b7185544c63538fd49fe708ec51c476986060bfc05b87688ed70074990876a903313e4042833d037244c494282e921b646823b5c01d1032301466685a9026e145466786fd1f92226c2cf869d1982139c34a8ff3229e1dac25e48198b522064991c1112639206600e8ccd194e13c440c8c0519820f9c34a84bd102a1ed47e48ccf26431e746284819803a329c2788ccd19820f9c34a84bd102a1ed4628929306d2333c85d837510310e6636483990e510fe62b383f8a0ab13c482a531f8d4e0c1a5cfc37b0d5607ac1da84c7173e1fa298ec12b010a0cc47a8531b82560c9c0af531989e20f9c25e86d308554c5e22580b7260940ce127824d0ba240ca82cc18320b24c12408c4f1218e204436d5055897a206c2cf844910fe4152403c8070db543161b490c4a61302dc225837b261e227c450881304664c142668182a5830dcc5324f49891a3d22294c6950a2a1aac1bd86fd261214a4987889b113a167c7f98827229e12f40b181650db600dc080845d08ae0ecc3b392c1262b02cc39f531394de4c4695b8ad0a61f0dec85d530d855e4962985c0cd08594c261bd8df2a60f1a546f95305891a11ba863c49d0896431a0b9c31b02320ddc0b9492f873a24ba862c39521894c0e62386951869442e405869d22154c0604f8b98a5ff0c940e992bca5fb0f9c64552f5851a33fa979c9db259f1fa41dc52c38d920e8c3944f798d920e8c7bc4e2b863613d4355837b1c554aae0538134a2bf0dcc28f50af81f642ba55ac29115691e8614887a09f2b163455a48cf8bb61c22466c6fd18b116a62d48ad722be16a446788cd003a2aa428a8a710b0a2b2425b869524ce2a1c357831706ee048436d8f95122e21f401b8f5b103e05fc0c1805780ae058c0b287498e921db408052678d2a0da4157929315b21aac1bd90bb113622742cf8827229e1b6c07d831324b706e417052038d5e0c5c36d515f8b522a62533c59114cd276e18d88270eea1f1481b8f3524b6009417f83030cfa03bc933488786f60ddc61e47a183a64aaa236c4cb08d916a62d4831b0232276c8af888718761abc90183690f420e741a682a502e705cc17f47a198761abc18d811909ea355440e88a91daa45ac3d0887d0ee219f40778303206e0094933c2ad1eea3d62901cc93110f16a44ed915f003a05e436788872406088495b8737033a383c0d18d3d187a420c69f520386d20c6c08c8b75126e1abc69e8bdd073a0d3415282ff0f8221f479a86951799221e2d489db17ea4bd4443515f86f60ddc5fa8c3d213b4adc5ba49db8b520c6c00e86cf213a276c94983950e6e0c9476449db992616a48af8369055e4a4c1ca834b044224dc4ed515f8b52007436789ab1a7a325487cc3a321f142762d4801d06ea42741b990c506ea1b3c36690f98d923fc2862c2af231142761bd8b8925262f72841c695110d404617485652509276e69e8bdc8b5300742d48319180a0c4c6669011055e4a4c667889106d242ec44d859f016a06e466082e101f6453a2d4c01d199a42746028c510b52333c37e908321f116a61b486cf073a0d34183834f056e135426c822f180a1abc66689dd13b613d466088b1122e4a5c03683e5194e16a4222509d803a333427a901106d20abc9498ccf0d56420c36d887d0f6a02d485d83752311420e34a8cc0a02300746284ff1a0221c8a3ced2b701691d363a6879c9a7b0c6c08c84f50a2a1aac1bd86fd0e2e22a444e88a110fa1dc411986db004a050c34a91b691533d6c3da92c28d9b31441bd8c948a5b176c84143a58a5a427209cc5390a821b34954401d8272066c1d586cf06de3fc419c83d107ae007469e829b025a128c1d292ad19f612d48af43a5822247a47ee819b067213e47fe83830749007609c819b067204441b78ff107ae47a47ee801d07561b3c901812d24ce43140fc92d51f8222a2933c68b03f20ba2862c5db022247a40cd833907a20dd404f8df31a7e4acc862520386de04e47f8819b0672499a7f8c36f0272066c367811106723f748f48ff106de04e490186cf0e664b3c0cd833925494b6e241865708f94b3e1c18c92a4a7141c230520382720ce41b7813903361b3c0888fdd23d2480c3998ff1a5aa3f047f883a5803a07e4454401d807600741d248a9a50a22a4170520386de04e408892530706480a3b5c1b302c61daa862cdf3218a33f21a4d28505c217941a452538e5e04e41b7811124a60ba40dc8b88a4a704e40888fdd06de47a401d819b0d160a8c1e683751712029c96785d1190a139c92992db0b3e12f41f389b1135a318427c807b02ba049401152dba2ba21fc36b858d0372093c968c26b0419) (ReplayFast.packedGroup 6 0xc5c0ac8bf3010a1a545f68f4f17dd086e276821b06aa0b5c1bb87c71bc60b7e152868b067a0b9216bc4ed0a3620bc413882d0d3a202c41581491eb62fcc34a90cd185e1b6c36c83e517de132c2c690e50942446c5f6852d17e213e44418bf6843713b428d88370fda0eac367877d076a2fcc1ba869504363fc2082c10707561b3c17582d703960abc39b8e21026e04140888df4820b213407787bd0e9e0414080803721990b5e08384ed05ae32347fe869509f231a47a78c7685af0eac0b9c6cf21f105167178c3d0e79041e0b98107028a2a1c02b8ac8828b0074610801d2106343a083c173028a041c546805715a1041e0a284ed0a3620dc3b2882f104e20b42cf8fff02e6041c1b488e3150a0b5c8a7831301f605dc04f82df21ca29fc2dc8859150612848a480b700da038c531828b0ff9238e02b931285af0eac3678a850d2a238a0a2c4ed0a3620bc3ba882710561f047ad8fff02e6041c1d586cf063604640a3806d028a413439b8e2f06d24c0c36c8e5f16fa163416b82c3053e083c920834c828b13b408c87750636051c81385150d5e0ddc4708144a09b13b428d882f0636209c1d586cf060e4adc40686a70db61a545b94fff82e6041c7d38fff14f6015c54b4fff863613b428d882f101a04643ba8147104e20ac0a48f5b17de4a2c2508ca917e62fc434a904d2239203608c880c82e7041c1d586cf02e60c6c61e8fed8e6e43aa7d3c01d18dd291600e8d1e82e7041c0b98749987a2a8236ec0370e9105ce1758107055e05cc7ff8e2115b213b428d882d0b3e2b44866914f054f00dc7d3417387561b3c61e8736828b46d48db41078d9e0eac39e810709ce1a5472f91691cb605140b982a718de378c5f742a78d2a139c2ed801d1bc62fda0b9c17322ba2a4a0b9c5db22ba2a6a0a2c6cf07561cf408386951cbe45a472d84e70a2a05140b9836905be0c6c08c8fed1c5e03ec07f80fd05ae0b0c0bb8e071c4248bc15585551c921e243c88fa5036a0a9c36e83f085bf015c5404173828a1b3c1d5873d020e1a5472f91691cb6139c2ed801d1bc644f495b8c42828b1b3c1d5873d05d60abc7ff8e21028a45745614145834a1b3c1d5873d020e1a5472f91691cb600742ed85d70bba42748668a4506363fb422b8d35109a1ab435482de820f05140b98c6d0d9e0eac39e8c870bb6396c2f68d83152e0c6c08c84f5003a146c24f81b9105e4194703877500560aac8d8878f0eda041c07480ef057638820b9c1450d9e0eac39e915d152d051636783ab0e7a45bc0b983690b0a2aec6878c1f0636146c1bb8bb5105e21840a283b882e71b3c1d5873d22de05cc2ed8e5b0bda0d9c00e84ed0a36127c416882f1ca6202c3ba9311063604648d880fb02ee06e425a809f1c0e1074851846682e735140b98aca828b0a2c0a2516f9ffe2b448aec31b21d544f62f68e5b1e962dba898c5db17c544566368c79218e317a854c7ed076d015e34a84e7096e1454357831706ee04849018917228221f41ed80371eb61f0440f8f31030646d402b47678ece04027d3c0ef054e3e9c0804f4b8bb62dda139c32704e50d261b381b9069105ce61883690d5e05cc1528f4aa13b1b3c56e8ad120cf176c34a8e5b22d2397a82ac28d077140e61b3918895d3121c57450179b4a4b0a7cfc1d30d920e8c1884f3f89da3cfc8674f4b873a0d3276ad067105d1f1e357812105fe40e43e34de3a40640e4442421b8d4e1b245fa84ed0435362e41d87929a6b13b48b74c3d8c324b0a617c4c722292e7e31492c292df186c33848e3a63e1b6a40dc6c907561b3c1834811872a38fa2d4c49b0b512036357837713b5201e18b831b15151f0e24490a88efb13b418b912a8ed70a3485b476986fa2faa36ac3e7101916a61f3859320a9147e225930488930cf428f423386e62e3a00ec233190a08cc36a801c846708cc76a876884671da4345876b0b5208cc1898317264204441b488e2846700743b4876b08920ddc3be849d07ce08cc1ce8806846704841bb87c30f8e1f0440582330fce422c0c183b90a12033c230477d873a1df2224c44910351da600e876b0b5204dc40887690daa32123b4c377062e1abc27390170ed120464088bf51037427400e4811803a42542d4480d89ce12f23fec1b904291da609086af0a2a139c36d887d10fe3d6c3e0859f0ed2060a3bec12106ee1abc28a84b709ce1a5440387c70f8208cc3fe87e710fa060c1da86df016e02cc1ae85770fae1df2403c1210d5e0bfc3c2c3691f3d1b5695b8bcc8a530a545c44449803a072c2d4401d8a52007464a42d987ce30ba00ec529190a1b5400e85290d9a2e7c16c8c61190a127435583e7097a205440d880d1eb61ed495f8449019a1c5c216850b099a05fa36aced50a532e7c3b5852919fa1b543c28c3d062e0484443915d09e2201c40886db053234d443e861b1eb61f045ee8183060608848cf46d58a5216a499086d5062604441b482af25ee0b8236acb9f0a5233f42d48d3f025613c41f384bd0662167c43f91310db514a65cf876b0b5204dc97f86d5062e25b44b78c1509e230bc2948c3a901b205440d87b5101a494c38b46d5a5fe1dac1bd86ab173e16a409b8d8b02220da436a4d8b8d560b6436d887f104e167c3c08c2f1fde3052615cdbd1b1603346f14b9f973e30ac6428ed58d2a324a6f9c0852279)))) (q (q (ReplayFast.packedGroup 6 0x1abc81b83190fca163c8da8071019a15242ed846707b61fc21f9c695015a0eac63683f31f620dd48b18bf287e7142434986950956176c23180cf014612941f945f7823213b428d882d0d3a20ac7ad87110a2a060c0be83750a0a142c0b281630ea217dc38482d10ba2176c1aa8bef133a26845c186c906563e142fdce5902d2029c054812f004517de34a85fa87e714242ed85f708be1f647b583f28ea320bc3ba882710561f0427691bf0d5e40dc18c87e5103e163c8da806f00e20f743a845fb87560dfc3f087d718da17de28585db0f9906ee0cd83ab02f206ec228c35b18e106ee27684ab0a3220bc3ba8827105605247ad8711075606ec6408a9f18ea02dc76a844b223a11c408c818302ca058c265840d081617dc5c7829708a23cd436b8f9517f511464df89c31fe2322a0ddc4ed09561464416869d101620ac0a48f5b0e220eac0dd88b711762a4c54a85db1daa112c228911b2246142c0b2816308c6103420585f70e12028c3468693001d06ee27684ab0a3220bc4028827105a1a744158149096206ec2fd8fcf18b631742ed90ab1da917ee34a9114837713b42558519105e1dd408c8391104e20b434e882b02923d6c38883ab0bf602dc63585db052e269479a87090f7a2fc42858b8523961b240e9832b1d5a06ec97349a58d2a31e22fdc11902fa142c2fd87090bb631ac88e912309963e0a2fdc11902fa058c0b281830d2a1a343498c79223a448c1ee840d081617dc4d285fa9f9f01d47e74ff5899a11ca7f8c6970d1e17ea7f6c37f21e21f822fdc83d001e1f8c03887e506fd114605b84ed095614644178827105a1a744158149099a133c090846f08e6142428384510bf6479c7c1837f0d1a1a4c41e87e29f073fdc36b4f75871240aa78ec07501c91c8639087230be60dd482281810a12146481684709dab125428c882b1eb60524715c44b016e408a712d123029220ac8444d25984646e46924593891e3b548f044a58b26129210dc33d0435105e20b84de9c430c9c08881588c8716343214e13a202008a6a4c12d196134f63b48c58985f00ac2aa8f1a985b0ecc7174a87862e0c6c54343b39c3e0ecc71d4ae390761e7a564c40523be20ac0a48ff4951b0e549694a838d5640f2522d1d5152503e608580f8931304841bb8182930f0e7471249838f163c6a4c0c37b259125fe8eb864692db0eb41d88e1291c7394c38f8e3c912338547184885835a06ac1a54859880a121c216481d873a1c9240dc39d0c3220343318724901b06e41108367049d201e37e850c8ffb04441b791e88eb31d6444247bd89da05e41ad85db093e1464885882c8eb33dfc8e2452d8d561bf4296474f864648c22d4c5ed185915265f788e118d914b648b8d3508ae261a278c3251f3d1186273909088431a542d44227844e093211fc4f1252d01ee34a920280af01ec1bd871107561b3c39b8e3f00ae387c12c826704ca097c7078e5d1bb6382c2e280af241e08ce7c1821e80af08cc367807b0e220eac39b8057067a38bc0bc837b1c7e0ea41d983691c75015e02b807b0466118438883ab02f20dec36787371c7e0ea492581b90442381c70785f1047e1082230c7111c5620748dc8a8a88433c743ac85c51bb609f472e4233a5fe01ec1bd86cf0e220eac39b8e3f03a6382c1198e1f04b2099c1328e0f1cba376c900920e84671b3c03d871107561cdc2108057076608cc71d44218d9e0eac03d87111fd90b7e63392fd18e90a9e39b8e2e843701fc089815880f701ec02b8107803a347203dc05707561b3c03d81070e6e311c18b8e2f04363cb46a4421b905e203419e8ae2820f041c02b83ab0d9e086c189831717f60444296421b8d9e015c08382a707560b7c183839d08420d541ce811104350b7e276805717f61df43e38de302220d5416f42a787560dd41bb8bfb060e04441b4821ba56e2e4c0bb834f007628e2083c10700ae201c10d839d054e10861b48e30854f0d542768057069e0d3411082a50f8e2dea10dc4ed17f62a7c357812113b60516417851a820f015c40384ed07561b3c28a837506ee260c4c0897f130a2a2c5fd830706d2046426a84d90d4e30cc1a79063096e3cb4117806d105620b44178fe7103e202c41387750a924aec36d90270b1a15dc210868f097603ec60d8177088e027c2428c2700a6118203dc05707561b3c03d90950e6e0c9c65082af1122204203dc05707561b3c03d881b0e6e4574571407b80ae328402b807b07561b3c1928144820b037c28c407b86362a7a02bc3ab0d9e01ec388930f0e6e22847bf91c5020a015c98788a11efe471444e837b0d56046469e89db12d90416175930f11423dfc8e2889b0b3e041409b811104e637d408384e1055e086c7108695054e12f2083d30f11423dfc8e28fa6820b4c3c4508f7f238a04141578e21034a34f42c28ac924ce29c2082d30f11423dfc8e289ab1a7a2a6203dc10500f6041c09b80578396015c10dc01d1a1d072e00e8c20820b01ec522810703963e9c03dc107020a0b5c10d8bfd13162624088836902ee30d407c8c2921ca2df460e92af014e13e403d80228437044410d42d789da146c417882710561f047ad86af062e0b5a10dc21b07561b3c183833d16d514b65b5830685af0ddc09087c71bc63cc418186df03061a340b180550af20ab47ba81cc84370444276821b0626) (ReplayFast.packedGroup 6 0xda42ed828d094a2a12281cc7725fe30a21adc6cf1a920d6c2a490f90a0515263ce8c568a0713b428d882f104e20b434e882b1a921b3c39e85150b1e176c3be885d17d61c2409086af0a06207c2a48c4e8efb4adc1ce85ed0e4a3b44837458f8f3a312a1adc4ed0a3620b434e835b25fe315c42e8c4b119a233a1adc4ed0a3620bc413882d0d3a20ac3da92b515162b445f085db09da433434a83db07da1c2436b91370e1e1c0437f858f13ce25121a4c179023e06745338349187a0d24276897306b631d45fd84a1062e0ddc3be87cd0a310d6e27686cf05ae2fbc5b4837306b62fcc7a7881917d93b561ba872892e71b3c1838369256e0e741a682a512e61f1e5bd84ed062e0ddc3e3497385ae2dbc5b990e51e5e2db21a4c4ed06924bfc4b98c751942322c25086ab06f6225c796850b0a0e20ac416882f1daa361c95f880b100a3204056861b20160b7e63a84a105be319c6d1d30b1e4d25ce276851b10561ed49878c8d18ee43944b94349869230d465091b917f530d6276851b05ae20ac5fe87b5261d0d262768369186a146c6b4882b230213b41a48c47062e0ddc3e6877c8693088414a87b50d9e0dec38d92bf0be60cf40568349050935a69258be8986713b428d88370fda46046198c47062e0ddc1dc4c3389da146c41b87ed105e2014416859f06f646e444b83b91866306c2858d872631349661391b91a5530d627686cf0a360b5c41587b5261e30d461490e5150b307440c8b7c94cf047c3d88a67023e05e40ce84ed0d9e2a1462b885d1896313c7a78d2518912a1608f879c94cf047c276851b105e209c416869d10561ed453383691509299e367873709da315c42e8c59119a1aac38a87090dae17cc05a85d114cd2a1608f8179033a1b3c6b48a8b15a22f848728a851a4b206405a4be1980646e46634ad199b646e46054a8b996e46e46004a8597fe46e46554a678b1a0a54338404b80960ff24e1cc9b12e60a3425249a597c20b824b9d31d18d1250604f9244915701e498d489386623f5242ec695189d1fc60d692d68fc30c5c27683770efa0b5c28d87cd8d5e0484415882f1eb61f04413818306061b7c1ae80550af2481c3ec4751895614622a4c40309da1a5486686d707ca107c2c68c4907e713e479b435b97f61a545f941d5851a2dda035c1d500d506ee0428f50823f05e41d5819b023e18b41ad81bb07e62b041d5817906b646e454086ab09da3f6c1ba900315250fce0dd819b023e046435583ab02f218b41ad85150a9231d41f98c6c8a930eac0bc862d06b6401408c91b90d5618b428a8c27183e0fce276851b105e209c416859f10561a541f986d6837706ec0cd83ab02f2047c316835b15861cbc30c92f1152506ee0dd819b075605e408f862d06b6152461486e39a56238468b454986de214c08f81bb03360eac0bc862d06b631da0ddc1bb03360eac0bc811f0c5a0d6c397861925e2152463a41bb9286047e0cd83ab02f206ec1ad811f0f9a349233ec4a700ea3c7a305c0b7225106ee08f819b09da1b3c1b7860b037619f428d8733105e209c4a087510d2a1b8a3a8d16d0db60c4c8c346e3950a46e4568467d8c16066c08f81bb0d9e19f45628a8a8cfb0dbc33e41bb86de047c0cd86cf0dc61d4439984ed0a3620bc413882d0d3a20ac3da83ab037644dc79a8c290bb61c24004878d0faf0dd48e947518dc60dbc08f87511e4620ac41788271e6a0cdc3678733188e42c445447518dc60dbc08f868b1e4620ac27686cf0ea106ee276851b10561ed434a81bb0fae42ea0ddc82f22e21a2c41381bb26051d46399875111521f5e1ba91428ea320bc4138c47230206ee18c81ba8dc7182c1b7811f0d9e19f639992e28c17047c0cd860b0dc629ec0cd860b06de047c36787330ea1182e08f84ed0c16146c415882d105e1ed441387cd0cfa1a742768695211a44dc5fe47cd8d9e047c399836f1ee9182e08f8f2310560dbc30547bd818222aa3a8c32307120f3c1498a648dc746e4550467d97e646e4646460b8d9e1ccc19b8297079e0dd44548ca08bf73fd42fd43f389da12dc80090cd103e00dc2a78577083e16641f887f3108d047e1f9811e8bf7125489145f78fae1e5a228c0b7224d0fce0cd83ab256e00220ddd037066e25ca09ac135062104be086812e823f06ec2348711033611441f98a9f09da12ac28c883110ce20bc413882d0d3a2a4c45d88b70756176c96e87bd0e120284051850b0e021bfc08f91cb0c9242dc2c78591107a2174305411f899e047c08e8a670dad0fce0cd8451037613b479183f3105620bc7ad88270eea19f479a85f7015a1f345fd45f79e6a04640c18375138a27045fd8b8f06e20cac3648f850bf64ba42fb467d83361144791882f0eea20ac3e081bb07e604644e189bf18ea1d4405680b3015e0e443148297050e071c0e98bfb0d5e0c643f286e3060201c4077867d1b451d460dd819b08a20fcc3458f23105e1dd408c89c1138a20ac7ad846909da14540c1817d06ea14140b281630ea22e3c5fd85f786561b247c28371037217ec17492e701f61574449814088a30eac0bc845087e713b428d882f104e20b434e84690e220eac2fb80ad07e63cd43f085db0e121c3c7f6878c8fc32fbc3e6c38d22c50fce255811909da146c4178775104e20b434e880b10561f047ad86950d1a1a4c1f982eb237e)) (q (ReplayFast.packedGroup 6 0x25d619f807d17ee3e644ba8c3724e220b42cf807d09ba049c544897700ea305c2dd834723461a2c1f28ff5186125de9298c0700fa2fdc6bf8d710e720e7c6ba8369075a35ca4bad253186e49c4416869d00fa2fdc46784dd12ea0e7c0c783691e8125d626e84d7180e310c39c8e2f203e1be4345820703660d541d948cf80fa3e645fb407d9612308c03e8c3686d74adc39c407d97ee494c6039271105a2ddc1b5882f0eea167c02b8c3f12ea25dc19f81b9255e30c427188cf02ee0b8417480a7056a1a2c0118f4f182e0a4403e9050919f0cfc07d81111512046427784c1124a12fc0a0868b182e0f9446752978eea4b3a938cf2d1861499e880847ca4a72fdc8ab8b769b1304946c4524f89ee111a925c1ad03520c22826c54f209949161cf834ea27715f42e2913a9b97491473b82431b95491612482451b691f2e7c78f7b1ebe14943e55241832a062a918c1cd23f2165a913c2df003948862ae85e6a43f0e9c394516d824a042c8b6413f827e146a90cc33f21cd29760cd8a5ca40f0ddc5fc5201835a06ac1a9442b88be18bc2154ba382222e8a7b6cf6d014947c60d481ab05051eb61cb87ac94bb04ac19c8ffd1fba135452e51ed9dfa1b4c77a45b38b6606fc108515589f60d148aa51e78aaa47b28ead1d51cee154c73951d58ab6155478251d38bfa125c37e90b710c60f1e0a487b51f3a132c38a430b878e0c2a8e6c4ef1fb546de095830c81eb06340c7811501ea026c1a74fd7865a066c7eb51b5822226928d0c385032e0f428cfc49f0a394676149927087a70e3c1e950a9822a42a28c3c38f032e0f3286fc4ed21bd461643083b6a3030ca4088925aa2eb0cfc0dc912d0419200e0cd87fd22de4abc0538802a2e70e9c8435171824e45be088916d86823622881c2df00ad1dfe3f388610efe1ed42629102a2c70e5c8434833874220ca8b0c38f210d050e08d831902851de618a8778a2bb04cc2784e23836e1ca22c9c4eb080a164a70ac6a30aba0b6a4b6c3db22c122464488e1512da388a7d4cfa90f951c9e35e87268fef155c3fb4f618b8248623fbc4bb1ec21fdc34f5143a44e3c6a89ec79f0f5244ee0e68007043d44ce18a9174a25304840c14fdf89e63f7a7e1c38f1f853f3626d84d31f9920ce0998832a24f0f9c9568d76a247071c143511d8742421a88dd101224a12d288acd95084e3bb2887c4150889441600f80170155440627b84b4a1e31e2c07950eb88ba47c282fc38320bd41b6276906ca1ab21b4867d1cd01c542c61cf87230e4a13748ce4eb5a1623ad431a8eb0a16318e431b8f0ea157049c0cc9184a15305a497750a78ab6260a84ec4950a39131e26384cd085d3d067a08f90a123049c3fe8fdd031600ec3e9508f89da1462841c1490f6a11c236dc4f506361b6a37ac4fb0de941d635b8302a0bf0a4c1b183cc9fc3423c0814f1d90d63dfc28e4c33894e3c72238c47308e2132c882471d905e1aac08d837913b511d624a9005186506060c18181099a133c284850b08ea3f8438e5023892a3b44801882b2045009e013854b08ba413621383f09ff70de47fd9294a08b1af43958928a07b0a348109138934b2694172502b8d2a0b4243ac37b1d99053e09586c1029d0f1639686bd0789053e19a87fe8297053c0a6814b10e93b363da8f5b1d99408e0c184c70a3140160a48f5b08a1400e3c190451026130c2395001816e3d6c0a487cd06ea1c9c2f991269fff0dec6c34eb38cda3aca4c0c98124413fde27184c09feb138c25e4ff18d8a44ca27fc4e522e5014e27f80529f8f13cc7e34f7381aa3dca204c4f708113fb627290d49163139c4584fd58e5641727e7c51320e91a6e243869a85131af439682889f6741f43934fb18596459a7cac0af26293dd6269910e9ed70cbc89d4f4d97f2217464f4f378d7a3522390c6bd1ec517ee05b84951b0e14741ba882b0e523d6c0a485f30bf506163918375016e125439084c70986417c28481849e3f42a441b4ed3a1fe30ca1afc37b06bd3b4624a87cc9d9b06040c1850b0991361e24a851d0f9a20aa6b4c4eb09c6338a437c495016e13ac4288405105641140a4886e9a930e743944d259eb61ed438c871b0a1649a261ac7b51f1930ce415851c97c33ecc7914ad1a25a0852545c1d704252a167d7814094cf1bf438649e78b6e08524e1c71b099646ba4b9c4ef062a44aa467c06d216922a67bf91ac90bb13bc412481989de4b32039c07301fe05023f0c6fd016e43423e6c1491eb602dc0c18181099a429a3e3c11903051e763988f4c8efb13b445490ce8c03136c188458f9d9a109c76941bb867a06ea05cc0b90c02003a2a4c49f1731129625d8ea686b701147f942df85be047c0bc921e86934ac405a42df82f2047c0ce834906b60b7c25290950a921f845fd454986d24adc1ce834d054a1f1a252c35b05be1b3c39e82d70a9243e4276851b1062219c16b858f17ee127c2ed828d094a19245b48bed0b1a0cf404281b9052208522c7d2b70efa2dda2a4d09517de4adc5b742df89da15242c7851b105620b441787b5101620143ce92ff19421aac1bd92bf09421c5c2858507263a361c16f479d8fc22fec1b484a10d9e31041468c33103235a22c7cc7525fe34922a4c4ed0a360b5c41587b5261e140c2a492ff1936176c4e1454989da146c41587b5261e0b5c3678c351886) (q (ReplayFast.packedGroup 6 0x2ebe4298a19142628545c7c4ed18452dee1b78541067246d259dc36d1cb1214e50d8a13142a0dbc4d182f7143a2cec47f87bb10a625a259dc9a30676065c82f893095f31b0409992a894ef047c0cb88fe8c1316fc2aa85df1ed247ca303c6070a4a1822368c5e50da1270e0678de8929f046c18c91b11f5e47124a6c51b098a42e24a5c375233525267cb8b908ee3046c3b847e9862a0c5c53a46e38dc61fa23b8c07509e60c5494b81468ce70a341bc89c32035135618c811b0d5e0de4979430b823243fc18a87708547490c70941838d8216dc19986f880972e3c02592ff16f5012e0258af9167629dc08d894d12922f6c277885d17d20a8c5f2830b25962f4c79683e91056058c0b28f5b171e060c17b80b5062a25cc899814706ba03fc888430b85462f940258af9167629dc5ed885d17d20ddc5c782f701690a8e59d804b06162e3a038c39b1d91012e59d8a770236253c4a58bdb09de13545f28bd31e5a20b4417859f0eea0cfc5d784f70b763de434586a30d4219cc7fa80fb07ca0a8c05a83150096051c036844500e2136439c83a71b4a1ca2151c5bb09ee0cfc5ed8bd31e5a20dc3b2819706de05dc5de809f0942461c14582a301ce3e4e0369124975f2f6c5e98f2d105e1dd459d8a7702362ebc2808fc500ea0c5407d80b500120dbc0bb8bbd21de449a7bccb3b14ee16ec1a382db0d7a2e3c7bc83ab00961ce27bcc0b500123eea26acbd3167629dc5ed91bf175e0c6435784ef0a1e046c25b8f2d20c620ac417806d103e209c3ba84031e6a46c425d84d5171d0c760cb836f0639135659d8a770632046c4178775236203ec41390370b1a3cd4345882b0f821abc367836909aa2fa438e80b500120c7226ac39f248a0d3485882a50602071c26a8445088e3de47a084dd1f261cf433683f5041d3de60c78e23032e195c39e44d5873e135426b8f4103252cee5c78b3b1e662be26c0c19520852f2636282b906192cee5e98bdb1e5a20ac7ad90d316f643fc5f48b8f073a418405a8989015a02dc5e4862920fa1ca23d1c29b1fad19f63c187a286172cec5f4867d016a29dc57c8bdb10ba0c2a59dc67d016a0d841c386cf15f22f6c16f833716760a5c89f467d94ee2be41d580b502320c6c27a86cf17b63cfc33e8be920f243e41bb8b7a86170c2c5bd47718ee23f7a185c36125c60eac004830a8b1f04848b5907480972f6c6c086bd0e5641dc0258f2d17a5012e41b87ed105e1dd46c0872b0d7a44245ed84ef07720a2c7668b7b0236051c03685b7067e439c10a88170d46012c2c78bae9d9b1cac7bc4d81a2122f6c2778be91b022dec08d86b706f23b3428c882b105e20dc3e087750fda0c0c0a383b9038e01b4145902f8b6e0cfc1094ecd97d22f6c8848d8116f6217457c8bdb092a2f248178baf09322ef26c0cbe91b022be43d68b8e9b032f6c277894d129204641bd88610f1a4b349658147076a00a45e98f2d01fa20ac6c08ecd02ca0d74888c04f0901442618a90d316f543f61bc90ff062a406a869d2ff171d060624b818093871ed40a485fd092e270a83ccbaf0232434c7ad8183015a02dc83c8bc8a1bb104c24150d390562f6c7908bbca14f0e3452ec36f14b9418696a8b8e83030dec0c04471824e49020c0c5fd08e202dc0c0489f81924a72407d111089617f440791d3113e033c87e500986460d84804430b87120c8c1b082af06960c2c1e6504d82661b048844fc589e63f127a8c1a9034e083279cc43d09690f561c183d48d7f1afc2d086f88093137479c808500923d42117c22f06a500b6016904c9f7f04441b787f08d370f9c34d4f999f5e44ca2f5c5c90ca217aa2b0c56111113d7e09e802900ed1cfe2bc873e9883166462088448e7f16648fc8f5e8347068c049804f0e7d3d6641c8604839303bc0e44e2b897639226b9c579246135c602090d298833e3c7ac4c299cbe276e72b86d31c5d1b8e35789da8a0734ac1d5850316961b8c63b4025884e0092371ccb718522b0c3718d1e9853458c6148d1f1a2e1d6635783170eb21182371c6e3185235c46208d169ae332dc09b8d7098831b3c1928c409ae32d2c621c19d00ad31066948c41185223846954c419e5a20bc4138d29196e0c6c62086a702664422620c4611a55224e09588928a07140c69582d71a3d204e148824c8f070dec69244718f0e228c3c18813016e17f4238407189ee444a008c0710021123e276848f188247940a48fbe988313b43558507112d30fe27386950d56418261bc195024e03240c54c3186ee314a611c6950ce5305e35e9118980f0db496f4a89815a2a225fbc08700092dde3838466961316ec927449189224372544c39b032525de20e83e7093a36bc5bf8e4092eb1234715485982b22dac21e82fc8fdf01fc0af456587ce216227ec19522e101f6620897724a6159461f84fd062601f461b873d24e20b7c4178b09104e44643f7897492ef159461f84fd06261a9c61b9271105e209c4bac4611861233e41384608acb0cfc27ecb7703722fdc1b4807d04420a44126824f02d202a405382e905c2159415a91e309fa48d4828407da4a6301c03e8975187e1cf44bb8e2f06362a2409388ce92ef494c4ba873d187e30dc938882f104e20b42cf831316ee308c2508e53067a06e425a8c311512381c20e914f01fe1a548668461214e1b641f686ad22b5) (ReplayFast.packedGroup 6 0xd2406583cb0aca13342f98853092a0f1c35e872b0e460dd481188fd0f47462c816909c878f17cc429849508ea23f448689110dfa0f1a266c4cd121a271492b8a4d1d063ffc4f244cd899a1e8c92b89108f47361c1ba87a311ca0ddc49f895b1d9a273249fd04b12ae262c495c295151923964c980b5256e27aa3d1c29b05120a144e6822112ad13362b284950dfa13346c3851d21a20dd41bd882b02921e8c86388e5052a0a14110899912b6432c4c947a38f462682472d0c71256246486580b48f47361c1bd8967175a2752266c4cd11e5159624a80b711fa23cc486904b12221bf41e385f3099b239414a84cc878f112c8ed83c70e2a20ac2628518899b088400b8021003e006c546828511d20dd489788a11efe4272239c8370eca03821e5c3cb0962006c00f80cb10a6125429e85330bce11cc26686bd0aca37ac3d185fb120d1e8e2fd876b91fa176c4864565892a02dc47e8907121a23e46a4828d0be63c7485b44cd8a6614f42f384b10036007c0658853092a1594266873920de37bc05b8906879712c400d801f0196214c24a853d0a7211cc17b862b079602dc47e890712221ee448643cb8a6614f42f384951bd637b493e876b120e291c5038a430dfa23146f790d107962a3403e476b8c660a4c6f044738a6614f42f389a1138a23cc4dc80b70bb637aa1a4c13908e60d24374c39b2562012a266ca4d0e7228645214473938a0d261f083e3099a12c41a48473133213dc2dd843e869314cc29e84cd0bce12c442984950692393493d86e909c21ce472946e986c638d4383905f1ca61ba47284349832e1dac266885313aa27843dc89eb074e0d223b5c5330a7a13342f384b110a612541d5909d105620c43da88670f461dac39c906f148e1bf43d689468ed71af47c892b70be61dac49f47a38aca4adc4964565940e1ce450c8a10899b268c429856511fe12541f083e30a3a20ac41681490f6a202c3d684cd12ba27544f5912f08961bf41e38375016a17cc1108295050a0a0405692830b6e273c27b844503ce0d9c81944cd90a6268c2b2849511fe147441581490f5a20bc3ba87b507c20f8c57c8a130f4613bc266898b02360c547ef814713f601b42db8a8989ee1112266c4950a3a112c41b876510561ed40a483e107c61bf494a83c7123217cc110829507360a140569283260a16dc4b184cd099613dc8e6844500da03941d89064942723fc429812715124a0c509929524ca258a57cca11252a259a509d26513f515964d08993213a20ac41787b5100a26a42718a1312b62be493184f7117a266403a856494274a5447f89cc9347268c3988d8522c244844ad88bd139a1adc8e6837506862f4a4ebc2a10f390f5614d873107a9268e1b28731067646824a3c07d148e1e9c4f048d78bfa1adc38a44739372214c20e84b317ee22f4239882b10a111ce20284950292235c23985fd128e27344c98a1313ad235e3da814909f602b405b88f313462be485589cd12b6235c4c94bf7883a125400b801b026e01d45fb4a13a13a20ac05b886f10ea045c94089cc93af268c479497d86260b6a4a3c5f30bfa284c4e648d786f246ba3d1c8db13ae22d446e882b0f6a4a5209cc13911ae26f44298a37092a251c48487a3015a40544be839b253a064c26e8a49211220ac3da819713c60c1c94a8a4a8f47251c484813910a626f452488d7146e1254844882b0f6a1e8c52590ed148238944f1829b06ca0cdc8c34e25a52a4bfc4be49478272214c4de801f003605e406588d7146e38942f980b702f2251c4f1819d1b0e376c1bb873d0e6e30f44be4e25823202dc24a90031c49251e23a87a3149617f4520838305360a1411089468f474adc4a34139937a214c09c8909016e28dc24a8a2723f620ac7ad90051da21e8c4be837d1312292c96a89e28f4717cc1cc8a4b0bfa0dec52087a313c504e651b89bd0272360452544e1873e4ac209cc9bd2512278c09387111e0e25f409c837909c2466c5244f07a2c626f2764c69514412e8619c8c06918b12345d0448787c2231c46288db1196121c34a83e71e0d3b0606580b71bb5396624984b31ca528ae51586951499384e51286951485376605b8dd89847262c51f88dd142228ac357831909121a5469a43d3832e0f4a5f4c4ed0a3220bc4138be588c224025edc33706de46525e9c19723912ef618d903c975f049c84383a702712ba64828a77803a281250ed1c3205a2ba2215c49323f620bc402882d101613ac202844b07ce10ac56445278a4e299a50dc4e31e9d2866429853d0a7218b42fe862b09623c5250bc0331d8128561c891d094271af4396918293fb02142dd926c93af478428e88c5090a124c83588d49347049c940496989ee2be2498c333209923fe35e872b1ef923263198a66912f0c6c355846090a7214c4eb89fd143a286c44b88c9142a13bc28d882b0f6a4a544b489a3218a24c244bca151436225c50c885313ae440c47f908706ea284c86f8a1c9427214c4eb910311fe0e7c4d14897912e28744fec9a3256e24c244bca1b112e498c4b448979426138c42989d706f2466a429ca1b066e214a296c69509da14b2429ca1510a6286453b89a306ca13b45d780fb02ee27f450b92e1143a1bf4355910509420a849398896942f28544298a1913fa284c34a85410a661a9429e8a170bce127c2ed84b11e21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae03c806a8bff0d948d041998332424219cc3391f7d0f7e0cd8fcc817317fc05c405387be014a291d1f10a451fae08d92fa8c17125c30547e1852a206a3b5c4ef22ed004e0098a1e89cf139c48b44098e621022039c4e900e51da61bd87688e9f08340aa820e8dd3128486a467383360cb41e6462b851a0ee43f58f7f227115960ef83108a73154401a91a88a5b156c89a80f2899b37e475d44c5898a18cc31b8e54898b386c3178e1889670a3c7c3876e8837107420d448f9cba394c3188e5a890f2d3c5ad869516b111be7ec84dd1f211036148880c869318a490f4343874e18a40648e2282e73b2451d41398372436a03dc07b0685047e08f900880f7150409c86cf0a661a9403d840d023e05e4429801f0036032c6ec807b08de006c0bc801f019604e4206811f09da05cc42983e120120d2446c882f0eea121c51488db130a02dc74d84bb1ba9121e09c846f00f610340b9811f20120d2400d8179003e032c429869512d602dc46291b91bb612c43978c2288df05cc03d813910a61b3c2998365002e007c08887fd067202ac942823b069e0dd46c38a7686870d0c206c07b14ee04e21a1c07b02720d0c1e5d10301690d0e09c86cf02e601ec0bc8853003e006c16f80cb016e376c95b873682e70d0c09c807b079604e403d834302e610344ad89cd138a26c486f83750646301c490440d939a46e44d84173868605cc09c88530e5e26c44e289b909da124c28c882f104e103445e846f12b642344d4446f90a604e403d817306861cbc1e5840d117a26c44dc8493138a1b3c2a0853313521a94852869501f60dbc19192850e9e38b40fc8ba6881b1b3c2a08021214e0aec5bd43cb823e26c21a1c99300f6214c4d88d8708ea0dec1bb85f3139a4b0c4ad4173936204e403d82df00f605e4429801f00363b0203dc17300f604e41a1840d144236144b88365070a0eac51d83cb11a2229442983d9069a2814152846f147e1a5418c84f51fd617fc37e84b70d5e1444230891710fa21fc1f683c70d3a102c0d984b9128911be0cb8365070a063c7dd8f40881b01ec51d8139079623444ee831b25fe25c43578a2108c221f43da9295098a28fa1e5c34302e63e5c0ca834282e726c403dc34300f6458409c8173071622f44cc8d85237e256a1e3c6af0236207a1c5c197070a0a5c18ec361253505ce429849502e60e2c1e583c7070a04e427683e10a3220bc4138775063a25ac81b87e5032e06342c691c0863b04e42768519105e1dd41c586950d1613b44c28319028603ec25d831c87970f1c09c88cb0d2a236a1e3c173070a04e44298017032e36141b283c711b6232c45a86af118e12248528d3501f60c4c0bb83cd24ea0d3a1e3cd850272214c1e3896b0d5e0c6424a8d34878f05cc09c8d851e5a20bc4138f3522ae24620b9c139117a27144d48d8511c2256a03dc34302e601ec4d48173132622f409c83c70d2a27121e3c13909da146c417882724061b6c4ad86ab026613c44e6407b868605cc4c9813909da214c0939087032a49044d48375015a0f1c4cc91e1091e20bc4e6882720a6271403d895a878f0d0c27c819502721b3c7e88bae82e705cc1e386e910a604e427683cb11b220ac3da90bb06ea421c95889350a5a02d418d88b287970e6c958892c878f27ac5088853027213b446c882f104e28ac901898b12ae0e5c95841738a8204e436785330d4a13b428d8173105e209c1cf885307c20f8c843834909120f1c26b84dd22323e4439e85f30cae194c564843f090e27bc4b1908d13f10f1e429813909da146c415814902e60e7c84383490912112c2a086cf0a661a9441788270e2214f47ec819302e202b492284e1060e42c413685ef0d4e1cf43169283231a11bc205840d009624d427690cd0d2a0fb436b8599108a3e3c41c92050c0616fc7434349941a259c46388e1140105ce0b98138868724344298905068612541a489110042005c00d801f078e23a409c84ed0a3220bc41383cb224223e21e5c6af062e2f921a4c8f302720d0c1a48021002e006c00f83c711d20f2c1c1829b06720d840cd83cc879723e44868379120a13b48cd43c7869223cc09c8ff90d9e150429986a4869304e447988530042005c00d801f120a22b4486834911d21254276851910561ed4157836925260d3485e8910869313b424a8519105e209c846890086870d0c09c89070d9e14f42a085331202179c3b5890d0d4a49da1a1c853120a241c249813911e61b3c1a1890123f620b440588fd0ed6243439e844b08c642941b2809f01f647a21a1c8f310a62414483849302721b3c45683430e66005c010801f00360e64474890d0d5e0c645f4434390a6241448384930a7a04e447986cf002e008400f8539003617cc315871f11fa243439e83c717d20d9418c834d055e23a209cc349136204e451f839d069226c4958893c82730d2409c89b110a60d0c862893c868724144b887e1147504e61a489b102723ccc468413986860d244d8813914760f2c47f8a3f0f5a25c41bc86b7062a046c94a889d0f8a24f41cd82ff054a40e21e5c34906860eac09c88530a7a14e45198497099a28fc39c862b0bfa0f2c78a897112d212ca266c3491362131695b893c87970c543394343869227740cb8349136204e449e834320bd0f1e24484c5099614648168f9c869304e4429801f0036) (ReplayFast.packedGroup 6 0x3c7e0dc829f041d1b7e35783170dbd37561578dd495c715f40e68ae30c051d3e0dc874e91af17f446b4f11862e215a429c05110a53c2e8a6834e8dc7046c371458f86fa163a783c57d0c09251635189449adf1b046b74a778a9629da694c3e31a51395601581e4949b117452640bb808e426a05cc0bb0171345e05385ec81eb221407a4ad19a2e2b421e3c4f5078d28762758a1c907f15cc41f4df387420a026b5c46b11d1183e0678d6a8b9f42fc72a436786ce3692114c60f0452173a20bc6cb082d34a629985411be530d690082130b5a34a24ebc3e313ad08be1bc86fd186a4a520efcff1257a077c15792bd072a06a4117462b862a0ddc3154ee389423b4a766c0ad01393b267a8861104f24592760c3a913023b9a752c3a32586492c6894e9ba10a3a1e6898d489d07368490c41cf86f2073a1a4c6bd069139561cd8e548c2f185c92b487390e621b272ad2010add1e8e24487a29c731f047d04e258d820ca437b4e2388fa01ea687c5db1a1d09fe0d481ab04fd386e192930c9b7336e41714e1984e23b8a6eac3671ba901262db80489bf30de45fa4df38c223a9403d48838b6a220a207c5b509ee220a091c745107a048c20784d0823b04740074def8d8246da6f6c34709fe2ce228bc3150a2d37ae8628bdc9bc312a47e34dd9890a03926eac1b924b236e681282e087830a441e0481386ce06e411088129b5b42b43244da5873645426b3c25b1d1d345e0d481a70415076e0ed820c8fdf3b9c1d88ec68227044c3f74cdd853e3372670d01d1c3d06461d38191232201ec6704191874e0d2406484dd032134566f88e33097638e20dbcf91073e06da379c6f30a35344e314807b1b4934461d1905c9a1f127c3224d098d164b1a66ec5e50b5a19da2d1c3790ee10a060e98295064a2ad444585a30b5a0acc2a38225050132b6245918a8d8b0d9c92d430d8d8a0c32636d011049d307e72d82491b6108be1178546901f1aac25185db0dfa203a378c6bd0de249525dad2eb09612d0e3968a14865f0cbc9354abb871e4a9242bc4ed10ad280619a86c10de927fe6d6913887930f24718456d80fe082a10cc2192405158e2b1856d0ded275e241807a86db0db44eb48d78926420a167c6bd0e510afe26e84d7067e16dc37b42138426083c16782be8a2f0de427790f2881342c49224381870231b2082c4ef0f4e0c540e7811b113a22843ba8f7f020a051a1c0cd670a2e343c2048d131ace28044ff836507022d0c1c292890f32464c7b8818f1576307c8df8cdd238a20bc413877501ea0fac81b87e502ee1634036804723450e062048d13176a345c68788d72372307c1c08a5c91af2ed46878d671a2e2aec42e8db88813359c2048517995a145c5a188d71f2e2aea46bcd0f1ace145c5a18799183e2ed468b83790d6e473468a44099a1e235c415851b0a3a13ac2428cdd081212ac68848d791ae2aec9448b43176a345c87f8dd5183d235e19d8d67176a345c68784ef1bc220ac3da8dd916861eb45648c1f0e62345468886fd11ae3f0c6844de18a36343a6eccbb51a2e343c6ea885d183d37568048d679ace307c5da8d171a1e376465681971baa2d0a6eccbb51a2e1adc687851706f22d0c1cd90871a2a473455d4dd590ba066c55d4dd3a1a247d405681c704fd37260cd8e3a90af1d4442b90549b73402460f4dad851a3c7a6d3c28d204135be0958335254d145e6b78d0f176a345c1bd885d23721adc55d8d1309f6145c68a8fdb09d633746c38df31a11145e6878bb51a2e43fc41591b91a26217455d83ab1a22145c66e8f2f0e7245525dacc6d256e2ed26b7cc1f1acf31b48628bb4839f1e9c18a81ce827f13bc09f4d619b5a358409e8db885031844140447b87c611ec03d4d4787862c6a694c5a30a8d184630d807b0c2133861f5818e9847126c1f3846697ef1b0418846c7810a16ec10a431da356369a14bc297070e0c72312c6250d8e35225f4c15d024a4a8a57ac4ab15ea3c8a5f2c4ab219e3c8a5e9c4ab0c911a0e3418728975f1abc95d4689856e1a225d6c49f21252e9e093819502b511ce23991fa96f712ec3844af99e420464864494d8dfa0c6c3558695207e11823f5c7b51efe25320a1c7750fd603ec0a147e9a40e2c7a3b7c76f0fd22de23f7c33d0fdd2b3609983a10add2b261c2836186c20f4221dc4f3100a1dd421d842c951b0e7c1a64a778c5e48aa526c55300660fc241fc62f107d28ae51580d701be359a515cd6f01aa374a119c08f0465287e37e90d08b0b2b342c284e309d22b5250cc5791f51284e0d481ab05010af615e8708942313b42718d46938b09ec74049a386ee2fea4c2c379039e44ba4b4c4fd15cd259e93490b8928f0e6c2b74945867e4762426c43721b11dbe18d87e914c518ce31985bf08ba17822acc5591e350bbe177874b8afa1dba30acf1b0f123dec7dc42ed85da1d2c42640418082185249fc5510af21662496c2670905245e32a918e921b4b6c25a48e98afa483c5718604914b229465b48e5894e12ac67048d989ca3fba465c8751055231625184ab19bd22ce4598dc91e12116c78548b391663c4c22c8dce9167115c22e8dcc914b140c694485380560aac91c807684671714119921a8f6f13b43db90fa8dab1a5436a481b8cc23e22406c65b231d1dfe1bd877e8fef00dc3fb452d807214b20a1c4f50285)) (q (ReplayFast.packedGroup 6 0x24407886671d2903c62598d94812336546e28033000e107477c845d149a1fec3af809081b709d477d4091819a02946f4808f1acd01666ca8dc5000e107473780591df2023606d8ef107a6023477a8e550f123dec0668de9101a096c77d92151d1d0236333855d043a3a3c06684b11bd211e41de40599cde1174296402784c237a2003c3ff10920ffc0138ea11b8a101c444808d0c5a0374778865f0c9e3bd477d854f000e1d6c16a8f8b1dea15cc0fe81e71d8e165c74082ef23da0b2c75e4007807e033c6f4911f095e079c0fe846908ee3a0409b80330a9e01246ae8d5f1c76066c0a8819502ae05346fe84df0d4e001c050886d10561ed402c9213108a20a47c788390f661d2c78386072452170c3d3405983420f6c275841f07ce207c02c80eb1fc1001e0678de900920294003808f1ae63a3c13882df0fde2c9a046c8890c5a101c6e280271d420124737855b0c661e243c887931ece3dec41c875d10520374778865f0c9e12bc77a8efb08d215cc9098597083e13ac0678de91aba357c4288e3b105620bc16f808d08aa028490a8e8f04e23b9c30386ab0e26134428680f102cd02360198d5d1abe029404680910a1a170c30246339cde156c0198f1a880f37141ff802710e23bc444484071d4212bc4e182012375101e44488711b8a009c1ff806d0092095477c845d1d422e94275862d1de2154c25780cf10a211a46f4882f08f246ec4028efb0b1a16fc319842f109e101c7ac488990e212d477848719b8a009c06e8ea09097036475044d98b823a3a1ffc0271d423e746e243fb84da37a2013c02709b235c477680271b8a0ffc26c86671de20fec3308ef507a600cc211854f0d7f3db41f844d987fe18b40138dc51df21364778865b1df616fc0fc8e6f0d7e212686c8eec8d7f43ac6e2415382aa054c0bb44d9890a081c33780d104d237a21ffc0271b8a012425a8ef107f62392013cdc509b2009c77c8d950cce12ca013c62d1b2a036c778866b0cb63bec0138469095d009e2df8ef50ae636540138eed07fe39bc6178f590f11009e2b9854b084e009c0da884a87a7023c04583d28afb036c6ca44d99b2a371425a84b381b63bc222dc56711110fee22d84591df235c477643d39ace37a21e1c45b08ba3bc421b8eec877b098477d82331d010cc620e820703da10dc77a8e811de218ec49f42d9938a3bea13ecdfd02d238ea0e8cd950156034c0c1c0971bd101260c192ff03a201240c183d304fa369405a427d87363b9c4978da517ba0de45ba41d1830601246d28fae8093060c02481d083d715fc02d81cc809324bc6c68f69066201241ca8ee7110a09f419a84fb2076498c35f85ab0f3501261988d8d1ed224bc14c85291dce07ac1a28871125201241fd8eed077a0f0c61082d918290f0e87f888d10e20d1449480490d76136426e85b71ea213ec08880f902263b245ca86750ce212bc2e892a114ce28ec01143bd9a7e347a0f5c92f1d8237247bc81210d6e07ac87f8317111a2f642068d510ba2299a198cd8d1ed224bc14c8ea116562d745ad83310e822c1c1e183950fdd0cc63458871090d09f66e4837b1ef107460c18faf256e12cc7508cb91ed23df40e88ee70a523edc19887ef1b91074675081831f5e088474783bd08d23e846f4827d04ee3bec74085c5109215f489e87a510763e2c783921b0c7207427d0cea101ae034c0e84f7d96ae0a345954cb9a2ae3eba443c0df1de112ce7d7822109660d3a294c887199e0df460244b3877a099413392ea83a33bc46ca80850969060e0c181d11efa0e841e98833096614a475083250fdd12ce175862d195e32e42468ef1095e3e8475081d30b723a0477a857909653e8614a80b49efb3e840c181d11f7e34f47738fbb1bd20a647508e3b019e3df27dfc3d318a13eee0c48e3a9f43060c81881d08b2b48ec2ca4df9844602720e8c3bd0306323c1a181d11066314464a8bf5051a3fec6494d3d9bf232521dec4b11de20ef468c848d1a5d0ef62588ef109463e820e8c1971c75060e0e883bd1ed2365c27d8183208a3da20c1c1831a793de668f801d1aa53b06610801d18713726657801d199534f67608d3d16550f0e1988f68877b37240e88d9716360a6c7b58ea107560f0c1de85b721ce3bd43458f79192a31bc5fa8c6121fe205446c8c849ef31b3c316841d0b3a20a43d9828e9a7f34fc1f38cfc9b2f365c58d4dc983a20a240e88d971b92296c5ac8943160e0c6419b8ec69a7b0ea469e8ee69b2f31bc00e8c908de3098c74041d183a237246cb41d1963607446cb8c6f003a323c7bc8ef9192213ec3784f798bb6324a0e8ce3b0d9a3b9c0e88f789f5f17b47a08ef89f4312c468584971de13e7606c8d949f0f2c9c2ed8b3083a30ea412c826704ca097c1758e8f1df637a474081d10ff1365e7b48d970bda38ec1498f799d42323c7bc8f7d82de37127bcc0dd019e03647788de91b2a12d48c7843d1df618dc77a4d979ed23be47a082931d42324c7be8f79191e18fc31e8ef11b2e3bd27bccf7918dd3df65ab85db16893de62ed801d1a953d067a0804a9ed3067471d4f4f957a296c00e8ad49e832f5c2ed8bb68acb313c62a869518ad0f4601d82b087931b2c2b243bfa41a0f421dec3c9077e0ef2656c5fd19590f261e48ee69e6b1bf464f43cf85421cc41e74f2f854249fa61ac1c71869) (q (ReplayFast.packedGroup 6 0x28e4747802d1df6193c2f64093890a174404f82411d1e00b477d864f231e12d46f4841d086e024c7769179214614b43c491fb1ef620b410f880b0b8e118a016c02d1dea154404a841d086e484c77688470f1645e204ac02d1dea18dc2578d7108d23bb479d8d8b22f100b632f8f38804f009c124802d008a07ec2b481e31dea17ac77d80911de218d477d8e81008a3fcc0558e8f012e17146b58de8812309243338d17015500b673780951dea15440488ef11b2a009c0169249088500b621481a108b623143288eed1df615cc2cc88470fe6128401640959036009a048c0270cce3e2202cd1d72385009e02c8026811b193c0ff4059808a092c0e88ea0804f365475088871b2a3a84737802b004e3bd42a88059083a3c6c2a887931052034c13840599cde154475084b50c9e3bec22d8eed222a484c8788846804f39bc75080bb1dda156c32f84b5083a12142e8809f23e6428c296878923f63e3c7bd882d01a6202c6f48463043a113c77d921524360164747400d800e0124006808d03f239bc77c8091012a0244778841d004e3bb42aa8331108e1e2c0d840959de21dcc14f81a0812300ec93a8e8f0aaa17040488ef5012a107421b8eed01e203cc77d87931052029204ac0911dea12d432d8efb0ae600ec93a8e8f03da0a7c74080ab1f52060a048c66b1e710236003800d0092023477c8ea1012a3bc431f803b1fe63a3c2e080db083a080477a854b0122079c74040db812a3bc40d082010ced0256750803b1df247ac77685531fe63a3c06d841d087a025477a8de90c7a3d8439f87a51ef63a0416a87ab24260a3c0fe8efb04f21fba06dc4b5095e08044b7408d9df23a84737800d0092023420e80eb1de218fc0138eed087219dc06d84a11771036e77c8e6f1d42023420e8ef1049e036c080c0d71bd1036e77880271dda10e477a84a1107e036a075c41d0aaa35746af8485086e10f47768ef5007203cc851863d0f1e1e4c27191fb0eda1d4c414882b105e16642ce88270a4a15d42bb85df103e4294230813b01d60402046cef91cde023477881030cee068625088e4820710e47768457094e14b2046cef91cde12d4257846912de18b421c86551dda3bec07985bf0f1220e4783804183ea3a02006c007001a010477c81fb1dea090c022927501563a3c04b85c11bd2078c50c8e808083001c0068ea11b2a01044438ea11b2a023420e917f012b3be477a854b1d4218f40228097015608ec74785c101223a0413d8efb0ce2484c2b984b1108a11a47ac40918af21664414913c811b3a846ca917f237a12d2020cea11b2a3be44438ea11b2a45fc6ca8045012e245c0558efb04763a3c0208f81243501de0978022808307a4740400d9b2a3be400380491cde15540208ea1185e1e4c414800d083a034c6f480771dea18f4909893f05b101de4438c2f01a637a43c48f7b122e3bec03b88411d1d01de61780d31bd21e247c7921b00b309b4740400d9b2a0124003804100b2003412384b4801b01240038e6f1d423be46178059090a1e2441c8f7b1f1e35746af85611dda003429690a308a647ec41584b5095e18b432a84691df6486c3048e8100ee3a3c90a8095100e181a006c0070ac23bb4737802b1df230bc02c87930ea61e3c3b687891ef615540468e8f049e17047b08de9012e02ac25a80430c5a19546fe85e11df60f9c90a800d00ea040a046cea1185e1e247c784b50caa3bec90d8e8100ef034c1fd4059910e3a82020cef91cde15546ca80411de230bc02c87890f2602ec023883910523bd493a8e8f00ee10740528efb101a37a43e586f080ef3bc425a84af0c5a196c2348f3b1df5016677683db1de215546ca802b01e61e243c887930eae20a402c84b5083a428c04680431bfa024477a80a51df6203412e8de900ee3a3a052c62f242102460f782051d023b1c0288f5e811b3bb47788d950aaa03cc3c9882900b212d420e809f24ea02347474077809e068c03b80fd04f9023685191fb106e1d9407987891ef60a2c0468e8104c23d846f4408d8f96038a02cc62d0cd6196c77a8efb084e4842020ce6f00823bb402385551b2a30bc3c98753094212ac93a84d90bc101067378d95084a009e22b852c800f016477680270082001a013c0591dda0fd46e28d95000e212c7378dc5011a3652003c0591dda001c20e8dc51df2024421b843907860fd477a8ef91de218ec6e28e6f014a3a0401382550cee2ee2013c0d1004d029649f91a523cd024677c80591dda371400383f51b2a212c7378d95083a15f477884351dea03346f4880d1df618bc8f74059800e016420e80a50342371475080911df207dc21e8ef50a9e08f4747808f019e37a410e8efb242a1e9416a9212847b15a42e5823d0bdd07de7508dc501ba3bc2048c41d0786154c52681b501ba00cc06788551de2023c6f480911d1d068605281f900b1029602c8dc5000e1074737855b014a3be40d08ea101ba3bc421e8ef503ee1e4c41480cf04e3484c6f48efb043b193c8c741a19b8a001c02c80a51df20f4c737855b083a00cc22c8ef10cce48dc74780f11df617140b3d1f701e503c640682631bd23a043e5878901e500ce01986be814b00cc20e83c3149a06d43fd88550ebe0294047808b1d1e37a40488ef101ba096c7504091887a09d477a8a771df501666e280591f3a3a8202ccdc500b2) (ReplayFast.packedGroup 6 0x1c4e16f8f4d0d7d190e58d8a53163e2c8c3218b188de32a8453d8ee315251b1e8ab8b208d7f2a7416f8a52820f041c5ad469b825a31c2346d1571531177e25085de8cd746e403e466189d2130232dcb5b1a3a00746a8465594c20b7c5704651958a2b7a325d1c505be20bc4678b048c871aac27786fd20561a5431f84e706ae3fac69a85bf08ae154c87087dc8c7f1aac37e8695111e118231bc12106fa3ed47e4463589de0464319c77b2359183e2778119150a46b2303c7330c0d182624f8f1d1759181e58f8b2315ce1f5c86f432386460b922fcc0b124f117be34586f28bd7146c4158b1f21fe2fe22f0cb79104a2f9a0b5c25504a2070c0b545df89562d1a2e3c97f0a35170e34587070c861bda1b1c38306c517060dc859685370a844694289853602c4398828908763dac1ba83e912ce2ff22cbc0b105d221ec127457d8e6649aa2bac72f1429158635d81b908ed14b60588c6c80d7031c035403f81623ef201ec03f007a0ba2293c1ad034e0b62292c3ed0d2e3fd2291c69921e9106635182e880d710640354513835a069c171436386c64742286c06d15e913c60dc82e689cb43ec89b85f90bea1a4c346883c89b30cfc8af44b39a92097492244af87d6492c6f9430d85660c3223cc68b05d111be34580fb05d108ee237823b24890dce4178827063240dc2c6837281b72a1c06d410586f2041223bc0b11d2d116e05892a288b30d1436341fd863207f2224c0b108910f0605883c0887702c43ce440781623662173c0b105cd0b9605882e485d302c417442e381620b8a170c0b105c10fae2a28d28876f02c43f84373816245121b7c2991d91050e058814284e709cc5f44139816204e21b4c37323010bb64eb852285b302c46dc42d1875a0bb2163c0b1134903d61b480f484fb02c480842478d1244b437b41dd819201ec1f54171815a235c63f41038c8e19142c685d1042a250412a4101887620ba075c37b02e102c605880eb080d03c68818c9e81d70da4081836906e60d540ee80f104fa1d1c345837b21be04040758b8d09f62e1c3dd82c716d1077608086fd01e203ac1aa81dd06de091c62a856505a1091e37e8355189e138c3dd86f317d61a2c16c41dd86de2c42080c369048e03c413e91030202091c960837306aa03c413e87470d161bf43bc81dd16d109f61b98ae681e30da40784103820609f2078c10304fa0da4078837309fa421c1ba90df171903c612383b706e61bf41aa85850de611640788b8c88b32a5c34a8a9c876f0dcc37e835525821de44988b6885b313ec163c5b71c4907760758299064a1b040ee42c58e624862117c88d0fd622520eec1d30b6e459c15f82c5061d03ae075840682e31dfc1db40eb81620da41b98b8b01d60774081837306d20dbc39c8171016a08bc88e8ae722062e32117c32706aa280434582c70e860dd46f7417186de0da41b986fd06aa02d4532817106f62b9c4988bbd1719077612380eb03ba0d541b98369045e2da2075c10301d505c6277851b230a3e3441687b50d3a232438c41038206101a005c33f0d46002a081c1031b3e05c4081824706d20dcc1aa8ae717162e1c271828d230a0ddc5b4845b0b6211620b8c10311fe091c081837306d213f416c817120a50b665c5835516d240f418a8a6482070b640814123907a1ae4091446b8dca4172234c6bd1d0e1a8474d44598652116222dc3250d9213c41d1888b09ae0b1c37b44599d4a11563509106889f075c8144429928a3a1a212c72b24310b6616c840701620e9c84391c5105e209c1b98369170e2994846915d16d1107e34a8af085b3091c203910305b1101e1b9836917110ffe25384a119450ff630c8a1287f70e9c31480c91f650cc66de83311d6d0f4e1ce91b287a3139434d43c386f201f21dec60f1ac90d4e6ce8d6508ba36a2198c45d1d510bbe6fa8e2b1cbd0b661b9836915cd08164c0820484fb0dcc5c842718a4e4a52123c36f0f61081662c8769040908ee13a818e843b1abc2304205a43a2bfa0ffc399202a17cc86141fd8d5e416a0fbc335208d07a634a838083c72b9c02b8b8c83bb0dcc1b48b8a83a3176c53341cd89ca3f3a0d1c4970f99060e1ce835281630dcc0254011816200420abc5130d6e427c94a410386d204061b98b8c81d70dcc07540f1929a2e1a075c3691721036e55483191809032e3f88da0814b0f8c711409b832e05da04ac4a31a3d018e20e84b480bf017c031409389522312048c157029a137a046c37d163901de85f819280d30f4410a406586663d4a024c09b019601a403280ca80833dec89d402d83ba01da013c1551c6d003620e83fc800f0124003800d005a0924013803b0156023477a809724ea3a3c02080910ca23e22048cef11bd23bec31a846b0b8a23a40f68e80811b198468b4041805a009c01d8090805b009c016824b04023bd40f38e811d4200ec7f980ab1d1e025c68b8de90c5a47f43cf883b0082035c778404184023bd42b491eb011a3bb477d854f1e761cfc23491fe805b009c0168ef11d4200ec02080ab012e0402020c027005a3bc473780411dea025420e809324923bb2000c5510af224fc42288471f1e1e2c0e680011e3502566b88eed0846024a020c2411d1e10e477680411df6192c0d0841d08723bb4049c4a10a5901068bc87891f1e3dec89d8040805b39bc750803b0126)))) (q (q (ReplayFast.packedGroup 6 0x4ee009813b1b0a1b3c8628d968277040c0cd813b05be455c36780131b0a0eac58a86070c5a13b428d882b0f6a2c8c87d90df0d561bf447888ef105e209c416869d0b3e3dfc3678b190c861a542928b8f20561c2436b82d106ae175c2b98681208104ee36780131b0a04ec95b8d968277004c1b881cb256e040c16f80131b0a0eac276851b105a1a742ef880b0d9e2c5434d813b0bb605a43af41cb866e0a6a09dc4ed0206146c416859f05be066c36780131b0a0cdc35f8b190d2a19840dc8b3b01f609f2081c01306e21d1a009c13b0026040c8ab8bfa8207004c081915717e9040e009810306e20cdc0e5822709de146c417880505121cc41e7836306ea3f6c35384cb102e13bc9458bed094e2fbc21683e717e50a26113828922ae2bf2144c07d09de146c416869d0dfa1b3c19b83ab22ae2fbc2ed81d10e120d5c34587d90ac21f3c18f8347251618d2113d15714f625644ad88028397004c0e5915717f9023607f80fd0e89004e009808d22ae324a046c13b02060dc419b808d079e1cc41508337058a16dc0dc86a106de3d44106867104ee075c2f189d71d050236081808d0026072c19b829d0dfa089c5ab8b4f168a176c8ab8d47225e226c2cf869d0e121a2c0dc82e908ee03ec35d8dec844f1bf41b883ab044e0df437e86b702363cf487f90d1135e26ac6478c6f05123212113c293044d0a7600981cb22ae3252144c809111a14240b181650166128c2ed837303a1089e1c1822123120a946e9408d8276004c0818371066e02343988f2f03360d8c54c408d8026040c0468903120a200c52d408d8206072c009808d044e066c34642278dfa0cdc82f8fc911361a7454c833702220ce48b688030a8228cc50282bb0bb62204172408d95b228fc51e8802802704ec00982890d8d004e1448103002604ec37e86b706e20cdc11384ef06da47341ba851b105a167c34e92b1011a2c640dc8b150bb60ef43848b130d1615841a34227a2ae294c19c88f31005004e09d81030512072c591890f1222200c5aa84e306e20cdc28d882d053a06e42cf82d9056a2d2c1de8b410b76498400980830046029c113436d866e252c1e7428983960efc144915710ba3282144c3bf0396040c8ab84ef05260cdc42e91ad191a20ac4168f5b0f6a167c34e81b905b20f7c1b68289058a16dc28582cd041a09ac2cb43df837246b4416869d0b3e202c42e89c9191a27341498371066e326c63b84ab0bb60ef463485bb24c2083403681d70c1e03ec174868b1b421c24112850720650efe081915703961bc40cd872f07be1ff48b7833922da2e840538129004601ec8be84851da627321dec8d908de24921b9c45f06ae0fbc24041cb82060dc43a941458942129c607414398560ef406980d91b55040e2968585020605140a18d3b096e04ec61c8d511aa61bf45ac90d11f9e324405680b708060d8c69892db0e65050e0a1813b86e20cdc09d41438206050c0e58b0682870514081852d066e3d3c0a18d5516b60df43ad4143820605142968f4f077e0c6419b83731a8e050c3c08c9486e70dc41c19189054a18dc3a141458206051495b8c90828b040c0a292b717e905160818145256e324a0a2c14502064adc18c86af066e32148a0837311610efe18c86af02360cdc243900d21ee0dce07d806d06e50516081852d256e2a62081c33702060dc409dc293230d040e09d8103066e14b42c28145097217ac206881303720efa25ccb6503721c4c2068813077f05a413e414586e20cdc14983cd07061cfa09dc1030276065c1b8833715760cdc399919c8277040c287852d0b0a0eac2ba814505be0efc5878b0d160a23ac47386ab1fb61bf428d864b096e2e3c8668695205620ac416813b05a21ed440f869d097243ec38483570af6154c2df9040877f146c41788270eea17e20a2c1030aea14b42c28371066e0514328873305420f341ba83bf188e1df458643bf86ea437c1c18bfc828b0cdc1df8375028605122bac52d066e15d452882df20be29ea2bac1030a5a16141b883370aea146c416869d0e960efc16f865514b21bf41498b8f14a603ec11085c0877f0cdc1df474b86ea437c1c18aa08ca30cdc8ce45758ca2297a081c103032e1d2a081c1030aea4adc64e45758a5a040c2c2851b105a1a742cf880b06e20cdc3a58575066e4adc6448c9718e606e425585db05b21d7c0b491cf1b062cea3afc1b9066e0ba413e868b16764c04384437382724982081c52d0b0a0cdc3a582df02062c3452f8b531e5a0a741b941038e960b7c296858506e20cdc28d882d105e202c34e88270eea040c2fc875f0aea01f23afc5f9160a2e3c07d8695066e12ac0dc827d1676027c8868b028bf340dc53487e482071d2c29685850a3620c443388370eca20bc413882d0d3a202c16f8371066e0eac5288a590d5e2e3c34a80fb0dae163414e81b9041a09f459d824f013e09ac52b928d094204b42ed8b99020514b6149811103360cdc29685f8857b176c15e91c28ebb0e4c843475b82861e02296c1b90a5a04e496846538cd2194c23d463d87120a02081cf830dae1c2431e810281ef0ba407b82e286e71abc41788df06e51d5e24184db032513462bd84d086c70cdc1b14753866e2d0a3a5c3370722301a3a3c33721310efe1df83cc8e873de45ae473f9912327c27185ea8e5f0dc4054810f23d1) (ReplayFast.packedGroup 6 0x16c2bf80fd01fe05943a6920880e302d43d68c1716ea2f7418a8379067e01c2123c33f01623e8c0658246863f0cfc18f432b8dfa012a191c2f706761cb4058811103363f7427d83d703f209ca18fc3ab02f20c7c5c4929316ea0ddc0ce8986863f1af449c84fb128a11a45c4431195e600745db40459712011401d810506222f7418f8bb686232edc088832315e600745ec834109f60b84174931b054a1a2c1888b74864704440ca84fd035e05645ec8375062630fc025431f863e3604579431f822202c449e801d17b20d04312839d05d2452c0654311809643fc8fa86fd111a071c384856d05323d02176ca39069d0b5615780b1072e0d32168d2ff17110b1619f86bd08d2352430f8531037e2b42123c33f048d0a6e34587071b590a3e277919b02360c5428b9075028e0d742fb921a820301d442884a70201047e11685ce820b2f345c3810525fe2dca082c11f15e204140ca8a6f09de0a3c05a8b8702360c5414d8bd50d6e0de428b83550a3638e4415429b970e047c578839f051e02d4082819514de0c5408d84ef126a146c415882f0f821dd40a3806d01622a3415282b7053623fc5e886af06020a868a5829918690a6e5c3811f15e202c454682b7248a42c4082819514de0a3c05a8315023614045d489330e7a1af427b8428820b02c45c3811f15e21e645b9828f016a3e5c1cd8a6f04762f5402586fd02090a3e5c3811f07162bc208fc11f17aa0a3c5b98293a1fe20ac4368380851f4bfc5c3411f823e2f4414786e701690a3e5c3811f17a20a3c5b986bd12660a6c5e78293062a29bc14ec4fb128a11a214dc11f17a224d449992570e5618343098e82852702c408f8bd1051e2dcc1bb81210d7a0e746a48f63069a17cc5e082a5092614744158f5b0f82052484582ff0a1211b2147d293170d047e08f83cb05be0a5c5c3411f89da2f54355811f05133f6c025411f97aa46e45b98b8706f6047c05a422f87060a8a113ceb51d723c5c3208f1483972c9c16f8cb283670e245ed417b86564652081c6fd0de5024e37e822f0e1102362d38a8a809306840494013802601240818d85011a0cdc1b88389079e431458f408d802602341b8833705260e2484c817b0a6614f42f3816f167505ee360813b02f604d411183c0826b492c09a408d80260dc419b857d0206004c6c28049256e2c7a024c01306e20cdc046813700921b041c4832f03661e8455a81cb0dca00f2049c09319ee127468c41cb9afa1e820d9c013009205f62dd8ab482f707047ab824d04aa1a8c11285e68277492c05480a7027600b4188413b81524aaa083c0a71bf10126024810300264314648408d8092004c1b88293071219cc34640498206004c19b8049011a041c8ab8c751e4220b42cf8c8b03722ad41de85bb18cd041e8628c9c811b01240098371066e455c0838a9e80931454081801305d60eac0e591570512046427791ad105620b44178f5b0f6a202c34e8293071210ec09d86fd044e26cc4db8c71190e128425b828f0092299c38483570d321a443ec808d107a05f4226816302ca118c22f80a309761d14037860e80931454144811909de46b4417882b0f6a04ec009838903960a4c21d9157044e321c25b828f1b0a31c425089b7136620b434e859f1eb604bc0818371066e0eac2ee85d702f605f40b1816503661a2c38386911eae20f4024428f8d6a134488b40499372492c36087a50f5e48b414787bd096231f4745886f009213dc631428f851e377a0d9c4a1036617a47fa835701fe11743ec874500de11ca0bdc4a1137226dc4d986fd066e0e249258293235a20ac3da882d09de04bc28a82eb075602b405b808d18fa1f641ab86f30d163d5c17685f30c42189c38c829d02f603ec29584532181089e144813b0dfa0cdc00983892496072c149843b235a20c4433882d0d3a20ac0a48f5b22ae04bc36081030956182c14d89a9070231e42ed822703a104d60168134853712ac37e8389052646b44188867105a1a74405882b0f6a3d6c2778119025e0bac19b83ab0a460a6c2ed81d10e120d5c34587d91eae0b543e782a102fa142418f845f09762062150c5db0dfa02b417685f30e321c5485b860902f61ad48e58c230b350a6e8d6882b02923d6c30586fd066e0e24925882d0d3a04bc17583ab133e26844cd8c6b0536299c38483570d161f647ab8f670f9e02343de85f1063e06e46ee429b93420cdc925812f0ba22cec7c2923282770cdc009838903960a4c21d82890276455c08182eb07560a6a14ec33705d20c8c0e19072811b02bc05987cf011a0c7c40c429ba35a20b44058c8d1396271c63b8c9b0942176c14d850b0f1a2e6457c837f0142028c05980cd0fc61d1407e860e853746b4416869d0e1a1c241ab87d90faa3d9c3e787df0be20dfc18f81b91ccd0a2609d81cb22ae004c09786c106e20cdc1498389087619cc92591c70a3a20ac41688311eb6052434e886715421bf454d88bd1526182c2ed81d1152a089e384868b1eae1ef497585f30b86134c93341cb8276004c1b88337071249ac9258733156a194c31e413b86e21d4c009929306e2072c0818c970026040c09d91ad105e1dd4113882d0d3a202c27781190956176c3d090af0ebd089e9498c728277004c1c6810314ba4a4c54e410783364262081c0131b0a04ec083813b0026361408182df1c51)) (q (ReplayFast.packedGroup 6 0x2c40ef8071016a0dec01f84e30a3620ac3da87170d4e067c345835f0a120474412803d0e220a845b782b707ea0ba215bc177013e012c345803f09c6146c416880b05de345439c8707210211941f38b6c854300fc27188250d16047428d882d0b3e03ec08884bf14c60f94307806d216a01d45b641df833e1a2c03880b506f600fc271851b10561ed438b86a7023a19f42f98875015a275c0ef41e38162224420382571ec9077e19482af05c60e540ef8fcb0ac5067e03880b506f600fc271851b10561ed438b86b10d6a132c1af816302ca20bc402882d0d3a167c43a88250cfa00f47fb84bd01f600dc025870b0e120d540bb804f033e069448982af06a20d6c701404f8b7e154c1ed84e3001e02e4400804f10b61814318862f036610bc4b6411d807e138c03880b506f600f4388811d0e6e015c71f83950bc1047601f84e300e202d428d882d0b3e078c34584bd07b63fdc01b882f104e20ac43a87b51eb619f41bd891b171a1aac87486d70a161c14381854f0ae602bc059811d02fd078e03880b502f200f40f1803f09c601c405a88250e220a8415b8a631e7e178215bc071016a0dec01e87110e6e2042150c03f00e202d401e84e30e22015c02285e0837f0e541e4879a807b00fc0df803d05420adc16f804582563fe41938111171a13ec0228922856f06fc01e81951ff22b9a150c03f009600f40df812b032a138c28d882d0b3e1a2c7fb80fb05422b9c15783271f6e2bdc16390df06ea2f22150c03f09c6146c416859f097a1bf434e87090aa60f6c7fb803700e202d40df882b06f619f443a92911fb616fc05780b302c61ad4358800f25fe246a0dfc03d032a00fc271851b10561ed403880b5010606fc02586fd225e1c645728b6d0be621d476880ad21ba2dc20dfc03d00e202d40ca803f09c6146c41587b5054206fc57242a1807e129c01e8071016a065404184e30a3620bc402882d101620ac412887516de0f9c02592911fb614242658da281070dec1bc8ae4807b00f4041828f94c601c405a803f09c6146c41587b5037f4a540254083807a00fc03880b5042206745b484e30a3620dc3b2882f0eea20ac3da81490202020c5b680751f8a04fc08b84cf0736064c05680c918662dc41d884910a0e1c5a041c03f007a01c405a821116d206740b6803f00e202d410884e30a36020c5bc86ab051e0dd41764083807e138c28d882d0b3e040425f83e500e202d42f4868b0422246448a833f216a0b941a38083056a13744a34101816200fc03880b50422246448a871101f6040435386ab16f20cfc0df8b6d068e13dc2dd86a10d461be439c839b2296184415041bf8202132c01f8071016a0844271851b105e201403a84a7085a0f9c5b7410181f600fc03880b50422138c28d828f06ea0bb45b6807502020cfc0df8a1b16dd06fe058914b01f6246448a803f0d1612ec17482e50b2606f40df82b7056a2dc42a381dd0c4e1d5a080c03f09c6146c417882716f21dbc36d84bb02010bb648c8915105e209c41587b500e202d41768b79112e012a176c0b122960cfc02591170be60a84168c1bf08310a862dd84f7048e3e8c227428f807e138c144421189c6146c417877510561ed43e083790d6e0a3c38d403d80e20674150803f09c6146c417882700e202d4097893114ca248448e8b8d0d564aec36d858d0d160c9409983a10ade074c0de803d04210af601f82f10bd10a8603882d5033901c61d5924d00e106ce27182bc80e302c403881b3007e138c5b48ed9071e209457341cd873603d20e2cf6316e1047e8008b84813702c40bb404585d20804712403f971200fc538809b07060d943fe804505d9026e197803f14e2044405881c502ee026c05a8af300962edc08f8bd905a22f0c0e68bd7054217cc97580ad13121e1c45192951e6e2f72168c37702420414088848d20b21f342618405102a2eac0dd814b8b76052a150c0b5051a026c5798377176e047c5ec90b710c634943908bdc839b041425b8939127a21a45ee86fd21a202b430d8ca909062eac20181cc838b00fc538811f17b204140888341176e13ec04f816f008a45bc5cb8b6b0fa6136c0368945253e3dbc5d583e707a225dc724890d1785047e188809b807e3ccc538403f807e026c579403f807e0b545ba403f854200fc5ec409b826e0b4405a800900e30e0c5ed403f826e02c449e803f016a002419d838501ea063c564809b0fa61cc401d8f410b5100fe08284e90236012c18a803f17ae23fc5ee92950dfa0de435b889d039e1dd43e2828b028e0c0c03681c7205d00fe18a811b009618b403886bd007e3e445d585f31fbe0a343bb8867216e2eda038c3ab0e7201c201fc62d016224e449e839f069e1af47c885cd073e00fc3128469023e36842d781c507ee17b42b842a1863e2dd4025810502361abc05883190d9e04dc34a88b108c2139c036807510fa0f945d587c10f6a0a8405a8009070a0cdc7b88e2d23463d541a642a1816224f41d5929517ba0e7c546834f054a0adc858830105421cf218fc2d517110b465c482d116ea05e41d5831f00950b46949817907562f74168804a863f2bcc05a831f18862f6218fcaf3016a29c418a82d1063e2f7219cc33f0b624592168c0b515e629c449b893b05a22dd402d8104865f4bfc5ba405b8dfa13a425b83150b1e055c33f816121a2) (q (ReplayFast.packedGroup 6 0x1c601f803d15f60414271882d0b3e202c4158f5b001229e416f819b177e2f9c05a84fb00e22df479889890a1202b48a3809d0202052c5d8410189ba0d042cf88d90d161bd415f8738813b01ac07c8111007a254c4ab803f0376044c5d8802307ce08b4208809c80e30d0427d803f09c6044409582af26361b0416c81e7061d002600492ff00e1020e1ca840680e301c405a80090106250c5c58d8515ce00fc277851b10561b2408084ab171a1cb41e2811e820300fc0048071016a020c1c682df02f5020e01e8b9080e301c408e803f09de2184965800901060ee4189803d17220e8c0808f9e823b002401f803d06ea01c45c886c90e5217cc31484751709040608c84d703a600f45c886c91242247419283090566040418d8b8d128a405a080c03f09de0c940e98921123a00f45c88fdf028e2e0403685b3202d01c60388ae6810700f45c8828d187a2e2a038c009007a45745c84011807e3cb40824009801202d40418071002204041bb8ae6820300240418071002202d45738315023600fc27792cb10c2051c1dc80b981a6037c9284011802200240388083016a0e741a682a502021a9c35e804b062a046c01f84ef0a3620ac3e082ff06ee02e457b410180220e741a7803f001204dc038819d016a020c18a811b09de1c8c394826f04ba2244183851b0dda20bc3ba9133028e03ec036817706b6083a07acf991e5901c60088071248a42c41d3888522960d0c03d8009016a020c18a811b007e13bc28d882f0eea051c03680f50e7a0c1c30c8fe7036e09b42d68299042503d6041811b007e13bc00480b5062a146c4178775028e01c400883a7110a0d0c03d86bd096601b4162407180220e9c00480b501060c5408d803f009601c42808b8101ea2e3435e84f7067e0d1c4a286a11a261ca207ac03f017323840824083809600445b48009016a00fc0418ae522062de435e85fb0389020e01f84ef0a3620c4433801116d2002405a80830d7a23fc7c8807d03aa17cc6878b6e810700240088b69007e02d409b876f16f213bc28d882f104e0c1c3538461020901c60d681ab06a22472008c009007a2df401e807117ce02d418a811b007e14045d88bbf09421dac8328083007e00f45df85bb1e4220b42cf882b029201b407d84f7023625544a8895709de143c19f8105096e03f405c8445221e42cc201841301961a2c40f8bcb0b7a12f435986b90f860fb400840b987ea48bc1744083807a02d418a803f023614045d8807117ce2efc2dd8f21105a167c415814909424194036876b01f613dc2778105067e020c05c844507ca0fd423c84bc817300fc01e8bbf1e4220ac0a4806d0806104c7ba8bcb09621f0c33680cd01a63582041c5bb00da00fc25084f7007a36fc58486fb019a100c28f8bca80a7014c7934071820a020c01f4009801201c401f8b69020a020e470804a801301c40048b8d007a2e4439683911b1d00261d58137001101c61d581370012020c038804a8107020c01f803d0172255c5f38afb06760e142ff818f01ea0f3439880ad02ee0a2c5f1809f17c902e617b838704762bda041c3ab026e002401f84ef0096146c416869d101601c404180fb02ee041404f810105ee2bbc5dd8bdf093e176c05c4101820a00f45f38bbf06760f5401f803d17c644c424f80b988ce2e645bd4083809601c401f84ef0a3620bc3ba803d204e183c189829717ce0414036803f09de146c416859f007a12fc2f483e50d1642d403a8bb080e300fc038807381f62e3c0824071807e13bc28d882d101600f40bb8105013e238434a8b6f16fa2bbc03e8f4b0a9206ca027c77f06f60ed201ec105007a01cc027879900e202d401f80b90106084448c81cc810700f4039804f0f32020c14740b9807a02c40bb809f00e6012c0278799010601c405a803f09c61c4428d882b105a20bc3da859f104e4a545318b6f112e2de405c84f7020237d46f885e9097e1ce438383e522f6220c5b8410180e600f40258071016a00fc271851b10561ed494a804f0f32020c0808a6281732dbc01f84e30a3620b44058b6d255a0f9c50d849916ee38ca027c08300e6013c01e8071016a00fc5278f2d042220bc57288270096225c57b8329072a078a041c04b0172013c01e8071016a047457b8d6d010602e4027811d15ee00f401f84e31ada466c572411d8172013c01e803f0d2a2bb450d92b315d502e6039803d1f2d01ce027803d00e202d401f8ae7017201cc5c686ab009e2b9c01e803f09c606bc1ba828880e700fc027803d00e202d45738073017329941088fd116d101ce4b4804f83be01c405a837b007e138c28d882b0f6a05fc38b86b10d6a132c1af816302ca067c48f891b104a2da408e8875015a20bc402882d0d3a167c33e85f3007a012c05883291ada29940398259170a02e434c84bd009e1c2212cc03f09c6146c417880520162e045c192ad093224941f38e27027a10b2039c03f09c601c405a851b10561ed41bd817f099220940cf8b69023a20bc3ba807301fe0af45c041df80e202d41bd803f09c6146c41587b502fe1c5c35886b5033e247c48d882516d20474416869d10ea19f401e8711171617d402580b10e72148c71f884306521ea4717915907660964707417f823a00fc03880b509c6067c28d882b1eb60dec01e850b0f1a05fc532811722dd067e195811d067e) (ReplayFast.packedGroup 6 0x20bc4139203020a286c4d4839912d504164cc839912c5016602c8d0e81cb1a5448040a581623bf2019c03307d628140088a3702e628ec00985410a661a9429e8a330bce1cf47d6408b8022384c520403d813e02aa019c01115d228da008c08b002201ec0198617147d00ce019808b0026004407289f3007a005c00d808713ba01d41f58905033a0dec1858d7512e20e544d8408b80220fac00880e50026022c4e7803300ea00f400b801b010e0f840ce925f1aed022e0458013007a005c00d801101ca021c01980a5020a0fac0ce8f2911f5041601984ef0116146c05288370eca00440728013007a0fac03d83e325b602b400b801b010e0f840ce88fb00ea129c7e980e11aee23f4331845d1af5022e009808b00220394019807b07c627ec4f58075094e477c41588371eb61d9408292db015a30cc1f589110c6a0ec43e341058026022c00880e513f600cc01e80170036021c79483eb0339039603d83e1081d0296277837b11521e3445087190be611ec4eb8485015a232c28c4033807a00cc4568013118601ec00888d101162374463886d105621d430d80ad13ad022e03d8617002100ce1f580118066004401e801311aa01ec46d808b06922372045c8c311a212ac28e882b0f6a01ec94a8833116900ce008803d0026002446d88d5118e176c299853d0bce067472d836b117900460088a25002228cc00989e100f600cc03e8211148e1c844dc403380224bfc4dc4011802214cc29e85e6802300442a0814b09d21d44416859f0012004c0108033051a275419f81b9081a0ef416c89cf02fa0aea019c011029613a43a888370eca20b42cf84ab001205dc0bd85f30b8e152c08280e701ca02b404580a5096a10740cb803302fd065e22e817f9fea430434580fb09b1041600884ab029613a40bd85f30b8e16340bb810507c201b403a912513da176c4fc417b802204141f0847b13ae12d40568af500da16ec89241778022052c27487511062219c25583e117a619142c685f308f6275c88d80ad0a19004600989dd051a28ec4d892ff12e2004405a8a3e829728841c08a2909de1d444188867106e1d94255810500260f842ed89d9051a2f4c322858d0be6275c05680e51f26052a082c03d002e006c27b808707c204145198a2513ea129c03a91011eba281a082c013007a04140ce80170042151488081dd0149052e4f78a2100ea2bd405684b50149041601e8017003613dc04381051e5227cc255811f896a394a082c03d001213dc37586ef002e06e414882b0816b1bf40e74073816201ca009c01300110116132892c807b011401e80ab816249ba008c5330a821514008409da56e0022022c009013a0294022847a813b002404e80ab13fa12d2055c29f016200f40dc8254813b00f429e85330bce193c32f866713ae0f04136874e80e70944004407187521ce41028e3e807b012c00f80170156004c93185450a6600f44ee88f912ba276445789eb08d2264a01ec04b007a275c056847b090a007c00b80ab24c601c495b8073120a25c451f8a1f147501ce28e882b1eb61ed403988751312262a039c0170042007c00d88ed12164a544884071803e005c055926300420d0408881b908b5012e00b80210a8a0774238403d803e005c055803d008b09a413a807b0c3602c429e85330372179c127403d814a04441a0807b0c52186c00f80170156004c25a816f0e72216200cc253001302c400440118d7a3a1a004c009007a004400c8a79032a252200cc01122e60064022403f89da378a00cc0090096006405a8011007e0a345398343187a23fc5368a630ede29d424a86af1a6a1a5408240458012012c00c80b5002200fc08284e31e5a20bc413804514ea1a549018a652032298a022c03f020a3cb441888670012012c00886bd14ca0e7c47f872914e617cc6878a6a80330044004803d0032066453c40198022065c004875d072608ec5324011801200fc008809d00e61b241cc85f3023e0064025814b08ea01c4022803e8297429c5274019813a004403986c900320c1a08fc09d002201cc1cc85f30d92006401f8af708ea3d8c5e3407380e6006401f811f16f2004404e814b016a0ddc6c38bc702422eec436882b1eb61f044c480ad073a0c1c1e98629069a1a9c39e82a50532448c182414b80124b5453a407380e6047e008809d003200245278af715ca4b5405a804b007e13b48e2841f043102765738019171a01ce01f82df0022440c05a839117b501160398fc0803300440048019008a0274532810500961af427d834115ce047c8228b8a823f00fc796883110ce20b42cf882b1eb6138c14684ab16d2246c48f83771e6226244ff816502c602cc14d85e90dba12f204ec011008a1af40049243013a0a74527411d88d20406351856305d1027601f81051e5a20c4433804b0d7a17ec8258d491ec617cc5d98bc5051a343a038cf6314d901160048011016a0bdc1918a6480330024008803f020a138c1948f2d105a167c29392930d9e299449080450d461a8480b4011802200f45c8803d001229e40888afb12ae00fc07c810500e205dc0258bbf003202745f3910321ca02d45d88fdd010208ba04ec03f007a002453c8071177e128408881770032027c07c88370eca254c4ab916f172e13ec26d806d0076038407387d30546451c145848304f2189c3108339048d))))) (q (q (q (ReplayFast.packedGroup 6 0xeae25880e51ca50e6608883b68727069c0d5803287230cfc19b41e783ce4be4011437d8d6e0c6434a863f09ce115c1be438f833a35fa1c6c72b0e4d0e2e1948bf687130b7c598438783ce11fa1c2c39d069d0b9e088931a81a3376c0688db0835b06b417343838ae6125425385950c090dfe25080e70ec620c4436437d8d5634d21b9c7e918a90dc612e801886df0a3416241598b9a17240194043864e025c021815906db0174011436b862e30fa1b4c1b9077901e603c802286cf47741ae4365814e008a1b1c6cb0c02162a1b0d191018a063a024c48501ca3d14024435f822209f2021c03b008605621aac48920d10d361d68ea286930de491f434789de3e648d6433b862a3f9219ccf950ecd0c7e2ed85bf0bba4b1430242d18a860c7a0fec9a31641076e28981fc8353169c0ed40678352019a114c2530451041e19f82d08183030408342b9872a22141a6914b0572060a158c1ad0d0a060a139c3250561077e44281de834b02c413940cb8162032a016c1a90059055e1fc83f516fe093a02dc4e902ae0c5431b83dd034a016a0abc1610a0a055a19bc1b905d105ae0db825102d50cb61968246865f1b8c1dc432d8cca0062173c5430d4a0b9a195c49d07ce2ddc46c43239456385c6eb80d31af10c7e0c686888623045408680228037043408a801a80cf025c0338022861f13b4369928f2385002615780088617315462882df162105de360817683b70ccc0ed43098942128c0354307992e319484b8c7e82f705ec394410389da040a182c02b05550bde32491d70a310bc62c08ff485df02c476f42ed816238da172c0b11c750b1654d82c5013a2b72162c06b00262aac55f886d10561ed4162807d06f244bc56d42c5a5fe2a6a11dc89d0f8a08ea0f4c10d03b900460358acb002244745a840119a861c4400887331a820b7c8818cc3065a437c643837506c10046360833509f604ac51180b1022204040088c86800f02c4003412d996204b4668400983d20022083c107001104ee09d8008857f165c00442bd89e2002215dc4af001108a61148008856f3c7c00441df83be0022158cdd500110a8e495800885431b14004429f9026002214ec3c100110a6670d8008852f36940044295983e00220eac1d500110a4666e8008851f13840044139827200220dbc1b700110a266e58008850340cc004427986d200220d7c1af001109be206800884b32ad40044255a55e0022125c24b00110916122800883830704004424384860022124c249001109061208008815302a40044235846a002211cc239001108de11b8008844b0894004422384460022115c22b0011029e0538008837306e400442538bc60022128c2950011093e12a8008849b179400441c383860022123c24d001108860d681a702220d04170416b82d6002205bc0b11c6101ae009806b1a9e002495b8c8e80d7323c0358ad3016e2d5c6648a2d1462353497f807d00b634e205bc00906ce323a035c06b1a72421c1ba8cc909fa35346a58c3f062e323c1cb807c80d7323c5ab824700fa002451780f91a9a1bf486880ad016e34bc110810700d60f040548022848f4bfc647423b86f24662117c5791881083e10784fd041e458439e420f841e08b60098b2c83c70444080830d03c5083e1079173013a2c7210cc68b04271124004420f87561ce20fec1cd0ded01067c7804083d306e419282e0837f1bf46494011802206fa09ac011026904ee008813a82d700440b541e780221ef2062c0110189078e008901681970044065402d802200b203bc01100ed077e0088f0a83ab004414041cd80223e8a0e2c011159906de00886d0835f00448ba419f802242a20cdc011124d0666008912c832f0044434418d80223682084c0110211060e008854680470044011417fa1761f240fe417d844200220bdc7250d7a1cf20bbc4fb0ded05ce00890bf0319039608280e5091a125468c4105892e128c2558d0a81cb34bc2508d0c811742840ee407b835606b40c1404b9b4e1d42019c24f001100869588008803700440d58f00802f13bc08c83150c650046008807b002600cc00b89e513c627644ea86951436273c6548013002e279400889e313b21a544ea85410a661a9429e85e70e7a3eb44f04017806601ec00b801b07d6186c23d84850a3a20ac010804b22060392025c07b0c36275c056847b07d600444848875149626f43f08008804300cc00b801b07d6022c008807b0c3611ec242851d105a1a744058ca900421c2428386fd08be012c92e408b8022282488188fc8043006c1f580330022004c03d861b1952150429986a50012008439b804b820a289c50d89f680430f847868e5f08ba06746e881690891006e00b80330022004c2a085330d4a01ec1f0853d0bce1cf400d8a41144a022c50384ed22063c3478c84570a32241c41783fb0096209c523889711a9006e00880130e7a14cc2a086a5003e006c1468eba8037007c00880130e7a14cc29e85e7002e006c2ed828d1d6d006e00881e91411005e00880130a8214cc35283e10a7a28a450680170bce1cf4521828d0036007e14880088037133419881691c3d005e50688a714520044524803300f60f841ec80170042007c00d83eb1952186c48589f908f6489c50d83e70d1e392472386630cd239147bb8e42829706540554105806613b423d84850a32) (ReplayFast.packedGroup 6 0x78416843f9a52a3f8c59f4293966e0a4c60943eb8d9e027414b836b86d60a8c11d83eb07ef0fdc59f43eb8546440c11d436b854608ec8818b40854708ec6828297167a0dac41588750f0643fc05685f3054630621b5cf2d19e108ee11d83eb167108ee67d801306d605e411d8cf9194e0d0c147436b802605e411d8cf9194e0dac60a8cfb10660a3a1b5c01319fa329c1bc8cfb002633f41b5823b19f20fe4653436b802608ec67c8c61194e33ec1f58b3922c606548438c15208633b41ba836a87d7004c6538c61013a0fea11dccfb0026329c63083eb07f62ce41cd8f33156633f42038c150f0a08ea203c01307d6318465383fb0f5a2ce211dd295062a046c11d4043825e0654238814b0222010a1fdc40707f62aca203c40719f2007466f4407822203e414f89f1172a0d96054836487f733f467683fb00b633ea1f1c3e3080b0f8459c8b13213a20ac3da9295013a2d02147c28f166e004c34a8b3907ee2d04367803f1602404c58943f7a1be0de41f1cb1325fe2c02081c69502050a3e1f0828f07c60fdc67e83f906f231841fdd2ff18290fe6559831b187e33b21fbc28f07c20f8c1fb869507f2040e08190de87f313b455c91ad11c220b460e859f04e631a2081c4ed02060eb497643f799ea2ac435591ad239a1c7462f8375250e304a1f1d08706ea0f8c8b18c6121be31a21f1d08706ea0f8c60a8ced06d70dac67e43e3a10e0dd41f183f721be33d21fbc6af062e421c1ba8695187e34d4244850287c7437c60e428f87c60a3c1f7c6cf002640d480790d6851f0a3c5f643e387c60fae04e8c6087c700fc34a809d18bd0f866728d690a36004c1f58ce918ba0f8459a8ca510561ed43d68c11252a0f8a1f5c01319ce13b46748c5d194a146c416859f19c61a5401f827318210f8662e809d19d60f84557885d25fe30421f0c3e107c7027467543e1802632948818ce71ad220947db8c1087bf0c541a443dd8d7a1c7c30e8623031a1bd21edc4ef062a48fa1ecc33f20910f5605383d487af15447d58845108e3dec3c59215000607921eac223048d047635e811c82b7088427d815a87a30dec3bf83b8879f3cac84343cd8ba2093a085c1250216057a1e5c01306f60f2c2948deb0d990f2e1bd80f122060dec1bb92ff18890bf61a082fc816302c46164159816205621c2c0b10709054e0588152857302c415c41578162055a0b5c0b102d50cb6058832c852f02c414b43c1816210221dfc0b12295077e05881de850302c4140424f8162093a1c9c0b11121091e058824686e302c478143518162217a1a7c0b11dc10d2e0588ee885db02c46f242ab81623b92154c0b11b6500660588018806702c4019426381623a7212ec0b11cf9096e0588dc084af02c4735421781623642101c0b11d8507e6058835083db02c41a541b181623a2a084c0b11de103a60588ec68177083c618807c80f302c41a74061816238d200ac55100290176154835680ab02c4670404d81f201e201ac0130e69009e058804d1d3e009c6f380cf1b8605bc71b40278162009c77b80351df2195c8c740358162013474f8eef1c6e037401a404d8162009c77b8055016201346e180cd1b2607e4058802706e23bda02ac2691bcd013605880271dee0974746804d1cfe090c73682690a42379a026c0b1004e098c77b403582de370a013c1b90162009c127816f05d9009e0588e6d006a364c013804d04c2096c73f8019243601543cb4035816200d41038ef2806b02c47368551009a06c43c480b104c2096c73f80411d19009e05880611b2600d410180b100c2364c01a83c10162013477780611b2600d474f824f0c7208247368ef30076009c88f841d0001009e0588026806b02c47628e6d00ba37ec01a80e9017602c4026826d1cfe39b43c48f8f021103a60588e6d00ba37ec01a80e90f1202ea084c2171c3103a60588f7b1f1e0134746803304c244ec73f405d816201340308d930162017400d801f006502ee05882ab1cd9018605880611d3e013473682611cfe026412d8e8c813300ac02087890555018605880df1ddd01563c58054809b02c46f381ed009a364c05880d31d3d015605883cc809b02c412b8e6d079e015402680611cfe48143cb878b01e63bac05d90e31de5015605883cf00aa095c01d81ed1d3e39b41df8ef301d2026404340e981620f2a04cc0b1072600ec73680330132008c0748137021237ec01a81e5006a19621e7c0b103da3a7c1e78de680ab02c40f68e9f1bce01541e7c0d71ddd015605881ed1d3e39b402a81f51de615444268eeb01e61e4c4148063242501560588de71cda39fc02a92050f2e1e2c05880f31dd610dc25a43cb883a10dc2a892131dd6211c01c898283db02c41e78d9304ae08dc7468de70ff21e947c581ed01620f2c6f343cf80da02c46f382571cda364c06a8eef046e3a343fc87a51ece0f3672a8ef3017603cc77542578162379c6e18257019a364a12bc0b1049e081c0588019049e095c0588e6d1de615446e18031228639fa1e5d20f1cfd0f162af82b0878307c473f43bf816219a477c43b78252017c0af42d185a2060a1b6c4d703250856128821484f709ec70540978076025c1b642b38652063415982e2876b1a240c143b3955a2cc46058ccd10ba336a1c4c38919990ec62778898833713bc5f04177866a05da0adc19b02b5)) (q (ReplayFast.packedGroup 6 0x22fa248c013181912260098c0a890f004c65b448180262c9a23dc013196511e60098c0088eb004c4e8446d802632ba233c01313a511960098cba88af004c65f445380262a92228c0131899113e0098cc6889b004c627444980262a9a221c013180510ee0098cc0886f004c662442980261cf2211c0131979107e0098cd28833004c66644118026335a207c013196910360098aa28813004c556440780262aa2202c01314f910060098c5487ff004c4c843fb802626321fcc01317d50fde0098c4a87df004c54743eb802631421f1c013131d0f86009873687bf004c39c43db802627a21d4c01319b50e7e0098b2e86f7004c595436f80262bfa1b5c01316510d460098b108677004c598432d80262cca18fc01314a90c3600983a885a3004c66c42bf80263022151c01319a10a760098cca8537004c661428f8026335211dc013199d08a60098c5883c3004c62b41ad8026314a0d3c01318090696200800e82f7063471241738886003a0a2c535034e06b2090ce571ca6108c724411f867e0832042c085001d00be312817d005d01a65cd800e805f09440dc81b70065003e08f8c67028a01a4090800f023e00bc47f8343051e31920a2c121023e2c4a034c069023e318a090c11f00d2318c11d811f005e003c8818d9f18c9003e0078c69023f0274017829700d2003c680812106d501a608f809d00d1020e0b980a9013501a611d8083152200bc316830d00d2046c18a84ef09563c8c0cd882f104e12d400f814482af027c05380a917ca02b403b414580d200bc0418a91062a3a4c62f81571d4e12ec19f920318c9020e0418b1322e6047a09dc33b211101a60348bed00d2306c009823b005e01a40418b01023e0e7c8438a7f1e4620c4433828d0c5a05ec2f98d0f181d023619f81b9053a023417482250195020e11d811f028a1af4017808306ee361c1f08f63010600bc1bb813b1522319c088821318be1a2c1f4850b0366316a0a2c02f01060ddc788811f013a3192041c11f00d208ec017910318322fb435e8082827700bc08f8069047618ac04e8bec823f08ec00984ab005e0a3431684b5003e1ce4758406980d2003c97f8c6880d300bc09d86c900d2047c1f18f63162501a611d84ab227220ac7ad814900d104ee9498c66823f41ec1a883ef12623192041c5fb1ec60f82034d2c3173e17cc22883e0801f051411d800f005e069441587b500d24a54009808302761c4439c823b00fa303c24f811e80d34bfc03441a59e5a46b4558413b80d21c4409d802e828b0a6c034400f80d21c44017800f0277051409082a2801f08ec017806919e6138c97a800f156e0f7c97f8c1a80d3004c017814518ca01a438887390476020c62f813b152208445f68329033b007c058413b802600bc0a28c6500d2020c38884fd1ada01c2034c1e104a2020c034802f0b6e0cfc1c980b103724b441964069810616dc19f81b900d213ec08881a4810704ec01780830452048462f413b8276020c114802f057e048411d821117d904ee009808304520afc09b819d0d8203ae19481330ffe04ea041c083061a03aa15fc0eb005e0b4415f800f061b00bc1468c62857f03ac15f82d185a200bc11481210476317c45785b704b22fb2168c2d1005e08a40908b1285a300bc1148121032a2a4215fc36f005d03ae00980eb0536067414b80ea8537003c01740eb805e03ac11d819504522a44277893107be2fb209dc3a102760f24186816a81d700bc149823b16260f4418980eb06f608a427d8c67132a265c62f8fff115e138c796867d07c22fb47ed882b106217cc62d86c10d6a1ac443a886709420c7c05680930d160a6c500817718c611fc2c68eb28527004c0ce422981060786017814518c9020e14b808283434bfc03e4083802600bc007819c805f004c6248297005e0274041402f802632ac0418b2504760ffc769802e8107004c624402f82fa020c5ff400f80260514388823b0452138c796882b105a3d6c3da880b0d3a3ccc1fc82930dfa4bfc58081e112be25841bd92910cfa21d409081111fb614240b181650e7201f40d084b5181e1ad435885230bea380405985db08c600bc0074293847608a4796882b0f6a3d6c0a28f3307f2340c7db8c1a8453051411484fd19e108a611d8293028a3edc67841e1967a209460c4145847608a40a2823b210e0dd486f81e10026065423886cf0e2218b439d80c90c5a08ec72c83e0828b08ec0a28229a2060fdc11d4145847608a414b8a91051a3c8c26a882b17da41fc41980ad028908a611481e183c2319a114c1e10476040c62f41e184760fac67f810319dd051646b83e082434bfc11d81e1028a048447f8ab919ea307418a811b20c6085603681858b6e0cfc0dc8214824307840c28121167e101430b8b40824304841bb8d9f157213bc00b80b907b5061660e8b010d7a495c39586170be606141f041458476078414b8229183629fc58091ad252220b4284880b04a205f4607814503720a02114c6b706f20afc114919a857f2cfc42e8ab6845347342718ab083c304441a08221032e13f40f08b411a0e33d460e837707d23cb4285882d0d3a05f412881b9057d078607c8111068213ec27e82210526138c796882b105a3d6c3da869d07f2306c58086fd1ffe0dec33e887507c23f6c2f980ad04a21a9c0be80c10452040415f82830382) (q (ReplayFast.packedGroup 6 0xe9c009408d892a3432009c01318e20014046907b015a004c035834318fa1384961408d802601ac0029087058a13bc388812d00fa046c18a89b51932146c1a38011105620b407d806d00de1f040a4880b035e0d0c00f830918fa12c403b831d0117023421440778896027c05480a708c601dc2eb80ad01161f0c3d182a509962b8c180424d801e1b8412642b5825a4a5464c41ad83720ef40e6811d0ded04b60d68013852e00160098005025900b6209847c800b001435e8013035a01ac0098005005a3d8c2fd84648027001404e802d00d6440c15a837506ee01f464b801305260ccc2894013800a004c68842b58576004c016806b1b0e440c00289b5192e31f417e82b517390aee035802d2206001416284ef235a325c41686bd0b3e321c0d781b9067e0b641de801f023a073407b86f72446251415842b586820f72046c01f01190ace24f830e8547150c1594113864a044a14dc5b707b10a3e12882468507140c243400f888e003a13bc43f001d0936220800e846312b4007422d886a003a107c5b9001d082e2da800e83eb169400741f18866003a0f3c5af001d078e21e800e8103020400741d3882a003a0e6c4f7001d067603a8de081e303c4114411387420aea016cb1d013a0012008d1ad09de046c18a877a80170c5494a811b0ea90016035800b002213bc28d882b0f6a074c0028b63252a068458e400583a600b4035800522063502016c005025a002c035801109de001401691030796325c6ac919b034100b60058005022601aa008c2c500160014035802d033a07345b18b5f00220f0c86f41cd80d6440c6ac801100fa0734769419d858a00b4002806b045a0a3c15180110cd500b6002812d00160014035802d02272d8c0818b5e805b01ac2719103079635647ed919b0d4e01f44498c96801700141ef806b083e355c5b08d5b23720b7c1e5807d1c7e0e5464c400580d6074c0028b63163a2d845a88f2d10561ed494a81a0800b01ac0028d45190e0e041848ed30341001603583df09c6001403e8825193605f4005826f0372007c01685e6800b01ac0e98f2d105a167c27183df0652149c00282930339001627d811120764c6c1038a010d4240ec08884fb263604ac09788ab0332044c1008023046200120e9c28f00d6107c14d822d0f7601f497f81ac802f0c541bb811909de48fc05c8016839b0c2469041c382fa07e20ddd29f001d053e3168428823b16ec00740138852004c25783df09f60d04088811d0359004e1ef801308520c4c03580cf09f61af40888101029e003c0e18111037616ec26d812507e60fd422d41c3844211a20a7c4fb0d7a0444080822108d22144416859f190e06e41de8c70802710a40a7806b07be004c1a084fb0442044408e414f87be033e0a781e28027004c6438d6318e221b441b87ed105a167c405882b1eb6083c03e801313120ee464c8c87019e0a2c19581b908b2003a0d7c09d18e1056e78784271e11056612883250161047e0e9801f037203dc0d781a9056503de1128004818f16dc1288f5102fa09bc0dc808704a6488c038409989f2003a04bc3890821021e0e1824d006501c60c681cd0769019e70f8e530c82395a024ce171c9e392c70683d71c0900160ac852f048e02a40b78f6f000a39247038e0f1cba03cc9058788800b0124123853f02b20014019923506ca14dc29d81b707be10a4167827701ee047a024c5370a7e14ec01981b7048e0564002923506ca05bc0ba80a905062ed402481f503e2394c2148d89010e10747028e171c9e469c7254005848e05d4123853f0a6e14ec01981b702b205bc0028bb50645001629b853f0a7600cc0db8247015214bc0b783d5005a001404b806702b62e4c214925500e1025e29b853f0a7600cc0db824702de02a4064819101ca12c41ef8e5280cf091c0b785370a7e14ec01981b7005a00140ac807100ce09dc39282cf0851019e123803302de14dc29f853b036e02a42978f6f07aa056403384b103ce025c21480f70a41025e1c78e071c1e397404c8e0a80cf019c1c78e5301be387a033c429067e082a016c02d070a00cc29b853f03f2091c0ac853b036e0f541ef82b50152079c1d5402d82de091a002c24702b20f5405485290a7e091c002812f012d0016123816f048e14ac054802d0a7e0564097838700ce03940028e0d1c9e381404c8e08805b00cc129824702b200b4141852d018e12c2296c53f017500b612380a907aa00b2295c253006514a6016828281ef1b9437680f680ff2a24007404d80fe0132222c445001d088e11183108a4b0f840584523859e0f7a290d11b0851147633c80f2837b008c0de845a8a2b04a41b24513803e0e4a286c6ff0d2206ca282c6cf067e06e4174868b1fea286c1f6859a8247048c3ec44f183721362270c5f30f45136619f89e689af3f9484444138826003a0f1c3a3066a04ac27d86c903c5134e14a8e1e84eb09d4134824688d70fac860844c85fb1af41a082fd08d61bd205dc12f06c9004e00980ba8713004c1c443b380260eca1b9c01306e50e3e009838e8617004c18544d18026485a096c013025901c600980708397004c0e542a780260a9a102c0130409036e00980da899b004c2b244c980263e1a261c013114912fe00990f88973004c46644b5802623da259c01311e912be00989de8933004c46044938026) (ReplayFast.packedGroup 6 0x1a9c03b8ed505f501de359800b01de0be415683b90f7e3e9405c88290f122c7c2ce8305074e39c2037c61905d60c0c180837506e60a9415e90a10d060d940b5406b8d5e00fc36f868b0d260af4152822f0601014e54f800b002618b408d831500d632840378c9d19161abc08d83150a0213bc28784b71e5a014c415882f0f82207c41392030dbe1a5c2bb8599108a3e3c7d281eb03920c02037c00b0a02073414d406b80160844645405389c603d2027c03f163d012e005804b06260c5418b804f00a60dd41bc82f305ea421c5508a97153a1af41a184b709c63cb454a882b105a3fa42cf81cd023a06e400f894524461bdc16c80f70561014e005804f00960c5c18a806f09fa01ac54b84e313fe00147ea805280df26ec54e819505ca086c0c883e080d7002c027804b062a13f454b84e3074e014e54f919b1541013e025831705d6002c0278b19134e01ac644837700a60c340cb89ff0009014e005804b009e01ac18b8c8919162c641bb8d8713fe31e4002861b208a16dc1558c8d069e3b4c13887410a9a16fc1c1404f862a0bac0058f2d105a1a7402789ff06ee07f452981110426342458a404f862a0c5c175800500a6294c149804f06ee0c3405b4053800a002c1898f2d09c620b42cf852705d604440298197040a461414585b70372084c02bd22301ee0632029c00b09c60c5c1758b1f06e632741f482130a1617ba027cd9f1539012e005804f0096322c271912b1641012e027800b00ae322c00584e31ac648f40258379000a002c796882f0eea209c416880b1056138c25b850f194226fc54f834311fe046c83185012266320464e80d9175e1abc1e392030a9a102c34784bb00a631d2027c00b009e269c81e8d63247a00141ba837905160ff44e4404f8016013c03e903d01162a5c08d8517235a0d1c0088501191a20ac416883701f601bc3e0814910161fb41dd83811e8e037c06c834318f201dc7a490a303720aa2045c00b207a00146b1923d06f2022c55088ff0eb22a72045c28b000a002c08d83470022238407d806d00de037c06c84f100163cb4416880b105605243e0837906ea327c6398343037231fc03b83cd22f501f6175800b00d6138c6b1912b06ea0814529801311c218641c6837280d7002c54b89731631013e0058057207a00140358b192206013c6448197191901ae175800b09c6358c796912b040a20bc8228827043a2c7a02bd08706ea358c4398380801701ac648805717ea002c1f5808b22e62a6403e800b01160d0c63d851100ae2fd48b98a9907d60e9c0358c910d5e0c5c1288c9318de12342258c85096e118427388b1047e21f443f83e5037201b410783c710160adc2018281088a09b41b6408b9b2e01ae02b8bf500160fac19f808b1636367c002806b0372007c54c80f70222041c10982e1244a0ac2045c05717ea002c1f5917311fe022c54c405781a6324400583eb011a2c6c84a8056811b457400540578526015a02dc231082609da005cc9507d6043454c805b19220c6c27a80a917ea34f4046828d000a324c0df800b02fe2a0c03681c70b1a0ada054c325021a2a641f5805b19220c6c153825902da04e202dc3eb021a2a6464a81bf00b602a40e78116828706e40d4812f067e16dc10681d906ca091c12785cb054606da054cc8509d2324c1f5828b051a06e400284d9022601b40058bf480b7043454c8c85192632544d683eb1636016c054412d84a20012046c3eb17ea34f4046411792622fd2086c10d163606541f5833d09fa007c292410d9f4e32441a284fb192a31bc0868bf521fe205408881b9190a116c109810b0d162364042410d9f4e32441a2812b0d82491c08685b704a23ec40bb410d98de3e9c64883eb000a0f7c184828d20760474031801f1d61034e4d6811e8153047c5fa408b802601f46488c6f000a128c0358b1b051a0c541a184b1011501f60098c6f000a128c0358b1b051a135464a834300f9023618a832e8117007c19f8e9280fb12c4367801f08523ac2035c28d062a0ddc87e877107721f9c7ad81a30f8e02b464a8c7b0c52104c241401385d6046c002831509de0a341a484ab0276066c07d8f23105e1dd40a3806d002620dc3b28375026e01ac149809b003e027c7088e1701c612c40568629050e0a1470e81f304821312035c00509560a3409d8f23106e1d941ba806b013e055c07180ad003e09fa035c00509560a3409d83150236066c07d82eb09de0d24791882f0eea051c0368013000a12ac1a1801f0962022c758401386ea001414684ab040a27241ef801f02ae3ac40a180c90961003e0e68413001d0016054806b000a02340ca82c509de004c09680d31ab6348c184851910561f043da810d00fa046c18a86b7056a0de438e82ff1aae0a9419f82a0821b326416a800481a701ac0968005011a065416291ad10561ed400980d300fa4a5414b8c9a81a7001441984b10742004c1ef8297002601ac0968c711936321c184810306e20ca464b40a98152023407d8005032a0b1406989b48153043408a808d01f600140ca82c500d604b41a380a881a704b40358347034102a60e2807c811b02a4162801307be0234002806b025a06bc0c5818f1bb6045c26d813306ea11f403e8485062a135c0699064835f032400240a980260f7c0468c370009023603584b11ca612840464013800a)))) (q (q (ReplayFast.packedGroup 6 0xa3400f8e1e807b004c012c1370525008e277851b105e1dd4413831b08c21a5486684cf004a1b62009c00b00a6013c025803d004613f4009803e8047014c88e8053009600f436084fb00be014c025803d044202ec035886d1056052401e86c10256088427d804f025e137c20180430102104c0f881d3004605ec0098b170a3e08ac7664043807a21b44178805094201b4027804300262c62035c04f007a004c58a404389d6286c1f3868b086216340bb403d807a01ac1938043011a01dc796882d0b3e02141b4808a811b00f4036804f064e3ff40558099013e214425388370eca039c14584bf0a4901be0788b2280d70c9c1cc403d80da013c0088bf922062fbc57e84a108e206540568bf3007a11ca025c053009e0044025806f17f22fec88191c517de2bf4416859f17e6044436a806a811731cc16f8b1480ef322416f8b1880df013c0378e21032a32248818b1880df01bc0888145009e010c6399103162901be0888f2d105a167c98d832706d20262025c05300de012c027406f89f613f4173803e809f01bc045830b09f601dc1a881110682013c491844d02160fe422d84dd025222bc11483e30382008c2fd80c108a1022e03b8ba280fb049428a407787ee01f4226808b022207842668076811701f405583e322de45b428a407d87ee01bc185844d02aa01b41a8807d09423cb4417880509c6286c1f3868b086216340bb887907f23b4c114407d80de0c2c250844d06a201f4345808d04523b4c1fc86c1011605da046c1550d7a21e4045c1f1012101f650d808480ef026c04f8f2d106e1d94416806d00de0d442508a1b229211cc8858451015a176c20980050c36120a037c471032a02b42268f2d106e1d941fb84a100de01b401e80e080df06545d1406b81322e9a029ca93153e0fbc0088a7b00a600143a4800b07de01ac529801114f604cc0298005117204bc03783750326030c0ee836503820a3c54b826d02060e2c54e406f80160fbc0358a5310da20ac3da801114f6014c00290df21722a7435380ea80d70fbc0059103153a014c002801114f622e4128814280b7047c00f81b9067e0ba417183d508ee0c44343805f20a1014e549805b152a002c89c882b1eb605240358a5312ea014c54f406b80b62a54549800b07de44e44158149002229ec83f80ad195a463455085f321ad016e1f7801114f6016c4198a5280b70fbc54f801114f6002c0bc9103153a1b04194805325220a4c55082550746030409a405380160fbc8818a9d152e2a4c8cf882d1016004453d85db093e1424285845f0366291434581a4809f13ec0fb403f86a2004457e40138682012c0098d6d007d012e1a08111044213ec008931b1246042c26e812908b60704011804b01822fc2025c01100163ffc2fd8bfc8027002c008814d0026012c5f88fff17fa1af42fd404b80260d04088822109f61b04097804b08aa137c1db804f03a607c481d80cf02d60f7a027c6c109f6137c0058851083620b42c185870b12167c0bb83630d160dd46c38c6b11b231e2025c05f06c9004e1a0822109f6004c01d80a7007e1b04097805f004500fe008800b17de2fcc436882d0b3e06e41de8084802701b4005801309f605e4008803f17de2fcc250886d09c620bc402804b09be1a9c35e82051fb62ff2025c40320e2104a01fc11109f60d04360810108aa04bc036800b04420edc20b84df0306100c20984eb10a2129c4178805085e163481d803f0182008a01fc1c1007e094c8f192c307bd00fe1278d6f0031004e005811109f600445fd931b19163cb4416859f19160d040dc8085077a31d2008c013002200fc27e8b2106ee002c6c38011007e0d0427d822102220bac6458c8109c63cb4457882f1942201482286bd000a2e5425586290096248c26f806d010a100c21683e718e9012e26d8125254206f201fc0110222002c6458c9d14223cb441788270432480a009c04b002204dc00580130e0e00fc27e804f133e266c1c08b151e5a17a41788377105600dc1f48f5b02c60ce44c4404f802213ec025870700160bac43685db105620b400287b50b3e411494a8c8d1646081417888d91b0e0f94105805b190500fe005804b00261c1c01f801105d631cc43685db10563d6c3da9295193e45cc02783731b0e2624056830714363222009c0110016004c0298c7309da1abc16b803f162a1a541e78f47210d014e00980110222002c27e8381162a3cb41bb882d07d21a7428588810425004e0058011094221b4415882d10623d6c3da880b0d3a219c94a80130d9e13f402987090a16141c37f87011e62117c58c8b2311e223bc1f383ed09c64114002828d00b22f4c2b98823108a166a029c01102220862009c01102220864005886d105a1a744158f5b0942004401f87092216142c04f8f3102962c7a008c00b00a600440098a9d25ba00fa009c053002222ec45b800b152e138c796882b105a20c43da859f10ce4a5455086bd00260014146833f03720b64549850d00b2176c0d68bd30d160b342b982f1036614142a7905680270044029800b152e3cb441587b5252a2a8454b800b084a0a6c34581cd148a0bc2008c00b0026004403681850016014c18a811b09de140400880130c5a0d1c07d91ad10561f044178827106e1fb403587b5252a01b464f89bb04a2186410781b9056e398c0e381d700de) (q (ReplayFast.packedGroup 6 0x2a01dc01f037203dc1c886a1019606649114039813a002a01ac469001500ae137800a801b01ec0054001803200ac70f80df01ae03746bf8ddb1b6200ec01a8e5700ce0154002824b052219d4703800d000209ea01ace1f01be35fc10082090872381c0588e4901e6156c01c8791036a00d41f8820f061100d624e84a708d900ae09680190056123c72d863b1cae081c6bf80d504d2376a015c0190952128c25584971a16104c124915301a1003600681208033394c001c043006a006470b8e3d0006099c7274003837238140018e41008603cc3c48e0d0082097c70440198372010c00c828b006600ac36783df006a238c02480f7244100d61ba804e805710a400cc1b91c0a000c72080431c1a18b4128803301e61e2441c80191c96394c3268e4f009217142b986cf006a180a00cc1b900860944019865d1ca5000e00181b91c0a10e46bc802b003239342aa8f1b0f123dec02188411c19006600184391af2010c7068019049236bc0668dd704c2382411982691c9d006602181b90031000e02181b9000600c60198019a492091a001c1b91c0a392c2a880431c1a094400180191b5e159c04780311e361e247bd821f0b7a179a02bc39d0015000e1248e4d232e010c0dc8e051c1a01842b58e510e0e0d743ec87d51ece3dec2ac80032459015603386770009014e157800a809f01e4005404382fa002a01fc1c3001500f694e800a806b1c441f04023a5fe002a009c1f9001500460f6800b8022002c011899d023d0046005801117dd002e00580130046047412c40138046002c08e81cd0022256400f8023067e00fa005c01309e60044011800b25b220b42cf8035067e06e41de8bf2806b004c01a84f30016013c01e8005051a01642f9807515ea02b403180430b1a127409b801f000a385c113829320f60f7a01ec00b04a2010c2c6801309e6004401192d9105a167c19f81b91ea20ef401e404f8022008c027800504a22fec4e08142809f00d4146862d0086004c03a800b00c62bd4056805325fa004c27992d9105e2014416880b093a01d41aa804e80a7004c279800b25b220bc402828d00ea0dfc57a80ad0c5a018c24e862f08ba2874027c42d080611f46404043893a004c03a84f3006a010c146804f00164b641bf882f08ba03b2027c28d093a004c27982f70015010e005800504a2008c2db849d002601d4279801125b220bc4028431098e0f9c83283131ea200f60a18bf2806b008c00883f907c6047a008c023006a0854011803d039a004c08d8011006a002c277851b105e1dd40a3831304a216dc1f1803f8372015c02d403d8022002c00984ef0a3620bc3ba844d0236051c189814107ee00f450d40358022001400581e1002612ac844882f0eea20b41fd83ff0236008c19f844d006a3f1401f83f6806b004c2559089105e1dd4011811d039a113419f882d09de0fec1ff811b07ee00d401f81410bd201b43458f43088900fe28685db096e1a742cf84ab09de143c07e80ff007a06cc25e870f22161c041f683570142048a01ec0fb0d160cda01ac44d07ca0fd4235846f05e1008e01a803f0046440c0054023807a008c0218bfa804700d4008804f007a2bf4009803f09ea002c28d882f104e008c1d38619007e00d4009831b007a008c39486a708c22fca027c03f006a004c18d84f5007a008c0028043051a002c214885706ea2fbc80380588087004401a403f807a00d40088bf8807b12fc0114035804612fc20083f903c2004c01f800a8047008c0f0800b004632840118c9d0026008c79f8b2100261aac0088023006a3c8c41788272576163412c8bfa806b0014008802302262fea011c04f006a00f40058043025a004c18d91ad105e209c1f0800500a6323434a8b8f0046118436c86ad0a720c940dc8e6880a7004c18d91ad105e209c416869d10561ed486f86ab21f64aec2f9858d0ce2174453383af064a3a62027c03d001600440218bfd02062fca021c043007a004401a8bf902260012021c035007a002c037800507c2010c00984ef0bd604dc1498158809704e412c40438026002c09b90df06ea09441498054807b100411486ab002613d425c8035000a002c1f091cd0a360dd4415882d105e20dc3da869d104e1d9487d85f3007a0c2c02183f90266064c056844d099a2e3c23087090dae04f42e8858d0ce219bc1458dd88087004c01fc4f50a3620bc413908d089900f611486ab0016004c8e68375007a1e541fc83f706fa113201ec013001608a435591cd06ea0f8c0ea8204806b00d4114800b0026100427a8f23105620b441787b50d3a209c2669136806b18b401a801300860c6c01e828d00222ff4192801f1d3100f6021803f00261aac37e831b051a073c01e800b0956040c83687b70b1a17f4025883317e5012e12c8bf0808700fc00981371e6a327c14681cf17f20a4c009800b1e4620ac419817120fd00fe01f804308020d4411483f7101e176c22883e304aa0d842268375260d010e01f862d006a010c025828320ce3232025c013063613d414684d50d56012c58a8fd117dd012e70f85db0946396c14a8865048a08e405080a30b22381c30a8e0e8087004c146803f13763cd458f8c9f039e09545fc8c73025e04cc8e9818b018a31fa01fc62d006a00fc3168035080208a41fb801d00261bf4791882d0d3a176c38484cd007f) (ReplayFast.packedGroup 6 0x48c08e401d88da031c23d801d081a0e0485288e101f611e4192804a803b04440558033003a022c109403388da031c23d908f105a167c27683810d2a12f41f28111105e02ac1898033020a018c09c815a8067044404c81bb05a6072a00ec01d08f60cfc23680c7070247ec416859f09c603a476b8ecf01de1c1c03184bd098200dc3fa83f0803b11b40638381211e20bc413882d0b3e13b423a90a50d2a118407f84bd0db21abc35486ad006e03e423c896d064a03ac76b400b809238540734009807e002c05580091c5e03b476b80f51d3209140b6827c8013003c0298009003a2b540298081146a00fc01981b90176007c8288364806728d402680a7017500760058053062a008c61c400980160c5c18d80ab007e014c00e800901b60164019837080b301f47a74009815600240ca800100c60172004cb0702220022019cf4f00c2036a005c053053a10ec0898073007e002c029829d08761a540558073007e01bc02c808b01b600cc72f406f81aa03b476b8f1300fa036a02ec111024e02640ae4059853a02ac21d808b0d2a3b72029c053007e02ac02c805d01da489c0378e2f1cb6026c224808b0632033c221409b811630a4088813880df037c847882d01da4a6202ec05900ba008c15f405d80b2014c06f8ed300b9016602980df01da21b4415882d1eb6202c02c8f310a12118c04f80ba80b3008c02c805310da20b4405882b0f6a037c076897912f600e41e58c45252221d485c8783012614240b2816301661ad433d80fd08be285c2314059a206014e06880df00a6423c4178827105a1a742cf882b0f6a13b4055806f01ea01642f980a5020e480c06b809a814b014c27680df211e20ac3da882d0d3a20bc41380ab007e01bc07680f5025e163402c85f30262276c76b810d052609141af406f896612d401c832d024a04a47cd405381a20e7c085803910562d943da806e8067014c883907f00660b1a04dcb0f017e2d5201fc13b01a202ac03980df007e0e7c21b91fb10561ed401182bf1f92017601c82d0807f037c01f831300ba0dac04d80230885026e847882b0f6a3f2401c844e80bb037c847882f104e20b407681350d2a429423080a5221603ec357809f00ba026c75f82df00a60dba09dc03900d603b406880f50176027c19e829309a504ce08d83b0820312946fb40dd8582004a01fc2c3007d01fe031807e813b3a4c1a6826280ff01c4018841300fd00d62098070802f037468e80171a4e02ac099837906ee34ac04e8b48802f347406e80351582005c0688b48806b13ec09d8d2b0d7a282c0888341020200d209dcd1d01ba03d40078ed306f22d2409d84fd15810506038801881bb008c613400581ba001209ec8210009018e031800480e301c400241358a1a0012099cf11000904c61598004825f0bdc002405980b20012096c5c7000904a62728004824b07440024123833a0012090c4c9000902e605c8004823f1ee400241178302001208ac42b0009044e2108004815302a4002409181220012047c08f0009023604680048117022c002410d9db60012085d1390009041e89b8004820b3fb400241039ee6001207fd04f000903f62fa800481f3164400240f5851a0012078c5d5000903be2ec800481db176c00240eb8ba60012073c2dd00090396245800481c3126c00240df893e001206ac4a30009031e2558004816b12a400240ab829e001204ac647000901ae0358004810f1924002407d800a20cc038400f8072001425584a3020a11b404a806b1a3a0a340078d1b00ca3084043846d079601f2043c0050956128c23680951a3a0a34035800f1a36019461090bb11461fb400483b902220c6c55e4065862e2612007c005094612ac236828d020a12a424281cd023a01940078c21010a02d455e407d90662d1203dc06904ea00b2017c0d10525001606880048017026408882d2800b0014005833d03720d7c015400b8682088427d800b00fa05bc8b7400b825a010c043802f01aa00fc00582cb03b501be94a802316150036088916f00fa026a002c06f001a0a4c1f081b90002381c0188e49008603cc70780050f12482c72e406f867e031a005c06f001501ce03c837a805f089403d8072801b0034017407988da007414e402f80f200bc36180aa81bb1c7c035407780660a4a005c0770015036602a801080670624008400580660012031c62d00c501c631684b0801701c400540c78016031c0024087810e0012026c04d001500be005802f0009035e40e800a81ab0a3c00240098012002a069c2b90015034614b800a819f0a6400540cd913e002a065c3bf001503161e9800a818707fc00540c183be002a05fc273001502ee14f800a817318b497440b79f2e002a055cd49001502a63169220813b0f0400540918c5a0e92047c62d25cd02363168d82811718b48b4408181f2002a03dc253000901e630c800480ef1684002406f8b560012035c62d07bd019e1ca800a80c30e5c005405f867e00ea02dc293003101561cd800a809317242414031808600c2019c2510c9e00ca018c01f07ea00c2010c021001500460248011035604c41114011802201240988041033e02fc18840118022094425880e50022012402d818704d20154729401182ea006c12382c90021006e02481310036016e0b6818e80ab148c2144049822a064c0f48041a402))) (q (ReplayFast.packedGroup 6 0x4dc42940078066000400880f50826001c6de801d1b9e023404880a90aba03041328048803b002402183671b6d004600080030012027c2c680f5082600445ad802102161ba4418886702050046008858d0826120c00180010012001407a84850be60254431886b0f063dfc43686291aa9004600080030012027c00280f5090a02b407186e90ec22d6c32d8f5b131207d40f380d318750016008802d019200ac00180010012001400884130132007413b8c370b1a035407a80690be62d6c5a984e3025900860008009000603d4011401d800200240018011082603d40028021013e011c00e806d186e008e1bf8b5a80430fd403d80118006004406a80050042065400c402180122d4c001800916b6044410c8a1a80230344004800101ea001452f803900462d9c2d18b0c801f00a46dd40058022003c01083f5048608d4001804f04ca22cc002847e80430004001800901aa03d41318ead07ea00a46dd835b06ce3a22008c0010006003c06a801901ea0914125823d1b763a2405080110026000c00483f51d4e3ee416587a5244e3abc43b855702021a7a008c00301aa05b400c400f80620024000800301aa03d400782631d4e1474732400f8042003c11c847f04ce013a007c00301aa003c1a5825705da009c05780f1002208dc0b381b0801f000c06a91d50032003c739800900060354782835d0fb23d9c78d8835014637fc0b48dc6801f00241ae87d90faa3d9c7bd80f3001d0086001800101aa0994010834b04ae0bbc1bb8025042e098412e8051011203ca012c0010006035400c826505de0ddc12b834b02f21344101922702f203cc3c787d1004a0c82010c0090006000406a801904ca05e41ae87d90faa3d9c7bd800f01e63bfc01083ad09a23b2a010c00301e603541828d9a801f000c06a8e73001e36d4144823710823982007c00301aa028422e8fb91cee08e47304009801200e4035802104ce0994017800f090601c2017c00301aa00bc78a40098006000406a80f5007201ac09d80430012034407680351d6e3ac41498e1500c613ec009816d01ce03dc16582db203e078c0af40358006000409d80b10726015c035400d801e018c006402f8002000c06a80f51d6203b478982491b9a02841228e7904723a442e2821f0f4a3d9c07980311e1100ae00180d500b50046001825b08ba0d2a005c569011d000601c800b000208ea005c0390016000400883db00bd002e001800101b20cb406f886d10560524017800b00e2115c00c93170526100c0a8810f0039002e001802b00020364196802f0826010c436882b1eb60044027806b00460dd406e8491225202b4005402f80060004436882d0b3e03ec27f844e8053000c95c8eac8023000c0048011000202ac06283a88023000c0048419000601c406a8019000600bc03880d500220654001886d105e1dd44138009081212240558411206e253c3f2810901f200a41ac81b91cf100be01b8017802e000a008c0030012108c00180090832000c017844b01ca0044004886d105605240618096805f000c004800107510046001801100f2037c0a04011800600247e8833a801f018c01a400d81320214008400180060354000800f001a02dc011804a801b0004007800d005d00060008409000600040118405007a0c7c87f888d024a124c24c803e807b003c066803c805f0024001400f80821c44007806b01a200bc022804b00420dd4026868b068213ec0358053203e05b40af405382a20e42026c0030dfa03b43848093111a069c972837a8097106419d8ed3091101160958067066a09e4500903b01960f241e240418006000401b8009032a102201fc003143e058487f8357015e02cc284816310121f6409e80a30e8900f600180010812101c08f8452806f000c0048096800304dc0178000802300c422240018002015401e8011008202f4041400180061c4409b80010d9e002401183b2800300dc038871100d6000201bc037073e1c4419d86fd00060cec090837b01be13bc28c882d0d3a1c24001868b06f601ac00080311c920dac1f384bb008a01b40f1897d027d00de0018711023200fc209806b0002121402581cd008a01b40f1804d01da1bf472d8037067e1c44035800b0df202b43608a1f034d00de00180ed09de1464832882d06261a744408036809b01ac09b8419076641943608f248097000c0048410808b01ac000811d00fd00fe00180e10077018c00c401781aa0502001c0170006103a00bc003002d007604c824c8007000c00e802301a22d14581810b10561ed494a80391695007600e8179004a00fc08880390076283c02284c28077000c011801d007e03d4088804b1842259416f83d1184a0c4c01d404b807e003c00180f5022201947698d1b140601161a0803a807f2af41c084e30072008c5618825150100760198003000203d403880631c3e104c0228020801b0884006400388da031c00e8467070247ec416859f00061a2c19f8ff701f600ea019c03900d5000e23680c7003a0e048fd882d0b3e138c19f839101f61304001803305b500de37b82db0d7a01aa001c46d018e007403586bd070247ec41787750d1603ec088840d0066000c0e68e250dee11e41898132800711b420680fb018e01d40318fc50c1e000c08d848100ee41ec23c4033822210341c080c723f620bc3ba88050b1a) (q (ReplayFast.packedGroup 4 0x1e00080b500c6001400c8007004206540068045005a009c01f804101f61a2c1c84007800202d4031801910a220ac0a48043008e001c0ca801c800f000402380228007000405a8195007500060198031000e01c40178001000639e4784810901e61e3c3ed80348007090c12283f5000500060008007002d00060078007005e00dc0388eb101561b3c0b78dbb007a0004004824700260fd4753816d1bee0b2c0254009800e00bc75880ab0d9e172c11e80a91cca3aac0f2879304d620a400a8e7a800300dc003802f00e23ac405586cf00d61af4000808f0172002c37685671d5e091c0b98ea702a60024015801b1bed003e003802f006e01c40b7800e80970024757400f849e0fd4007402f818e00bc0144001813a0002001c8b30005012608b8000808f04540014045a44e000a004c0090fed010e86380028083286c001403f924a000a01ec0a3000500de07a8000806b00241ae402f81ca000a016c0091a6d00a60048d32804f0024696402580123552011c009159d00860048ac6803f002456b401d80122d4a008c00916b500360048b4c800f001c002801f01a200cc00080f51c3e0034149400781a2001411681e3090a004400380090002000c2c680f5023a02ac32d810b1062219c04385d108ba0cc41a98e4903de07ec1498e851cea) (ReplayFast.packedGroup 1 0x30002018c09b80d10055000e0008007003e000c0088063000a00a402480390049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37211 : (runProg 6 (evenMask 217) (s37211,get4 s37211 0) p37211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h78 h84 h87 h90 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R (R Z4628 u102 102) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5664 u102 102),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2804,(R Z7282 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R u87 Z1196 87),(R Z4994 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2047 u111 111),(R (R Z5736 u29 29) u126 126),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2916,(R Z7538 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4232 u106 106),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1384,Z5249,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z5813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),Z7799,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4506 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,(R (R Z5455 u22 22) u29 29),Z1599,Z1599⟩,⟨(R u113 Z2602 113),Z6787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1070 87),(R (R Z4676 u106 106) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1847,(R (R Z5682 u102 102) u112 112),Z1847,Z1847⟩,⟨(R u87 Z2829 87),(R (R Z7352 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z251 8),Z3885,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1242,(R Z5011 u29 29),Z1242,Z1242⟩,⟨(R u8 Z2064 8),(R (R Z5752 u29 29) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u90 Z2976 90),(R Z7659 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4328 u22 22) u29 29),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z5266 u29 29) u126 126),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u49 Z2491 49),(R Z5832 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4524 u29 29) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1615 87),(R (R Z5471 u22 22) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2659,Z6870,Z2659,Z2659⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,Z4712,Z1131,Z1131⟩,⟨Z1885,(R Z5703 u126 126),Z1885,Z1885⟩,⟨Z2859,(R Z7377 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z342 87),Z4083,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1336 90),(R (R Z5034 u102 102) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2178 u46 46),(R (R Z5774 u106 106) u112 112),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u107 Z3035 107),Z7734,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4357 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1455 90),Z5284,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2518 113),(R Z5857 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3318⟩,⟨⟨(R u90 Z926 90),(R (R Z4546 u29 29) u126 126),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1660,(R (R Z5488 u22 22) u106 106),Z1660,Z1660⟩,⟨(R u49 Z2688 49),Z7003,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1180 87),Z4936,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1965 u46 46),(R (R Z5720 u29 29) u112 112),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2879,Z7417,Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4194 u22 22),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1354 90),Z5055,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2242,(R Z5792 u102 102),Z2242,Z2242⟩,⟨(R Z3078 u64 64),Z7771,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,Z4479,Z617,Z617⟩,⟨(R u90 Z1546 90),(R Z5308 u126 126),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u113 Z2551 113),Z6719,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3392⟩,⟨⟨(R u87 Z981 87),Z4576,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5504 u22 22) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2757 u22 22),Z7112,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1035 84),(R Z4640 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z1793 43),Z5669,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2812 u23 23),(R Z7314 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u87 Z1200 87),Z4998,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,(R (R Z5740 u29 29) u106 106),Z2051,Z2051⟩,⟨(R (R Z2942 u105 105) u125 125),Z7572,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z486 78),Z4244,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z5254,Z1407,Z1407⟩,⟨(R u45 Z2310 45),(R (R Z5817 u102 102) u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7822 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R u87 Z1603 87),(R (R (R Z5459 u22 22) u29 29) u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z4688 u106 106) u126 126),Z1077,Z1077⟩,⟨Z1856,(R Z5686 u102 102),Z1856,Z1856⟩,⟨(R u87 Z2833 87),(R Z7356 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z290 78),Z4053,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5016 u112 112),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u8 Z2068 8),Z5757,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u43 Z3002 43),(R Z7672 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4332 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1443 90),(R Z5271 u106 106),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u49 Z2499 49),(R Z5836 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4532 u29 29) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1621,(R (R Z5475 u22 22) u106 106),Z1621,Z1621⟩,⟨(R u84 Z2664 84),(R Z6880 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,(R Z4724 u126 126),Z1137,Z1137⟩,⟨Z1889,(R Z5708 u29 29),Z1889,Z1889⟩,⟨(R Z2866 u64 64),(R (R Z7382 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4096,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1341 90),(R (R Z5042 u106 106) u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),(R Z5779 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),(R Z7747 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4361 u22 22) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,(R (R Z5290 u102 102) u126 126),Z1503,Z1503⟩,⟨Z2522,(R (R Z5862 u106 106) u126 126),Z2522,Z2522⟩,Z3323⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4550 u29 29),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1670,(R (R Z5492 u22 22) u126 126),Z1670,Z1670⟩,⟨(R u113 Z2708 113),(R Z7021 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1184 87),(R Z4957 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,(R Z5724 u29 29),Z1996,Z1996⟩,⟨Z2883,(R Z7452 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R u90 Z1359 90),(R Z5212 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2246 43),(R Z5800 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3091,Z7776,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z708 78),Z4488,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z5443 u22 22) u29 29),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2555 113),Z6742,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3413⟩,⟨⟨(R u84 Z1019 84),Z4586,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1745,(R (R Z5508 u22 22) u126 126),Z1745,Z1745⟩,⟨(R Z2782 u126 126),(R Z7144 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1039 84),(R Z4648 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1807,Z5673,Z1807,Z1807⟩,⟨(R u87 Z2817 87),(R Z7333 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5003 u29 29),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u8 Z2056 8),(R (R Z5744 u29 29) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2952,(R Z7622 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4252,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,(R Z5258 u29 29),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5824 u102 102) u106 106),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7838,Z3211,Z3211⟩⟩,⟨⟨(R Z775 u111 111),(R Z4515 u29 29),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u87 Z1607 87),(R (R Z5463 u22 22) u29 29),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2639,Z6850,Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1084 87),(R Z4695 u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1863,(R Z5694 u106 106),Z1863,Z1863⟩,⟨Z2843,(R Z7362 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z304 8),(R Z4063 u22 22),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1283 90),(R Z5023 u106 106),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z5764 u102 102),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3011 43),(R Z7677 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4344 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1447 84),(R Z5275 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2508 113),(R Z5844 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3308⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z4536 u29 29) u112 112),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1630,(R Z5480 u22 22),Z1630,Z1630⟩,⟨(R u84 Z2669 84),(R (R Z6931 u16 16) u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z4925,Z1145,Z1145⟩,⟨(R u45 Z1904 45),(R (R Z5712 u29 29) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2870,(R Z7386 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z357 8),(R Z4104 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1345 90),(R Z5046 u106 106),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2225 43),Z5783,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3061,Z7759,Z3061,Z3061⟩⟩,⟨⟨Z602,(R Z4365 u22 22),Z602,Z602⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z5299 u106 106),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,⟨(R u49 Z2526 49),(R (R Z5866 u112 112) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩,⟨⟨(R Z962 u23 23),(R Z4557 u102 102),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1674,(R (R Z5496 u22 22) u106 106),Z1674,Z1674⟩,⟨Z2734,(R Z7036 u64 64),Z2734,Z2734⟩,Z3585⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3840,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1188 87),(R (R Z4961 u22 22) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,(R (R Z5728 u29 29) u102 102),Z2020,Z2020⟩,⟨Z2888,Z7463,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z417 1),(R Z4211 u29 29),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1365,(R (R Z5216 u22 22) u106 106),Z1365,Z1365⟩,⟨(R u43 Z2250 43),(R Z5804 u106 106),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3099,(R Z7786 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R Z4496 u112 112),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨(R u78 Z1559 78),(R Z5447 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2574,(R Z6769 u16 16),Z2574,Z2574⟩,Z3432⟩,⟨⟨(R u84 Z1023 84),(R Z4602 u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1754,(R Z5656 u29 29),Z1754,Z1754⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7179 u16 16),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4664,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u107 Z1828 107),Z5677,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u87 Z2822 87),(R Z7338 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (R Z5007 u29 29) u112 112),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2060,(R (R Z5748 u29 29) u126 126),Z2060,Z2060⟩,⟨Z2963,(R Z7651 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z519 43),(R Z4324 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R (R Z5262 u29 29) u106 106),Z1423,Z1423⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5828 u102 102) u112 112),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3235 u64 64),(R Z7851 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z809,(R Z4520 u29 29),Z809,Z809⟩,⟨Z1611,(R (R Z5467 u22 22) u106 106),Z1611,Z1611⟩,⟨(R Z2651 u20 20),Z6857,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,(R (R Z4702 u112 112) u126 126),Z1125,Z1125⟩,⟨Z1879,(R Z5699 u112 112),Z1879,Z1879⟩,⟨Z2850,(R Z7368 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z315,(R Z4078 u29 29),Z315,Z315⟩,⟨Z1293,Z5028,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5769 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3019 43),(R Z7686 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z567,(R (R Z4350 u22 22) u112 112),Z567,Z567⟩,⟨(R u90 Z1451 90),(R Z5280 u112 112),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2513 113),(R (R Z5853 u106 106) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4540 u29 29),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5484 u22 22) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u84 Z2673 84),Z6972,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1176 87),(R Z4931 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1956,(R Z5716 u29 29),Z1956,Z1956⟩,⟨Z2875,(R Z7393 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z365 8),(R Z4114 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1349 90),(R Z5050 u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2238 107),Z5787,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u64 64),Z7766,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z612,(R Z4470 u29 29),Z612,Z612⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5304 u112 112),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2531 49),Z5870,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩,⟨⟨(R u84 Z970 84),(R Z4568 u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1678,(R (R Z5500 u22 22) u112 112),Z1678,Z1678⟩,⟨Z2745,(R Z7066 u16 16),Z2745,Z2745⟩,Z3601⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3847,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1192 87),(R Z4965 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2032,(R (R Z5732 u29 29) u106 106),Z2032,Z2032⟩,⟨Z2893,(R Z7478 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4216,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1373,(R (R Z5220 u22 22) u126 126),Z1373,Z1373⟩,⟨(R u107 Z2277 107),(R Z5808 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3103,(R Z7793 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z724,Z4501,Z724,Z724⟩,⟨Z1579,(R Z5451 u22 22),Z1579,Z1579⟩,⟨(R u49 Z2579 49),(R Z6773 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3437⟩,⟨⟨(R u84 Z1027 84),(R Z4616 u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5660 u29 29),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2792,(R Z7237 u64 64),Z2792,Z2792⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),(R (R Z4630 u102 102) u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1784,(R Z5666 u106 106),Z1784,Z1784⟩,⟨(R Z2809 u23 23),(R Z7296 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u84 Z183 84),Z3861,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1197 87),Z4995,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z5737 u29 29),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u113 Z2921 113),Z7548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4234 u112 112),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1385,(R Z5250 u102 102),Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R Z5814 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3117 45),(R Z7807 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4507 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1600 87),(R (R (R Z5456 u22 22) u29 29) u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2603 113),Z6799,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R Z4678 u106 106),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1849,(R Z5683 u102 102),Z1849,Z1849⟩,⟨Z2830,(R Z7353 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z260 8),Z3886,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u84 Z1245 84),(R Z5013 u102 102),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u8 Z2065 8),(R Z5753 u102 102),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u90 Z2987 90),Z7661,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4329 u22 22),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u90 Z1440 90),(R Z5267 u29 29),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u49 Z2492 49),(R (R Z5833 u102 102) u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4528 u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1616 87),(R Z5472 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u84 Z2661 84),Z6871,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R Z4716 u126 126),Z1133,Z1133⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨(R Z2861 u64 64),(R Z7378 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z343 87),Z4084,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1337 90),(R Z5035 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2212 43),(R Z5775 u106 106),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7735,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4358 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1457 84),(R (R Z5286 u102 102) u106 106),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u113 Z2519 113),(R (R Z5858 u106 106) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3320⟩,⟨⟨(R u90 Z927 90),(R (R Z4547 u29 29) u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1661,(R (R Z5489 u22 22) u112 112),Z1661,Z1661⟩,⟨(R u49 Z2692 49),Z7005,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1181 87),(R Z4954 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1967 u46 46),(R Z5721 u29 29),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2880,Z7425,Z2880,Z2880⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4195 u22 22),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1355 90),(R Z5056 u126 126),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2243 43),(R Z5796 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3079,Z7772,Z3079,Z3079⟩⟩,⟨⟨(R u45 Z631 45),Z4480,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1547,Z5309,Z1547,Z1547⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩,⟨⟨(R u84 Z1016 84),Z4580,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5505 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2764,(R Z7117 u64 64),Z2764,Z2764⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1036 84),(R (R Z4642 u102 102) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u43 Z1801 43),(R Z5670 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2813 u23 23),(R (R Z7319 u16 16) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,(R Z5000 u126 126),Z1201,Z1201⟩,⟨Z2052,(R (R (R Z5741 u29 29) u106 106) u126 126),Z2052,Z2052⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z488 90),(R Z4246 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1408,Z5255,Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R (R Z5818 u102 102) u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7829 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4512,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1604,(R (R Z5460 u22 22) u29 29),Z1604,Z1604⟩,⟨Z2626,(R Z6828 u64 64),Z2626,Z2626⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R Z4692 u106 106),Z1078,Z1078⟩,⟨Z1858,(R Z5688 u112 112),Z1858,Z1858⟩,⟨Z2834,(R Z7358 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4055,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1278 u26 26),Z5017,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2069 8),Z5760,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u43 Z3005 43),Z7673,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4336 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u84 Z1444 84),(R Z5272 u112 112),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2505 49),(R (R Z5837 u102 102) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3295⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4533 u29 29) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z5476 u22 22) u112 112),Z1625,Z1625⟩,⟨Z2665,(R Z6900 u64 64),Z2665,Z2665⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z4728,Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R (R Z5709 u29 29) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2867,(R Z7383 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z348 u72 72),(R Z4100 u106 106),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1342 90),(R Z5043 u106 106),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R Z5780 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),Z7748,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z592,(R (R Z4362 u22 22) u126 126),Z592,Z592⟩,⟨(R Z1514 u125 125),(R Z5291 u102 102),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u49 Z2523 49),(R Z5863 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4551 u29 29),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1671,(R Z5493 u22 22),Z1671,Z1671⟩,⟨(R u113 Z2714 113),Z7023,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3581⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R u87 Z1185 87),(R (R Z4958 u22 22) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2006,(R (R Z5725 u29 29) u102 102),Z2006,Z2006⟩,⟨Z2885,Z7455,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z408 1),Z4207,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R Z5213 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z5801,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3095,Z7778,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z709 78),(R Z4492 u106 106),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1553 78),(R Z5444 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2556 113),(R Z6747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3415⟩,⟨⟨(R u84 Z1020 84),Z4588,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1746,(R Z5653 u29 29),Z1746,Z1746⟩,⟨(R Z2783 u102 102),Z7159,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1040 84),(R Z4652 u106 106),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1815 107),(R Z5674 u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2818,(R Z7334 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1229 87),(R (R Z5004 u29 29) u102 102),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2057,(R (R (R Z5745 u29 29) u112 112) u126 126),Z2057,Z2057⟩,⟨Z2957,Z7646,Z2957,Z2957⟩⟩,⟨⟨(R u90 Z499 90),(R Z4321 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(R Z5259 u29 29),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5825 u102 102) u106 106),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3226,(R Z7839 u64 64),Z3226,Z3226⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4516 u29 29),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1608,(R Z5464 u22 22),Z1608,Z1608⟩,⟨Z2645,Z6852,Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z4696 u112 112),Z1093,Z1093⟩,⟨Z1873,(R (R Z5696 u106 106) u126 126),Z1873,Z1873⟩,⟨Z2844,(R Z7363 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z305 8),(R Z4064 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1284 90),(R Z5024 u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5765 u102 102),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u43 Z3015 43),Z7678,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4346 u22 22) u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u84 Z1448 84),Z5276,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2509 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4537 u29 29),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1636,(R (R Z5481 u22 22) u102 102),Z1636,Z1636⟩,⟨(R u84 Z2670 84),Z6937,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,(R Z4926 u29 29),Z1146,Z1146⟩,⟨Z1949,(R Z5713 u29 29),Z1949,Z1949⟩,⟨Z2871,(R (R Z7387 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u8 Z359 8),Z4106,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1346 90),(R Z5047 u112 112),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2228 107),(R Z5784 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,(R Z7762 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z605,(R Z4366 u22 22),Z605,Z605⟩,⟨(R (R Z1518 u77 77) u125 125),(R (R Z5301 u106 106) u126 126),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨(R u49 Z2528 49),(R Z5867 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4558 u102 102),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1675,(R (R (R Z5497 u22 22) u106 106) u126 126),Z1675,Z1675⟩,⟨Z2736,(R Z7056 u16 16),Z2736,Z2736⟩,Z3587⟩⟩,⟨⟨⟨Z156,Z3842,Z156,Z156⟩,⟨(R u87 Z1189 87),(R Z4962 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,(R (R Z5729 u29 29) u102 102),Z2021,Z2021⟩,⟨Z2889,Z7468,Z2889,Z2889⟩⟩,⟨⟨(R u1 Z420 1),(R Z4212 u29 29),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,(R (R Z5217 u22 22) u112 112),Z1366,Z1366⟩,⟨(R u43 Z2251 43),(R (R Z5805 u106 106) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3100,Z7787,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z714 78),Z4497,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5448 u22 22) u106 106),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u49 Z2576 49),(R Z6770 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩,⟨⟨(R u84 Z1024 84),(R Z4604 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1755,(R (R Z5657 u29 29) u106 106),Z1755,Z1755⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4668 u126 126),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1833,(R Z5678 u126 126),Z1833,Z1833⟩,⟨(R u87 Z2823 87),(R Z7339 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1236 87),(R Z5008 u29 29),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2061,(R Z5749 u29 29),Z2061,Z2061⟩,⟨(R Z2970 u26 26),Z7652,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4325 u22 22) u29 29),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1432,(R (R Z5263 u29 29) u112 112),Z1432,Z1432⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z5829 u102 102) u112 112),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 Z815 78),(R (R Z4521 u29 29) u102 102),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1612 87),(R (R Z5468 u22 22) u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2652 u20 20),Z6863,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z4704 u112 112) u126 126),Z1127,Z1127⟩,⟨Z1881,(R (R Z5700 u112 112) u126 126),Z1881,Z1881⟩,⟨Z2852,(R (R Z7369 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z318,(R Z4079 u29 29),Z318,Z318⟩,⟨Z1306,(R (R Z5030 u102 102) u106 106),Z1306,Z1306⟩,⟨Z2175,Z5770,Z2175,Z2175⟩,⟨(R u107 Z3028 107),(R Z7687 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z568,(R (R Z4351 u22 22) u112 112),Z568,Z568⟩,⟨(R u90 Z1452 90),Z5281,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2515 113),(R (R Z5854 u106 106) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u84 Z922 84),(R Z4542 u29 29),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5485 u22 22) u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u84 Z2674 84),Z6976,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1177 87),(R Z4932 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1959,(R (R Z5717 u29 29) u102 102),Z1959,Z1959⟩,⟨Z2876,(R (R Z7394 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z366 8),(R Z4116 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1350 90),(R Z5052 u126 126),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2239 107),(R Z5788 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u64 64),(R Z7767 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z613,(R Z4472 u29 29),Z613,Z613⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z5305 u112 112) u126 126),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u49 Z2532 49),(R Z5871 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3375⟩,⟨⟨(R u84 Z971 84),(R Z4570 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5501 u22 22) u112 112) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2748,(R (R Z7067 u16 16) u64 64),Z2748,Z2748⟩,Z3602⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨(R u87 Z1193 87),(R Z4991 u29 29),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R Z5733 u29 29) u112 112),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u49 Z2895 49),Z7506,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨Z1381,(R Z5221 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2278 107),(R (R Z5809 u112 112) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3104,(R Z7795 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z738,Z4503,Z738,Z738⟩,⟨Z1582,(R (R Z5452 u22 22) u126 126),Z1582,Z1582⟩,⟨(R u49 Z2587 49),(R Z6775 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3439⟩,⟨⟨(R u84 Z1028 84),Z4620,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z5661 u29 29) u126 126),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2793,Z7261,Z2793,Z2793⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1033 84),(R (R Z4632 u102 102) u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u43 Z1789 43),(R Z5667 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2810 u23 23),(R Z7301 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u84 Z187 84),Z3863,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1198 87),(R Z4996 u106 106),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,(R (R (R Z5738 u29 29) u106 106) u112 112),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z7551 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4236 u112 112),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1386,(R Z5252 u106 106),Z1386,Z1386⟩,⟨(R u45 Z2308 45),Z5815,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3119 45),Z7819,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,(R Z4508 u126 126),Z750,Z750⟩,⟨Z1601,(R (R Z5457 u22 22) u29 29),Z1601,Z1601⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u87 Z1072 87),(R Z4680 u106 106),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1850,(R Z5684 u102 102),Z1850,Z1850⟩,⟨(R u87 Z2831 87),(R Z7354 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z3954 u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨Z2066,Z5754,Z2066,Z2066⟩,⟨(R (R Z2993 u106 106) u126 126),Z7663,(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4330 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5268,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u49 Z2495 49),(R Z5834 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4529 u29 29) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R (R Z5473 u22 22) u102 102),Z1617,Z1617⟩,⟨Z2662,Z6872,Z2662,Z2662⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,Z4719,Z1134,Z1134⟩,⟨Z1887,Z5706,Z1887,Z1887⟩,⟨(R Z2864 u64 64),(R Z7379 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z344,Z4088,Z344,Z344⟩,⟨(R u90 Z1338 90),(R Z5037 u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2213 43),(R Z5776 u106 106),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),Z7737,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z589,(R Z4359 u22 22),Z589,Z589⟩,⟨(R u84 Z1459 84),(R (R Z5287 u102 102) u112 112),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u113 Z2520 113),(R Z5859 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩,⟨⟨(R u90 Z929 90),(R (R Z4548 u29 29) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1667,(R Z5490 u22 22),Z1667,Z1667⟩,⟨(R u49 Z2694 49),(R Z7008 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1182 87),(R (R Z4955 u22 22) u29 29),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1968 u46 46),(R Z5722 u29 29),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2881,Z7428,Z2881,Z2881⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4196 u22 22),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1356 90),(R Z5210 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2244 43),(R Z5797 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3089,Z7773,Z3089,Z3089⟩⟩,⟨⟨(R u45 Z633 45),(R Z4482 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1548 78),Z5311,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2553 113),(R Z6730 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩,⟨⟨(R u84 Z1017 84),(R Z4584 u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1731,(R (R Z5506 u22 22) u126 126),Z1731,Z1731⟩,⟨Z2773,Z7139,Z2773,Z2773⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1037 84),(R (R Z4644 u102 102) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u43 Z1802 43),Z5671,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2815,(R Z7326 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z199 1),Z3873,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u8 Z1221 8),Z5001,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2053 8),(R (R Z5742 u29 29) u106 106),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2947,Z7601,Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4248 u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1409,(R Z5256 u126 126),Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5819 u102 102),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7832 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4513 u29 29),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1605,(R (R Z5461 u22 22) u29 29),Z1605,Z1605⟩,⟨Z2628,Z6833,Z2628,Z2628⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),(R Z4693 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,Z5692,Z1859,Z1859⟩,⟨Z2840,(R Z7360 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5019 u126 126),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2081,(R (R Z5762 u102 102) u106 106),Z2081,Z2081⟩,⟨(R u43 Z3007 43),Z7674,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4340 u22 22) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1445,Z5273,Z1445,Z1445⟩,⟨(R u113 Z2506 113),(R (R Z5841 u106 106) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3297⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4534 u29 29) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1626,(R Z5478 u22 22),Z1626,Z1626⟩,⟨(R u84 Z2667 84),Z6905,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z1142,(R Z4732 u126 126),Z1142,Z1142⟩,⟨(R u45 Z1898 45),(R Z5710 u29 29),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2868,(R Z7384 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z354 8),(R Z4101 u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1343 90),(R Z5044 u106 106),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),(R (R Z5781 u112 112) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3047,(R Z7753 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z596,(R (R Z4363 u22 22) u126 126),Z596,Z596⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z5296 u126 126),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u49 Z2524 49),(R (R Z5864 u112 112) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4552 u29 29),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1672,(R (R (R Z5494 u22 22) u106 106) u112 112),Z1672,Z1672⟩,⟨(R u113 Z2720 113),(R Z7026 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R u87 Z1186 87),(R Z4959 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,(R (R (R Z5726 u29 29) u102 102) u106 106),Z2017,Z2017⟩,⟨Z2886,Z7457,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z411 1),Z4208,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1361,(R (R Z5214 u22 22) u102 102),Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R (R Z5802 u106 106) u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3096,(R Z7781 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z4493 u112 112),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u90 Z1556 90),(R Z5445 u22 22),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3417⟩,⟨⟨(R u84 Z1021 84),(R Z4592 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1748,(R Z5654 u29 29),Z1748,Z1748⟩,⟨(R (R Z2784 u102 102) u126 126),Z7160,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1041 84),(R Z4656 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1818 107),(R Z5675 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u87 Z2820 87),(R Z7335 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z211 1),Z3878,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1231 87),(R Z5005 u29 29),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2058 8),(R (R Z5746 u29 29) u112 112),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2958,Z7648,Z2958,Z2958⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4322 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(R (R Z5260 u29 29) u102 102),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5826 u102 102) u106 106) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7841 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4517 u29 29),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1609 87),(R (R Z5465 u22 22) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2649,(R Z6855 u64 64),Z2649,Z2649⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1122,(R Z4698 u112 112),Z1122,Z1122⟩,⟨Z1875,(R Z5697 u106 106),Z1875,Z1875⟩,⟨Z2846,(R Z7364 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z307 8),Z4076,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1286 90),Z5025,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R Z5766 u102 102) u126 126),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3016 43),(R Z7681 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4348 u22 22) u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1449,Z5278,Z1449,Z1449⟩,⟨(R u113 Z2510 113),(R Z5846 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3312 u126 126)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4538 u29 29),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5482 u22 22) u102 102) u106 106),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z4927,Z1147,Z1147⟩,⟨Z1950,(R Z5714 u29 29),Z1950,Z1950⟩,⟨Z2872,(R Z7388 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z360 8),Z4108,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1347 90),(R Z5048 u112 112),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2229 107),Z5785,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3068,Z7763,Z3068,Z3068⟩⟩,⟨⟨Z608,(R Z4367 u22 22),Z608,Z608⟩,⟨Z1519,(R Z5302 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2529 49),(R (R Z5868 u112 112) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4560 u102 102),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1676,(R (R Z5498 u22 22) u106 106),Z1676,Z1676⟩,⟨Z2737,(R Z7061 u16 16),Z2737,Z2737⟩,Z3598⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3843,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1190 87),(R Z4963 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,(R (R (R Z5730 u29 29) u102 102) u126 126),Z2022,Z2022⟩,⟨Z2891,(R Z7473 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z434 65),Z4213,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,(R Z5218 u22 22),Z1367,Z1367⟩,⟨(R u43 Z2252 43),(R Z5806 u106 106),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3101,(R Z7790 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),Z4498,(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1572,(R (R Z5449 u22 22) u112 112),Z1572,Z1572⟩,⟨(R u49 Z2577 49),(R Z6771 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3434⟩,⟨⟨(R u84 Z1025 84),Z4608,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1756,(R (R Z5658 u29 29) u112 112),Z1756,Z1756⟩,⟨Z2789,(R (R Z7187 u16 16) u64 64),Z2789,Z2789⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4672,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1837,Z5679,Z1837,Z1837⟩,⟨Z2827,(R Z7340 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3883,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u84 Z1238 84),(R Z5009 u29 29),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u8 Z2062 8),(R (R Z5750 u29 29) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2971 u26 26),Z7654,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4326 u22 22) u29 29),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5264 u29 29),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z5830 u102 102) u112 112) u126 126),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3237⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z4522 u29 29) u102 102),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u87 Z1613 87),(R Z5469 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2653 u20 20),(R Z6868 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R Z4706 u112 112),Z1128,Z1128⟩,⟨Z1882,(R Z5701 u112 112),Z1882,Z1882⟩,⟨Z2853,(R Z7371 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z340 87),(R Z4080 u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1334 90),(R (R Z5031 u102 102) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2176 u46 46),(R Z5772 u126 126),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3031 107),(R Z7704 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z579,(R (R Z4352 u22 22) u112 112),Z579,Z579⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5282,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u113 Z2516 113),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4544 u29 29),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1657,(R (R (R Z5486 u22 22) u102 102) u126 126),Z1657,Z1657⟩,⟨Z2681,(R Z6981 u64 64),Z2681,Z2681⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1178 87),Z4933,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1962,(R Z5718 u29 29),Z1962,Z1962⟩,⟨Z2877,(R (R Z7396 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z369 8),Z4120,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1351 90),Z5053,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2240 107),(R (R Z5790 u102 102) u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3076,(R Z7768 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z614,Z4476,Z614,Z614⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5306 u112 112),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2549 113),(R Z6597 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3378⟩,⟨⟨(R u87 Z979 87),(R Z4572 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5502 u22 22) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2751,Z7072,Z2751,Z2751⟩,Z3604⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3858,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1194 87),Z4992,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5734 u29 29),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u49 Z2902 49),Z7533,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z463,(R Z4224 u102 102),Z463,Z463⟩,⟨Z1382,(R Z5247 u29 29),Z1382,Z1382⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5810 u112 112),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u45 Z3108 45),(R Z7796 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4504,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R Z5453 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2588 49),(R Z6777 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3445⟩,⟨⟨(R u84 Z1029 84),(R Z4624 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1780 u102 102),(R Z5662 u29 29),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2795,(R Z7264 u64 64),Z2795,Z2795⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),(R Z4636 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1792 43),Z5668,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2811 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1199 87),(R Z4997 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,(R (R Z5739 u29 29) u106 106),Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z7562,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4240,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1388,(R Z5253 u112 112),Z1388,Z1388⟩,⟨(R u45 Z2309 45),(R Z5816 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3176,Z7821,Z3176,Z3176⟩⟩,⟨⟨Z755,Z4509,Z755,Z755⟩,⟨Z1602,(R (R (R Z5458 u22 22) u29 29) u106 106),Z1602,Z1602⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z4684 u106 106),Z1076,Z1076⟩,⟨Z1853,(R (R Z5685 u102 102) u126 126),Z1853,Z1853⟩,⟨(R u87 Z2832 87),(R Z7355 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z281 78),(R Z3966 u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5015 u106 106),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u8 Z2067 8),(R Z5756 u112 112),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2999,Z7667,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),(R Z4331 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1442 90),(R Z5269 u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u49 Z2496 49),(R (R Z5835 u102 102) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4530 u29 29) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1618 87),(R Z5474 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u84 Z2663 84),(R Z6873 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,Z4720,Z1136,Z1136⟩,⟨Z1888,(R Z5707 u126 126),Z1888,Z1888⟩,⟨(R Z2865 u64 64),(R Z7380 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4092 u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1340 90),(R Z5040 u126 126),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2214 43),(R Z5778 u106 106),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R Z7740 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4360 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1497,(R Z5288 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2521 113),(R (R Z5860 u106 106) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩,⟨⟨Z936,(R Z4549 u29 29),Z936,Z936⟩,⟨Z1669,(R Z5491 u22 22),Z1669,Z1669⟩,⟨(R u49 Z2700 49),Z7016,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1183 87),(R Z4956 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1969 u46 46),(R (R Z5723 u29 29) u126 126),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2882,Z7445,Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4205,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1358 90),(R (R Z5211 u22 22) u29 29),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2245 43),Z5799,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3090,(R Z7775 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R Z4484 u102 102),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R u90 Z1550 90),(R Z5312 u126 126),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2554 113),(R Z6732 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩,⟨⟨(R u84 Z1018 84),Z4585,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1742,(R Z5507 u22 22),Z1742,Z1742⟩,⟨(R (R Z2781 u102 102) u126 126),Z7141,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1038 84),(R Z4646 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u43 Z1804 43),(R Z5672 u102 102),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2816,(R (R Z7331 u16 16) u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5002 u29 29),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2054,(R (R Z5743 u29 29) u112 112),Z2054,Z2054⟩,⟨Z2949,(R Z7604 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z496 78),Z4250,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,Z5257,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7836 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z4514 u29 29),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R u87 Z1606 87),(R (R (R Z5462 u22 22) u29 29) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2633,Z6842,Z2633,Z2633⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),(R Z4694 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,(R (R Z5693 u106 106) u112 112),Z1862,Z1862⟩,⟨Z2841,(R (R Z7361 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z302 8),(R Z4061 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1281 90),Z5022,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z5763 u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3009 43),Z7676,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4341 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1446,Z5274,Z1446,Z1446⟩,⟨(R u113 Z2507 113),(R Z5843 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3299⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z4535 u29 29) u112 112),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1627,(R (R Z5479 u22 22) u126 126),Z1627,Z1627⟩,⟨Z2668,(R Z6926 u16 16),Z2668,Z2668⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1143,(R Z4922 u22 22),Z1143,Z1143⟩,⟨(R u45 Z1899 45),(R (R Z5711 u29 29) u106 106),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2869,(R Z7385 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z356 8),(R Z4103 u112 112),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1344 90),(R (R Z5045 u106 106) u126 126),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2224 43),(R Z5782 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,(R Z7758 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z597,(R (R Z4364 u22 22) u126 126),Z597,Z597⟩,⟨(R (R Z1516 u77 77) u125 125),(R (R Z5298 u106 106) u112 112),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u49 Z2525 49),(R Z5865 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨(R Z960 u20 20),Z4556,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1673,(R (R Z5495 u22 22) u106 106),Z1673,Z1673⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7033 u64 64),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3583⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3835,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1187 87),(R (R Z4960 u22 22) u106 106),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,(R (R (R Z5727 u29 29) u102 102) u112 112),Z2018,Z2018⟩,⟨Z2887,(R Z7460 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z414 1),(R Z4209 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R Z5215 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z5803 u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3097,Z7783,Z3097,Z3097⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z4495 u112 112),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5446 u22 22) u102 102),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2558 113),(R Z6767 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3418⟩,⟨⟨(R u84 Z1022 84),(R Z4600 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1749,(R (R Z5655 u29 29) u102 102),Z1749,Z1749⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7162 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4660,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u107 Z1827 107),Z5676,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2821,(R Z7337 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R Z5006 u29 29) u106 106),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u8 Z2059 8),(R Z5747 u29 29),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2960,Z7650,Z2960,Z2960⟩⟩,⟨⟨Z512,(R Z4323 u22 22),Z512,Z512⟩,⟨Z1420,(R Z5261 u29 29),Z1420,Z1420⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z5827 u102 102) u106 106),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7847 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4519 u29 29),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1610,(R Z5466 u22 22),Z1610,Z1610⟩,⟨(R Z2650 u20 20),Z6856,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z4700 u112 112),Z1124,Z1124⟩,⟨Z1876,(R Z5698 u112 112),Z1876,Z1876⟩,⟨Z2847,(R Z7366 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z309 8),(R Z4077 u29 29),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1287 90),(R Z5027 u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5767 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7684 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z565,(R (R Z4349 u22 22) u112 112),Z565,Z565⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5279 u106 106),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u113 Z2511 113),(R Z5850 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3313 u112 112) u126 126)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4539 u29 29),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5483 u22 22) u102 102) u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u84 Z2672 84),(R Z6970 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1175 87),(R Z4929 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1955,(R (R Z5715 u29 29) u126 126),Z1955,Z1955⟩,⟨Z2874,(R (R Z7391 u16 16) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z363 8),Z4112,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1348 90),(R (R Z5049 u112 112) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2230 107),(R Z5786 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),(R Z7765 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z609,(R Z4368 u22 22),Z609,Z609⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z5303 u112 112),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2530 49),(R Z5869 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4564,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1677,(R (R Z5499 u22 22) u112 112),Z1677,Z1677⟩,⟨Z2742,(R Z7062 u16 16),Z2742,Z2742⟩,Z3599⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3845,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1191 87),(R (R Z4964 u22 22) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2029,(R (R Z5731 u29 29) u102 102),Z2029,Z2029⟩,⟨Z2892,Z7475,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z440 65),Z4215,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5219 u22 22),Z1371,Z1371⟩,⟨(R u107 Z2276 107),(R Z5807 u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3102,Z7791,Z3102,Z3102⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z4500,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨Z1578,(R Z5450 u22 22),Z1578,Z1578⟩,⟨(R u49 Z2578 49),(R Z6772 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3436⟩,⟨⟨(R u84 Z1026 84),Z4612,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1773,(R Z5659 u29 29),Z1773,Z1773⟩,⟨Z2790,Z7232,Z2790,Z2790⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4674 u106 106) u112 112),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1840,(R (R Z5681 u102 102) u106 106),Z1840,Z1840⟩,⟨(R u87 Z2828 87),(R (R Z7342 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u84 Z1240 84),(R (R Z5010 u29 29) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2063,(R Z5751 u29 29),Z2063,Z2063⟩,⟨(R Z2972 u26 26),Z7656,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4327 u22 22) u29 29),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5265 u29 29),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u49 Z2490 49),(R (R Z5831 u102 102) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4523 u29 29) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R Z5470 u22 22),Z1614,Z1614⟩,⟨(R Z2654 u20 20),Z6869,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1130,(R Z4708 u112 112),Z1130,Z1130⟩,⟨Z1884,Z5702,Z1884,Z1884⟩,⟨Z2856,(R (R Z7376 u16 16) u64 64),Z2856,Z2856⟩⟩,⟨⟨Z341,Z4081,Z341,Z341⟩,⟨(R u90 Z1335 90),(R Z5032 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2177 u46 46),Z5773,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u107 Z3033 107),(R Z7732 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4356 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5283 u126 126),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u113 Z2517 113),(R (R Z5856 u106 106) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z4545 u29 29) u126 126),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1658,(R (R Z5487 u22 22) u102 102),Z1658,Z1658⟩,⟨(R u49 Z2682 49),Z6995,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1179 87),(R Z4935 u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1964 u46 46),(R (R Z5719 u29 29) u106 106),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2878,(R (R Z7397 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z372 8),(R Z4193 u22 22),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1353 90),(R Z5054 u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z5791 u102 102) u112 112),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨(R Z3077 u64 64),Z7770,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z615,Z4477,Z615,Z615⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5307,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2550 113),(R Z6599 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3380⟩,⟨⟨(R u87 Z980 87),Z4574,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5503 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2756 u22 22),Z7109,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3859,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1195 87),Z4993,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z5735 u29 29),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u49 Z2908 49),Z7535,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z474,Z4228,Z474,Z474⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z5812 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 Z3111 45),Z7797,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4505 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5454 u22 22) u29 29),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u49 Z2591 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩,⟨⟨(R u84 Z1030 84),(R (R Z4626 u102 102) u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1781 u106 106),Z5663,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2801,Z7272,Z2801,Z2801⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37211 ok37211)
