import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30250 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204071) (lf 8317830993846334) (lf 3589)) (node (lf 10492234943714850) (lf 27425583180) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 60658375) (lf 58783796) (lf 60658375) (lf 60658375)) (node (lf 62770887) (lf 6274932737073172) (lf 62770887) (lf 62770887))) (node (node (lf 27022144137) (lf 204137) (lf 27022144137) (lf 27022144137)) (node (lf 32123999887) (lf 32252164208) (lf 32123999887) (lf 32123999887)) (node (lf 106063) (lf 15346759126024) (lf 106063) (lf 106063)) (node (lf 17075330639) (lf 6697971986495524) (lf 17075330639) (lf 17075330639))) (node (node (lf 40184453) (lf 42810420) (lf 40184453) (lf 40184453)) (node (lf 15717386773) (lf 17483242732628) (lf 15717386773) (lf 15717386773)) (node (lf 61017) (lf 16386429344872) (lf 61017) (lf 61017)) (node (lf 32408720049) (lf 12942094397482) (lf 32408720049) (lf 32408720049))) (node (node (lf 11842341913732) (lf 16517144830006) (lf 11842341913732) (lf 11842341913732)) (node (lf 16545327) (lf 14043782879290) (lf 16545327) (lf 16545327)) (node (lf 115423) (lf 8386818101245960) (lf 115423) (lf 115423)) (node (lf 65922747) (lf 6697973865543730) (lf 65922747) (lf 65922747)))) (node (node (node (lf 75403) (lf 214327) (lf 9023445002147920) (lf 75403)) (node (lf 46488235) (lf 23393794094) (lf 46488235) (lf 46488235)) (node (lf 31327621831) (lf 17484859636790) (lf 31327621831) (lf 31327621831)) (node (lf 32407670473) (lf 7331288541329428) (lf 32407670473) (lf 32407670473))) (node (node (lf 44899979) (lf 218023) (lf 44899979) (lf 44899979)) (node (lf 29647407) (lf 27425586252) (lf 29647407) (lf 29647407)) (node (lf 7825252091006094) (lf 15349719267364) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288293583) (lf 8389845516341284) (lf 34288293583) (lf 34288293583))) (node (node (lf 20574972553) (lf 34134113406) (lf 20574972553) (lf 20574972553)) (node (lf 25683650199) (lf 17477876644904) (lf 25683650199) (lf 25683650199)) (node (lf 114327) (lf 6274106492733448) (lf 114327) (lf 114327)) (node (lf 64875251) (lf 9023577340828714) (lf 64875251) (lf 64875251))) (node (node (lf 31052354215) (lf 17482170301516) (lf 31052354215) (lf 31052354215)) (node (lf 34275684015) (lf 17482172660812) (lf 34275684015) (lf 34275684015)) (node (lf 58987) (lf 9023160460562440) (lf 58987) (lf 58987)) (node (lf 6886012573489609790) (lf 15968178829368) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 51712645) (lf 206149) (lf 51712645) (lf 51712645)) (node (lf 89647) (lf 16517141946422) (lf 89647) (lf 89647)) (node (lf 8177645701663880) (lf 8458294947518536) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 6626091413294116) (lf 29152811) (lf 29152811))) (node (node (lf 27829018247) (lf 210303) (lf 27829018247) (lf 27829018247)) (node (lf 15449483827) (lf 24469072948) (lf 15449483827) (lf 15449483827)) (node (lf 32401366733) (lf 15352406777904) (lf 32401366733) (lf 32401366733)) (node (lf 15195757137) (lf 9019316196368422) (lf 15195757137) (lf 15195757137))) (node (node (lf 49100427) (lf 45152323) (lf 49100427) (lf 49100427)) (node (lf 95803) (lf 8458290652551208) (lf 95803) (lf 95803)) (node (lf 47691) (lf 8385306272746504) (lf 47691) (lf 47691)) (node (lf 126583) (lf 6697973597108272) (lf 126583) (lf 126583))) (node (node (lf 14105727527) (lf 17487002139760) (lf 14105727527) (lf 14105727527)) (node (lf 31289) (lf 16516057688110) (lf 31289) (lf 31289)) (node (lf 100003) (lf 7330463102296078) (lf 100003) (lf 100003)) (node (lf 33881713) (lf 17624968783928) (lf 33881713) (lf 33881713)))) (node (node (node (lf 39657095) (lf 211285) (lf 39657095) (lf 39657095)) (node (lf 5444222897855679502) (lf 14595949373516) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 11688645606021706) (lf 30118312012) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12814822679300172) (lf 8597103459721252) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 41521) (lf 25007304762) (lf 41521) (lf 41521)) (node (lf 15718443571) (lf 17479216200758) (lf 15718443571) (lf 15718443571)) (node (lf 124627) (lf 15971287879740) (lf 124627) (lf 124627)) (node (lf 15194169905) (lf 8175853332626470) (lf 15194169905) (lf 15194169905))) (node (node (lf 18979) (lf 27691621428) (lf 18979) (lf 18979)) (node (lf 6697975103968410) (lf 23399036974) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 108187) (lf 9019312169836552) (lf 108187) (lf 108187)) (node (lf 67490521) (lf 8317829114798128) (lf 67490521) (lf 67490521))) (node (node (lf 31317118629) (lf 34132799614) (lf 31317118629) (lf 31317118629)) (node (lf 5840189336398889988) (lf 30112508980) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64346853) (lf 8388193296097294) (lf 64346853) (lf 64346853)) (node (lf 213265) (lf 8599305704218684) (lf 213265) (lf 213265))))) (node (node (node (node (lf 9735) (lf 199979) (lf 8319480261300286) (lf 9735)) (node (lf 25144679083) (lf 32257421424) (lf 25144679083) (lf 25144679083)) (node (lf 8106588688450694) (lf 15418175026230) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 9019313780449300) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7048439726935172) (lf 200045) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 32128196239) (lf 12529534790696) (lf 32128196239) (lf 32128196239)) (node (lf 6020685853485732878) (lf 14525078206472) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6597710796861000782) (lf 8316453114640420) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 14588969297028) (lf 25007307834) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664854567) (lf 32253737072) (lf 7664854567) (lf 7664854567)) (node (lf 60951) (lf 6624438387743752) (lf 60951) (lf 60951)) (node (lf 34557252305) (lf 8175716430542890) (lf 34557252305) (lf 34557252305))) (node (node (lf 15691169481860) (lf 17480967322678) (lf 15691169481860) (lf 15691169481860)) (node (lf 33324591) (lf 25009649722) (lf 33324591) (lf 33324591)) (node (lf 34553051857) (lf 7331424369671176) (lf 34553051857) (lf 34553051857)) (node (lf 17346914877) (lf 8386823738390578) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 99987) (lf 212283) (lf 8601235755161704) (lf 99987)) (node (lf 31859235499) (lf 26883428404) (lf 31859235499) (lf 31859235499)) (node (lf 31327621829) (lf 13768892387386) (lf 31327621829) (lf 31327621829)) (node (lf 63296229) (lf 9020138414176276) (lf 63296229) (lf 63296229))) (node (node (lf 105099) (lf 205173) (lf 105099) (lf 105099)) (node (lf 57905) (lf 32257424496) (lf 57905) (lf 57905)) (node (lf 107089) (lf 16246159497252) (lf 107089) (lf 107089)) (node (lf 34288291503) (lf 8601226628356132) (lf 34288291503) (lf 34288291503))) (node (node (lf 29031214228) (lf 45172276) (lf 29031214228) (lf 29031214228)) (node (lf 33201942183) (lf 11979770059816) (lf 33201942183) (lf 33201942183)) (node (lf 8670640303869078) (lf 7329637663262728) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64874163) (lf 6908392636441648) (lf 64874163) (lf 64874163))) (node (node (lf 6415535501558918) (lf 27700033614) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17480431529134) (lf 27694004302) (lf 17480431529134) (lf 17480431529134)) (node (lf 124645) (lf 6203738553337870) (lf 124645) (lf 124645)) (node (lf 34560929519) (lf 17617452562488) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 43330181) (lf 216393) (lf 43330181) (lf 43330181)) (node (lf 6589009423) (lf 14043777636410) (lf 6589009423) (lf 6589009423)) (node (lf 28089931) (lf 16522791673928) (lf 28089931) (lf 28089931)) (node (lf 62248619) (lf 8385310030842916) (lf 62248619) (lf 62248619))) (node (node (lf 14179603649670) (lf 217471) (lf 14179603649670) (lf 14179603649670)) (node (lf 25146779283) (lf 58801204) (lf 25146779283) (lf 25146779283)) (node (lf 30253882057) (lf 16383601597488) (lf 30253882057) (lf 30253882057)) (node (lf 15195755057) (lf 13078997004326) (lf 15195755057) (lf 15195755057))) (node (node (lf 96917) (lf 14044991363118) (lf 96917) (lf 96917)) (node (lf 8202769947) (lf 30108874792) (lf 8202769947) (lf 8202769947)) (node (lf 38427) (lf 7330049980126216) (lf 38427) (lf 38427)) (node (lf 126695) (lf 8316454725253168) (lf 126695) (lf 126695))) (node (node (lf 7663276581) (lf 45169816) (lf 7663276581) (lf 7663276581)) (node (lf 29233) (lf 15420051984430) (lf 29233) (lf 29233)) (node (lf 30724709) (lf 12938336301070) (lf 30724709) (lf 30724709)) (node (lf 67494625) (lf 8316593774820412) (lf 67494625) (lf 67494625)))) (node (node (node (lf 52252295) (lf 218453) (lf 52252295) (lf 52252295)) (node (lf 32124526251) (lf 17482167417932) (lf 32124526251) (lf 32124526251)) (node (lf 31863445189) (lf 30118836302) (lf 31863445189) (lf 31863445189)) (node (lf 32408721069) (lf 6697284791723044) (lf 32408721069) (lf 32408721069))) (node (node (lf 39660179) (lf 27700047950) (lf 39660179) (lf 39660179)) (node (lf 7126927893) (lf 25005979706) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214411523140) (lf 17617452574268) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6633810030940430384) (lf 9021515219640358) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 84643) (lf 58803764) (lf 84643) (lf 84643)) (node (lf 8809037429298330) (lf 28499290164) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 8811378329097370) (lf 8597237140579336) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33081643224) (lf 8389847126954032) (lf 33081643224) (lf 33081643224))) (node (node (lf 23800924809) (lf 13766483808296) (lf 23800924809) (lf 23800924809)) (node (lf 28641168005) (lf 30113559604) (lf 28641168005) (lf 28641168005)) (node (lf 64342693) (lf 9023161265868814) (lf 64342693) (lf 64342693)) (node (lf 198933) (lf 8600954971672636) (lf 198933) (lf 198933))))) (node (node (node (node (lf 71301) (lf 216367) (lf 9023442586228798) (lf 71301)) (node (lf 31590275755) (lf 12530338524206) (lf 31590275755) (lf 31590275755)) (node (lf 14112033289) (lf 7473130105772086) (lf 14112033289) (lf 14112033289)) (node (lf 15194165801) (lf 8597238751192084) (lf 15194165801) (lf 15194165801))) (node (node (lf 11279883) (lf 197999) (lf 11279883) (lf 11279883)) (node (lf 8386960926004366) (lf 30108892200) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32132931275) (lf 15972884860936) (lf 32132931275) (lf 32132931275)) (node (lf 32409245391) (lf 8175853064191012) (lf 32409245391) (lf 32409245391))) (node (node (lf 40185479) (lf 27700051022) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 12530074283048) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 8594763239398408) (lf 111303) (lf 111303)) (node (lf 9023792654438608) (lf 9020141366966314) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 5299825684777029154) (lf 17479754382394) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062194735) (lf 16519563108424) (lf 17062194735) (lf 17062194735)) (node (lf 17622443342040) (lf 9020686559381512) (lf 17622443342040) (lf 17622443342040)) (node (lf 6849983639570135100) (lf 8316592432643122) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 9703941) (lf 211265) (lf 9023997979191400) (lf 9703941)) (node (lf 31856089765) (lf 32252158004) (lf 31856089765) (lf 31856089765)) (node (lf 31325522569) (lf 15421665749050) (lf 31325522569) (lf 31325522569)) (node (lf 63296201) (lf 8599300335509524) (lf 63296201) (lf 63296201))) (node (node (lf 27425576068) (lf 201607) (lf 27425576068) (lf 27425576068)) (node (lf 32392960681) (lf 12530340097070) (lf 32392960681) (lf 32392960681)) (node (lf 21274185) (lf 15349719791654) (lf 21274185) (lf 21274185)) (node (lf 8953355324476590) (lf 8174478943081510) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 81563) (lf 28499330644) (lf 81563) (lf 81563)) (node (lf 16929599868054) (lf 22581110824) (lf 16929599868054) (lf 16929599868054)) (node (lf 111317) (lf 9018487536109576) (lf 111317) (lf 111317)) (node (lf 16807945813) (lf 12942899703856) (lf 16807945813) (lf 16807945813))) (node (node (lf 8104935922943110) (lf 17483244043348) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8949980942916766) (lf 17483246402644) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 124647) (lf 6626088460504078) (lf 124647) (lf 124647)) (node (lf 9024756340350174) (lf 16795500060728) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 3936775) (lf 216397) (lf 3936775) (lf 3936775)) (node (lf 6319525391) (lf 25004406842) (lf 6319525391) (lf 6319525391)) (node (lf 8247326714725514) (lf 7473270497516620) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65918635) (lf 8174478674646052) (lf 65918635) (lf 65918635))) (node (node (lf 12852745) (lf 51199128) (lf 12852745) (lf 12852745)) (node (lf 12806297306258) (lf 12806291747894) (lf 12806297306258) (lf 12806297306258)) (node (lf 15421268400328) (lf 28369254456) (lf 15421268400328) (lf 15421268400328)) (node (lf 17343765097) (lf 6697972254930982) (lf 17343765097) (lf 17343765097))) (node (node (lf 25677346447) (lf 16518892544046) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048293930) (lf 12530343767086) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113355) (lf 12112896221192) (lf 113355) (lf 113355)) (node (lf 66973415) (lf 7331429738380336) (lf 66973415) (lf 66973415))) (node (node (lf 14107824677) (lf 25005994042) (lf 14107824677) (lf 14107824677)) (node (lf 11267803498704944) (lf 14179598638126) (lf 11267803498704944) (lf 11267803498704944)) (node (lf 28625445) (lf 7331287736023054) (lf 28625445) (lf 28625445)) (node (lf 201987) (lf 7331843665856572) (lf 201987) (lf 201987)))) (node (node (node (lf 19141125) (lf 215387) (lf 19141125) (lf 19141125)) (node (lf 25682075279) (lf 17482435853390) (lf 25682075279) (lf 25682075279)) (node (lf 31864494789) (lf 30120409172) (lf 31864494789) (lf 31864494789)) (node (lf 32408705709) (lf 12941289091108) (lf 32408705709) (lf 32408705709))) (node (node (lf 7400970914441363) (lf 32263450736) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8202250773) (lf 14595950946380) (lf 8202250773) (lf 8202250773)) (node (lf 32940337861) (lf 15972899016766) (lf 32940337861) (lf 32940337861)) (node (lf 32409246385) (lf 6274935689863210) (lf 32409246385) (lf 32409246385))) (node (node (lf 84517) (lf 42793012) (lf 84517) (lf 84517)) (node (lf 32799291) (lf 12806295417910) (lf 32799291) (lf 32799291)) (node (lf 59095765) (lf 15961199505416) (lf 59095765) (lf 59095765)) (node (lf 33356411) (lf 9023440707180592) (lf 33356411) (lf 33356411))) (node (node (lf 12117354301576) (lf 30108889128) (lf 12117354301576) (lf 12117354301576)) (node (lf 7473132551373956) (lf 14595931543604) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 11289873106964) (lf 27577895) (lf 27577895)) (node (lf 199973) (lf 9023442317793340) (lf 199973) (lf 199973))))) (node (node (node (node (lf 71303) (lf 202035) (lf 8319482677219408) (lf 71303)) (node (lf 8245123388097674) (lf 14179605978158) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877871624) (lf 15421664700470) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12673603213496360) (lf 14313536385044) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 79499) (lf 209263) (lf 79499) (lf 79499)) (node (lf 12869161) (lf 23399054382) (lf 12869161) (lf 12869161)) (node (lf 27836386959) (lf 14523474927652) (lf 27836386959) (lf 27836386959)) (node (lf 32409243311) (lf 8317827504185380) (lf 32409243311) (lf 32409243311))) (node (node (lf 41758343) (lf 32255065200) (lf 41758343) (lf 41758343)) (node (lf 5588619561984091174) (lf 14591658600488) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126675) (lf 9017388024473608) (lf 126675) (lf 126675)) (node (lf 9023792653377712) (lf 8317828309491754) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 24607806119) (lf 14595952257100) (lf 24607806119) (lf 24607806119)) (node (lf 25684696735) (lf 14595954616396) (lf 25684696735) (lf 25684696735)) (node (lf 54885) (lf 8599298724896776) (lf 54885) (lf 54885)) (node (lf 17347436095) (lf 9023990731434034) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 18106885) (lf 198981) (lf 9023998784497774) (lf 18106885)) (node (lf 49633957) (lf 13768362856502) (lf 49633957) (lf 49633957)) (node (lf 8177645701663940) (lf 8953348182564922) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8460291869348008) (lf 9023986704902164) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27824823947) (lf 215421) (lf 27824823947) (lf 27824823947)) (node (lf 32258743468) (lf 30110465070) (lf 32258743468) (lf 32258743468)) (node (lf 29663821) (lf 29976719408) (lf 29663821) (lf 29663821)) (node (lf 8953285932850350) (lf 6626778876502054) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41760403) (lf 32257427056) (lf 41760403) (lf 41760403)) (node (lf 7664855593) (lf 15418171356200) (lf 7664855593) (lf 7664855593)) (node (lf 59093657) (lf 6626087655197704) (lf 59093657) (lf 59093657)) (node (lf 13097123361892404) (lf 16241447170096) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 5513169417) (lf 58803836) (lf 5513169417) (lf 5513169417)) (node (lf 32313) (lf 32257407088) (lf 32313) (lf 32313)) (node (lf 120515) (lf 9018900658279438) (lf 120515) (lf 120515)) (node (lf 8989227831901374) (lf 17623358165048) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 37556871) (lf 215375) (lf 37556871) (lf 37556871)) (node (lf 14910510607) (lf 30117277768) (lf 14910510607) (lf 14910510607)) (node (lf 14654151237) (lf 8458845240207436) (lf 14654151237) (lf 14654151237)) (node (lf 15195228749) (lf 6626778608066596) (lf 15195228749) (lf 15195228749))) (node (node (lf 21258767) (lf 26218147886) (lf 21258767) (lf 21258767)) (node (lf 8527424342803602) (lf 14592998156342) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16522794080456) (lf 15349993995324) (lf 16522794080456) (lf 16522794080456)) (node (lf 17343765041) (lf 8316453383075878) (lf 17343765041) (lf 17343765041))) (node (node (lf 15281266963598) (lf 24470383668) (lf 15281266963598) (lf 15281266963598)) (node (lf 25416263323) (lf 14179611221038) (lf 25416263323) (lf 25416263323)) (node (lf 128735) (lf 7330462296989704) (lf 128735) (lf 128735)) (node (lf 64875241) (lf 9020279611227184) (lf 64875241) (lf 64875241))) (node (node (lf 14105727497) (lf 28495654996) (lf 14105727497) (lf 14105727497)) (node (lf 104131) (lf 17484857539630) (lf 104131) (lf 104131)) (node (lf 62247653) (lf 8597925140658190) (lf 62247653) (lf 62247653)) (node (lf 209815) (lf 9020693538703420) (lf 209815) (lf 209815)))) (node (node (node (lf 27017941639) (lf 207203) (lf 27017941639) (lf 27017941639)) (node (lf 23533014671) (lf 17483241159764) (lf 23533014671) (lf 23533014671)) (node (lf 58038981) (lf 17487018130544) (lf 58038981) (lf 58038981)) (node (lf 16524545464492) (lf 16239836557348) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 18977863510532) (lf 51196028) (lf 18977863510532) (lf 18977863510532)) (node (lf 15718443541) (lf 27690334286) (lf 15718443541) (lf 15718443541)) (node (lf 7755433910044820) (lf 17620560576592) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255345) (lf 7330466860392490) (lf 34557255345) (lf 34557255345))) (node (node (lf 5263726380768838660) (lf 12806293058614) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49641133) (lf 14593001826358) (lf 49641133) (lf 49641133)) (node (lf 113365) (lf 6909074462504968) (lf 113365) (lf 113365)) (node (lf 33355323) (lf 13080607617074) (lf 33355323) (lf 33355323))) (node (node (lf 15966585310344) (lf 23399051310) (lf 15966585310344) (lf 15966585310344)) (node (lf 101959) (lf 30118812724) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 8174064210298900) (lf 62771943) (lf 62771943)) (node (lf 208165) (lf 7331843934292030) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 5637) (lf 207143) (lf 8388199738548286) (lf 5637)) (node (lf 10492233332311050) (lf 27694018638) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 52792967) (lf 34150087732) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 12114506833940) (lf 62770855) (lf 62770855))) (node (node (lf 11565309168772) (lf 207209) (lf 11565309168772) (lf 11565309168772)) (node (lf 25681546895) (lf 17486999256176) (lf 25681546895) (lf 25681546895)) (node (lf 14919441935) (lf 14523467587592) (lf 14919441935) (lf 14919441935)) (node (lf 17075330607) (lf 6909078220601380) (lf 17075330607) (lf 17075330607))) (node (node (lf 55915157) (lf 51199028) (lf 55915157) (lf 55915157)) (node (lf 5552520258781471764) (lf 32271055984) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 45591) (lf 16386966215788) (lf 45591) (lf 45591)) (node (lf 34557254353) (lf 6697972791801898) (lf 34557254353) (lf 34557254353))) (node (node (lf 15691170269858) (lf 16518894641206) (lf 15691170269858) (lf 15691170269858)) (node (lf 33324603) (lf 14181221833786) (lf 33324603) (lf 33324603)) (node (lf 114383) (lf 8597924335351816) (lf 114383) (lf 114383)) (node (lf 65918651) (lf 6909080099649586) (lf 65918651) (lf 65918651)))) (node (node (node (lf 83595) (lf 198969) (lf 9023582441102416) (lf 83595)) (node (lf 31856089771) (lf 17478140886062) (lf 31856089771) (lf 31856089771)) (node (lf 28104298121) (lf 16517134606390) (lf 28104298121) (lf 28104298121)) (node (lf 32407670441) (lf 8175713477752852) (lf 32407670441) (lf 32407670441))) (node (node (lf 53288587) (lf 219505) (lf 53288587) (lf 53288587)) (node (lf 25129) (lf 27694021710) (lf 25129) (lf 25129)) (node (lf 8389164252632206) (lf 14525353983012) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293551) (lf 8600951750447140) (lf 34288293551) (lf 34288293551))) (node (node (lf 29165431433) (lf 34142502014) (lf 29165431433) (lf 29165431433)) (node (lf 33201942195) (lf 11979751185448) (lf 33201942195) (lf 33201942195)) (node (lf 126663) (lf 11288262494216) (lf 126663) (lf 126663)) (node (lf 65923827) (lf 9023989657692202) (lf 65923827) (lf 65923827))) (node (node (lf 24607805063) (lf 17482178690124) (lf 24607805063) (lf 24607805063)) (node (lf 34275683999) (lf 14596223051854) (lf 34275683999) (lf 34275683999)) (node (lf 6381115388755739682) (lf 8601222870259720) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560931575) (lf 16243057784888) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 76421) (lf 209221) (lf 76421) (lf 76421)) (node (lf 6589011495) (lf 24467535926) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701662856) (lf 15420864109640) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773995) (lf 6696460157996068) (lf 62773995) (lf 62773995))) (node (node (lf 27829026447) (lf 211867) (lf 27829026447) (lf 27829026447)) (node (lf 5516420955310679586) (lf 25005945908) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883081) (lf 15971284734000) (lf 30253883081) (lf 30253883081)) (node (lf 15195757105) (lf 12254361707558) (lf 15195757105) (lf 15195757105))) (node (node (lf 79509) (lf 51206268) (lf 79509) (lf 79509)) (node (lf 8471737907) (lf 15420855721000) (lf 8471737907) (lf 8471737907)) (node (lf 63069) (lf 9018624975064072) (lf 63069) (lf 63069)) (node (lf 33353271) (lf 6909079831214128) (lf 33353271) (lf 33353271))) (node (node (lf 7661178377) (lf 17487010528368) (lf 7661178377) (lf 7661178377)) (node (lf 33847865) (lf 15417636056110) (lf 33847865) (lf 33847865)) (node (lf 8530729332999330) (lf 8315625528123406) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 33880689) (lf 6909218880781372) (lf 33880689) (lf 33880689)))) (node (node (node (lf 43851399) (lf 212309) (lf 43851399) (lf 43851399)) (node (lf 23802500775) (lf 30118326348) (lf 23802500775) (lf 23802500775)) (node (lf 11688645606021700) (lf 17484865403980) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12815647716463692) (lf 9019315927932964) (lf 12815647716463692) (lf 12815647716463692))) (node (node (lf 18702447680520) (lf 26886352968) (lf 18702447680520) (lf 18702447680520)) (node (lf 8201201189) (lf 14593535027258) (lf 8201201189) (lf 8201201189)) (node (lf 108179) (lf 16246165788732) (lf 108179) (lf 108179)) (node (lf 17343750705) (lf 8177090283216934) (lf 17343750705) (lf 17343750705))) (node (node (lf 20003) (lf 27700010036) (lf 20003) (lf 20003)) (node (lf 8809175004832938) (lf 17478146128942) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128715) (lf 6626912288924680) (lf 128715) (lf 128715)) (node (lf 17625267687640) (lf 8388197859500080) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 23800925833) (lf 23129567272) (lf 23800925833) (lf 23800925833)) (node (lf 5840189336935760900) (lf 16517131430964) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245573) (lf 9021511998414862) (lf 62245573) (lf 62245573)) (node (lf 215313) (lf 9021518172430396) (lf 215313) (lf 215313))))) (node (node (node (node (lf 9739) (lf 203051) (lf 8389849006002238) (lf 9739)) (node (lf 23533541003) (lf 45166716) (lf 23533541003) (lf 23533541003)) (node (lf 102985) (lf 8457055581008950) (lf 102985) (lf 102985)) (node (lf 119401) (lf 12251945788436) (lf 119401) (lf 119401))) (node (node (lf 13766483841670) (lf 203117) (lf 13766483841670) (lf 13766483841670)) (node (lf 6697148857535630) (lf 12804412699688) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6020685853485730830) (lf 15349980363784) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6597710796861000750) (lf 8386821859342372) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 77335) (lf 26221296698) (lf 77335) (lf 77335)) (node (lf 8470687271) (lf 17487000829040) (lf 8470687271) (lf 8470687271)) (node (lf 6165082517612825622) (lf 7328125834763272) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557252273) (lf 8316453919946794) (lf 34557252273) (lf 34557252273))) (node (node (lf 85543) (lf 30113613370) (lf 85543) (lf 85543)) (node (lf 8471211567) (lf 17479756741690) (lf 8471211567) (lf 8471211567)) (node (lf 34553049809) (lf 8175849306094600) (lf 34553049809) (lf 34553049809)) (node (lf 17346910781) (lf 8597929972496434) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 6836920372497540) (lf 199997) (lf 9023448223373416) (lf 6836920372497540)) (node (lf 62216875) (lf 27420301364) (lf 62216875) (lf 62216875)) (node (lf 28104297097) (lf 7473130642643002) (lf 28104297097) (lf 28104297097)) (node (lf 32407669449) (lf 8386957150813204) (lf 32407669449) (lf 32407669449))) (node (node (lf 88709) (lf 203659) (lf 88709) (lf 88709)) (node (lf 23802501801) (lf 45169788) (lf 23802501801) (lf 23802501801)) (node (lf 10892384841) (lf 16795915315236) (lf 10892384841) (lf 10892384841)) (node (lf 32138698415) (lf 9023439096567844) (lf 32138698415) (lf 32138698415))) (node (node (lf 14863981684872) (lf 24472798774) (lf 14863981684872) (lf 14863981684872)) (node (lf 13081309170838) (lf 12529507526696) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374409) (lf 8174062599686152) (lf 23374409) (lf 23374409)) (node (lf 65922739) (lf 8175030041076784) (lf 65922739) (lf 65922739))) (node (node (lf 8104935923207842) (lf 17482447125582) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17480431529118) (lf 17482441096270) (lf 17480431529118) (lf 17480431529118)) (node (lf 117443) (lf 6625951021549582) (lf 117443) (lf 117443)) (node (lf 34560925375) (lf 17617720998968) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 51718789) (lf 218441) (lf 51718789) (lf 51718789)) (node (lf 14911036967) (lf 14181216590906) (lf 14911036967) (lf 14911036967)) (node (lf 54368971) (lf 30117263432) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 9018628733160484) (lf 65920747) (lf 65920747))) (node (node (lf 14179607584394) (lf 221567) (lf 14179607584394) (lf 14179607584394)) (node (lf 32664022707) (lf 32253730868) (lf 32664022707) (lf 32664022707)) (node (lf 32401365705) (lf 14525357653042) (lf 32401365705) (lf 32401365705)) (node (lf 17343766097) (lf 14315952304166) (lf 17343766097) (lf 17343766097))) (node (node (lf 113301) (lf 14594747181102) (lf 113301) (lf 113301)) (node (lf 16524801579) (lf 17484855966760) (lf 16524801579) (lf 16524801579)) (node (lf 63003) (lf 8174474916549640) (lf 63003) (lf 63003)) (node (lf 126647) (lf 8386823469955120) (lf 126647) (lf 126647))) (node (node (lf 6587435529) (lf 23395381294) (lf 6587435529) (lf 6587435529)) (node (lf 33845809) (lf 7473129032030254) (lf 33845809) (lf 33845809)) (node (lf 27576901) (lf 13075775778830) (lf 27576901) (lf 27576901)) (node (lf 34560663776) (lf 8386962519522364) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 6977933276680327) (lf 210263) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25682075303) (lf 30118850638) (lf 25682075303) (lf 25682075303)) (node (lf 53843653) (lf 17484865928270) (lf 53843653) (lf 53843653)) (node (lf 31871310509) (lf 8386134664569892) (lf 31871310509) (lf 31871310509))) (node (node (lf 40708755) (lf 58803864) (lf 40708755) (lf 40708755)) (node (lf 15717393957) (lf 17479753071674) (lf 15717393957) (lf 15717393957)) (node (lf 6128138514200037396) (lf 17620555333692) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246441) (lf 8389845784776742) (lf 32409246441) (lf 32409246441))) (node (node (lf 85667) (lf 58820148) (lf 85667) (lf 85667)) (node (lf 8809174868251802) (lf 58808372) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 12937530994696) (lf 24422989) (lf 24422989)) (node (lf 34424344792) (lf 8600953361059888) (lf 34424344792) (lf 34424344792))) (node (node (lf 31319216805) (lf 14041361717288) (lf 31319216805) (lf 31319216805)) (node (lf 30788651653) (lf 24997033012) (lf 30788651653) (lf 30788651653)) (node (lf 60132005) (lf 9023436143777806) (lf 60132005) (lf 60132005)) (node (lf 199957) (lf 9023167439884348) (lf 199957) (lf 199957))))) (node (node (node (node (lf 75397) (lf 220463) (lf 8601367556971582) (lf 75397)) (node (lf 25144678027) (lf 12805216433198) (lf 25144678027) (lf 25144678027)) (node (lf 14114132489) (lf 15420590954550) (lf 14114132489) (lf 14114132489)) (node (lf 12674084653025352) (lf 9019451219403796) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 11286027) (lf 201071) (lf 11286027) (lf 11286027)) (node (lf 8386960926002318) (lf 16515264471080) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105873039) (lf 14525079779342) (lf 28105873039) (lf 28105873039)) (node (lf 32409245359) (lf 8598065532402724) (lf 32409245359) (lf 32409245359))) (node (node (lf 48050839) (lf 28505357396) (lf 48050839) (lf 48050839)) (node (lf 7395364375) (lf 13767024873512) (lf 7395364375) (lf 7395364375)) (node (lf 126681) (lf 9016975707610120) (lf 126681) (lf 126681)) (node (lf 9023792654438576) (lf 8316591358901290) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 5299825134215644166) (lf 17480968371258) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25684700847) (lf 26888697928) (lf 25684700847) (lf 25684700847)) (node (lf 17622443342032) (lf 8177086256685064) (lf 17622443342032) (lf 17622443342032)) (node (lf 6849983639568037948) (lf 8598067411450930) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 18092549) (lf 213313) (lf 8601373730987116) (lf 18092549)) (node (lf 49636013) (lf 39909428) (lf 49636013) (lf 49636013)) (node (lf 31329723081) (lf 16522788003898) (lf 31329723081) (lf 31329723081)) (node (lf 63296169) (lf 9021512803721236) (lf 63296169) (lf 63296169))) (node (node (lf 73231) (lf 211325) (lf 73231) (lf 73231)) (node (lf 23802239144) (lf 12805218006062) (lf 23802239144) (lf 23802239144)) (node (lf 29663823) (lf 14525354507302) (lf 29663823) (lf 29663823)) (node (lf 8460704723606702) (lf 9018903879504934) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 79507) (lf 28505364564) (lf 79507) (lf 79507)) (node (lf 16930540702870) (lf 17477328726056) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994457) (lf 5992768952880136) (lf 56994457) (lf 56994457)) (node (lf 16807930421) (lf 13080339181616) (lf 16807930421) (lf 16807930421))) (node (node (lf 86569) (lf 17483252431956) (lf 86569) (lf 86569)) (node (lf 32317) (lf 32271063152) (lf 32317) (lf 32317)) (node (lf 118467) (lf 7329775907523598) (lf 118467) (lf 118467)) (node (lf 9024756340341950) (lf 17620136927288) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 10228231) (lf 218445) (lf 10228231) (lf 10228231)) (node (lf 14910510631) (lf 17479751498810) (lf 14910510631) (lf 14910510631)) (node (lf 105037) (lf 15420865158220) (lf 105037) (lf 105037)) (node (lf 61707947) (lf 9018903611069476) (lf 61707947) (lf 61707947))) (node (node (lf 21241353) (lf 45172376) (lf 21241353) (lf 21241353)) (node (lf 16655125669538) (lf 13768364429366) (lf 16655125669538) (lf 16655125669538)) (node (lf 16520780028104) (lf 28369779768) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195230801) (lf 6909078489036838) (lf 15195230801) (lf 15195230801))) (node (node (lf 25677344399) (lf 23396677678) (lf 25677344399) (lf 25677344399)) (node (lf 5660817894048293914) (lf 12805221676078) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128733) (lf 6626774849970184) (lf 128733) (lf 128733)) (node (lf 66973367) (lf 8175854674803760) (lf 66973367) (lf 66973367))) (node (node (lf 14103628297) (lf 26885042248) (lf 14103628297) (lf 14103628297)) (node (lf 35395) (lf 15421662603310) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 8175712672446478) (lf 30722629) (lf 30722629)) (node (lf 203659) (lf 8176268602279996) (lf 203659) (lf 203659)))) (node (node (node (lf 19157513) (lf 207763) (lf 19157513) (lf 19157513)) (node (lf 32128197295) (lf 30120423508) (lf 32128197295) (lf 32128197295)) (node (lf 54893253) (lf 17484867501140) (lf 54893253) (lf 54893253)) (node (lf 31869737645) (lf 13078728568868) (lf 31869737645) (lf 31869737645))) (node (node (lf 76309) (lf 39909411) (lf 76309) (lf 76309)) (node (lf 15719494197) (lf 30118329420) (lf 15719494197) (lf 15719494197)) (node (lf 29181184661) (lf 16797532743742) (lf 29181184661) (lf 29181184661)) (node (lf 32409244369) (lf 12117459623978) (lf 32409244369) (lf 32409244369))) (node (node (lf 10277415441155076) (lf 51181620) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 16793237045) (lf 13768368099382) (lf 16793237045) (lf 16793237045)) (node (lf 59095757) (lf 16373517938696) (lf 59095757) (lf 59095757)) (node (lf 32831035) (lf 9023578146135088) (lf 32831035) (lf 32831035))) (node (node (lf 15966585310372) (lf 16515262898216) (lf 15966585310372) (lf 15966585310372)) (node (lf 8036082504795268) (lf 30118287412) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 6625951826855956) (lf 29150759) (lf 29150759)) (node (lf 202021) (lf 8601367288536124) (lf 202021) (lf 202021))))) (node (node (node (node (lf 75399) (lf 205107) (lf 8389851421921360) (lf 75399)) (node (lf 8245948021818506) (lf 14591922841646) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28104298181) (lf 8458842287417398) (lf 28104298181) (lf 28104298181)) (node (lf 12674084653010984) (lf 16787446984724) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 87691) (lf 211313) (lf 87691) (lf 87691)) (node (lf 12869161) (lf 45169716) (lf 12869161) (lf 12869161)) (node (lf 32132404879) (lf 15348108648484) (lf 32132404879) (lf 32132404879)) (node (lf 34288819919) (lf 8388196248887332) (lf 34288819919) (lf 34288819919))) (node (node (lf 48053911) (lf 32263453808) (lf 48053911) (lf 48053911)) (node (lf 5588619561984091158) (lf 30109945896) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 5851894024521736) (lf 108183) (lf 108183)) (node (lf 9023792384942256) (lf 8388197054193706) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 23532490375) (lf 14595960645708) (lf 23532490375) (lf 23532490375)) (node (lf 34275686063) (lf 30118336588) (lf 34275686063) (lf 34275686063)) (node (lf 58981) (lf 9021511193108488) (lf 58981) (lf 58981)) (node (lf 6886012574028586078) (lf 13081949796408) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 70277) (lf 200005) (lf 70277) (lf 70277)) (node (lf 62216869) (lf 14043240765494) (lf 62216869) (lf 62216869)) (node (lf 7614145052117128) (lf 7262026287585352) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 5992772710976548) (lf 120427) (lf 120427))) (node (node (lf 27829018251) (lf 217469) (lf 27829018251) (lf 27829018251)) (node (lf 32258743464) (lf 16516069777454) (lf 32258743464) (lf 32258743464)) (node (lf 29663817) (lf 14525088692272) (lf 29663817) (lf 29663817)) (node (lf 123505) (lf 6697147621204006) (lf 123505) (lf 123505))) (node (node (lf 41760395) (lf 32263460976) (lf 41760395) (lf 41760395)) (node (lf 14970409) (lf 15420050411560) (lf 14970409) (lf 14970409)) (node (lf 111305) (lf 6696456399899656) (lf 111305) (lf 111305)) (node (lf 64349909) (lf 16378886647856) (lf 64349909) (lf 64349909))) (node (node (lf 14103629349) (lf 58820220) (lf 14103629349) (lf 14103629349)) (node (lf 33848889) (lf 17487004499056) (lf 33848889) (lf 33848889)) (node (lf 120483) (lf 6274931931766798) (lf 120483) (lf 120483)) (node (lf 131713) (lf 16386939738168) (lf 131713) (lf 131713)))) (node (node (node (lf 39654023) (lf 216399) (lf 39654023) (lf 39654023)) (node (lf 8468057615) (lf 26883455048) (lf 8468057615) (lf 8468057615)) (node (lf 5984586550283113540) (lf 14595942033484) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16806894157) (lf 6697147352768548) (lf 16806894157) (lf 16806894157))) (node (node (lf 25097) (lf 42807348) (lf 25097) (lf 25097)) (node (lf 8202250803) (lf 30112562230) (lf 8202250803) (lf 8202250803)) (node (lf 43603) (lf 14526165583932) (lf 43603) (lf 43603)) (node (lf 15195218481) (lf 8386822127777830) (lf 15195218481) (lf 15195218481))) (node (node (lf 15281266961550) (lf 26220194868) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684698795) (lf 14591928084526) (lf 25684698795) (lf 25684698795)) (node (lf 114331) (lf 8174887233413128) (lf 114331) (lf 114331)) (node (lf 67497705) (lf 7331842055243824) (lf 67497705) (lf 67497705))) (node (node (lf 14107824649) (lf 58801304) (lf 14107824649) (lf 14107824649)) (node (lf 100933) (lf 8953346571952174) (lf 100933) (lf 100933)) (node (lf 64344805) (lf 9020137608869902) (lf 64344805) (lf 64344805)) (node (lf 220075) (lf 8177093236006972) (lf 220075) (lf 220075)))) (node (node (node (lf 27022135943) (lf 199017) (lf 27022135943) (lf 27022135943)) (node (lf 32123999911) (lf 32271052912) (lf 32123999911) (lf 32123999911)) (node (lf 62233285) (lf 34150087804) (lf 62233285) (lf 62233285)) (node (lf 16317982808236) (lf 16377276035108) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40184467) (lf 34134110334) (lf 40184467) (lf 40184467)) (node (lf 8201194005) (lf 30120426580) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530516) (lf 17620136934992) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409232049) (lf 9019316733239338) (lf 32409232049) (lf 32409232049))) (node (node (lf 10280715586651140) (lf 14182432414774) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 49640620) (lf 30112569398) (lf 49640620) (lf 49640620)) (node (lf 113357) (lf 7331286930716680) (lf 113357) (lf 113357)) (node (lf 66975475) (lf 16379155083314) (lf 66975475) (lf 66975475))) (node (node (lf 15966585309320) (lf 45166644) (lf 15966585309320) (lf 15966585309320)) (node (lf 20746823) (lf 27681397812) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 8596276678510612) (lf 64869095) (lf 64869095)) (node (lf 197927) (lf 8176268870715454) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 9733) (lf 208167) (lf 8599305972654142) (lf 9733)) (node (lf 10492234942923786) (lf 28499325012) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 60661447) (lf 32244817972) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 6626776460582932) (lf 64868007) (lf 64868007))) (node (node (lf 13764332424324) (lf 209257) (lf 13764332424324) (lf 13764332424324)) (node (lf 32128196263) (lf 34131213436) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732934) (lf 15348101308424) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195741743) (lf 7331290688813092) (lf 15195741743) (lf 15195741743))) (node (node (lf 28628560517) (lf 24470436918) (lf 28628560517) (lf 28628560517)) (node (lf 93751) (lf 58801276) (lf 93751) (lf 93751)) (node (lf 60999) (lf 5780013451320328) (lf 60999) (lf 60999)) (node (lf 34557254321) (lf 6909079025907754) (lf 34557254321) (lf 34557254321))) (node (node (lf 8033879178167428) (lf 24470419510) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 16543279) (lf 30113617978) (lf 16543279) (lf 16543279)) (node (lf 130783) (lf 9020136803563528) (lf 130783) (lf 130783)) (node (lf 17488499299514) (lf 7331292567861298) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 99979) (lf 205113) (lf 9023994757965904) (lf 99979)) (node (lf 45438629) (lf 24467500084) (lf 45438629) (lf 45438629)) (node (lf 31325523593) (lf 8953347645694006) (lf 31325523593) (lf 31325523593)) (node (lf 61198025) (lf 8316450967156756) (lf 61198025) (lf 61198025))) (node (node (lf 53302923) (lf 199029) (lf 53302923) (lf 53302923)) (node (lf 29647401) (lf 28499328084) (lf 29647401) (lf 29647401)) (node (lf 8389164252630158) (lf 15349987703844) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32139746991) (lf 9023164218658852) (lf 32139746991) (lf 32139746991))) (node (node (lf 20574709896) (lf 30108894760) (lf 20574709896) (lf 20574709896)) (node (lf 33199842983) (lf 15416560737320) (lf 33199842983) (lf 33199842983)) (node (lf 102039) (lf 6625950216243208) (lf 102039) (lf 102039)) (node (lf 64349875) (lf 12255703884848) (lf 64349875) (lf 64349875))) (node (node (lf 31052357287) (lf 14596229081166) (lf 31052357287) (lf 31052357287)) (node (lf 34275679903) (lf 30118860878) (lf 34275679903) (lf 34275679903)) (node (lf 118501) (lf 9023435338471432) (lf 118501) (lf 118501)) (node (lf 34560931567) (lf 16380497262648) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 84613) (lf 211273) (lf 84613) (lf 84613)) (node (lf 6589011471) (lf 17479214627894) (lf 6589011471) (lf 6589011471)) (node (lf 20748875) (lf 8458432386473032) (lf 20748875) (lf 20748875)) (node (lf 65919723) (lf 7329778860313636) (lf 65919723) (lf 65919723))) (node (node (lf 11978432910470) (lf 213375) (lf 11978432910470) (lf 11978432910470)) (node (lf 5516420680164066322) (lf 27421874228) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401366729) (lf 15972895346736) (lf 32401366729) (lf 32401366729)) (node (lf 17343766121) (lf 9019453635322918) (lf 17343766121) (lf 17343766121))) (node (node (lf 49624725) (lf 12805219316782) (lf 49624725) (lf 49624725)) (node (lf 8471737899) (lf 15421661030440) (lf 8471737899) (lf 8471737899)) (node (lf 47643) (lf 6204150064894984) (lf 47643) (lf 47643)) (node (lf 126707) (lf 7331292299425840) (lf 126707) (lf 126707))) (node (node (lf 14107824679) (lf 34134097020) (lf 14107824679) (lf 14107824679)) (node (lf 31281) (lf 8456779629358126) (lf 31281) (lf 31281)) (node (lf 117349) (lf 8597100506931214) (lf 117349) (lf 117349)) (node (lf 67501809) (lf 7331431348993084) (lf 67501809) (lf 67501809)))) (node (node (node (lf 52240007) (lf 214357) (lf 52240007) (lf 52240007)) (node (lf 25682075307) (lf 16520094736460) (lf 25682075307) (lf 25682075307)) (node (lf 28105348805) (lf 15421670991950) (lf 28105348805) (lf 28105348805)) (node (lf 12815647313021004) (lf 12254093272100) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 75283) (lf 27423223884) (lf 75283) (lf 75283)) (node (lf 8201201173) (lf 30113610810) (lf 8201201173) (lf 8201201173)) (node (lf 109141) (lf 16247776401468) (lf 109141) (lf 109141)) (node (lf 6633810031209914416) (lf 8317827772620838) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 22051) (lf 28496930868) (lf 22051) (lf 22051)) (node (lf 8809175004832922) (lf 24472742964) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 104091) (lf 7330599735944200) (lf 104091) (lf 104091)) (node (lf 34424350952) (lf 9021516561817648) (lf 34424350952) (lf 34424350952))) (node (node (lf 31319216807) (lf 11979777399848) (lf 31319216807) (lf 31319216807)) (node (lf 28642218693) (lf 24460160052) (lf 28642218693) (lf 28642218693)) (node (lf 62245541) (lf 8319473818849294) (lf 62245541) (lf 62245541)) (node (lf 216337) (lf 8319479992864828) (lf 216337) (lf 216337))))) (node (node (node (node (lf 4650039322884967428) (lf 204075) (lf 9023167708319806) (lf 4650039322884967428)) (node (lf 31587130027) (lf 34136469630) (lf 31587130027) (lf 31587130027)) (node (lf 14114132549) (lf 15420054081590) (lf 14114132549) (lf 14114132549)) (node (lf 15194181193) (lf 6626913899537428) (lf 15194181193) (lf 15194181193))) (node (node (lf 13766483841668) (lf 207213) (lf 13766483841668) (lf 13766483841668)) (node (lf 8386960926004390) (lf 14041363290152) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853350202382) (lf 14527762571272) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6597218146260130862) (lf 8597928093448228) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 40185491) (lf 26894744648) (lf 40185491) (lf 40185491)) (node (lf 7664848407) (lf 34132786300) (lf 7664848407) (lf 7664848407)) (node (lf 111315) (lf 8313288260590600) (lf 111315) (lf 111315)) (node (lf 32407659185) (lf 8386822664648746) (lf 32407659185) (lf 32407659185))) (node (node (lf 7394316839) (lf 30115984442) (lf 7394316839) (lf 7394316839)) (node (lf 17062196791) (lf 14183100881992) (lf 17062196791) (lf 17062196791)) (node (lf 9022690991124688) (lf 9020274242518024) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 16807942717) (lf 9020142440708146) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 68101) (lf 205117) (lf 8601373194116200) (lf 68101)) (node (lf 25413638821) (lf 27688737844) (lf 25413638821) (lf 25413638821)) (node (lf 31329718981) (lf 15420592003130) (lf 31329718981) (lf 31329718981)) (node (lf 61197001) (lf 9020275853130772) (lf 61197001) (lf 61197001))) (node (node (lf 105093) (lf 215971) (lf 105093) (lf 105093)) (node (lf 32392961709) (lf 34136472702) (lf 32392961709) (lf 32392961709)) (node (lf 15187877453) (lf 14523475451942) (lf 15187877453) (lf 15187877453)) (node (lf 34288279215) (lf 9023988852385828) (lf 34288279215) (lf 34288279215))) (node (node (lf 29031214216) (lf 26888717896) (lf 29031214216) (lf 29031214216)) (node (lf 16930540709030) (lf 14041341782056) (lf 16930540709030) (lf 16930540709030)) (node (lf 59093717) (lf 8385168833792008) (lf 59093717) (lf 59093717)) (node (lf 8813030826419378) (lf 8597242509288496) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 8104385361822854) (lf 30120429140) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17480431525022) (lf 30120433748) (lf 17480431525022) (lf 17480431525022)) (node (lf 117411) (lf 7329638468569102) (lf 117411) (lf 117411)) (node (lf 34291441343) (lf 15970863194168) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 51726981) (lf 212301) (lf 51726981) (lf 51726981)) (node (lf 14911036943) (lf 30113607738) (lf 14911036943) (lf 14911036943)) (node (lf 61710027) (lf 17484864355400) (lf 61710027) (lf 61710027)) (node (lf 62772939) (lf 6626366291203108) (lf 62772939) (lf 62772939))) (node (node (lf 14179607584390) (lf 42793027) (lf 14179607584390) (lf 14179607584390)) (node (lf 32662972051) (lf 41482292) (lf 32662972051) (lf 32662972051)) (node (lf 32405562061) (lf 15349991373874) (lf 32405562061) (lf 32405562061)) (node (lf 17343766065) (lf 15965226037286) (lf 17343766065) (lf 17343766065))) (node (node (lf 113341) (lf 30110467630) (lf 113341) (lf 113341)) (node (lf 8471209515) (lf 8953345766645800) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 9018899852973064) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66973427) (lf 8597929704060976) (lf 66973427) (lf 66973427))) (node (node (lf 14105727525) (lf 41496628) (lf 14105727525) (lf 14105727525)) (node (lf 66105) (lf 15420588857390) (lf 66105) (lf 66105)) (node (lf 27576869) (lf 6697969033705486) (lf 27576869) (lf 27576869)) (node (lf 199555) (lf 8598068753628220) (lf 199555) (lf 199555)))) (node (node (node (lf 70153) (lf 214359) (lf 70153) (lf 70153)) (node (lf 23802498703) (lf 16520363171918) (lf 23802498703) (lf 23802498703)) (node (lf 62233291) (lf 17482429036622) (lf 62233291) (lf 62233291)) (node (lf 32408718029) (lf 8597240898675748) (lf 32408718029) (lf 32408718029))) (node (node (lf 47000211) (lf 58820248) (lf 47000211) (lf 47000211)) (node (lf 15717393941) (lf 30117280840) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523092) (lf 17617452580412) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557255405) (lf 9023164487094310) (lf 34557255405) (lf 34557255405))) (node (node (lf 87715) (lf 32255041588) (lf 87715) (lf 87715)) (node (lf 96829) (lf 45152308) (lf 96829) (lf 96829)) (node (lf 32815701) (lf 13074970472456) (lf 32815701) (lf 32815701)) (node (lf 34423820504) (lf 9023165829271600) (lf 34423820504) (lf 34423820504))) (node (node (lf 31317117577) (lf 14178800671784) (lf 31317117577) (lf 31317117577)) (node (lf 30791801541) (lf 30117236788) (lf 30791801541) (lf 30791801541)) (node (lf 8601235784829092) (lf 6203739358644244) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 205077) (lf 8390123615475772) (lf 205077) (lf 205077))))) (node (node (node (node (lf 83589) (lf 197939) (lf 9023580025183294) (lf 83589)) (node (lf 31590276779) (lf 13767289114670) (lf 31590276779) (lf 31590276779)) (node (lf 5911824443228325896) (lf 8458292531599414) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674084653025320) (lf 12939141607444) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 19682827) (lf 203119) (lf 19682827) (lf 19682827)) (node (lf 8386960790473870) (lf 22590060584) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 28105870991) (lf 15349713500174) (lf 28105870991) (lf 28105870991)) (node (lf 34288819943) (lf 9020278000614436) (lf 34288819943) (lf 34288819943))) (node (node (lf 41758355) (lf 58803870) (lf 41758355) (lf 41758355)) (node (lf 8470154775) (lf 14041902782504) (lf 8470154775) (lf 8470154775)) (node (lf 111255) (lf 6202638236395528) (lf 111255) (lf 111255)) (node (lf 8495820645179568) (lf 9020278805920810) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 5299825683971458054) (lf 30117283400) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25684700831) (lf 17481635789896) (lf 25684700831) (lf 25684700831)) (node (lf 17622443339984) (lf 8317823746088968) (lf 17622443339984) (lf 17622443339984)) (node (lf 6849983638762731580) (lf 9020279879662642) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 9710085) (lf 220481) (lf 9023586199198828) (lf 9710085)) (node (lf 31859237549) (lf 34131213364) (lf 31859237549) (lf 31859237549)) (node (lf 31327621769) (lf 30113593402) (lf 31327621769) (lf 31327621769)) (node (lf 32407655081) (lf 8600949602963476) (lf 32407655081) (lf 32407655081))) (node (node (lf 20733455) (lf 212349) (lf 20733455) (lf 20733455)) (node (lf 16516476655784) (lf 13767290687534) (lf 16516476655784) (lf 16516476655784)) (node (lf 15187876425) (lf 15349988228134) (lf 15187876425) (lf 15187876425)) (node (lf 8953355324464302) (lf 6274935152992294) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 79499) (lf 58808483) (lf 79499) (lf 79499)) (node (lf 8668436843023510) (lf 15417634483240) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093705) (lf 6203875186985992) (lf 59093705) (lf 59093705)) (node (lf 13097123365570612) (lf 14317294481456) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 6587436581) (lf 32271058544) (lf 6587436581) (lf 6587436581)) (node (lf 33848893) (lf 58808444) (lf 33848893) (lf 33848893)) (node (lf 118435) (lf 6626363338413070) (lf 118435) (lf 118435)) (node (lf 9024756338244798) (lf 16248963387448) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 10231303) (lf 210255) (lf 10231303) (lf 10231303)) (node (lf 8468059663) (lf 14045656684616) (lf 8468059663) (lf 8468059663)) (node (lf 14649955909) (lf 8458432923343948) (lf 14649955909) (lf 14649955909)) (node (lf 8812479994762410) (lf 6274934884556836) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 25103) (lf 51206296) (lf 25103) (lf 25103)) (node (lf 16654588003474) (lf 14043242338358) (lf 16654588003474) (lf 16654588003474)) (node (lf 16522794081484) (lf 29980392504) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195230769) (lf 7331290957248550) (lf 15195230769) (lf 15195230769))) (node (node (lf 15277104901262) (lf 26218133550) (lf 15277104901262) (lf 15277104901262)) (node (lf 25685227187) (lf 13767294357550) (lf 25685227187) (lf 25685227187)) (node (lf 113307) (lf 6697143594672136) (lf 113307) (lf 113307)) (node (lf 64868023) (lf 8316592164207664) (lf 64868023) (lf 64868023))) (node (node (lf 7663276553) (lf 27421913164) (lf 7663276553) (lf 7663276553)) (node (lf 101059) (lf 16522784858158) (lf 101059) (lf 101059)) (node (lf 30722597) (lf 8316450161850382) (lf 30722597) (lf 30722597)) (node (lf 205711) (lf 8317006091683900) (lf 205711) (lf 205711)))) (node (node (node (lf 9293627404848132) (lf 220075) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32124526223) (lf 16521168478292) (lf 32124526223) (lf 32124526223)) (node (lf 58041037) (lf 8953351672225876) (lf 58041037) (lf 58041037)) (node (lf 16524545476812) (lf 14315683868708) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 18973560415236) (lf 42807420) (lf 18973560415236) (lf 18973560415236)) (node (lf 7664323093) (lf 17482168990796) (lf 7664323093) (lf 7664323093)) (node (lf 32939281045) (lf 17622166470718) (lf 32939281045) (lf 32939281045)) (node (lf 32409244337) (lf 6626779413372970) (lf 32409244337) (lf 32409244337))) (node (node (lf 10280715587439138) (lf 34134096948) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 32799285) (lf 14043246008374) (lf 32799285) (lf 32799285)) (node (lf 115421) (lf 17610473238536) (lf 115421) (lf 115421)) (node (lf 33355379) (lf 9023990462998576) (lf 33355379) (lf 33355379))) (node (node (lf 8174891678910600) (lf 22588487720) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8036632260609156) (lf 27412961332) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31247911) (lf 6696320571557908) (lf 31247911) (lf 31247911)) (node (lf 204069) (lf 9023579756747836) (lf 204069) (lf 204069))))) (node (node (node (node (lf 83591) (lf 211253) (lf 9023170124238928) (lf 83591)) (node (lf 8245948290253962) (lf 30110461998) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31325523653) (lf 16522786955318) (lf 31325523653) (lf 31325523653)) (node (lf 12674084652486696) (lf 17612083851284) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 104075) (lf 213361) (lf 104075) (lf 104075)) (node (lf 25135) (lf 24472796214) (lf 25135) (lf 25135)) (node (lf 32132402831) (lf 29973573668) (lf 32132402831) (lf 32132402831)) (node (lf 34288819887) (lf 8599302482993188) (lf 34288819887) (lf 34288819887))) (node (node (lf 48049799) (lf 42810492) (lf 48049799) (lf 48049799)) (node (lf 5588619561984085014) (lf 16515803963432) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114375) (lf 5992631513925640) (lf 114375) (lf 114375)) (node (lf 124531) (lf 9021515756511274) (lf 124531) (lf 124531))) (node (node (lf 31050257063) (lf 30118331980) (lf 31050257063) (lf 31050257063)) (node (lf 34275686047) (lf 16520099979340) (lf 34275686047) (lf 34275686047)) (node (lf 54887) (lf 8319473013542920) (lf 54887) (lf 54887)) (node (lf 6886012574028577854) (lf 13494268229688) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 39129733) (lf 202053) (lf 39129733) (lf 39129733)) (node (lf 62225069) (lf 14180679719990) (lf 62225069) (lf 62225069)) (node (lf 8177095005538440) (lf 7473132521691208) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153899) (lf 6203878945082404) (lf 29153899) (lf 29153899))) (node (node (lf 23529856647) (lf 219517) (lf 23529856647) (lf 23529856647)) (node (lf 32258742440) (lf 23395366958) (lf 32258742440) (lf 32258742440)) (node (lf 28105874121) (lf 15349722413104) (lf 28105874121) (lf 28105874121)) (node (lf 15195757161) (lf 7330466323521574) (lf 15195757161) (lf 15195757161))) (node (node (lf 49102491) (lf 45152291) (lf 49102491) (lf 49102491)) (node (lf 14969385) (lf 7473128226723880) (lf 14969385) (lf 14969385)) (node (lf 56988313) (lf 7329775102217224) (lf 56988313) (lf 56988313)) (node (lf 64342741) (lf 16791205081136) (lf 64342741) (lf 64342741))) (node (node (lf 7663276583) (lf 34150106750) (lf 7663276583) (lf 7663276583)) (node (lf 32305) (lf 34136456316) (lf 32305) (lf 32305)) (node (lf 124611) (lf 12113701527566) (lf 124611) (lf 124611)) (node (lf 17347443313) (lf 16799258171448) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 43848327) (lf 218447) (lf 43848327) (lf 43848327)) (node (lf 14914706983) (lf 17481630547016) (lf 14914706983) (lf 14914706983)) (node (lf 11687544482993220) (lf 8951426453121100) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 16805841485) (lf 7330466055086116) (lf 16805841485) (lf 16805841485))) (node (node (lf 41481) (lf 24470433846) (lf 41481) (lf 41481)) (node (lf 7664330277) (lf 16517143519286) (lf 7664330277) (lf 7664330277)) (node (lf 109267) (lf 14527776202812) (lf 109267) (lf 109267)) (node (lf 17343763025) (lf 8597928361883686) (lf 17343763025) (lf 17343763025))) (node (node (lf 7824008685366414) (lf 26886311988) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25684694683) (lf 30110472238) (lf 25684694683) (lf 25684694683)) (node (lf 108235) (lf 8315624722817032) (lf 108235) (lf 108235)) (node (lf 67496681) (lf 8598479459878960) (lf 67496681) (lf 67496681))) (node (node (lf 23800925861) (lf 32253751408) (lf 23800925861) (lf 23800925861)) (node (lf 11428729413) (lf 17478134069294) (lf 11428729413) (lf 11428729413)) (node (lf 61196997) (lf 8177087061991438) (lf 61196997) (lf 61196997)) (node (lf 206089) (lf 8317830725410876) (lf 206089) (lf 206089)))) (node (node (node (lf 22722974341) (lf 201065) (lf 22722974341) (lf 22722974341)) (node (lf 25681548943) (lf 58798204) (lf 25681548943) (lf 25681548943)) (node (lf 62241485) (lf 17486992439408) (lf 62241485) (lf 62241485)) (node (lf 16524543891628) (lf 16789594468388) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 28628560531) (lf 34142498942) (lf 28628560531) (lf 28628560531)) (node (lf 15719492133) (lf 16521170051156) (lf 15719492133) (lf 15719492133)) (node (lf 8600133718083732) (lf 17622171189328) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557254377) (lf 8315766725174314) (lf 34557254377) (lf 34557254377))) (node (node (lf 23264053893) (lf 30112564790) (lf 23264053893) (lf 23264053893)) (node (lf 97855) (lf 24472778806) (lf 97855) (lf 97855)) (node (lf 48719) (lf 8175711867140104) (lf 48719) (lf 48719)) (node (lf 66975467) (lf 16791473516594) (lf 66975467) (lf 66975467))) (node (node (lf 87595) (lf 24472793142) (lf 87595) (lf 87595)) (node (lf 27041351) (lf 30120388660) (lf 27041351) (lf 27041351)) (node (lf 61198023) (lf 9018489146722324) (lf 61198023) (lf 61198023)) (node (lf 200999) (lf 8387375104821310) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5639) (lf 197931) (lf 9021518440865854) (lf 5639)) (node (lf 5372024291182003210) (lf 58808472) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54365831) (lf 34124396596) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 7330463907602452) (lf 60657319) (lf 60657319))) (node (node (lf 13766479907972) (lf 199021) (lf 13766479907972) (lf 13766479907972)) (node (lf 32123997839) (lf 23129570344) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 29966233608) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17074789935) (lf 8175715625236516) (lf 17074789935) (lf 17074789935))) (node (node (lf 55913093) (lf 26220248118) (lf 55913093) (lf 55913093)) (node (lf 8470687283) (lf 34150104190) (lf 8470687283) (lf 8470687283)) (node (lf 36375) (lf 6272594664233992) (lf 36375) (lf 36375)) (node (lf 32408707761) (lf 7331291494119466) (lf 32408707761) (lf 32408707761))) (node (node (lf 15690632610948) (lf 17479217511478) (lf 15690632610948) (lf 15690632610948)) (node (lf 33324599) (lf 16517684060218) (lf 33324599) (lf 33324599)) (node (lf 114335) (lf 6909211901459464) (lf 114335) (lf 114335)) (node (lf 17346914925) (lf 8316454993688626) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 83603) (lf 210235) (lf 8390129521055848) (lf 83603)) (node (lf 31855040165) (lf 25004373044) (lf 31855040165) (lf 31855040165)) (node (lf 29180138181) (lf 15420055130170) (lf 29180138181) (lf 29180138181)) (node (lf 61197993) (lf 8597925945964564) (lf 61197993) (lf 61197993))) (node (node (lf 88715) (lf 200053) (lf 88715) (lf 88715)) (node (lf 29647401) (lf 58808478) (lf 29647401) (lf 29647401)) (node (lf 8389164117101710) (lf 15972892200996) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288291535) (lf 8390120394250276) (lf 34288291535) (lf 34288291535))) (node (node (lf 14863981684872) (lf 30115975208) (lf 14863981684872) (lf 14863981684872)) (node (lf 25683644055) (lf 8456229068233768) (lf 25683644055) (lf 25683644055)) (node (lf 126615) (lf 6696318960945160) (lf 126615) (lf 126615)) (node (lf 65924851) (lf 6626917657633840) (lf 65924851) (lf 65924851))) (node (node (lf 31050256007) (lf 30118872654) (lf 31050256007) (lf 31050256007)) (node (lf 13150432353438) (lf 16520368414798) (lf 13150432353438) (lf 13150432353438)) (node (lf 120549) (lf 9023985094289416) (lf 120549) (lf 120549)) (node (lf 34560931519) (lf 16792815695928) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 100997) (lf 214345) (lf 100997) (lf 100997)) (node (lf 14911036971) (lf 13768899727418) (lf 14911036971) (lf 14911036971)) (node (lf 20223499) (lf 15421669419080) (lf 20223499) (lf 20223499)) (node (lf 62248651) (lf 8174203796737060) (lf 62248651) (lf 62248651))) (node (node (lf 14177456166022) (lf 215423) (lf 14177456166022) (lf 14177456166022)) (node (lf 5516420955041973266) (lf 27690310708) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32405562063) (lf 16246162642992) (lf 32405562063) (lf 32405562063)) (node (lf 15195755089) (lf 12941557526566) (lf 15195755089) (lf 15195755089))) (node (node (lf 96923) (lf 13770113454126) (lf 96923) (lf 96923)) (node (lf 8202774059) (lf 16522783285288) (lf 8202774059) (lf 8202774059)) (node (lf 63051) (lf 6626362533106696) (lf 63051) (lf 63051)) (node (lf 130807) (lf 8175717235849264) (lf 130807) (lf 130807))) (node (node (lf 14103629321) (lf 22590074920) (lf 14103629321) (lf 14103629321)) (node (lf 66109) (lf 15418172929070) (lf 66109) (lf 66109)) (node (lf 28627557) (lf 9019312975142926) (lf 28627557) (lf 28627557)) (node (lf 67501793) (lf 8175856285416508) (lf 67501793) (lf 67501793)))) (node (node (node (lf 43855495) (lf 217429) (lf 43855495) (lf 43855495)) (node (lf 23802500751) (lf 27420325964) (lf 23802500751) (lf 23802500751)) (node (lf 54893259) (lf 16522793246798) (lf 54893259) (lf 54893259)) (node (lf 32408721101) (lf 6626916047021092) (lf 32408721101) (lf 32408721101))) (node (node (lf 13380115) (lf 27431612492) (lf 13380115) (lf 13380115)) (node (lf 15719492147) (lf 16517680390202) (lf 15719492147) (lf 15719492147)) (node (lf 15725791765) (lf 16383604743228) (lf 15725791765) (lf 15725791765)) (node (lf 6633810031208865840) (lf 8388196517322790) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 26147) (lf 58746915) (lf 26147) (lf 26147)) (node (lf 8809175004828826) (lf 25009615924) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128667) (lf 8175024672367624) (lf 128667) (lf 128667)) (node (lf 34424350936) (lf 8319478382252080) (lf 34424350936) (lf 34424350936))) (node (node (lf 31317118601) (lf 12529533217832) (lf 31317118601) (lf 31317118601)) (node (lf 30791799493) (lf 14593515615284) (lf 30791799493) (lf 30791799493)) (node (lf 64342725) (lf 8389842563551246) (lf 64342725) (lf 64342725)) (node (lf 218385) (lf 8389848737566780) (lf 218385) (lf 218385))))) (node (node (node (node (lf 69253) (lf 208171) (lf 8390123883911230) (lf 69253)) (node (lf 25144153739) (lf 23393757230) (lf 25144153739) (lf 25144153739)) (node (lf 10890807817) (lf 8458017653690422) (lf 10890807817) (lf 10890807817)) (node (lf 15194180169) (lf 6697282644239380) (lf 15194180169) (lf 15194180169))) (node (node (lf 71179) (lf 209261) (lf 71179) (lf 71179)) (node (lf 8385998717799566) (lf 14178802244648) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 28105873095) (lf 15352396292104) (lf 28105873095) (lf 28105873095)) (node (lf 34288819947) (lf 9020140561659940) (lf 34288819947) (lf 34288819947))) (node (node (lf 41759383) (lf 27431615564) (lf 41759383) (lf 41759383)) (node (lf 15986880039) (lf 23129516072) (lf 15986880039) (lf 15986880039)) (node (lf 114393) (lf 8383657005292552) (lf 114393) (lf 114393)) (node (lf 34557239985) (lf 8597928898754602) (lf 34557239985) (lf 34557239985))) (node (node (lf 5298136284355380230) (lf 25007290426) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062196783) (lf 30117288008) (lf 17062196783) (lf 17062196783)) (node (lf 15491736383696) (lf 7331836686534664) (lf 15491736383696) (lf 15491736383696)) (node (lf 6849983639570143292) (lf 7331430006815794) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 5509637) (lf 209815) (lf 9023585662327912) (lf 5509637)) (node (lf 46488229) (lf 58798132) (lf 46488229) (lf 46488229)) (node (lf 29178038921) (lf 15420860439610) (lf 29178038921) (lf 29178038921)) (node (lf 61196969) (lf 9020688169994260) (lf 61196969) (lf 61196969))) (node (node (lf 105133) (lf 199555) (lf 105133) (lf 105133)) (node (lf 32392961705) (lf 23395330094) (lf 32392961705) (lf 32392961705)) (node (lf 21274189) (lf 15348109172774) (lf 21274189) (lf 21274189)) (node (lf 8953355324476622) (lf 6626366559638566) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 29031213192) (lf 26894751816) (lf 29031213192) (lf 29031213192)) (node (lf 16930540709014) (lf 30108837928) (lf 16930540709014) (lf 16930540709014)) (node (lf 56994505) (lf 8596275067897864) (lf 56994505) (lf 56994505)) (node (lf 125557) (lf 9019454977500208) (lf 125557) (lf 125557))) (node (node (lf 8104935117636742) (lf 30120445524) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17480430476446) (lf 16521173721172) (lf 17480430476446) (lf 17480430476446)) (node (lf 120551) (lf 8385169639098382) (lf 120551) (lf 120551)) (node (lf 34290392767) (lf 16383181627448) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 69127) (lf 215373) (lf 69127) (lf 69127)) (node (lf 8468059687) (lf 16517678817338) (lf 8468059687) (lf 8468059687)) (node (lf 54367883) (lf 16519550525512) (lf 54367883) (lf 54367883)) (node (lf 62772907) (lf 6907841270010916) (lf 62772907) (lf 62772907))) (node (node (lf 7689) (lf 42810520) (lf 7689) (lf 7689)) (node (lf 32664020627) (lf 34132786228) (lf 32664020627) (lf 32664020627)) (node (lf 32405562057) (lf 17620552712242) (lf 32405562057) (lf 32405562057)) (node (lf 15195742769) (lf 16377544470566) (lf 15195742769) (lf 15195742769))) (node (node (lf 29577262228) (lf 30115978286) (lf 29577262228) (lf 29577262228)) (node (lf 5658706694147429402) (lf 23399000110) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113363) (lf 6274931126460424) (lf 113363) (lf 113363)) (node (lf 64874167) (lf 9020142172272688) (lf 64874167) (lf 64874167))) (node (node (lf 7661177353) (lf 24469123126) (lf 7661177353) (lf 7661177353)) (node (lf 66097) (lf 15420857293870) (lf 66097) (lf 66097)) (node (lf 28625477) (lf 6909075267811342) (lf 28625477) (lf 28625477)) (node (lf 201607) (lf 9020281221839932) (lf 201607) (lf 201607)))) (node (node (node (lf 19141127) (lf 210267) (lf 19141127) (lf 19141127)) (node (lf 32124526247) (lf 27688761422) (lf 32124526247) (lf 32124526247)) (node (lf 29717011141) (lf 16522794819668) (lf 29717011141) (lf 29717011141)) (node (lf 32408717997) (lf 9019453366887460) (lf 32408717997) (lf 32408717997))) (node (node (lf 47001235) (lf 32255062128) (lf 47001235) (lf 47001235)) (node (lf 8202250789) (lf 17481632119880) (lf 8202250789) (lf 8202250789)) (node (lf 6128983214008076308) (lf 17622165946428) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 32409246417) (lf 9023439365003302) (lf 32409246417) (lf 32409246417))) (node (node (lf 91811) (lf 32263430196) (lf 91811) (lf 91811)) (node (lf 16021045) (lf 34136456244) (lf 16021045) (lf 16021045)) (node (lf 32815693) (lf 14311925772296) (lf 32815693) (lf 32815693)) (node (lf 128635) (lf 8390122004863024) (lf 128635) (lf 128635))) (node (node (lf 31319216777) (lf 14591117535272) (lf 31319216777) (lf 31319216777)) (node (lf 8036632798268098) (lf 26876088372) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29151847) (lf 6274108103346196) (lf 29151847) (lf 29151847)) (node (lf 198949) (lf 8601229849581628) (lf 198949) (lf 198949))))) (node (node (node (node (lf 99973) (lf 199987) (lf 9021519246172228) (lf 99973)) (node (lf 6556273527833738) (lf 14042167023662) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5912387943877872648) (lf 8458429970553910) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489131342348980264) (lf 13076581085204) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 73355) (lf 205711) (lf 73355) (lf 73355)) (node (lf 90673) (lf 17477337152552) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 15346766466084) (lf 32132931215) (lf 32132931215)) (node (lf 32409243343) (lf 8177090014781476) (lf 32409243343) (lf 32409243343))) (node (node (lf 48049811) (lf 58820254) (lf 48049811) (lf 48049811)) (node (lf 5586648824694721558) (lf 14179341737000) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108231) (lf 7328538151626760) (lf 108231) (lf 108231)) (node (lf 9023792654426288) (lf 8177090820087850) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 5299825684776764422) (lf 17481641819208) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34275686071) (lf 14183637752908) (lf 34275686071) (lf 34275686071)) (node (lf 52837) (lf 8388192490790920) (lf 52837) (lf 52837)) (node (lf 130687) (lf 9021516830253106) (lf 130687) (lf 130687)))) (node (node (node (lf 18098693) (lf 222127) (lf 9023998516062316) (lf 18098693)) (node (lf 62218925) (lf 12806290175030) (lf 62218925) (lf 62218925)) (node (lf 31329718921) (lf 17484860685370) (lf 31329718921) (lf 31329718921)) (node (lf 61182633) (lf 9023162071175188) (lf 61182633) (lf 61182633))) (node (node (lf 23529856651) (lf 213919) (lf 23529856651) (lf 23529856651)) (node (lf 16516476655784) (lf 14591924414510) (lf 16516476655784) (lf 16516476655784)) (node (lf 21273161) (lf 28366106672) (lf 21273161) (lf 21273161)) (node (lf 8953355323415726) (lf 12116922753062) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 95899) (lf 58820268) (lf 95899) (lf 95899)) (node (lf 14970421) (lf 8456778824051752) (lf 14970421) (lf 14970421)) (node (lf 115417) (lf 11425701448712) (lf 115417) (lf 115417)) (node (lf 13096641922902068) (lf 15966568214576) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 7661178405) (lf 32271074928) (lf 7661178405) (lf 7661178405)) (node (lf 16544305) (lf 34150111358) (lf 16544305) (lf 16544305)) (node (lf 124651) (lf 7330050785432590) (lf 124651) (lf 124651)) (node (lf 9024755801373886) (lf 16386402865208) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 18632199) (lf 213327) (lf 18632199) (lf 18632199)) (node (lf 14914706987) (lf 14183095639112) (lf 14914706987) (lf 14914706987)) (node (lf 14651005509) (lf 15421670467660) (lf 14651005509) (lf 14651005509)) (node (lf 121453) (lf 12116654317604) (lf 121453) (lf 121453))) (node (node (lf 41487) (lf 23396692014) (lf 41487) (lf 41487)) (node (lf 16655124874386) (lf 14180681292854) (lf 16655124874386) (lf 16655124874386)) (node (lf 16522794081480) (lf 31197024312) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343765073) (lf 8175715893671974) (lf 17343765073) (lf 17343765073))) (node (node (lf 15281266963606) (lf 17480965225518) (lf 15281266963606) (lf 15281266963606)) (node (lf 33738816187) (lf 14042172266542) (lf 33738816187) (lf 33738816187)) (node (lf 114379) (lf 6908249828777992) (lf 114379) (lf 114379)) (node (lf 67497717) (lf 8386960908909616) (lf 67497717) (lf 67497717))) (node (node (lf 14107828777) (lf 27690348622) (lf 14107828777) (lf 14107828777)) (node (lf 102083) (lf 30110447662) (lf 102083) (lf 102083)) (node (lf 26511909) (lf 8386818906552334) (lf 26511909) (lf 26511909)) (node (lf 206083) (lf 8387374836385852) (lf 206083) (lf 206083)))) (node (node (node (lf 22722974343) (lf 197987) (lf 22722974343) (lf 22722974343)) (node (lf 25681548967) (lf 28494067796) (lf 25681548967) (lf 25681548967)) (node (lf 62235341) (lf 32271038576) (lf 62235341) (lf 62235341)) (node (lf 16524545476780) (lf 15964957601828) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 9716666117399556) (lf 39909443) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15718443557) (lf 30118853710) (lf 15718443557) (lf 15718443557)) (node (lf 8600134121530564) (lf 17620136928848) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557255377) (lf 6908254392180778) (lf 34557255377) (lf 34557255377))) (node (node (lf 10280713976038404) (lf 34142485556) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 21732013667380) (lf 14180684962870) (lf 21732013667380) (lf 21732013667380)) (node (lf 58043085) (lf 6697968228399112) (lf 58043085) (lf 58043085)) (node (lf 33355371) (lf 12943168139314) (lf 33355371) (lf 33355371))) (node (node (lf 15965644998792) (lf 17477335579688) (lf 15965644998792) (lf 15965644998792)) (node (lf 8036632797480068) (lf 17482160576564) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27037223) (lf 7329639273875476) (lf 27037223) (lf 27037223)) (node (lf 207141) (lf 9023992073611324) (lf 207141) (lf 207141))))) (node (node (node (node (lf 99975) (lf 210231) (lf 8390126299830352) (lf 99975)) (node (lf 23801976485) (lf 16516068204590) (lf 23801976485) (lf 23801976485)) (node (lf 27030030985) (lf 30112544822) (lf 27030030985) (lf 27030030985)) (node (lf 63296231) (lf 6909076073117716) (lf 63296231) (lf 63296231))) (node (node (lf 40705675) (lf 216433) (lf 40705675) (lf 40705675)) (node (lf 29647407) (lf 26888715336) (lf 29647407) (lf 29647407)) (node (lf 8389164252632262) (lf 14525085546532) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409231023) (lf 9021514951204900) (lf 32409231023) (lf 32409231023))) (node (node (lf 6414433838244998) (lf 51199100) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25683650215) (lf 23129552936) (lf 25683650215) (lf 25683650215)) (node (lf 126687) (lf 6203737748031496) (lf 126687) (lf 126687)) (node (lf 30729779) (lf 9023165023965226) (lf 30729779) (lf 30729779))) (node (node (lf 24606232199) (lf 30118348364) (lf 24606232199) (lf 24606232199)) (node (lf 25683648159) (lf 27425568844) (lf 25683648159) (lf 25683648159)) (node (lf 58983) (lf 8389841758244872) (lf 58983) (lf 58983)) (node (lf 6886012574026480702) (lf 14318905096248) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 43324037) (lf 204101) (lf 43324037) (lf 43324037)) (node (lf 8316454742348964) (lf 30112559158) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8177644761352328) (lf 15420595673160) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628523) (lf 11429459545124) (lf 28628523) (lf 28628523))) (node (node (lf 27824823943) (lf 221565) (lf 27824823943) (lf 27824823943)) (node (lf 7933291059) (lf 17478142458926) (lf 7933291059) (lf 7933291059)) (node (lf 30253883085) (lf 14527773057072) (lf 30253883085) (lf 30253883085)) (node (lf 17343766125) (lf 8174891259944998) (lf 17343766125) (lf 17343766125))) (node (node (lf 49100435) (lf 45172348) (lf 49100435) (lf 49100435)) (node (lf 21448141334568) (lf 15420587284520) (lf 21448141334568) (lf 21448141334568)) (node (lf 111257) (lf 8174200038640648) (lf 111257) (lf 111257)) (node (lf 32946899156) (lf 17615841947696) (lf 32946899156) (lf 32946899156))) (node (node (lf 6587436553) (lf 34150123134) (lf 6587436553) (lf 6587436553)) (node (lf 33848881) (lf 30110410798) (lf 33848881) (lf 33848881)) (node (lf 124579) (lf 6626775655276558) (lf 124579) (lf 124579)) (node (lf 33881725) (lf 17623895038008) (lf 33881725) (lf 33881725)))) (node (node (node (lf 52236935) (lf 221519) (lf 52236935) (lf 52236935)) (node (lf 14910508559) (lf 14183632510028) (lf 14910508559) (lf 14910508559)) (node (lf 11688643994620996) (lf 16522792722508) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 12815647716463716) (lf 8174890991509540) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 21258761) (lf 26220245046) (lf 21258761) (lf 21258761)) (node (lf 7664330261) (lf 24469108790) (lf 7664330261) (lf 7664330261)) (node (lf 108227) (lf 15352409923644) (lf 108227) (lf 108227)) (node (lf 17343762993) (lf 9020140830095398) (lf 17343762993) (lf 17343762993))) (node (node (lf 83491) (lf 27423184948) (lf 83491) (lf 83491)) (node (lf 33738815147) (lf 16516073447470) (lf 33738815147) (lf 33738815147)) (node (lf 128723) (lf 8597099701624840) (lf 128723) (lf 128723)) (node (lf 64344793) (lf 8177091625394224) (lf 64344793) (lf 64344793))) (node (node (lf 22726658697) (lf 41496700) (lf 22726658697) (lf 22726658697)) (node (lf 5840188786643076100) (lf 14043220831284) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196965) (lf 8317824551395342) (lf 61196965) (lf 61196965)) (node (lf 211217) (lf 8388199470112828) (lf 211217) (lf 211217)))) (node (node (node (lf 27017941637) (lf 202089) (lf 27017941637) (lf 27017941637)) (node (lf 32128196267) (lf 34150101118) (lf 32128196267) (lf 32128196267)) (node (lf 8318658068976836) (lf 15346490689544) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 122479) (lf 17614231334948) (lf 122479) (lf 122479))) (node (node (lf 55913107) (lf 51206302) (lf 55913107) (lf 55913107)) (node (lf 15719492117) (lf 28495640660) (lf 15719492117) (lf 15719492117)) (node (lf 45639) (lf 16248990390376) (lf 45639) (lf 45639)) (node (lf 32408720081) (lf 9019454172193834) (lf 32408720081) (lf 32408720081))) (node (node (lf 30781297317) (lf 30115982390) (lf 30781297317) (lf 30781297317)) (node (lf 16545335) (lf 17479219870774) (lf 16545335) (lf 16545335)) (node (lf 65119) (lf 8316449356544008) (lf 65119) (lf 65119)) (node (lf 66975419) (lf 17616110383154) (lf 66975419) (lf 66975419))) (node (node (lf 10488934797427722) (lf 26888712264) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 54366919) (lf 32271032372) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 9018901463585812) (lf 61197991) (lf 61197991)) (node (lf 202023) (lf 8177093504442430) (lf 202023) (lf 202023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f761eb23688fa2b461e70dd9a79878c8d62b461df02a832d876c44210d61c335ea1c1857cd7a85761d72018055874cf2e1d461cf0b78b5e2db836200d85b181fcc8281f61bf0b7848286fa1cb00c80420d88b6216c61bf12082de872836200d80c616c9a162db848a86f61cb1208b5e301843a6cb848e6a45b1f3fe8faa0ff47ef0049a5201aa0d1016cbc20049a52016807201a9b1e68b87aa27a87ed871c2c22ea85fa0ba61c331e8cbd86fc43a6a461bb115843586dcd7633a61b30db9add86bca5e29461ab6ac83926b761a72ed8c71868c0d20d7619f3038a51836c0968364edb04b81893b2ceca2898ed943fd15643f619b0a0827e01561971db9ab1864c2ca3fd900e0c9800e10140136b780121e49ab1863db2e1449a15862d0163e9819985dcc826cb6173120a17202a9b1285d8325861cbca33b618332782d20508502112843185fc2a6062617b0b184820c8832618880aa6c484fa68561772f984fe6cb617312082c618583220c78be602a9b2e1409a1585bcca22b4616b4559115859c7aa1fbc8f61fb61631e98ba627387c540ad15e40a615f31e8bde857430f0b4830d857ccbe856cb46443915e43b430f2ef830d855cbca854c2d20c3614f1ea87ed852c0d229461472fc8c710c0c2d202284720c06143031835984ecbd20c1c2d20c1511f076a1193eccfb244761374578ff584bc2d20268bd60c3612b0b48bd2022830d3e6cf9a3fd60d30a49a2d3e9cfa63ff58831eb80ca24e8c02204515331f8401453db121db9add452ccea440cc8a3238ad141fcfa643f8c293e6cf9a073d0f630a40130b4845e6b7a12e68b801217c81cd412cffa3ead162404401300483ba39c4f9f0ee82d21318f9e0c28b4a2d3a1293e7c01e008835a2d7843139cc45e0b4808a0c041cf6cc8bd207343130b480220c449cb2f481ed15ac2d20c440130049b322f4845e07bc2d2073c08a0c4401369e845e0b480120739b260f5a139073c45e0739aca1829ade1859b1215a9af60b18be20e281ee3c68f126ca9b362f28e0a33b8c763218c926cb9a92129867e68581220668ffa3e79012101467f138857115ac2d262041ef1179ade2e4a12e68b838a2f8856a30c881619f8e724548faa41f8e5e64689ca07b8fd71ea809a2f587e5272e12e68b88a62729b1e1e9806e1f149cb84b991a1ea809a2f587ea2bb8a6227d467f27289ce6c787aa0268bd61fa456b1178b9284b9a2e0b490fa3e7914e39c89ce3f5401369ea12e68b80120d983d66c98b922f8856a27289ce6c787aa0268bd61fa881630c91023ea904a19f456b11782d215a8fd76c7809a834456b1ed856919fc67e6b7456b1178e5e84b991a07be1365b4401384b9a2e1179ade81c9b1e1e98ba601b89ce8509b262f8838a4528e720048ff63e6907243d87c630a88a635d8cb633c9b29004dade0e28be20b19a2e0c88886120801215a8d7630a90fa3e78fd607b514b0e28be20b1914a4538f9a3e78ff643e832230a848235d8569850c45e84fc2d284ecbbe0c161372bc89f9411d14a39bd15e40341cf0b1a12e68b845e6b781ce38f8612162902a3e6914a411a0726c78ba62738e6d411dade18482c638fa12e68b81ce162902a3e690460d9867d84bc45e0b4809284b9b2a2f2831184ccffa458902d84bc0921179ade0b483122f49b3284c85e684b61336cc82926bd8f1a5b6612f0a49af584ac35a00c8431849ca5e848caf227d611f4559079846ce4a16b6117132842d844c2d20c060730b4809a2f58309819d116814d1563f958ab330988b403915e44358831aa85a216980262d4831133ecae22968b1d33cccf22d38cf9066c2ca02a84a20c941970658032066587762a9876620895e622587725c896661d47876bd9b361e19add711e052711605b0b7826609b85ad62ac97625b896262a6053819a05235fa061711e0668165bf37119bf217f9d0d711c5fa1809c4581bc0a62f88325819e0663688d7a81c60678198d8a81b610f0528ad1842c1423248439424d142424610769e9ab21219a91840ce1e15d60ff154853a50f60fb2c089ba2968a5183dc3820da9a5583ccb0229b8f922c860ef09882a982ccb0682c60eb8338d5d839c6d2838cf063c08b85837e09a0ae827601548872f8832921ec8862888879836c7aa27a8bce1fb60d70b4a0d32f58311833cc9a3258ad1832c89a2b48c9625360c729e8255830d39605a93ad82fc26609a8055431ca7a0964c3b45b90c530dcc3a2cb8c3582ec89e25360b70b482d60fb50bb2c28a523d18ad13edcfb642e60b31ff894982bc7fe2c0898625060ab3bf8f69829c89623f60a33bf8e5616b4d6f327843935acd6e2d78d691b1ca7e096425f10b843209b8ca23298ad1092c25e28a82491b0c6c62b386c1827cbde3208d19826c22a09c82b9825c27a0ab609319b86fe15f8635823ca46289810221f608b3638d827f2608709882ad820db2e6ca8d866ac413304c813a2b4607f0b284ae1a2840181ec1da16a60770b082ed) (ReplayFast.packedGroup 6 0x3dd8f923e3963a58f96423408ee23cf458b3278d61161cefe11acea63d944532e48c29103c2d6303a1a10cbce9286743232dd8b5e02e8359002c00a6ac9a2e453405b40a8fdd002da2e6c484821aa9aca0049a520b0805a6cc85d62ea8e3e0c8869a6a484ce13184d26859a7a6cb80aa1888be60cb8ff63fe915e4588fde40b858a002a1b20bc43231aa9aca0169b3238f801269485d668b9b1212082c20c89a921149a7a13687ee6858122103901645590321838585114c3226a486aa6b2805a6cc8e3e0049a521759a2e6c484820b08622161903644b9002406845268584ea6cb8c822f9a081114c12202aa20a10343231aa9aca0169b3238f801269485d668b9b1212082c213384c61349a1669e9b2e18880aa2f9858684c832d016c01269483220168b9a6c98eba6b7846a6cd432368b9b1212086aa6b2801269482c22ce87ee69e86220c89b2e13484ea6a49a161a680aa0489b1e0cb43231aa9aca68b9b123208c7a6a49b2a0c886821a184526bd4323120801269482c21fb9a7a2ce86aa6b29a2e6c486223209a921339a1602a832e3fe916240b8b420c847ef13184de85d9a91016da2e6c486aa6b2805a1fb860f1839add1fbda2e6c484821aa9aca0049a520b087ee6cb84d213784ea6a49a7a685869a02a812210390164558ffe86c831d1fbcb3e68b9b1212086aa6b2801269482c22f99a7a13184da6a49a161a68122103901645590320c8d646161405b0169b2a1fb83226cb47ef68b9b1212086aa6b2801269482c213484de13a9a9269e9a16221862202a90163e9832d0c8c05a6ca9a2e6c484821aa9aca0049a520c891623f890122219a921319a7a6b786aa6b2801269485ba0db87ed221c2c21a6915111ada2e1dd9b110c8c05a6ca9a2e6c4848244983226cd8f3235f8d150c8e21a43e805a6ca8d7a0049a528348c29016da2e6c484821aa9aca0049a520b0805a2f0991a6c9900e6bd846a2219a921a6832269e84da685812210390164558fe6647a0d30e89add647c6aa6b2801269482c2647432368b9b121aa9aca6469b26016900e6bd84820049a520b086220dd83223fd915e3f7991f83482f1221da2e6c484821aa9aca0049a520b084ce13184d23249a1669e9b2e33b80aa188837635d8e0a2219b363ff8f32455912a345591b016991a6bd900f1aa9aca0049a521719a2e6c4868612082c20bd8fde4578ff640384028839a9269e84ce188a1de685591b11a8e022f08cee3228cf2646991e0a3a1e9820c32e003840d68bda2e0049a5282084d686c9a79820da2e004a1aa6945a2f1aa9aca0049a520b0a08269e84ee14285066a49b2e685a24240591563f99a2d820e0828419af5820c6aa6b2801269485c682061071aa9aca0049a52820a0d3174a0d1820e0826a4801269487ee8808fde685915e144a1926cb60831aa9aca13f9b2e2f9a17a3fd915e3f786aa6b280126949a2f1fb964716e9add114c4521bd46ab0049a520b09ade8899ab20e486aa68ba22e3f7915e3fda1be69e96468659b128209a9213ea17268560838659b12591a1be69e86aa68ba22e3f7915e6b78012694a2266ac8392864a20286356476b78012694a2266ac839286f83e2820a1061aa9a2e591608388a9a1686f9a7a1aa9a2e88b8fde45791223fd9ade0049a528899ab20e482de0b0a196050a10a6c4843a35ba08231d9b2e1258be60c88d16182a1d188ae1be69e86aa68ba22e3f7915e3fd9ade0049a528899ab20e482de0b0849288080aa6a483262f99b2e04d8d6d86fc6aa68ba22e3f8916243e8fde457900e8899ab20b7801269482c2647a1966c4863e86fa246873a1ca895843a6859a92048a2421019b2e2cc8b3a31f8c066ca83620d5a22a03483f63598bb2250889633a62478659b121aa9a2e88b8fde457900e0049a520b084ee14285068919a91895c0c689483f60d461bb324813686e61976b7a22686562131858be688462532ffa25188bdade0049a528899ab20e487ed88adade0049a528899ab20e48d763758c2a6c9622788b86aa88986f66bd611704da115872c2de87246ab89586aa88a620f12084c68839a91871ca7629447ef0049a520b0a1c60b987ee6bd62576c487726b762530318361893c2261b15a2f6b7801269485ea17b9a2e4479b31892c2de18f8bfe0f284d60d5511f0b7911d864cc8286462476cb9a16890cc8212c8122101623f1368bfe0f2a141871c01269482c2871620302a84a20b0a23e0c98b2e2ce82ea880a23188fc2c23fd8ffa45791623f790120ba8b3288c61c70baa1c60b98ba26cc805a6ca623b0308a51416d12e416623707685a30b785a188cc122128840588bc46688adaf6889c7826b761931298be686462232b889f5887ca7631b8ed1886ceba6c962171928a51884c2c20db84ba0c861f7050a1f5883c01269482c281f83fe6cb812213a9a15882cb3a0cb620704d8161880ce6e3f761ff0b78e4a16a61fb0b78e5616a5083439908187dc4ce10c61f32ec8ce987be136)) (q (ReplayFast.packedGroup 6 0x6b7ce963b451871ff887145bc07a02089f1458c23a457c0be29447db1f689ed456cbc22f18ec62918871455cae22c6422f08b80553f9ce763f951532c3a0dd097c2da0974fff3e28ffd450cb068325133022a0d544bc5fe89c5123262a0d10bbcbae0bb51132c39add442cb8e87050f3110a11543bc2da87650eb0b1a2313cec37e83d458f0e3a06d0b2c2ca454431f0b1831d0b3c2ce16343270b18325101c2ca10143ff0b283fd102c2ca10244030b284011efc7a61ef47c31e987c11f1c7a61f142eb0b082e90bdc2c20bd490f2be890d276c9b627649d326d89d1277c9b62774aff2bf8f393cfcafe3cf4f372bf8f35246cafa24649172be8915242cafa24249132be89110bcc2c20bc42e70b082e53f3d0ea3f3509743a9095006d15600650774589075415d1624154fe34588fe1439d16244450a345090a13f2d1423f24a174568a15426d16e4264fa34618fa1413d186413505f4179131438d05e442508741790853eed0e63ee4fdb44b8fd92d1d15e2d150df45791212d1d0ee2d150db43c8b452a6d0e22a64fa34378a99285d0da285401b3e880190cac2c60ca62a7098a25308782ad3d0cafe3d0616329fa2551aac9ba1aa406f01ba161890c2d689461f70b2a241850c2da87d611b0b5a14183bcb0e83b60bb0b7a11982acb0a82a60a32c1a0b9694c2de8284d6f0b68d6d1f7c7aa1f747eb1ea87e9078c9c6078430b0b483090d7c2d60d743630b5836110bc2da10b4b272c08b252c7cb022c74b1b2c08b190d6c2d60d643570b583550d4c2d60d449fb26e89f927cc9ba27c48a31ec88a11f8c7aa1f847e71ea87e5250cb062504b2b2c08b29204c7ae204443b0b6843910dc2da10d44330b68431251cb06251493f2c1893d252cb06252494f2c1894d3dccb0a3dc4f632c28f613dacb0a3da40130049a5116bc2de16b45b30b785b116ac2de16a45a70b785a581ec2de81e42b72c382b50aacb0e0aa42af2c382ad3d9cb0a3d94f6f2c28f6d898ca6a898465b1ca8659396ce9a39661bb0b6a1b988fc2d688f4f9f10f8f9d826cb0e82662a3015916a086824d8a7caea2c8cb0229a8b218a6cf764536297098a29308d873e0aecb0e0ae60872c3a085044c07a044a28f00d82118a2cc623b1628709e87320accb0e0ac627f2c2a27d8a0c076041627f08d8746821627b293825189dcb061ff8a5189cc5f21809ce1899c84a29462632c0a26185acb0229d8f92899507b85a9079429d0ea429626f434917989ac31a76f62672678b29898cae62648b1d23fcae625f88fd2cfcb022cf625f33e87a1423d15a42350334559031896cef22bf871a3a18f39895ce963b562472718a5111acb0e1d1846988bd0aa42249d726d89d588acb022c8622744d8dcd888ce8e3b34faf00690e63eb621b2ec8b85161cb0a161620f0ed9a61834c7fe83450d343a90d1882cb0229c8b21877db3e69683766a050ab46190a9590c2da59061d358e913586fcec63968ffd281ca06280863944fd14244f61b328a8a4e3b35d773a48c3e3b15cb71ce8b0a2cf5aab6aa9d760dc9cb5825cb0e2cf506f2c3a095409d06e40961ab262a0b1408d14240861a34329065196cb0e08d827a0ae46571958a4e196619f08182262998251406cb0e40645871cb8585865c92e065612726ea125414d16e414619326d87ba274612301d816140fd18640f562b2bc962958fcd4658d50d746190d628556373a68ea22e1563326ea12141ad06e41a561f46490b745090b5543cb0e1cea0954f1ce9608986c63fd8a5221a820202f810d183d50e4f1963658f8a6e0878252081961e58c86ea399860d589e0e2589618f2708ad1589c7261b286ce165962585ec132015514f2c08a6e4536177282882d85cc9ba888613317e9cdd410d15a410610b3a48e8a2e1610705b817a07f8055460d18215491868414cfb33e9181841d0621e860d334d893d820cefa3bd8b85396c9c23bd8e596cccbb231c5b2f12c9e9527dc9ba27d5b2b2ec8ced27bc9ba27b5b1f2c2874a34e8f6d6b7c232046c8062944117045801e0464fff3148ffd6b2c57e7c65ab33518d522e15a933b986e23c85a7b15f9f0168bcd1e34a8b85685c12e02c91693fdca7e3fd591f29f8251646caea0a74c0f1ba8c0d591ca763188ed5590cc9210c563b461918158bcafe3a1870e3ce562b081829d589c42a2e156233188e3145cce861c3901145ac20207d8055183d1722c08aea29b8b1e2c88f8e58f964218386fa1c396225438236821460f3e39642303917a43a90d245a916e4628afe26d90121838a0258b89d2261897e58987ba58a51732b6963d453caea2c850cb45b916940dd0ca3c8915a45c460715f860540bca7e400502b45690c9406c72a08da095404cafe3b88f7e3038f3a403d16a45b9189400c21e0944fff3a38b0a30f8b863be8d1e3d84ff708982513f9c9ba39ea0ce2e14cfb4619061303cf7e2e4cee23c84b3f087a095221cb0233e47ef2988ecd0bbc0720bb46ab2978af227c460f) (ReplayFast.packedGroup 6 0xdf98fd640d9020e5992d974cc7a33065cf2c395662c28b0e1c1957d827c90682759633df97b1650d94265e836a65865cb01e810d971c0ba0d665c302e835196fcbfe0d6551f05a951d96ee1ee96165b32c3a5b296dc70e1c195a196ccb0a2c395c22c28b0e1bf95d596bcab62ac8b0a2c387561d784121b465ab00f8b85969c70654b65a3029a57d967cc060d6659b3e08f8663d65972c28b0e1c48702575432b029832995acb062c3812e95a65933208405929cb9a3648bde92982e9963cd92962cbde30b658702a84be95f658302e805595fcbe60c9657b35da54d335ccd62e1657704b818d95ccdee35a656f0508d6d95ac0b206359af301a119284ca1266b99720e69939959ca7e3b55aa317885ea7464a13284998a0e89935284c3920eb994d18cc6320e8839e6c5463374883b6693462f18c8a1218b42430e683a66a8423f090823d958c06281d61433248446850655f8198cc1956cfd61f980820fd65572158fd52cbcb2e2ce8cc1705e55670585f6732655717285c66f853373438f3d4ccd3364cc8055193ca4e3d88f66301850a1938361954c5ea16f9ca9953cc8633a654b74f85ea7d94d2f34b880a24f65472188bba02087e9950c39a876653f2ec8bc23b141d7075813e015615f2e3a15d900cef2900653b04d843994dc0822ee88621f96533113830594bc20627c65139449cee72383866956513944836e0e79a7d944dae20dc9d9969ada6a0e683820ec9a3569ae5120e9837669a65139449a3d94acc9e90b652734d89a238d652307685b1947c3760ba651b0dd838272c651723b89a9944c38e71e650f0f4a111942e50a9439cda17c9bdd943c5ee17a9c21942defa705860273243072f28305941cae2296a229940cf6a3db8ea282064ff05f817201564fb268a4f738d892e38964f30b582d20fa64ef024809a27c64eb2d98b7235964e72d38d65938caf227b64df297a451936ca8e24264d71698e563948f65934caa62aa86cd933c89e01564cb32388a1931ca5e22064c3021808e27c64bf2ec83e992ed6363db456b022856992dcee63c864b304b8191230c97223064af820963f3d9963e3da64ab2d485a5929cc2e928d0e23fc649f28a8a4a21f649b2e6a07687b8325925c27208a82ad924d0861ef61c309ca1c1923c2620a7648b24b89a9921c88a244648310486c191fcac63da427f09f85a98b0c2328b0647b01da31191dcee632d8f2591cc2662288ad1916c266168423f074823d8a3c01e8a34867025a14d210c8662108a512fdcbfa2fd8a5184ce45a91ca1327c6647317385d6747645b756a45a7fb456b2f2847615a47632c38b0a1d8646f1ee89d591ae26e2e46467394a079918ce4a81e645f1159641916c5c67cc645710486cd108c4222e1503b0218211181c606896963a40e46071b98605914c7fe2628881913c10208990c58fac26e8fa46ab1f4820e1aa644b3ec8cc1911cd3a3db6443008810990fd0ca3c8643b3418f4190dc14201548c332d88c1861cc9286164333bc871e2bf642f04d843190acd3e2608945909c0ba8a064231ec8ad1907cd3a82a641b34d893d905c7ba7e864132fca081903ca4e0ae640b3b58efa3bda4072fc8bb62e164031c7a3058ffe0823d863fb0cc83e58fdc3360f863f32f08c862e163ef0cc83f1436d0da42087bd8facefe1b263e731b8ed510ac42a1b363e30e59e7d421d0863fc63df29ca3c98f6cd4e3508b858f5cbc61f9427709d81720aa63d33408ee258ea3523cf81661be82b58cec8868ce885609263cf2048a518f2caea88a63c73e3a2218f0c22204363bf3bf8f718eec7fe24f63b703b8222093637703b82228dd63b302387e18ebca7e89ea3a58eac7f683763a729fa3a33198ed58e7cc663b2639b0aea39705b817a01563932bda0be0a760a7260a0a58e3cf8a8e2ce8e3b5615b8568cc98e1ce8e3d863833a1a2bd8dfc166245637b3178b858ddca7e09563732f5a14d8dbc21e83b636b29382598d9c21e096636331888818d7ca8e230635b088a2a18d5c7fe26a635358e90aa3b88d023cd8a0a245634f02e83e58d2ca4625363471d182ad8d0c9ee1ed88b98cfd0b64648f418cec9f28cdc08e1f9633342688c58b6e2da464632f05fa0ed8cac12e058632729382ad8c8caea29a8b1d8c7c23683b631b02081098c5cc6e31787e58c4c0b2042630f1cea30b3bf8f65046c0c204663073418f3d8c0c87e8bfca463b560f71cfa0f58beca8e3cd62f710986cd8bcc132058515729691558bbcb868bac89a348893d8b9cc7a2e38c2e8b8ccc28b7d0e643e62db42d89118b5c07a0424937833893622862d302087e18b3cbc233b62cb29b8f922ca422f08e822d8b1d0a24335147245961e3cf4fb73ed91458b0c22a01562bf3b88afd8aec2aa09e87518adccb637262b328aa0ed8abcbce1f962ab225893d89cca6e88ccaea2c761db2e6a075870c22a07861172ee87e583dc33219960df2228909835c32e834ce960d860cb34187223d0606f31b8879))) (q (q (ReplayFast.packedGroup 6 0x5a36207112a205868e1a21e867a70cc83e9843cefe84386ce9e8cca6228679f257890d907c7369076173296a1719e6ca6a1ff898621d45170638515875c7ae87556df1ba96dd9a2e68a02388759e5ca5a930a7359e4cea61d08f719e3cea61d0a4459e2c14e08b67873a98f619e0c3360fa677f7d385f673e5c177059ce27bb85d270a677b9cea7772ae894d9dcc32e0d767132d2a711989cb7a2dc87b2989676f1ec889e45a676b0f8a2420fd426b09a8ac2089a6a29ac916245a5b3f2d987ae2dc87b26cf676700781619d8c94e37b89419d7c12e9d5675b29e810d9d5c0b20626373026a3719d4cc9210e4a9b2858a999d3c092854674b09985b19d1cb4e2d48f099d0c1da16b673f2038a519cec3520d580ce0cb6737296a1728aba5fd9ccc2862b4672f0528439231c80686b48bf22f8a82231664399091759cae71a2f18ad23c18ce9845c852845672709b8efe1b367232498ad19c7c80621f671b2f18c8e33a671750aa65250c67132d78ce99c3cf1a815670b2898a2a19767073918f099c0c80603d887d9bfc0b20415f770d186657dade727da8d927dd66fb110a2059bdcbce9bcc08e853464719186422944a1f2878ad19bbcb522db8ce99bac41e1b366e72f4a15127ee12627e66e3203894d9b7caf22b466db2c187fe86b66d706080559b3e6ce0fd66d33348b859b3e34e04265279498e2508cc26282182b204b82318d5c87e8d588799b2c3c69b1c0ba043665b251894e1ff89b1843cb0a3bfa10e1b349fb3f589f9991ca6699665b796da64657566c31e8a1a23c766bf342a6b63ed8dc99aec972342a6b63eda2b59adcd0a9216457151860d8d7d13644e963a4268afe2a1ca868d75f2307f820e01556db1b786e25b6503b40e829d681c7363bf9e2567fd98e67f8d926815e2709b86f29155dfb77e9e267c8868e7e45dfb9ad9e161a19df99adc69a1a29f0d9acc7ae26f8a5191cc042271a4719abe52e299a2ae996635b28aa3599aac21a07866a72868a36094627b289a2799a8c2de0b586619a7ca32270a69b16b86619a5de867a689ce7025f877e49f8622b9f899a4e6921e087927a7669379f878a7d447739a487821dc87927a066939a49e661e29f359a4c77a1d99e619a3c806035668b22088769a1cbba853665f2bc8a66997668302ca67f01d810d99ede3a7cb868e7f1667729ea52e0818856093667346290521a9666f9218fb637353134c4930e45a666b340961f3d0961e921520b482920e015666748e923e015666308880f2093665f94ba65a2f3a4c21f944271098412058665b0819631995c73241b665329a89862c7664f2888b1d992c2361cfa08591bcad691b423308c81d201566471bf870657064a70e6a4a591dcade91d63533dea35124dcaa224d515b2ec9159090c3a209060cb3a1a0c998ec22a0aa651f2e6a51d6a8c5f26a865f72c2a639943cbce97d4a973b88a95909c3c6909464f033864d08fc0b608f63c701fa50d8d1ca6e8f1512308da3450bbcb0a44842c30b082ed43cc2da43c65ff296a5fd936cd029368f3d933c94a251880e933664344f8dd13a6cea23a6a08268b8f6986bc9ba86b4937051893598fc27a0aa663b26f87ae29fa6373a38a5198cc6e291d5f7b7dea63217985fa73c66337d19fde17b9d117dedf7a75485de7f750373999036276662f298a4e194bcaf294b48ff1ea87b223f61df2968ae227b5a6b69aa1de0e383a672466273c28ad180dc10298a5dd780c9ebe361a035750e50a70d85ba6fd5b3f358894d69fc3d20c25a6b6cf9dd60dc9d413ceda6a9898f3a723839669f662b1ea87ae29e887d93ae4ea8e146bb1ae8ad1984cea6984652f299a52d906c7b21eba419989da6a6ad9cbe0dc9d7d84fc3d684f6623298a61f2bc89f1986ca6227c661729f89be1eb8e96984c226294660f29da3e57c4cb863e193757bdce963db5cd77359ef673d85c67d25ef716e85b67455cd77359ef61779f11982d3464cb87ba4d950ef04d90ed981cf8a8e166039538cea3228f618adc9728ad5187262918597fcae227c65fb0cc872619965f727a87e92a5cf7e58b46a31cda3091a7c6a22a5869d8decc4e8de640b2fc8c962e14f2b29b8f8e3a3a3c63dba40a3d94f1f3c78a863ca65f3007803205861670238bc685965eb34c8d262e165171d6833219852ab2c18b0294552a74a992aa2e155f305a95f1917c13691765df0b782da1b4458f0b1858d016c05a0b3598b02e8105643d90e66264a39288c29973cbfe0d565ab2ef83da01f830965cc3ce977594f43790f564ecfba3fb59372ad8ab29155923106841697aa5aa0d7590f64399220e5994d643c39a973590b301835d63fd90e63f99360e7990963fc3aa0e498fd643d97264e839664365ef21a810d97acb660d38055662d93664283a666265e72ff835d978c0ba02c851d977cbfe976c0ba0d765d731f8405973c3b263f57a334097a1965cc060d5595f031835164be5969735903640995e642837264d5903640836a) (ReplayFast.packedGroup 6 0xa5fce7e3b4697b0f2a5bda22e8ea40e667315fa672896682b04b91698c1cee28c15053462918e4659052410906a1a7a88a18b491b2828919247c226a0aa44e03b85ae2d889c23958a522b4891e20469772baa0f1a22c4861e841d729c81d6a2269730348359a5bcffe3bda605075c1d60ab696b3e3a3dda59ca7288c69631baa95f19b87a1a56c72a8a9640f08da085829c22203c90c534be40e3dc4983260a0a68ba8d2e336ccda2e169572b8916e9cd69532ec8ec9a53c2360ab50db1e990d9862c4ea922892e2c5a4b235a89a63d481192d0e18a43a4b3302e886a045a5ca647822665c42f73a38f6d016cb322d0805a0bd694b3d5851235a694713c8bfe846694322b881e1ef503329c8b290b3d01681490320b366f32eea6f196ecc7e10262bb2ff9f17103835e0338a51736e5ba0bc5c238ae875d176c032008810d172c5ca7c5a94217e85c670845cba5185ca74685da73345cb17285fe73669476f79be61739bf5a50df1670685d67135f1718085f61749f15a4fc0320088105a4ecba20bd8fde39b8c7e43a5c5f01c806a7176937361a5d1a4ccd82974692f9bf80b28a9818d2eacbaa180806a0bc500b402901ea4ac3260038405a49cace0ae69233df8f25a47cd3658da3fda46ca7aa45d16a40066bf32d853e9af691302ca4b1a43c1868a563c3094a3c2092633b991a52e2f382062bc8a668ce666b256a669709dc2617a85d27bf5c2770e85ba709690b0dc83967606357a3ca35626c69076c288227ec6903200887da3fc04a00b8161a3ec04600a8161a3dcbce8cd68f329d8a6e26c68ef226894da3ac036010819154acd9236aa069549c5a288d81de093551b54a952632d9519a39c14210e68e30fd83e602e8361075c25a09480b201e81d52cdc2d22cda151a37c07e0c368db5f0977e0c6965d10bc14210b68d739285a5a34cb8e2f888263698c2da33cb96163a8cb1efa8c741d8ff99d5c022064610f3bf8b0a843427304b8106015a75609ca6a9a10cca210d5efba109cda7c585de7be6843a109d1a16e9f4da10c5b61719cf9908cb0e098a421667e84266762fb42a963a8be68c329b8b29a2fc93e251880e06268bb29f8ecd986e61a39f68b702a84920c968b372b9cee0e09c7d6f8dbe21769cf9a2bc2620ac68ab27386025f863cf0cba3cda29c18226868a3156a5ea389689f391a74639f689b71c9f8217a9d59a25c9ba2708e7d90ec71290e68933a98f718bec9162448a0a8be688f1618ea610e8ca23d8688b08782b5a21cefe3d85c3720887bd0ffc1220ff4d6f1ad8d6d70ac5a216980362d883615a9dc2a70d85fa6f8569f5b096c64fc96a65a76883a20826254c68832baa0f25af8a6e2c796c25b1a88225f85725ac8d6a1548d027a586ea5a768832ba829e021816204b95328db93f1a1fca6e3e3a229a1dce8e3e2a3a55a9d5321ba8ade5a9901a5a8a87645c56a754c821e5a98ade3df86ea3b88f2e8a987523fd81e6a1da19e40496b628090355a9c6fa1c1906e5a968773978e66a1d687b2b68ca73999036280901110ccca610c687799196b5a1ce44e183686f29b8f8e8f26793089a72f3a5a6a19c6e0829e447db39e8a621f666b7256a6b598ccf8698c49372b28935456ca7645648d3234a71991bca5691b666329ea66198ec27298e61cf329a72d872c63e13b86b6872a1ce10e63332b5a3314f1ca7e4f159230b599218f4cf7a8f466332b7a6318d2e34a3db686b3c69abd8bfce4a39f6007288a2fd800e0068008d7a7ff68670f28575a18cc523b4685f95180821fa8bce3b4685b355894d8efc7368ef685734ea605a14cbd239f684f0ce83f1a12cc4a3b568472f08e7d3c9cee23c9684327189c216a64db3d08a0a936683f3e28585a0ecc668fb683730f8b85a0ccee23cf68273188879589c03e01287ae0628941315c726a099625310cc56310682f022a205310cc422e1642326fa421458cac2458682b089a51590ac89690a66d723b88da24f417705da6d5a09c34a149682341d90f9a07c89625ea3b9863cb86838a18d6c9db2674b8372771617b28d822285e681b2028a51a05c2060924e5b3969a2d8daca268da62f7866a2f60154e9b3a68f65a04cbc685365df09ba5dd943cba20ba433f025a50d035c33e03549f7417900927cc9f28ab89f5024c092844680f0b782d619a680b0dfa5a1a01df2284968030b782da1b067ff024a6e59fecaa63d967f71fd895620a67f3031835d9fbcbc62f089ed3edcd0a3ed67eb3d98f6234e874d9f9cada40d623b032a23990fe43e46267e302c8055945e5161974b372d58055266cae62668b1d0b3c2ce2cd82f59f7cbae0bd67db04c88a19f5c0c606263ab255a3a99e4dab29e467d31b798699f3cada6a467cb14f87a1993cae625fa64e8aa67c725f8b1d9f0c15e1bd4fb73738fb624548b72b78f262a388b59efcd3e38967bb15d9a0615e679f222a79d9edc6f20a7610f8438ad19ece7b234d8d3a5e767b36338d5a5ea67af1ee98319eac546)) (q (ReplayFast.packedGroup 6 0x600463b4ad902e4b592d2087a0ee07d82028e592ca5fc89b65f6863a25489665ff812e29e92d2064a1d602ca36118ed2b660092b64b297f228587fa28289fe26d902e4b592d2087a0ee07d82028e5977e14e82065fe92ce07981662b6863a6018d0e3b8a2fa3cd8fbe430888a22489d62768ba639890da01981c518ed2b640b82065fe8ada28289fe28389b65f692d64b4821e83b81f6080a3965df853a079a2a61be9cb689f97d25f086e23b98afa1e89062419903e30e90ca3a38f22397a21ea3686392bec67643181025974a174ad89b65f6902e4b592d2087a0ee07d82028e5977e14e82065fe92ca5fc81668a986fa5f597d2285891642b90be432902613098022b68ee66a4914639798063a3a27e887a8d9285d2b68a986fa087a0ee05992ca5fc92d640b81f608092d28e5977e5f597d226d97da14e820633f8d0e34298065ffa27e5f0980229e97fa4b492d62b686e228590ca4b89a91285d0661e886768e38c6e59749b74ad902e4b592d2087a0ee07d82028e5977e14e82065fe89b64b297f207981668a986fa1fd8a5625897d65f498021b88ee6451980689f97c22858cfe34297fe2be90661e88676a1d965d2bed7d23b997fa2b692d24b58c3a43292e23c84a172be891642c90be41a90261e884c2186861e285514734391455f5dcb640698065f08d0e3a1a33e24557cf087a5f54bbe0a692c4a8f046a4b1246ca8e24652e73a3a1bd4b8ce5e4b84f232768f221b897cd4b8ca7e3a38f8aa5b8ec54b7c2064b6ca6640052cb4b292b64b492c14b2d2d64ade96a4ac980e4aca966254a3de3dd8aea087a0ee059a2a61be8f924b892e660292b65f792c25fd8d021fd891642d91923cf8f423bc8e865f5901a5f252c3087a0ee8cb81724afd16a64752b7898a6525fa97f62228d0299a89123a190b65f291924068f3e3bc97d54accaea83ca96a4ad92ea4ac981e4b252b7087a0ee2c392b63fda24e9859a1544fce968c18d06464902244f84c23738316305866282e8ed14adca72087a0ee400825a02c92be4ada8294afc21e83b8a7209680b2a5980da40089528f78f76a5a81668a986fa04b916a4bb92de8e085524648fca07152bb3618daa680427302c807609c52b38f78f76a59821e83b81668a986fa4b6a72e4ac92ba079991d4aec9523a1a382462919230e90b660a92c299a8d024af891689887f64ae582b25f89864afa46e4ae4b3f1cc8b3d607e52ea5988e68ce581743090aa8ea57c73e3978b3a3a30959bce8e8c355bb91fa349520cc6ea7753073a38f8e8c353032fd8c7140dd03661146a33e386a140dd83a56ea9f64c0966e5208a72a5a821e61297c63b886ea400825a079820604098366078ada2959035326cc9a2285303a7d85464c09816520983a56ea966a5aa09661297c61be87323b886ea19e93065e287a2418906658e90ca4cd8c0e60b8ade25f98294c1ce5e399a9e14c0d83a52086824c0930656ea9172ba8a6ea1f821e83ba2a61d4816e05ea915a7dcf7e60ea86e61269f329d8ed5a7bca7689d69eb086991da79e35a09669e39919835a77ca7622069db7399d920da9e65a4ac92e35a41d708781d59fece8e9fea87d70dc2de0b5865543acf7a5a450472e59c3539ac27a3bf873a1b34e3f2f98c82129a9290ffc68e38f85ce0ff904639a4b3b84d8e6e0668b3a43a69d728e8a222928a2e2fd83de2128c71a74de1276b84a26e942e30b89c8a0e39b250b8c2e20e99b253e6cf9a0c969cfa5b8e21a72dfea78884a676f69c71d281863dc8ac62b3894e29282b9a70ce9629fa1623b38bb68bf69bf04090c5a6ee39613ea495a6dc0c613c83518cbc2228cb69b3295a99da6bc03a0118191a6ac9c216b466708986660968252a69c0ba97269a308782a93edc16a3ed699f079a7e5a66d596573857e56e68831d2a2a59edc26e9ed5eab0679ab9051c14606455637aa95a21c095617aac6fe1c295657a9dea67ab8d7a7aa66132c2a6119f6c22245767239f68ad18dfc986063617b0b582da14756c75afa0ee1d356bf089821e1d356bb086a1795ace0ce24888a15aace1e15c56a33418d0e5d3569f0a8a72154cd6ba4fcd3f254c96a25b08a725a7a2622668ae65aa96be2c7a87e25d897e5b18d6a5ac85721c38d021fd85522a59eae46487521d790b68dfa2d95abcf928f7569fa1b969d54ce86e54ca95a1bda8815a7d69e5ab47eb29887e9871cc723a5a1c5822e99a8229fb635e9fb9a66dfbe7f38da67f669977d49d1e0db9dbda64cdeaa5b670f9c3a0619dfc39e0e19c815a9ddaa0db9d0944bd6a644ba77d732c5fa732698f1739ef99bae6ea17085ee73366eb73885d67bb620b015a19a9ba4d23348a3b9620ca7e3a3821e2c38f8e8828a9e2a98aaa294a38662082a9a62ca7e8f96987379a96d0cac0620caa1ee81d69831258d198b6c21e98f4f37343816a8b68f359f1cd022598ee28ad9136837d0aa58ea0de2828f3508cc08608c674f2b9a7c57d5df567e785de1789d2a9d39c59) (ReplayFast.packedGroup 6 0x5d0c50e06457335cca50a17085d66f8573b7be973a732a6e95cedefa179a6e95cbce7e3b2535f0408c6e98a53573e38f924e152ff4d5972e2c3973a1a097ce26f82624bf933e2bda6254bfd73a2c3a6165f392fe4b586de1eaa52e4d7937e2b593765cfce6645c573b1a097255cbc682476972729b8b0e26f8aea098a3ca3e3a6255abc67615287a14d5d22e46896ae014802e00f804a2c0a61648286fe1a0a6661b89726489803e012802e014a6662b692364828b0247487aa2dc89be2d98aeaa5a924635787569898d0245c9ffa7e589ce0a29c554d4c7064d2499b29b89994d3c55ea0e534b3bc8d023cf52f73a38f8a6c752c715f86fe7bc52233a5972d474d1d2488934e29c8b02087a6b24b18e964bd52c74d38b0229c821e9ac87aa4b1934a8778eae94152c75ce93561c3934e29c821e2c093523dfa6b23a0a2be46290ca5cf8e664b1573f2b6973a4d58c0e4b1573ba5a934d5cce50a75085be1749cf95cbcb0229ba6b15cac3daa3757271eaa52d5c8ce962c382369ac571b0798ff55c4cabe2ac8a515c0cc7a2e88cbe819a5615bed7b21c0986d2c6cae62c656e7337a6d15b0c4da84655572f4a2fd551c43e42b553f2398f35505c46284f54079b98ec54ffdaa64f2c1aa68452c304ba76692c52b71fd87ba222a7f688b890d4a1d3ca03994294a0c29240b527f92aa15149eda4a0df9c813edcd028894eef0db9e6d3bae5de8bd4c1f3a5a3a1306d76a2ba8a6e4a0928649e927e6058b22a1f8b1e83c941655588165de89525dc92c208792b61549752269a0ee4ff87f634092ee22981665b08fb644d91463068c1e3728eea3bba1594add2b61c197114ffd28649fa64a505925aa4552ef58e90aa340896693652b71be97c65de870e555901a5be525f298963144fc4ea15c4b2344fa2622c89816497a96a2baa16a99493fe15492b65d09756556a2da496816654ca6ba5de52b7898a16a2baa6524ff92b640692ed4add3fe154a96a4bb925a4ad96fa8b396e94bbd40655052b73a1870e09b8aeaa59a96a8f7981654c96aa95c96a290e9eae465875e41aa2da4ad866e1e886da4bb829d4ffe966254a96a60595525dd973a5d3a2a6a56a2da49690361be816654c8e865a8961d4acc95a32d8ee2a488d028379165497d13e2c8925ea5a92b28988aea99493fe55694076058552555a7c655153ff087a0ee1bda48e4bbc2028ca52b389898165c0973e5d08aeaa59a65225495425cb821e99da3d24ac973249dd16649cce669f3525f44f8b2285a927249d8aea9949552087a0eea45a64a4bb525b087a65544fd53e5c98b22a5a972aa5989528f78f925c8925a25f971a49790621548a72605821e8a9a0ee4ac86fa05986ea1e8866e40096e607d901a992913e54c525f58ea3522a5816a5b9a2fa54f525b2c8a3de3e4a966496925e26992c254f4b232c893fd500c1868a14b23887a26250098162ba8b22994940615494169f1a30b3e394198c0c4ea139a8ad8bee64a54c62cf60596ee9f196fd8a6e1ee958621f85a941183dc2363a5a0f5878c7467bd58178a69815607c86a26c49db2b689d9605d81e60561bf0888259831ce9230f8ed5766ce923a29d9979ae0c679a9d960da9ce9831e0c672e837a72260c70db839275e608f293a08e040a0da8315d9b38da3f238c5d8781982c1411c0664115d6f2988ed5607d81e5035837766839a75b49db29589d9607d8366075a179df9a7160dce8e3dda8ba9598bb629f983654c926e49a8b0aa1da126591a9923ff860e5b5a89634d8e4a86f970a68596f6089866298480d28f35a17182831a19c857e6859d8586fc60e54c8f7616196f6685831a19c853275b61a73a382f69048f65849ce8ea5ba56560dd81e5538f7634e874a6c798363da5a7f75c9b7e1289de969ecace0ab5a172c2a5969ce9a032afa385612c9c626e8ac240e5847142a59560ec21e83ba68209358372b3a32560bc98a8ee582b021829d5b6c6fe69e56cf1ba96da5b3581f5da8f865d949d734389d5605d76a3df976d603cbb23758ced602cc86378a2cd04fc2a204fa8be0655807239a1155fecbba8cd57f74388c355fcc4de967405f01780e95facbde30b90f684d84a616357df023a1e28bc57d789ea5655dfc07604ba68213a92cea0781614b9d10630c52e32ef81ed4b3c4e2a4b52cb2158f3604250db2ee90c702387e6849a14d430e3de26c50b32f88f9942bc07e69f5087089a5f93cde6ae1f84f23136a7d5398ca768c04ba729d8e968f947c32eb87c22bed0860b04a171fd9145281c07604249ff9f6a5c9275d81691b49b718e945d245e2c229448933a58a7e858a1a63b347fb1fd8962245463b4ad902e4b592d2087a0ee07d82028e582065fe92ca5fc81e6059a2a61be863a3dd87fa72da27e88d97c26008ada3e197fe29fa8764b9965ea368e5e19d889226d97da1fd89622458cfea5ba38d26dd2b61fe980218e8f865ff8f763a39645224d0ae42c8c3a4108a0627647fb18e92b66018f7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4a619494c4a212c9db5488cbca92f4f2b19e85467984b334139061276c3a6720497f271a9a9247c66e9b041d7247897e089a79248881d655687423ca497f29f897e3a397263e38b226cfa87e2ca88161d28aa62b98f629fa8d5a269497f2479252556491f25f860e3cb89da83d891e3fd49db2cca9763cb925254ea2ca3978c1a605870e8e0919641a89da60596ce49549db605870e306a382465906a4628c3a2c8826e276991a1b692571e8866e54d49db0798206276970e5b452532c8a9762cc8c1a29f821e496a086400a36ea35863a4958512061970525fe9760d98a7e25f820694ba33a094824a02087ca02d810d25fc97e0d9857a915975e0d98b328f793c62c88eba5bc8c2219d9e6d25fc36615ea4562cc925225f93c72c888168f78eba3fda24e84ea5ca0d1a439494cc1a2b6836615ea4563cb8b32397981618286761c3a38245c918a1b68c3a2c8881627681e629f983a646826e4f14fb7897a3812ccd252183a4562cc8676306a96aa5da64615e8fb65b386f679853c71d59e653edd25a5c54b33494a4561838a7e25f82269e48e964888ed23b38f9215e81d63ed8ae63a58b0229f8ff6893a2622c7a5aa9728b329f6995a65b836e64c4fb73e4955215ea4563068b0233c954232d89727b0998e4f141d71cf81d525fca7e54e821e4968b225b8881662096fe25fa97640d497f2c88c1a6058c2225d96ca5ba8ae62c7897e5bba3d23ed56cb32da64298c525349496ca91f8ff654e647f5b2925285ca3465c58c198b2c55255456cb494a3465b28c1a081971755695365c3d32655256cb2c88c1a247925707998165bf8ee208196f28b296c9247c2263a583324218662076a24e3a58b0229f826a2ba891ea5952538d1a47e306821e83d86c603b821e647925a09882aa0ab851205b81861a8925288d970649591695c1c6ea1bd866e92497067d2970e3409715924c66e1b8857e7bb525308782620aa925206186a205b916991fcf928e762d3215a2d1886c2da27089be324a219901c9c226fa40590ec3e63bb860d906c92e37ba949102cdde95342cf407905e345405b01682ce102511b123a5912cbd08244691062cb8c2d904e82230b63f328d8a1a09663d73818ce98f3c5f607a63ab020a8118d8cb9a0dd8be230b635320581158d2c496a02615b208a1598cfc07602e83ce97b6333239a6f58c9c86a99f630f2cb8c298c1c07626f89c604ba7e1287ca1a28762fb2f9a5868bdc9f634662df3f5a7fe27b62cf2d28b4e35862cb29586ea9f9628726ea6dd864c03e01281897beca568645c4f25c987d6fdca463d7893d24ccb0628b89322b45aa31d3a7861d6512f44b9bf66a89be617b9c4d5ced73a9ba9ef95cee98e5ce5bf744b9aa217785e66fd5c2b2f983295dec2c256e9fa9412cc8212990494abce963a3875d412e5a241284051aec6be1ae52a70f197794a8c63e1419c294a7c53a15497a94a5dba27839daa8809d094a4d2927b48da27b7529335f8d8a7b351b34a786a246c928f263a2c946cd1b2a1b929d46cc6a24a787ae1ec8b722d98d6224f89864a3897e4a4895200f804a2bb818a4ab92a21ea8b7a2d58f8246ca52e8a1929646287ba8cc8cb64a962871a88b060878a729ac8e822baa2a690886fa3b78afd88bc55214e92a15d0c12e24b80c65d062272e38bde442a2de30b621f37da489861cf7a9f1615b019a8cd7fec5427fe57c701c97c51f0c0721f0614b296a955837cb9ea50552b36f952975bc9c675b5c8f2eb9c8d819c44e861580f321980d6cfcf8e9fe4d232268d2135bc4fe35b56271ec96252bbdb3e1a849372ae893511dc45e84f430711d8305052c14a9e8443305284311f6caee1f64c5790686a123fc8fe1a84ab785e8c5509acab609a5ffb05aa6b975fc95a99b5d6f28da69d589d6261a85d432b8a795723c0721f15c7f1d88362033a14971ece922ffa5656f8cb4a2d88e9231399af75b8e7d60dcaf62bca14d5f1cbae92482c15dec0ba5fc573f023a16623da4c68f5450f14399ad56ecba281d53571228122975531b73b838e71f4eef4c68eeea2c837a0e29cbd4c6d31a60d83920e89d7d4c6dc7e71e83ae7234eef0da83763bb52ff2db8b4e39f524753d8972531523f2e8a561487c50295b48132058811485cf861c4a3053d1cd5aa714d2f1d28d5a06195baa718f4634b51ff80ea04235ea045474c9be9894f4334387123d046a34c692fe4859356474a9761a8924648f92363e085529f1921e05791fd1a8d3562dc8b663a38f8ea2186a235957271cd97c54c9cada4c953574c6922d4c9c6ea5cf531b4bf93264c6977a47653274bf97264d58d766f893265de91f96f8cf8ea1fa7fa2a9874a93a53575c98a6e4d5a3c95c9d726474977a75091f23e085529f19be24735d432baa0f24785cfb0eb83a268f5ccb3a38f8aa215c5729d887d6f8c15e46a5b1f3a38f8a8c3577b012803e8b6925a064577329ea6114d4cf824d4576b403a9215d4c74611a8236a49574f3e2a78d) (ReplayFast.packedGroup 6 0x1a88b85414c4ea86547171c59051260cdf686248972258981849cf869af52b33df92b15fac38e5fa56fb3e2a1255aedefaa7356b329096b95a7cb065a7471b1c6a67109acaa25ac424709182693d0cf425be609f12ca09d04fcaca04f42e303682e1a18c2daa6e62e72f7a2e5a06d0661e86487154a485875e1d622065530cba5518bbca463a7a2ed68bc90612fa2f91fecd0e1fe4eab2c18eaaa0655e31eb87b2578563f68b963d33ec70a3df8cfa2a5683b20f810da0aca6239ea861a08c75696d9f9d09fc6c209f86cda02d8e63df98e19fec4f635c67ab154a7a99fdcdf67f1420b34da60507ec1fa082a3959fbc9ba9fb91499f9e53a6ac67e362f8f8663067cf6378f8663867c740d97aa0c6968d9e8d79a609831a59f679725086a1600cf8660067676198f8661a675b4408ced4adca2a0aa495729589564ad672f1ee9fb19bad6e6a2866df3a48e8a5b9608f1c495715f0c70e56d567b2918c6659ea08d597d65e59a867a5f057871c4870e5e166d31c38706604662b0878b0e09d98ba98a80552b0cac20ae66bb151853a59266b361096960c697b19a7cc62461666f7ed9d0a0dd9da999aca764614f431c487065e3491b1c48d0e3d0891a4cd665b6108f7e60f60cb1c48f8214fa0ca897c66e8976643989866198ae3229f650873a59085372c96634092ee3726627294832ea5c66132ee8c71966c73ea534cfb33e8531339e59a339465f3a58226a70865d339d8ee3df98f120ccc2220c4cd73398cd597edf9e1db9f513d1c74a3d1818629382b53d9ca2628a8f656cbdb7e6cb9de91b5c73a09e86d5544c67a19b9511595c61259565f77cc847d97ae12a11f64ef517866e51f5a7b93b947d5c3c7b25c34f6769e8f6593bc6764f862df2d8a2dd92de0828e1648714e95758d7ce5e92d565f19d866e59746237bb9d8e1889f35185de627a0861675c63232b082a9764e73a76446a719b86a58b7cb6e35960975828f865815a6f2b1a38562ec27605f80551fec16a1fe58b7256a48532ac36a742489b2268ca962ce35e8ad58af403a4012cac9862ca58a32da8b76359587b3a3985794fa60160ee65a26a58232b18aca1b257973b296af3a28e7d3a6cd8e7a34b3360e8e991a9c6fe1b7857e1e88b321a953673a5a8b94d8d3664d88055336c74660e8469333ccce336567b265810252055e325386a1530ce8e3dc533362ba86e62d98ba5e598222a5919641a870e530914e3e498b22ba8a6e2c78f7657898b60879a6e4cc96aea6f96795f8ce5e6a4579761597e25e5585799295e15f8d4c262ba97662c8d06578a9663df8ee26158f3e46490b661e97e226198a161ed87a8db9332059898e1fe98a1615c6fa1c1a09661553338db89a640b817205f81f608093315f8cf7e898a322254899e62c94c215495e2087a3d24189a6e821a9be1be97e259e867a1e85a6f1ba97e1636c50684657bb0dd9a6d5e8d7a26368d0a5ee57a334197a1723e4ee8b7a6e627e493329c9e59051c0ca28b8ad224c81452becafa7235f8300a803a29f8a760425f33022830d7bfdb0a74783a67f55ef378084a26e45ce719b93cd70bdc2e73985d27bc5cdf31983e5730dcc27bf9cde17b9f31730dcc273f85d67e0449b786849a6da655370785198f8e3e273f9cc60ea9a618f8e3e26ba83926b063e30e7a3e17bec7ae1ec893e1a85c3b2b59ef9709ce2e2fc8e35707cd3e1a8a5e91c7d5ca55c871e5835c071249d5d700c96a1ee88bd5c9dc265c99bf96f6dbda7009c061749e49700c5ea16e9c016f6dcae9549bd96fae89a6fa85ee17c9bf96fadc3a1809cfd5bfdbea5bf9c1d6fac5ba16f9be997bce8ea7c65d30cba5c596ae5068f78211967c17282865935cea56f2d68b7e39f4dcb44d8dc987ec6c287e86cd953ce8e3d9650b2d28b5e92e64eb2b18f5a2535cbf93a839e0ea9cbd93ade6e0e59ced936c16a45164c729b8b1d92fc5a6a358e52a2e5e5b087824d4b1c66e4b15cc316e85c275656cf5b3965d72ae4be72a9e5a16e9cc172ac5ee1709ca992fde7a72b85d6792628b29d8e8e3e2a28914cc67a14c87a18e6c2361cfa39992bca32833a1093c7ccb63e18f1d577c50202c892e577649335ea5d18b9cd7a8b955df050819155ad5de1c4956991fc92e26964572e683a681d440732084a6101643b62487ba637633b6318f7e63062cba258ec585fd7aa3e197ad84ed16a0925e672988a5171fc0c285f5b3f1a88d6692b8d5d6acc47e6055a2f3bd8efa6aca4b9663d12e9d09739653db066c28f0e6bf57837e797827c658830b582da146583b3bd8efa68ba4b95e0c69a788575f9e492f95c9dcfe16f9cdd3e6cbe22e68f99495e7fe49549db2769a715c5e7ee33a49ef29889ed5c3c7ae1a8a19234d894d27bc9ee39e8ec55c1c03600982529d6824927bcbba2ed89ed5bfc5ea73456f3009810d5bbc53a15497815bacc2a6538d155b8c32e71f56d32ed8ed55b3d66a15f9671550cbd282049db2769dad4f1ced25ca912d495e12e)) (q (ReplayFast.packedGroup 6 0x1c797ad224d43a51f871f0c68a965a4458709b8bee087962a8e7a3aea6f9f52836863a7ec866e161464f0bb82b240682b20bb8cf209b8892307871e2fb821e58a8a7e400a9be080864d307c26e1cc8186104a09a87e471f15da7aa7a742ef0ac82ee1c74bef93b9f5102bcbee02b8325161d8269eb98190bbc58690782ee7a795e65838546548960a2b78c1e45c95b61c9a5f9307ce5e8e745870bb9e9e14e95710bbc2ee907960e1579522307852e56d97c219d87a2418963a2a596090bbcc1e4ed85861d7a876161875e55c85667328d36611819676f9bb612882ed1c7c71e7a78552581471f33c960a5d9846e7f845877e79572823870a16195b5193c9b23cd9fc67ec924690e98bd0bbc44278842b30ac871e09882ee8f2a8c22baa3de85a8a2a296898e0a7a08683b80868c49b0aa2284e206d9e9d0bbc71e193a64a19384820bb871e0ac8d2e7a7933e7e78f426ed8d2e06a9e9d3d0c506061851213e9dbe7fa9e223208be615181c206d900a7f19b0a43889a2205885621a9fb27f58b969634d2f34b84e24cf9f9d34bc55e8db89ff69e9f51193c2ee0ac871e1939e9e4448d2e27f81c206d9fc66c280b201da4b2262a311193c2b20bb921e3d0864e34b89fe531949a53f8ef243c985e91350f305990f245194d5617c98a7f181ba6c2985e50351475878a0a451585f158985b01da6fd27fd9d667789fd487c71e0bb91138c78d2d193cd2e67599de27f94390bbc2b235d871e0bb82369e387465d4a1e211a8ea67e78d364878ef6a03a18a1939fc68878dde7a7a6ba14e95320bf847d193c64e1c0985a257985d193d79a257a7b10bbc71e0ac92f61c782b29a4a2760bb864e2689fc643cc1baa449b09193e276193943a43c856250350f351f995e89a93e1193c8160bba2763cb99d68a9821e29e90f2444a9be657a9ca193a605444cf5e444a4b143ccd765e6979e2579fc68878e0e3869fea7f89fd62e38c7a2f78d1644a90fe30942ef89d8d3605c817e0bb90f2913d40e158a13b04593e2a5c9b0943cc2628a9821e58aa3b27ec984243ca9ca0b5a8ce0d883c62d9a139610d79a5e487ba5e942ef0bb929a46c943a087984189ddbb68dba0eea2b943a2928a4e89da3e734da4ea3d8627705a94d50bbcd3605f82ee2b1a1ce3d8a9ca3a88361610c27605f82ee45a8aa292357ffa419fd52caca6a2ca42b345382b1193cca2a3942b3224871e19382b262f986663c87067e797fe1cf929e7a785766109fc625b8ba662458430ac986619398f21c19f9e5ff873e4a79e9e15d8ba626c57ff34b81868db94f50acd7fea4382b27f192465ff929e7a78ba615d5247491a9cd5ffc64e0ac9fc634b818606b9bb5491c96a71342b3193826226c9246061a36ea43a8f20ac533f9b497fe61b42b30ac82aa1be8a4e4cfa3e669e57ff1bf98414cfd49a51f94fe460a259491c64e0988d2e08d92460aa943a9229fea34194fd491c64e34b89b291385769a44d2f1d48f427e7464f0988d2e19398665ea87027e7874640d9f5219b97fd193d33e19392467f1464f3a389b2675a8f289d933e0988d2e50e864ea2ba48a0bd464f0a989b21ff82626ed82aa93a864e76f84921289e9e43c9e214cfd9d6087a32e09d933e29f8e8e89d89b225c9fc54cfd33a4cfa91aa73489326a9fc6224a72f62f895e633489326a9fc625ca9e11c7c8921c75acb4e980e64e34893a5d8892a088c1f67599de4ed89ff29f8e968588ff68938c1e31889fd224daca9e3a8563bd88916b2d3b657995ca55c87027e79aca34d9aa22b18ace0bb962a8eca72e576697303994b19cbe72e57d5acb55c95ee065816a6ed489356495ca56d85a66b2471fa60871e8f7960a5d997367f8471fa6099d6677a3de583960a5729606579a97233c871e3b892b25d9870645995ee7f89f9e58ea7121d58f3e2bf822633f8e8229fa16289d8a5287c88925768c92155833225a851e24a9fc55cdca7e61e4cf333c97367f858573a3a8f261569e326a98a62599fc5a73c9b261f89767f169c74ea93b21ee93a5a70c7ba57f69bb2b78f25a6ac5465a6698f5858706573698345393b5a5cd60a91d95e585be1ce85b69577d49d1ea65839e4a99b095d9d60632d95e55cdcc1a5d98cb65cd471f1d6871e7e7694b01da6cda50c37e72563831c8a3817c3dd1216e9f0da49c49e77a69233999c3962dcd0262d442383884218bbc98a8bba6d9587cd0e257816a58769175678712557608f823960da37daa67a2881e7a1593b01880ea64ea455a36cc820298be6129a8d30c989f634568cf96583566578ea20aa8ace3d868bf0dc9931a2cc7121c195655edc55214e97b5108c4221b3689b03993ed849c95a849622735ea22554fc08e54f52b32b792b15aecf8a5ae66bf2f9a9810cac3720ca471b3bc871909acaba09a64cf7bea4cd924cb8e924609f363a09d612ca9e61266730e3a8d11b5cefe1b56457018a455837c06683758070239805348c98a34849372ab8935862cd2a3478d36) (ReplayFast.packedGroup 6 0x37a84ea0b29fc606e9b0a0c8c3de15d42cb13a8bf237a99d6677a92a23a892e41486a2a6b8d662d3a0ce0a8a1a5047c4d2327825d024c06e0038dea0ac84de0f2815e15b406f00382b27fa806e02489fe6c2811e7f582ca76f838e2f79b0a22988ee23d9fc67eca9063638b9690490450b2c00e01b80920ee8305047c00e01b9416024c06e7fa82b274780927f5811e76f88ee23d812a7f19fb24208d8e20691068d8412b2e688a623b88f67f19fb201c8585047dfea0249fd62f79d1e2e6806e00382b2229811e78888ee23d9fc67ec8d8e01c881a1ef907242090de441a09e30b9bb60c89efd047c12a01b4093747809201b9fea00382b22298e022ec82ca76f811ea7288ee23d88fa7f19fb20c99b0aa7583de8aa856ea65977e6ed89062c996850c9cbae01c8372029881ea32a57d0b2cbb238099d6677a23e0f28bfe6ed88ee7f181a66c2a9d665ca426089a1c504ac00e131a45d047c00e01b8e020248c926ca409301b846e003406f7fa9fe231e800e0ac88a604a9fd62f78d7a924910e4458e6e437a11e0b283266c283d201f842e76f806e788a9ca87d84063469bb6047890202c92ce92c406f0f4954610f8bd22f59fee7ec806e0249c5110bc07e0f499d66778f9e02e9e2287d9bb65b084da9bf810e970822629e832d0c9c2ca7fa82b2229a492445a11e43f910e84d800e67599de4119fb20c99dbe0e3a672163a5867f18482a7284ba6ed88ca237843e7e786ba10b432700383ba117a0710b2dfea0ac88a69249116814910e39ba1360039d1e9159b0a0b29e2287d9bb60c89dbe0dd8e3d0c8c4da0f180b292ca81e9a042cb0ac88a692491168149d1e9159b0a43f910e84d8d7a0b682ca76f83768d895ba96182c2205806a6ed9fb204d9c5202c87aa45aa3190b2dd1e9159b0a00383c61318322097c44290b412b04a8476003412b7f89fea00382b204a9b0a0f79d1e2e88c7a229825e78882ca76f8be60c99bb6a658b410c9cba202ca6828c988162189fc67eca93201c907a1ef42cb88fa33e6ed9fc687d988aa4c425f0f799d6677844204d860e2bd825e131a99504add1e2e89fea003812a78882ca76fa9ca02983722f9a29a0c942cb88f9bb687d90168148bee48f412b2e8800e0ac88a667599de110812a76f83729588fde3fca1363ec9f52968a586a4ca2121209bb67f19f9e10c842e23a86b904ac00e11083ca2fb860d003c00e487412723e88da86e86ba32482da917813601d88f62ec812614980b2866a1ea8638f022fe9b2a2258c46a4b41272ec82da91780ba65c80ae01da1ba8668ab5003c61a00340af0f3a945003c12a7f19fe218a9fd62e39e9e36a800e0b282b222980ae0499dbe0e08be206c84926eda18278841277f89e9e0ef850e3019bb697184f60499e2102bdfe27fa8c7a04a862a7f19e9e7f58daa0b2800e0ac88a602ba49244390de1429dbe0e0a6be258a2e5142c0b27fa807e22987c504ac62a00382ca0ac9fe27f588a620b88ea2e39e9e36a88a61429dbe0e08be21249e22112a52a13f8129142c07e0b499d667780ba0ef990a1438c060438106089a5c6265897a211977214286a283a9f9e454a19aa63482f7f89fd67a79fea20b9dbe0e08bde2e38daa0c7a49120bc07e7f89e9e02e87c70ef810e205965e8b9462b003972a0b2462702c810d124cc7e121a44a402400f7a7800e451431f41f9115049cc7e62a935502bd2467f1400f7f89e9e7478ba20b282b222988e67ec80720039fd636a839a56e8ff23ec90e28c3400f74780727f89e9e2e899d26768c168cf9dbe0da95ba5f18afa3f78ff2295a13639b8fb2a4d9fea0c79e22121a5d602b800e0499f510c7c95203699d267681365779bb612480aaa2d80ae0c78bea20b908a435862a1899f9e35b9f190b2c2ca15a8f41187c50a6cf461b23b82b10b2db0a7a78d2e7f88f426c29e9e0ac88a62399fb22e797c24b89fd636a83b2a418b2e411412b97e9e9d049cc7e2e78fde3fb8ff284d8e6e4208fb20c7a5d60b287c6332861e186812604a8ada3b98a993d0db0a0ac8f427a788ee34b4f437a79b0a34b82b22299e9e7f89d1e2e89b0a018839656e8ff23eca9367fa97c23d09d1e7a79b0a0e5860e5d083e15f0c15e0ac40032e68be28d890f643ea1363f88326000a0755e1cdfe60757673fc90e2307565f0eb9f51491c1b26ed521f7a791470709fc544cc8ae5f1511344c9fb143cc4862f88c2e438900942be4fa26c49f78d289f69af4f430689bb534bc1be7f14cf3023a6f9307cd7a9624bef0e79f5127fcbca11890ad1c7c376193cb3a3f782c1161c81a1ef43d72f1a3350acd14e0ac42ef0f483d65ff42b30bb82b2406864e0bb82b216187328a9871e27f489320589a11c7c55e7a7873297e458719382ee0ac826e6c785869ae88928a9a36e58a86fa657965e18e87a276f9062419a6b29e8963a432871e60f98322b78e662e4471f2a5871d224e6ba67599de84e9a7a29da73a76fa6b25e187a2418963a224471f))) (q (q (ReplayFast.packedGroup 6 0x161c7427bd44532888a26304a3fd0acca622bc9c8d04ac45204a80020038e260ac8586022a20618aa3de3398e8e959462b041a6fe9788432151964d161ce2660582fe3b285863398a6e94196ae3b545873b2a3863a38ef666b445304a972a000437f043811629fa7d90c3c9ca3b2412b04a800200384520c3837e6be838269c437f0ec837e76b430f003800204a830e114c4520ac879614e9ad67d19d8e7d0856f2e380a642c450b39b8e3d114c08a88182b21e59ad67d29f467639e02a368c7a1258be64028f7e27d8fb232f8cc62e7895e7cea1167cf412b04a8452000430f022830d123dafe3c39b05114c08a0c383ab1149afa0ea9f41114c3b20eb9ad50c3c3660c3412b000800e0ac812a1148e26123849b06d93c9123c77e1e5853a7cd8506593445304a9f310b2c26e839412b04a87966b581be7cf412b0f08e2602282ca058812e04e812a60e42cb0f0808a0b4814e0b287966b581a26e44433126848e1229bad0b2ce2603180921418192062a22e71f98ba2718b06a3ca0d63b540931e5877e7cd40030249cb200082ca75c836e79842cb024843272c80020b29e8e0e89e6110cc0926a9800e0249ab272c80020dc9d720e99e8e0d9a946066437b45aa391024c00202484321149c820de9ce1114c09210c80020b29d0e0eb9ce110cc0020e4836a76380020e4839a7d082cb02e800e00083666aca33e65c8bfe38ba5c613b9ef601d81068f78ce506cda1206c9af50b1c2c669283b274342c70e683966be40930b182ca0249a490b2c2c600083964f242c7000806e00383666ac813613c82c6a6d80c60d682362d7843a1ca906d01bd27a0e5836a69c4003186800e01b9aa6605800238b9e8a0579e927a58d7e31e9cb210c9b7e68b9d720b29e8e94d83ce7a188ae5a042cb7a49e9635f8ba22f787767a182ca43e84523079e9a205a8f50b2de927a58d7e2e88fe243995ba0b2806a8369c0910cc07635f8ba21ef9e8694d856e7a388168898c1e3c390fa7a68fe283695ba01a9c09000c00e01b861a6a980767a49e9635f8c7a72c862a1429b7e1618e267a3843202e9d7212fa2fa00089021f1c81626944332e892ca10c9e8620597660b04587601a33e7a1858675c462b2e888a62398cc27619e85142c06e1869aa602c80767a49e9672c8ba24b29e860b08ff2438862a142881621a8c1e7a3462b186806e18a9aa515bc07615b47bf22b9132205a3128f798bd1e9c1c27ee4777206913118ac0b23898c668c9461b1e7800d185cbde2f99dad16cc1aa6ea4587961a1ee0b0456f3cda311142c0b210cd0c204244071019e890f4c15e605406f003806e06d88a672c9e927a58c7a35f8ba2957923d0c7c8161f942c713ca7d501bc00e01b81b672c9e927a59e8e4a48ba25c0923e3c38ff27a690e23078816208a8f67a1406f003806e0b180a60c79e8a72c9e927a58d8248f97023fb8f0e4208fba7a6a0de7a197fa8368816017c05e702431f0c7a34a3fe8fe206f9d0a48f9fb90b1c00e01b8e2e6ac82c672c9e920f49d7110bc8ae7a143d37a59e8a360813648f97023fb8f0e4209e9a8378bb67a1808e85391560f484070699b7d0f4c4f2890a88e33942c701b82c60c9c1be0689ba10c7c1be7ef42c7003806e38b9ab20b181be76a42c704d84f2890a88ea308ce501bc00e01b81b67a58be67a48d7e31e98067a187a672c8ba201883160b19ab25de970270a9e623f78fea3c3860a18486162d18fda7a69e4e38ea4621ad9c0a16c85ea07ac1ca07a430b2f9a2f6968406f01b81b6066c19e6df412ba3ca3c901bc06e066800e6ac813613ca242a2381290accdb23669fd904ac00e4538ce501bc00e31982b201b9d720689b6101bc00e6ac806e13b81290bbc2c27ea412b04a81a279887767a0412b6df877e6e6406f04a8d7601b800d0b2de927a59e9a31e8f0e32f406f6ac819e2ff835a033a5ce64a99266df9baa01b877e3c39b9a6eca1ca1948ebe99042b36aca946066c1b675c412b72c80930689b5501bdbae5c09ba9003c00e01b809204a89fe1188bca6c2a13e7f5819a0d9838e0c29dbe00797f1066c00e024812a0ac89fe6c288a623d84760c19fb27f583ba0bb8b964119dbe4208be24b9412b01b800ea55809201b800e0ac82ca6c2831e78892a676f9d1e11b83266ed980e7f58be204aa8c6066432711b8de244f42cb0b281ba7f1431f024806e00384d291742cb186809301b800e0ac9fe20249fd60b29d1e117831e8f19b090c7c2ca747845e229831e76f83260f49fc50c9c11e78888a62399fb285684a20c99bb50f4e67243e907641191110c9c4ea37d85710c7c4de0ee850e6ed81a69fd856d0b2c11e7888c7e22982ca6c292a676f83764a99dbe2f8811e7888c7e2e38b426ed84ea02ca4b224b9fc6369831e33042cb2e388a69158fee3fc90823ec90463309fb236988e67f1409301b800e0ac809276f9fe211da95611d9d1e0479e222fc8dea0b29bb62ce8fde48f82c26c29fb20f7886298442cb) (ReplayFast.packedGroup 6 0x2d28b6208d8b0e01589c60cb8a625cb477f0b59a022c2a1e23a9822e9898a7a4ed465b19682d66808b0a1dfa7863a9822e93a8a22989477f10383563a8a3e5196da022c29ef63db8a269ce462b8cd89a21f8953e2d68af24ed98ba09881fe0a7461b9a0898aa44461376b9c820e89d8d12ed95e8788f2112bc4ba12b9d5d12fdf8e768838e6bb443731e8cbe4428ba2743435b003861201742b32539c5626841a71eea809027c09e7f69d120ac9e163208e1a7ee8d760d6855a157a5f20699db210d9baa10b9a2d10dc4825df84e26bf9f920dc80a63cc877d069c55e3869fba88f9baa31881a699f9afd0d6c4363869fba158835a76c84a6592842f0db9f450d6e23e2ffa5c66ea81a66bf42b3027a6fa01d9afe3869fba12f84ce0699ba9027c5d210d86120278562055814e8e18e1a8ce8c3e31897fa2d1865a7be82d65b0a5ce971835a3a5822e034842e66f8a523af82b1184c44260544bf11084373198565027cc62027432b12f9db675784b26d8409f38697fa027803a0b782d600a82daa3e855a158810e4ce8cca18688ae7419fae7ce9af27c18ba22f986120ca409f3869efaa6497fa3869efa0278c6617484363af8eb218a44bf12f92521299bad18adefa159a33a055814e18a865b1868cca22b9d067eb9e0a7ce84a60db9649186dfbe7839f3e76a96a6186462b2ac8abe973822e98945d3156981510dce1a7be809e30f8c528388c665fe85d210d44bf78684be6da45d38ce85d2045a6828db93661d695627e145d317488ae7419fae7829af20dc861b1299649174dfbe7839af67429fc212983723c3965110dce1a7be809e30f8c665fea33a33296c297182b210bc8ae6e781a66bc42b37ef87867839ba27429fc27cf84b23c3839e594409f32890ee3c08c52a0d405f4538003027805e003800218682b27a38ce63568e8e7a48da2a7c89ae7a282ff624896263342b3027805e0038002186842e38e8bf22ef8ce63568d466cf85126df9f3231b83da6a989ae0699e89027c05e0038002186842e10d8bee34f8e3610b809e2688b2e0c3405f017800e000861a10b8ce63a382b21749e92022940629d81ee0bf45d30ac800e000861a7cc842d162cd428f69f124db42b30038002186842e0178ce67a482b23a383d2a7c82ff3f586290acc08a0f487bd017c436003800218682b210b808a0178bfa07ba525017c42e0ac8d361a8805d0acc42e38d9e920bf83d202282b22a6898a2be42b38cea12e0ac9e8684aa80a7a687ba3c398950bfc8fa10b805f38e805e027c15e272405f0d988ea7a49e8e2e38e3635d997665e85d229d898a017858a865a4b224d8ab64b082620468aa60bfa4ad017cd760d99e8e2058c364418fba2e98c060ef83626a9a39e398809e836805d174c3667a49e8e2e38e3635d90ae6df858a0ef8659162db7e75c9a7e3e744371868002003879610bc42e339842e6ac858a13d9d721409b7e02a84fe1209e9272c8ba204d8c9e38e978a3548d5a10d9b3e05789aa7a28dae61d85d23169e8d10bdab216284f675c85026df80aa1209e9272c8ba238e8d76174842e7a345d394690b110bcd3e1a88d3a34c850213f81363278c523798c622e1a10a7a2842e2bd815a174815e10d45d36df813665d997a09b841283886ca392859e7a68f0e5f782ba3ba9e8698b95fe2739c0a084819e29fa7da6a9442f8ce97fa10b458b35b85d2162966e82547bf31ba31618ac9b27a19e8a22ba7e1162c5d26ac9e92330858a2fc8c067a39d72368a51a5a345d36aca52a0578d6e72c997665e862a34d966e5e2814a3d086ba793829670285d2564462b6aca52a057815635b9e9272c8ba28ce87e638d848a18a465b0679aa518ade8e35d9e623b283a218a9d722f88c2a43e8fe20b0a4567a19aa6215a8f518acc06143a596971862a858865a6a9898a6b2448b1228ba61ef47e73148de63189e8a1f9842d411c3726a94fb306e9aa53e7c0aa42c4f436ac86b635b4e3b0b482da6ac4d6f6ac8c9e9f947ef39d87ed34bcd2e0da83827434d2f720839a76b4ccb76a88ae7694cc7783848676a4cc36ac858a2fc8c060f94c476f88ec9272c9ca8e74bfb9b9a2892a6ca762a6809a29da90201f8a992fbe12a3b24beb25ba4152d1d9c666e88ae66d4b2f34f86a234982d20bf8b2784296452becd722d3a1512ade19692c82629c0a2868dc49172c389152a6e6e675d49ff8b0a0ed23ed37e3df937523ac44a94a48df96c99b1236ce5616942bb8b082b9232c8c6853448b04aa1621ef43270c99b6a1219b610c9c48a70141b30c981b11efc3e6301a8e118acc9e301a7f904ae94a0fd4003003800204a87be453862a7a4489701f998918ade9635f8ce68e18aa63bd936e18a92567a68f0e63b462b3bd8efa0b4a37a18a482f08b86611efc00238987973199f311dfcbe6a3441ef022815e844412b04a800207b877d0d0cefe3bea08292e83420ce874d1dfc15e0c341ef2ef815e07b47438e1862b3a38ef63b58eca298a851)) (q (ReplayFast.packedGroup 6 0x17b945d1e6cc6e00398761e642ff000805e0b385763138c5e237800e3398e8e31b97fa4daa7e20bf858a1fb88eb9f38bea62442cb3af8e4a20b82ca1d382628b0891624e82a90bfc2fe1e6c79a7cf48df017800e3399efa23788e923ec5ee7f048cb25d9c4d0b3c2ce017800226c89aa1ff800e3398d5a0bda386138a4e9174c5d26859d8d174c5d20dca77e73845d3692836e6b542cf000800e0b3855660542cf000800e01784820b38ce61a6a7e25a382b299b807615e814e257a7b2174469b1a69fba3689fb51a6cdae36e9fc9174c05e0038ce63a380027be88de0bd968e13885d20ac42cf000800e01788ca0b38ce69ee88fa1398d5a1a88c5a86982de4daa7e225c9fba7839f8a7c28cb61a6931d23ec05e0038ce67be88de3168c4a23ad36a92d48df2379fbe35f9fb9237cd9636b9fd9232c11e11081361328ce63daa0aaa1042cf017800e2328ce60b38d5a61d9fba7eda66e368968d0b3c05e00382ce00048cb017800e00097fa339a7ba0b384ea8518d5a2d48bb661d9fc27429daa7ee9e0e7e89ba201ca93a18085d6710a7427c242cf3cb84828e182f62b184e2251987676a9fbe7ee9e0e6e88d7e2f98c820b3a1f51f9c2f612d47bf8019481017c00e0f4805d18ada8e18a9b01184cb0e4ed409f184809e7d0836e743465b031a4b1022c08a7e988266bc408b206881e6be405f022805e11789ca196477f7bc9d8d196c08a39c805d0d6c96e59d408b003805e0d68089127dba60dd9b550d6c35a15898150d6c35a34e849e143a5965d4952212792a637a848d127c35a37a849e1968e8e3b18a7e4f8465b37a82b23a3a28a3b18a7e045449f37d835a3158d3634e8dea127a9121968e8e95993e1196c11e19645d395985d1196c65a74281ae6d5465b159814e01d85d28db9572a74837676a81ae6d845d304193b600e89fd127c35a37a82b23a38d3a37d8c5634d8b0a0478566055814e127a9ae92c8196a3a80c20328e6a82e89369bd85d28a993e1174c2b23a3874617496ce73345d34f88a7e24599c666e99c21dd99b5127c2b2592849e1968f5a4f8a16229f96c609ba5de1b4a35a392a07a093435b37a84b60d692a6123435b0478dea1748eca12d82b201d87be9d7a6fe1df82620d647bf1e5a9d202784b75a48f7e5a544ab2e682ea4a58ff225b97f5127c4aa6d8849e6da44ab12d84aa75745bf1e19cce16f9be51e1c5ba17a9c191dfe68299aa911196db9a76884a278144bb7269c821289b55027c09e184427f0ca812e09f448f1239d0e69283b6738448f123839e0e89af9123df420e99ad510ddfce78484b26e943bb06781ae002435b58aa6f5027c38a0dd9ce1022c09e022805e117816204ba8fe9be800e0d68e720ee855e103c32a1e5435b017847611782d20d685660ee8e8e8e18eca8018c12550435b017845e022855e84442b30ac89d9027c00e01785d2027435316184d6942835d0acc9620dd838e692427f60a8161027c00e027981505fd8963df9899027c35a003805e0278e2235d856205f9fda7f29d127858bde0ac9afe1869baa09f84b276c837659242b32e683a6928a45505fc15601785620d6800e0278e2235d817e09f832a59287963cba3860bd8e8e0ac9646268810e02fa4e90acc32a69a896231e86162e38d1644a912643f90e63ea8c2610d8816123a2ae23a88226a3a1f6684427f0538156158827e970a162909427f578827e0bd9cca19689a21e18a76895874d09fc4ba12f877e0ac8a761efa1628db840e0d583521d7887e2d88e9275d80ce9bd971286b827e23747bf0b595e227f93b50acc9a22c1a9728588a7e3cd840e9ce8aba0ac477f12e82d6578877e2628a7627f951e64a99269cea1624f8478729d82d62c3a2c2895840e0d5835221f8b4a3a488c91dfc9a22c193e28588a7e103a77912fda8e6c084b268444bb57887962c29a0219689a229d877e9ce417f0538156158809e3888d76186817e3cb8b0a680a3860bd8e8e12e9c7e12f87862628a762a34787268890224a89365c487e229f93e269a896223a8c7a1858b8e344912a43f8c262089a8e18ac4a669c44bf46c964a69a896231e86162e38d1644a90fe3098816268862a24a88ea24d984105fc09e3888562186814e0558d7623e878612f9c7e05f88162628a7692c81960328b0e098887e1ef9a6a18587e61d489622e38c2643e90e610d848e836a6f62bca7b5258dd0e6be837276b448f3c3848e74683a67f447e729da1623a5984a29447bf8ce96923c38cba4f8962a9bd848e7f49dba78797ea7f9417f1e59c7e23ea33a2688b0624a862a1ef88ea258875e05f87e629fa52e093916a06993291f9c8ea23ea33a1f99896069a6227c886120c69309258e33a8588e9624d87e6069989524dc9ba79948eb7e99af20e39da51f9cf7e53f47bf71f88fa4f8a16229f824e1d781f605f924a015479765897ad12fc4ae59284be69a8f325ec44af1e584ae76d849e78647977819f961299da11e1c2d6846995e3c880c6) (ReplayFast.packedGroup 6 0x2a82d6000819a0ef832a801832618795e238c88ee1dd8a4e842a8ee268a0eea6f93b51dde3a65918129187ceca0cd82d6377825e766a3a65918a050c9c0aa000833a0b58326578845233943270ca832515ecdde06c437b0008ce60de81b1159c56602a857a02e827f01d827d15ec5660008dfe38081b1159c00202a8bfe2ec82d615995e292d8ce5159cbb20c9cc860c944ab12a80a90c9c32633945377eb9b9e12c9e09114c32a92d432730182d6356861d049ca22291a53d02ac12602a857a34d8d3a0c9a9120008dde375877637881a6159a45e59284522d1432702a800215e8dd637881a6159812634ea45e0c9964a000857a02a8de206985351ddcdd63788af515ec00202a8c8615e831311b831115ec00202a8c8615e815e0c4457b00081260de8bbe15e80aa3218cea61ea7e22f1915a1dd4bbf00080aa321a1f2057980d162c77e35385892e8c5ea7cf4b473319e892cbc1de1684afb23b97850adc2b64ed4af715a83e918adfb66bd88227e8457b15e8dc636e9e8d15ede8a36f9fb5049c126339453737583e512ec1168a08a7602f8871049c00215a8125113ca6239d8ec5049c00202a8de237583e6049425f1eb87b29e5412702a80023758de215e40ab049800202a8e8ea21a1b9049c00202a8126097a065049c44e04983e6049844e159825e12e444f02a8002111825e32483130ca8ced097c1260c48e3202a8002097844e2f28c9223b8cf50c4c00202a825e1138bca14d855e0c4964114dc00202aa532097c126000853609788ee38c449f00ca441097c00202a8c920978126127453702a80021158535186c026168453702a8536049862a18683e918ac12614d857b15984b5097c55e097453700080aa32484460ca8cf5127c4b602a80028508afa127412702a81263398002319a531049cce614d800202a857a115800238099423248bb233d8c3e8868e0237f9efa049461b04da12114dc5360f8861a14d806e12e461b14d806e15ecc6612d45370008bb202a8c92380844633b427f3198c6204341a715a800104fc93e6fd880a8ff40ab000856a09fa3863bd800232281a604f80aa15e877e14d88ee7bea37a0f945373a3987a5cda60229da47a48844af0a19149114c1c23ec440f06d800909fcce6069c13e73780a904fc1a604f800211ba3860ca8c8a33b41a7339813f0008e0e7be8e0202a8452103812e0008e0e38080aa15785621e584ae04f81a60fba0069b5a911069c8de8ce816209f808e01d8af281b862a05f81a62099fa5103c0023839efa38080aa157840e114ce8e0fb832a3b59f82114437b23b98550cacbc2a544153054837902ac32a0f480aa0ca857a04b8002650806e1598bb201d85368c99efa9a0a6fe21b877e339a306015821a2fda4b515ec326147a17d14dc0b2978832685f432b02a832a14d964a12d83262cb857a237861a06d862914dc00202a856637f9efa0ca8af614d8b2f75c9dea1299e952bdc7964a6a96d0cac0aa0ca851a12d879b1d2952115ee6063bd895238c9efa4928ffd0cac0aa000856637f832a7a28caa76a456734b9d729469e8d0cac0aa01b851e9a08952588406f1e6806e75c40ab00080aa0b3c46e15940ab0ca80aa13882cd0cac0aa13887e61568002380977e0ac40ab0ca80aa85f964a0008e0e3808af699b857a241849f1279b6115ec00238387965e79a6e25140ab02a800211b857902ac32a0008e0202a9b626da9bae6d59ba62f98c822e683762cb8f2e12d4b2f35d96e902ac0023838e0235d832a2be8b2e76d9fce02a9d152cbcd760ca8b2e241968690aa1aa0d6c35a59f4b2f76a9d0a7ed80ab02a8f992bec0023808e0e06ba66d2bdddb67f38376745469b1a6a5cd10cc4326cb44072ff8c0a71ea60e04a43ab0ea9e8e79883b66a942c70b19cb26a983a67a341b306c84066a94ab70f0886a01fa6c51a6cbfe96f80d21a647bf1ef93652a6e9de05f49db8589c7a0d849cb38d95de389449b2e3a67231fa2e1066d3fe126819926bc81626c496306e9fb924ec0b645743270c99a7d23ac07e9b947bf3ac8ebe899837d1e6c06e4119cb112ec4ba5a3477f1e693690f4c3d25a3469b033a1c512ed0ea5a543d33e196910c3c4aa15d42ff3b58a76045405f7f28d7e7f3400300383d2017800211784760c342cb3628da27f6405f0b2805e003800212ea8f212aa8660bf44bb0b284ba000805e15d83ca0038eca0f187bea3d869a339a7e23a38ed61ddca6223a44bb003805e0b2800212ac4de13582cf0bd8ce50b2c05e00380020b385760b289b231ba8f20bfe38a33942cb003805e0b28ce63a3a9f2000800e01782ca1a682ce15c8442339a7e25ea8e8e05585760d98eca9598ed60fb82fea3d8a62042a9d212e877e12a85ea8a39c3e712877671048df76a9e0e1299fbd0bfe5668c483ed0b2c00e0bf82ca1e6cf864dc42cb000805e0b385763138c5e237800e33985720538156110879a35082fe3a38c6e7c489c22dea1a60b2a8ba2329d0a7cf9fc2))))) (q (q (ReplayFast.packedGroup 6 0x1b6832612a863a4fd44ab29ba3663dd941240685520f593f90c9c2ce1bc832689393910deccb6a6e43270b386f20c58f921b683260de840654ea0ca10cc1d64fc44071bc93910f5ca961c3a25d0ded0364c99392a0595f90c9c2ce1bc95350b3c3260b38a6e8d942cf3e48aea0c58326931895209882ce1bd8a6e3dd8b021b6837a0f589029d384063a5823699282aa24a893610c848a98c916645e963a434a4029c5a92250d448b4cc927262b942d10cd49232da9ba459963a4859425101e74e2ba8f2e2c0826247486da101870615484328978a9510cc5521c18ee251da6325b2916645f8c1658e906a900a2be3cf87a25088e8233f867a73991ba061855683b83f628d8a4a0bea59e24544075248cb6a6e916658e8a9651b43d72baa4c6254826229b84063a58236992a40e0aa86fa059843205789a620585520f5846b9c594be114d8ae98c44333b883c289894963408f3e46490b652387fa509440710c870611484062a54453057947a10dd2b251d443351b8a961c3840719b91810deca6e3dd837a9d3944e101944a992945698c916658ea40250744072a5918a432a476515437b2baa4c6254826229b944e0de944a3a5823699282aa5bb816651683d734093528f4919244d916642d8dce2448c162a0a35e3b4437b2a5918a432a47605794550c9cf2e0de8316893875696d8a6e549a8160b386f62ba8f761b683260f592c656c840649c8e66994a74e45e95a656a90d270e440756b95b24bb92750f5d5a24c995c50c9c3269d39586560958a2a5900e98c432705783250dec2ce1bd837a4e643cf4eb92b24ea43c352592b2524437b0c58a6e2ba8f761b6a4c6254837a9d393a21c193aa98c916658e8a96900a63245f906a4e7939615487a25b2867a305938e155a3ed0dec6da4eb92b205793a90d4d45a4ac94550c9d58e4ac95890b3c3163e48a6e0b3a24e40da8168d995964c995f90b3c3161bd8f923cb8aea3dd8b020c98262474946252787060988a6e2ba86da0b391de83fa64a40d8a964c98e861c6918e53a8a8a41090128248e5e085a172930a1060aa42cf2baa4c625482623b88b021b683521e8866e19e90364f98e9608da64a90382aa50f837a07982ce53a89361fc892a93694d90b3cada0b3437b11984720f8863e6f643532baa4c60988ee22c09062419963a4328a968af8f3e49c90363a094ea08da64a0aa893650f892a0d0cd0e53643273e493b90c5c3160c9829224c43270c58312893a96a29c875654995d256692c656f43173e48f763e3830e0c4c6f2306430f5428aea931950252886da29b93be0c4919641a919240890b6254830e53387062c085521e894a21c1946619e866e4fa948683d8e9608d944283b8d0605998b613094de0c5892a75b8a510c4e25a900948699294410c3ca6e4ef8ef21c1a2629d394b653785524bb87f6418a4da1e89442992948619b94650bfc7ce8bb42cf3b88ca5069c292750417f2b7917102acade4cc40932baa2b22c7400f003800302a80920bf817e00084da0b3417f024817e15880aa00082fe88f832a8018e0e37884da196a6d68ba8cf505fcce63a38b0a02a82fe024a23e0008ed60ca8a1a980817e8e18aa62b3815e9d6417f00080aa02482fe88f8eca11b9809024c09202a82fe069985a0b5a30601da56a05f82261efa16105fd85a71ea7f1024c0aa0bf81a603182d6024a11a657a5be2d28b6605f82c612d83d23368ed905fc0aa0bf81a614380c6024a5be1d080aa0bf81a6031809296f83aa12d409360580020bf80aa14181a60c1830e14385861f98ce60b18c6205f8dfe33883d6024a8dd0c3c002069830602a82fe14180c60b5a7f29798b4a2d982c658f84b5069c30e02a82fe031831231981a60ef8341069c31231981a60fd408b02286290c4c30e02a82fe03183120f383be2768ce697b81290c4c30e02a82fe03180020ca83129da8ce692c8eda878846a3bd85890c4c0aa0bf830e03183c23b28ce63118e8e0d88ed629895569c287463b6430f02a82fe14187710bfc30e02a83260c483c60bf431302a830e0c983120bfe5c630280ba96f89da0bf431302a83260c383120ef83ce02e8343101a0d21dd431300080aa0c9830e0c483ce02e89da339a17e3a3a38697b8432a218c8a12784390c4c3be0f384890c3c3120c980020b3830e0c48326000837a06ca45e37f843218796490c3c31202a80020d08de20c34343000857a0de43130c495e202a819a0f282d6000832a0d484368e1a38e2b392b60d0443706683520008e0e02a83ca80183120c987962a6a45e5cf84be10d882214d435302a819a000832a0c495e20b58ce61148b5e0d443130008c860668de20c4435311b8ced0c9c0aa0b585660c984de57884aa02e83c60d48ce62d1a42512ac566000832612a855e0c180aa13584de12387e512ac4aa0c9c56602a832606680ba2bda2822d1c0ba8588a7e831835d2c9c32a2c94af702a85660c9819a33980ba3a3a5668a0461f0c182c50c9c566) (ReplayFast.packedGroup 5 0x9a9825289ea7da0868b2e0158b5a2df8e7e0f543c33a582269e48ff60f3a76e0a2a5ca945897e0f0440706982ce3e483121bc829229ca74ea598aea994a65e8b48f2e2c08076a3ea8fe058889e176812e9a9825289ea2f22928f063c0894e8de8ed298681d68b343130a484060b3a9660698f920c489a6215a52e21a80fe1a88f2e29c825289e8ed2a27a56e2ba96b1101cf920b3a9660c489a61bc85790c4c3129f043d75cc92010f3c0ba75ba7d90f0cad2395a7410c4c2921b68f760b383163e48f2e89886f20c4a9660f383d60f096aa35a8ff61d784325a8a4867ab43c33b88f2e1c4a9160f0956a55ba9b23fd43d70b386f207543cf239a52d0f0c70e54e43530a48ff50c5d2820b3430f07d90010b3cf2e0698f761b684060b38f924ee830e4e68ee229b8aea2c7895203693a21c185520f5939e3a583164ea83ce98ca652459917a4e9963a4258afe2808a0a20a87b6a71a61e1dda2d50c5ce96154870629ba74e89893ae4e9934a34092ee1fd919244d916642d8dce2428c162a097e23b442cf1018aea0698f761b6849e29aa2629948b1e21187e60c583c20d48aea994a2622058b0215483d60b384364ac8e9608da64a86b84890c5caea29a8b1e2118856994a26285a8b0251894ca2b7846a53aa1de3978eae45c831686b446b4c9903608da64aa44a0ed0b3caea0b384691f9c1a61278f2e85a84060c3cf760c3440710187bf1bc81a615e849d1ddc0b602fa0f9127c49e00f8a05127ca06127801e00e80b227f47435da8a95162e2c282145877aa9b8512fd00e3c944ab0a482490c5c23640d42cf9929479069c1a60b38f8e0c5863a51a431706982ce3e3959d069c4be29ba366162815e16286f23e384be12a82ce2ba83163dd86da069858699494d253894f25298cb618a948a1548e661bf891d18ac26208da64a0aa816618a458706983163e384aa0b386da16194d1069c58a1bc8aea12f83163e3a4c625484aa0b38f761b681a61d08776397948a53494a6154866e32d86fe9b0477798b87b652294d2529855219b8cb615986fea0647432baa6520988b0208da64a3a582aa231a4b118ae126511461f08da6a262e82a9162c2ce8c2458753c8e66161a26e3c745873999c3a52e457b2058b21159d09a43288b512fc4be893a96a29c82ce55686f2549875657592c6570455f32d866e14dce669b044bf3e382ce4f044ab0b38f9212a8a72a5aa36658544ab0b38f920c9cf8e54142cf0b386f20c58f92)) (q (ReplayFast.packedGroup 4 0xdd9a850c3c7ba2958e6691a89d10b3d17a3f381c502acada02a41a79a8a58220b40ff3e3830e15483ce3e483260c5830e03f8312a598a720b38aea0698f762c086da0f589860f0a5b658695ea57595c298c866e86843d71b689a6040885694b961a0d4a5b657a96025448cb614d432703f83250c3c0fe3e482ce58540ff0f583ce06983128db80b218e82620c5a9663e482ce2ba8b021b691d20c3855203f430f8dba2a62698406061a7921d440ff0988aea2c091d28db80b28a986fa087a96629c8f7603fa65299d830e10da64a05ba3964d893424e2855e4c34437a44a36d0f5c3ce06983128db80b28a986fa18e821e0c5a9663e482ce3dd86da4e0938661c98fa1018102a6a83d5101c21e269902e09d91690f5c10299d969a63a867a86892710f3c15e1bd83170c586f20b395590c9c2ce56743173e486f20c4a9660b38aea069a2a6087a36e18e901a2cf86ae02c97b65aaa91209d969e40b931219b996d0c4c2ce4f083120b38aea0698f761b6849e898a6521ef8316529946a53494e2154a63218a917e522906a1bfa95d0c5cf920b383250c4d50a0b3c2920698b022ba82ce29c83163cb831299484060f086f69d3a14a0a38f2e474807611c814e) (ReplayFast.packedGroup 0 0x313))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,17622300164668),(2,14317174956040),(3,34418554940),(4,14311925762056),(6,7154040715702963204),(22,535894124222954869764),(23,2199422118530604388412),(27,3392910798750775337),(34,4186672297880359484),(36,30253596302),(39,8175715909400617),(42,28507699805),(43,16034633162377),(53,3573301278731210887),(63,67486397),(68,7472853366680201),(69,26887663753),(70,4439367835581750919),(71,62743211),(73,34421983943),(74,8176541886662808),(76,17209723298955),(79,620176422372982130066685602),(81,4511425703014118543),(82,27702433451),(84,3699790403674115204),(93,3735818307338051204),(95,4477020779345975),(101,27694546063),(102,12942921240636),(105,1163494791869155569635972),(108,7331292315717692),(115,13659247071512616),(117,30244952217),(120,12252775786643),(122,18986319227396),(123,53825701),(126,1968079205579958332047),(130,34291180239),(139,6838365632402564),(140,13357122403989),(143,12528190827145),(144,12112909062693),(145,8667952042027657),(146,40183944),(151,54625934),(154,4313266564174263434),(156,1792546871731911990921),(157,27824827531),(159,32407622278),(170,21381065870),(171,25543128214),(172,4185966545633048617),(173,15418704080014),(174,1792762621682010100868),(176,39209685029),(177,4185967232827815977),(178,4295743293675065916),(179,26192870644744),(184,4186670233060135433),(185,20073077033476),(186,20079522631717),(187,2697482941880534585381),(188,10280715587439108),(189,34426707134),(191,583790357659621244750611606),(192,49631397),(193,62214309),(194,1035021001272032513545),(195,605636533098622570756149),(196,2364178425472197347848),(199,15695472822345),(200,16523993635977),(202,67230437),(203,8142874722520726),(207,32935873173),(208,4330714085361507887),(212,49639065),(213,15829952975015),(214,7895345008779816),(215,15829951401606),(216,15829952974470),(222,6849983777410947644),(223,4439367421914059396),(234,8175717244237865),(238,27963232271),(244,16522783293992),(255,1145809339831555741199),(256,20492646374443),(258,16455824417484),(259,14317174956081),(264,586208347414856227787981978),(265,14043917932164),(266,4511881036793994906),(267,4258020139957767717),(268,30244155950),(270,16105367754378),(275,17625267425493),(276,2310320029590386223),(285,61170341),(291,8175715633625129),(292,529912234625731878735911),(294,1034984937500827209225),(295,26885304457),(298,49623688),(299,2217886738614036568213),(301,17484855968296),(302,8177094326562953),(303,6904026972938090556),(322,13706939178176551),(323,32122162831),(325,974563112861256738477190),(332,5769115391336144425),(345,3848456387856627435580),(346,121509),(347,2021454951349243401),(353,8315625535494192),(354,6838846670836868),(355,20217631100425),(360,25012299410),(361,32529542323),(362,32528492178),(363,32529540754),(364,8316450161850417),(367,3392981027888591413),(370,8597929985124405),(372,6626091433228329),(374,26887657097),(385,605636533941257971198484),(387,45174824),(388,58834584),(389,8175715895529020),(390,25012299397),(391,2272685339922968159364),(392,3429362633117036599),(393,13766481482372),(395,10911423485731878),(396,4186036773160776233),(398,41759284),(401,4006810751191576243),(403,2430681990580751),(405,25549431974),(406,27694550671),(407,17620690103961),(409,4439155627148529817),(415,16518356490383),(422,2217814681018647007399),(423,11052161512006698),(424,105667),(425,2310139564453552154),(426,55939717),(430,4006951489216804523),(432,13081982624938),(433,40184968),(437,17548612031647),(453,3534859448248897922095),(454,2310315555570870810),(455,3699106494827023),(464,4477019709536311),(472,15350127750318),(476,49903792),(477,16935246172807),(479,32271058561),(481,3392979916565015077),(485,17484857541166),(486,8987433726988328),(489,8317830725400625),(496,5782117830693),(497,16520780027977),(502,60140237),(503,15696548434117),(504,14595962014340),(506,15697218472580),(507,34424350421),(510,22969371628079),(516,15833180736585),(524,3027304756852055626248),(528,4439755275993715350),(537,15696548432533),(542,15970888681608),(545,59091664),(548,15421268400201),(549,11567329783945),(550,8812479994764970),(552,16108059989642),(559,22829382801988),(560,11689816658844234),(562,15420595692113),(564,32274486981),(566,33737501875),(567,2198916166027973785647),(570,32927468169),(574,2254256392050116422181),(575,31734471363),(579,11757088458443790),(581,1163698193149439382459524),(582,6893260624059194894),(589,16934843550870),(590,8670640303837831),(591,16383207118022),(592,14321487285390),(593,16383207117966),(594,16383207115918),(595,16383071587470),(597,2996110820121608),(600,8317830725400585),(607,55407795),(608,2374719880105242485391),(614,63292109),(619,16522794080329),(621,58801716),(626,2365533030954006552201),(629,2290824721524350484),(631,11970670339852308),(635,17625263749333),(636,3970782161138690180),(637,2021525393110224393),(638,8600133716494996),(639,6836922118378628),(644,15972895377449),(645,605636478632801720622606),(647,17209454072986),(673,22831403409485),(675,2272956331818542783631),(677,51304528439),(685,16039733447305),(688,14525352717454),(699,17487010552974),(702,16317847544457),(703,13449243308649534),(710,17622441763021),(711,30256771280),(712,59070536),(713,4620181770076521634),(714,34418826953),(715,25012299415),(716,4620674625356528802),(717,5922332856618116),(718,26737658318351),(720,3736558609911311),(740,6849983777411741756),(744,3753615057550068245),(745,34412523177),(746,20081801185813),(771,13378805574973493),(774,88188),(775,6489096433257451560),(781,24754071572520),(782,213845),(784,4367979984651125922),(785,34420674217),(806,16451657373322),(809,310085905487173550395648532),(819,4367980190407951522),(821,4367838968524921506),(822,2365785408182540911775),(825,34154332289),(828,27432149675),(830,2292230787779812905),(840,32408182473),(858,17487022103726),(882,2310319204286102576),(911,10505161318092839),(918,2356363878522562372770),(923,199467),(924,46485669),(934,2143215219699798538288),(938,8142461599575702),(946,67234024),(950,23395376774),(954,1182384384255813952801924),(955,15966584522793),(967,13378666927266364),(970,12942899702313),(973,14045668520580),(974,8174891275718697),(975,13449243308645438),(977,34279874207),(984,17626477227246),(985,17626468547743),(988,17557085609150),(1000,7444245549811274778),(1001,203559),(1002,201515),(1003,7298155903778819076),(1005,1182883851643301948976),(1006,207625),(1010,217873),(1013,27432946341),(1014,204565),(1016,201509),(1017,1159188325357606077547674),(1021,48050836),(1023,8988677403673762),(1024,29032788628),(1026,7317582353863036967),(1030,49114783),(1033,221999),(1034,215893),(1035,41759380),(1036,34418827417),(1037,32260022326),(1038,7755155661992082),(1039,211767),(1040,215863),(1042,3908425618297865),(1043,211771),(1045,201533),(1046,204605),(1047,208751),(1050,222017),(1057,12875149955737),(1059,215881),(1060,217929),(1062,213837),(1064,217933),(1065,219981),(1066,211791),(1069,217935),(1070,1216004116748851499054230),(1073,16798207543956),(1074,213885),(1076,219989),(1078,16798878632596),(1080,208745),(1084,529884618552541964947495),(1088,8354875116201114),(1094,20493315102218),(1095,32932193941),(1096,34273574554),(1099,16792828323893),(1104,4241138670512977038),(1106,2217886738614036568218),(1107,131297),(1108,1792762621681473227908),(1109,34418830032),(1112,4439367831945810567),(1114,6836921314907270),(1115,15147331818117),(1116,4477020783278135),(1120,13484425785931832),(1121,8495405637407428),(1132,51207214),(1140,8952115813512346),(1151,2365478987762761785936),(1154,3284189711116601398),(1157,26267918590511),(1167,20080727443977),(1174,25144671897),(1175,64072340),(1180,13378874286306869),(1183,6556824222386820),(1184,49626777),(1185,7048854195166217),(1187,63292111),(1188,4295746323644473904),(1191,32271064113),(1192,13150431563407),(1193,32124522121),(1194,32274497233),(1195,33201937566),(1198,8389851825363505),(1199,6836921315169414),(1201,13080606830133),(1206,28630135444),(1207,55918233),(1213,34288787103),(1215,64345812),(1216,1135521116681964424876182),(1217,34284598943),(1222,4185192337487710217),(1225,8744173071925),(1228,28507678796),(1229,6886012574018337839),(1231,17484860714047),(1235,16586001699464),(1239,27028968089),(1240,2346560696264755838036),(1241,34423795353),(1265,4440141888801018421),(1280,27832180383),(1328,34291178686),(1347,34274623126),(1350,8458290664626728),(1353,7612630668489352),(1354,9023586195264049),(1356,45701166),(1359,28104034969),(1365,32939009701),(1400,62490254),(1404,14177451138575),(1415,2310319543990647855),(1417,27968494750),(1418,28637738137),(1419,26268053337143),(1420,32805857940),(1421,8989020060222626),(1422,211839),(1425,34424349385),(1429,3284535427239530535),(1438,8707408576991897),(1447,2309813579994122501775),(1452,4511353542591983236),(1454,8988608282337442),(1455,13150430245527),(1458,1182847403522725803568),(1460,17625267948248),(1462,3429362618889694773),(1463,17477865634365),(1464,595841864647711284180635286),(1465,4367980190405057186),(1468,13766482530950),(1470,8988608271303833),(1471,3429009824908079669),(1472,2237733707351869961),(1473,11565446801555),(1475,17555864247454),(1476,17281662946454),(1477,4331810448402918092),(1478,48050709),(1480,29042241183),(1481,9019453372170293),(1482,61164169),(1484,16791486146613),(1486,16792832002101),(1488,32132910735),(1491,34288791215),(1495,30107578934),(1504,2364612604068494342203),(1505,8354737942796425),(1506,34426682555),(1509,17625398757588),(1512,8951010109219439),(1518,2995182450250107400),(1523,34276720281),(1525,34420634260),(1530,1035020967602979360265),(1536,30098645556),(1537,61186757),(1541,88193),(1544,13975604524722),(1547,16593392080073),(1549,30659676804),(1550,4331844944100693134),(1554,55408792),(1558,22588497545),(1565,16520376848465),(1568,16380783058595),(1576,16524806544547),(1580,158763983572918554796940885040),(1582,1912738515754624294532),(1590,15831159361167),(1599,15348108693545),(1600,7858231926919209),(1602,16448426692230),(1603,8178122433302569),(1606,30248350868),(1607,40184980),(1608,586198478063903916389377156),(1611,29979401279),(1613,7859196958432941),(1614,3699312250065414),(1619,2365587071120497211400),(1623,12530342776463),(1628,31320526473),(1634,11567326368388),(1635,8601642184820789),(1639,17620553760818),(1643,9024137192919268),(1663,4295746328354415212),(1665,34274631341),(1684,34291410578),(1700,13378874294450235),(1704,4620498492369493150),(1706,1755617073034107052073),(1719,32810053815),(1737,2143575159334322085929),(1740,8460567150432424),(1786,9023988857634869),(1788,4185966406041653301),(1789,8989016565060799),(1792,11688991352199753),(1797,6626916070092853),(1799,8531211577286306),(1800,8949980403936398),(1801,9023792384680112),(1803,3429009824908079157),(1805,49901219),(1806,23380213668425),(1809,4620287392188786801),(1813,15969948371080),(1815,9020688169978373),(1834,8597242521872944),(1837,34274623129),(1839,8174890991505929),(1840,9023990740877365),(1845,8386823752571957),(1846,1025597568283200200196),(1847,16585060600996),(1849,6415121008323112),(1854,3176313734648058376),(1872,15490524221588),(1883,28368793254),(1887,1182631125187361529870),(1892,537785035406474188714176550),(1909,2199422119911302156368),(1918,4258096022131628091),(1929,17205419663021),(1942,14864787777672),(1946,7330466345558057),(1961,2199422118674351553584),(1982,62496963),(1987,2180108781720246972981),(1989,2273100658525699920039),(1992,7507624615810182),(1996,61165733),(2005,2365297222267525168181),(2010,4295746323640277048),(2013,8668436842228871),(2014,8601229862164533),(2046,4512204749314607),(2048,2199422119913181192254),(2061,15969947570841),(2068,203557),(2070,63530651),(2077,20079519484420),(2078,32528492181),(2079,20493318781483),(2080,8989294401258658),(2081,49888918),(2082,4295746327954907708),(2083,17484857556031),(2084,10915272179083798),(2085,32271056001),(2087,12885122160547343),(2088,16383070510219),(2089,52769415),(2091,15489718391438),(2092,16383207117454),(2093,31182898824),(2094,32932193938),(2095,13353362459780),(2096,14179607588879),(2099,8425243860378778),(2102,32936921749),(2104,8847113526539938),(2105,1088250721305268557792410),(2106,1201699009486669683989658),(2107,41757838),(2108,63292124),(2110,16935246204054),(2111,32257945649),(2112,17689003515048),(2114,17005177570466),(2115,1206236385265579545687706),(2117,16039743163012),(2118,15828877659791),(2122,64311461),(2123,51728549),(2124,4620283948412502069),(2125,199463),(2129,8460704588861608),(2131,15696548432516),(2133,31853726340),(2135,2237804076113101858),(2136,34420649625),(2137,62236869),(2138,63292105),(2139,2171499380147937171098),(2141,5912916810046411272),(2142,16378903742094),(2145,4477020377225776),(2148,26218151055),(2150,6838640511356036),(2151,55930521),(2152,13414050196123696),(2156,67233943),(2157,16317982808177),(2159,29031207047),(2160,23932512403),(2163,27295046827),(2164,196465),(2165,1097585026463819270525060),(2166,20080190573060),(2167,32808217284),(2169,1921456566119264700936),(2172,16524545479372),(2173,40026002959),(2174,3429363253768696978),(2175,32931145362),(2176,1832547665070607),(2178,605380804738976608546262148),(2179,2364142396675182580260),(2180,10351841726713381),(2181,2051487104609012240022),(2183,8424486197093007),(2184,34426710232),(2186,34418833624),(2187,32263461937),(2188,59093200),(2189,25012299413),(2190,8670640303840903),(2191,31319215759),(2193,8670640300698771),(2194,16037320680103),(2195,48050824),(2196,25543128217),(2197,34420666551),(2200,59087561),(2201,2273154701721233337481),(2204,115408),(2206,64828052),(2207,66940575),(2208,22588494470),(2209,17209721459866),(2210,34289607369),(2212,12599194104974),(2213,24607800974),(2215,67224265),(2216,1995748863672387177604),(2217,49888921),(2221,6633810856246811184),(2222,2273154701721228365991),(2223,13449243309435966),(2224,6836922120737924),(2225,174925),(2226,9024135444410579),(2227,17487022115502),(2230,25140474510),(2231,16731107859630),(2239,32943220915),(2240,32124526239),(2241,28362481289),(2244,13764333998724),(2245,16039070225028),(2246,13770376155782),(2248,28361698446),(2249,16039733695110),(2250,27425578628),(2251,27824829063),(2252,32939025093),(2253,30655221957),(2255,31327604361),(2256,1570080145871860851055178),(2257,66971873),(2259,8174891678372487),(2260,22588494409),(2261,4331633837868157064),(2262,3500503713500958852),(2265,29032788616),(2266,64828040),(2267,41759374),(2268,28507736741),(2269,22722979975),(2271,4060607032258794630),(2272,13449243309403695),(2273,34426713326),(2275,34288816344),(2277,3500961729889246852),(2278,1792636978496113550468),(2279,34423825065),(2280,17625266892969),(2281,17625266868889),(2282,16315023723145),(2284,28507738309),(2285,14866129954951),(2286,16383207118025),(2287,17556546614959),(2288,7613590855297156),(2290,67224280),(2291,9715083556168708),(2293,9058701609640652),(2294,4602202692574348450),(2295,67224217),(2296,9019315930071081),(2298,17549017314994),(2300,55390856),(2301,6204498121920647),(2302,8175373657133732),(2305,8636626584839842),(2306,4530145099213014178),(2307,49901215),(2310,17693038444175),(2312,33612203679),(2313,23800393865),(2316,13449243307570735),(2317,3500820990655270020),(2319,6904026835098581052),(2321,9024755802143919),(2324,8495405637407368),(2325,39219120649),(2326,25012299419),(2329,33199580821),(2331,23376050819604),(2332,4511848055745124499),(2333,6849983638351935547),(2335,8460701361344655),(2336,6697975103970989),(2338,8460703375923343),(2339,29577264788),(2341,49888915),(2342,970293153752857971716),(2343,15969947823752),(2345,3912690524250661),(2346,30784711859),(2347,2282486371669034747034),(2348,27694538374),(2351,17617198343833),(2352,29584632453),(2353,59095248),(2354,16314218419850),(2355,4294759441364491396),(2356,15212555105962),(2357,9024748271529139),(2358,1182883747329690074159),(2359,8495405234754184),(2360,32805857988),(2361,8460704186473646),(2362,8989291306385038),(2363,30112559161),(2364,15966585308808),(2365,4620181701090173071),(2367,3735817413582200452),(2368,4620674419198098594),(2369,67224277),(2371,20080730591269),(2372,8174203805159465),(2373,2347174596287253527702),(2374,3392910653373043239),(2375,20080193719845),(2376,16655125669525),(2377,1211282129273552777613488),(2379,55937177),(2380,31854514341),(2381,31326309001),(2382,31455796395),(2384,20080192932356),(2385,31328406153),(2386,4619015655016917525),(2387,34426713278),(2388,78686528399136379588796372797179030),(2389,14389802781321),(2390,4187376536704606377),(2392,20079519484425),(2393,34424344729),(2394,58531465),(2396,9059870506851502),(2397,27690344070),(2398,16455824414833),(2401,20218434833935),(2403,6489096157701104168),(2404,7472030078289461),(2406,24607800986),(2407,16383070518923),(2408,10351839440555529),(2409,8948396605601320),(2410,17622424167556),(2411,7859265676600493),(2412,29979405375),(2413,17479759379519),(2414,20493049026058),(2415,16035036089990),(2419,16036111405223),(2420,2051487102957728377993),(2421,20493045880330),(2422,15829951401609),(2423,33603810979),(2424,8385998717784711),(2425,16036109831814),(2426,4421844089565435048),(2429,4259608949863830696),(2431,30254925972),(2434,4583130353959238725),(2437,29847547545),(2440,55937172),(2442,595813447149213152348541572),(2443,64072388),(2444,26130208037435),(2445,8987299652668566),(2446,41756302),(2447,25140472974),(2448,1163753641889510270259350),(2449,64072345),(2450,48062111),(2451,32002907853),(2452,30256766665),(2453,25144671894),(2454,17484859638326),(2456,27017947271),(2457,5569182390880380),(2462,2364936863241665028155),(2464,26887659145),(2465,16040145816196),(2466,3898583486015310984),(2467,7083486392946823),(2468,34409111680),(2469,2254040225876890908720),(2470,4440069457806175378),(2471,16590439289540),(2474,12252776573075),(2475,14664681468548),(2476,4583551051099077671),(2477,11759356201950734),(2479,6597218146253824551),(2481,13766487773828),(2482,13767695733380),(2483,4186389445971357828),(2486,16933634019990),(2487,8707133160381090),(2488,16383071558791),(2489,32927468164),(2490,620115059351654027497396898),(2491,32677944012),(2492,31328409797),(2493,32939022533),(2495,11565310743172),(2497,17488500085946),(2499,2365587074143080468541),(2500,32274501324),(2502,2356327461936969899682),(2503,8177644760797319),(2504,2310066204542041168026),(2505,17549017314986),(2506,1135557902012938919966362),(2507,8459670166495313),(2508,8811378329097365),(2509,7931148401453188),(2510,4006810749039628455),(2511,4439367835583327367),(2512,32529540757),(2513,34157218490),(2514,16655125669531),(2516,16311526184586),(2517,14179603647621),(2519,23395376777),(2520,9058972856847502),(2521,16522788012602),(2524,2051487103507484191878),(2525,16383609769102),(2528,4185544952321740935),(2530,6838367111687812),(2531,17626474835631),(2532,48055961),(2534,15489718126728),(2535,22962928651278),(2537,4185791312452470920),(2538,32271061041),(2541,29577009812),(2543,4620181701090173103),(2545,4331349471966322727),(2546,5769118896299733039),(2548,15418159823413),(2550,4439367835569164935),(2551,20075361880580),(2554,2365785726085149322398),(2555,2217886527369828997274),(2559,32927468181),(2560,25550747299),(2561,4403021346264126598),(2564,16315023723140),(2565,55915144),(2569,16589363972232),(2570,33080855253),(2571,53565093),(2572,13449243309431870),(2574,7015250367155332),(2575,34288793271),(2577,32946903764),(2578,17625264271561),(2579,8178672192017032),(2582,8141842048179854),(2583,8670227447515785),(2584,6837817086647940),(2586,2253678104809418547208),(2587,130785),(2588,13837221835304),(2589,34288784025),(2590,605636534154151716743700),(2591,66962140),(2592,34271477401),(2596,17557083487415),(2597,64342227),(2598,8948395816817161),(2600,620115059423781990279502498),(2601,4042592845553278599),(2602,3826238146313734677),(2603,49888910),(2604,12805218041407),(2606,34424350873),(2607,3807241811435736585),(2608,67224272),(2613,32932195507),(2618,27694540431),(2619,16386830994574),(2620,32269247180),(2621,32936923333),(2623,53577388),(2626,4617889892538796553),(2627,27831131807),(2628,27694538377),(2631,1211282129203047132136610),(2633,1737170462747014487591),(2638,1965401985063853572),(2639,22588495497),(2640,2364179410627099641865),(2643,25549422234),(2646,25146769049),(2648,5769119720932141616),(2649,59089049),(2650,66962073),(2651,8988608281543842),(2653,123617),(2654,16035440316038),(2655,8672016845615316),(2657,8988607604163746),(2658,17625256383129),(2659,8953348190953535),(2660,8988607600222882),(2662,8457055593095219),(2663,1376592682942696028213),(2664,21381067406),(2665,13766487779977),(2672,7469961223377477),(2678,3428939595750338601),(2681,3897946999360131204),(2682,40183955),(2683,16933231366806)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30250,get4 s30250 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30250 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x280a1751ebce828da862e036869f57881667be8952071855248d467f16d922d170ca7e092a27a4f145b700b80522e084068db425f19f8b7a1a88b06985805216a8572012802e05887aa94b8b5609786f29208e7e13992061a787ae1e485b617047af1eb9b9206a9e611ebc5ce1c0c78a79e469f1a79e4a1e29eed1a7c7921e09e4d097c67e15c86a2356804a00b816229f8b0698587b21d58702097a0ae2ba91d20a1a3c21558771097c5721a88d5a1c08b06985867e0978b7a01485aa34f87aa94b89b24b5935e1a747031a88b060a3829a474469f012805200f802e2cd8b7a2d58e7e5ce467f2de86a22c1a61601485aa15c8d5a34f804a00b81621eaa52e2d5892e144a9664b58f9639f8ce6730847219fa5b62de86a22c1a61601485aa00b804a00f973a2cd935e232a00a7e285ce7c7467f11284721b0457315c860f05781d515cc7aa94b8572a5a97ce5c3962688b89b24d78576012805200f802e4d78b365f38b7a1a88b0698585aa2d58e7e72a959115cc5721838a06225460f15c8f761ea802e012a52e0588b7a1a88b06985805216a91b229f89be1eb803e8db821e8a9863a0598a521be87523a08eb63ab86f28da90025ce80da07982961178b36908a0363b7860e2c7a0f2254a22e071862f00b8052012803e3ef8fc258e8c3a2bf93464cba46e4d8460f14e93761ba9e6279385c31709e9915cc04a00b816229f86a22c187aa26f87ae00f85729a7867e043860e18b962519fca7e1ea804a00b816215ca52e2d58c662a6460f1a88a7e1ea804a00b816215ca69e8f78b6600f8b06985836226f80521eb8b36043860e18bc21e8da8a51183c03e00b810e1a887b21eb804a062894e37d8de63ce924d15ce3de1eaa52e2de86a22c1a61601485aa00b804a2d5803e20a889626ca2a618e935e1d48b361bc8ce639fa13114cd5661c495d5127c70255f44332bc8fe658c424729889f1075cc1a10c81d61ba93f5075c4320918aea03f81d60a782624e441d710c9392075853254c82462c8881612791a61838aea03f8a6e83ca0fe88a8b1e15c94120668d069069e95183d1aa08c4533091808607591a614c853f9258406a2b45332baa64a3068ee260586fa4fe93f683c962e19b91825044433091853e14c843114fcc1a1ba860d14cc1d60918b2230a8a162958c1a2b68ee22ba80fe605853e54d8532399a43e485453f923a99e18e45332baa0f255441d714c82462ba8c1a03f941a075a3dea59a97654c977614f857255682628dba252923a41a5b782028caa64e7a58d0a5d5460f18e953514ce86e091d6d6553824614c940ea20953214e8262894a36e89f96f6313970a60586de19b857e1e8906240f904e18b869e0c684a618387faa1d8f5619f9e751fed8161bd9f5114ccc4e5c286fe5bd954e89f82475538262313824649a926e503a36e087a2521d4816e05e92bd091d76e5538c4e5c2940e5b586de3a58ff6893824607d820229f87063bc926a49b9816966a62a54c974a4cd919246590b641a87fa14ca8725c74c4f553940e496953214e9cb65db826e89486faa5696f660596d619b8c1a311c6ea3ed4c2b0818b2230988167504c2722188e697f4a17552975a2ba8c1a30997623b880fe499926260582622c8829e02182321bea4c6254940a8db821e07581f605998ba5ad8a165d14c27a1b97592fbc52e2fb8bf1307c83e2178a51302c2069234bfb6d083727764bf735e8d8280e47bf1ef9ebe7b38d827b447bf1ef8da63639edd1efc7be7b04bf37758d9e36da04d2fbcd92370a03d0b8cd9a36ca04d004c2e26c9a1e60044beb313a84d1abdc161ab85e216d9bdd0d0c34250f4bcb29c8a8245a496f09b86cd232c8ca624896e62f4bbf055a7891c8ccb625c87221508d063a198b12d1c72258746ab1aa96292cfcb623138e92a5f4af785b84392bbcda67a34aaf5cea23644b4a9b5e58ed5010c042838a19a01586ca16784212a0c0ee86f4a1b15e8e7a9ba4a071eb87b21a8a1929d849db2768a4a2039151276e0a22538aca0ae49d33a48a76a1249cf7529f720e79b4124ce2ce253491f1f99301244dac206a9a251aac2061aaa66282f461b186927d242c3ce7f548c77ca868e78a441f3c59b450a0c41e0a0a90aa5048b70d5a5ce9ce8b4a3a4a2c9227db4e6c889ce68c441f0a09a620da9a850a0dac2a429cc5010c282010841d20cc04a00c80220108831225e1922bb4833a00a209095d11e82e825620bc0365bc482b2d98b723589ef91fdc0e620c47f3a62967a8e747ef803868a78e47e73ada2651efcd7a7b147872c3995e8c8a739107c41e87e47633138c451abc5de1e1423b2e38c1d035c23a035426b2ab8269196c4da196444f3a2844d18ac3be225457b3a287ed157c0fe64645371d896e1122ca3e92b446b3e196c910dc6ea33e414728e814510ac6de5b6440706186a28e543d73c18429000c0027a743cf3dd80010f0c7468a9437b03f93b50c9cf7a0de43174c990350c3cade0c340ff03f914d) (ReplayFast.packedGroup 6 0x7d840633143173cb8f961c483168db872205b817a2c8c04626f43171eb923230995fa29ca9662ba80fe1c48f2e0c586faa63870e09b90360a7808608981f63a5a24e332a0a621197122c84ccb29c90863a58665309c0fe991a52e08186aa309a8f50c5ccca0c59611332cf763fd961207987173b886eaa1e47133dd8cca55d87121c587ae5848ff63b886ea86781e6a1e95f91c5ccca3cb903655d8f761eb871609b8f9658480fe4c9962a57e471740d87ae19b8e86573a99a90c86de1c54ccb3cb8cc78db80463e5872229c820207d8c5ea44a365330c95e5878a0a936404f0878b0e02ca2da0aa9c22013916132fcc0a3b44cbba4f89fd142e1361424cab0f39fe110cc2969cc402f00b84312f2c02e2f246ab00b86a92efc02e2ef404300b8041286c02e286417700b8175276c02e2764c5f00ba4fd316c02e9c641a700b81a5187c02e18742ff00b82fd2c9c02e2c9413f00b813d054c02e0544c5700ba501245c02e24549ff00b89fd0aec02e0ae442300b842107ec02e07e4c4f00ba6dd311c02e3354c4300b98b930ec02e3964c2b00b8ccd306c02e3364c0b00ba1092e1c02e8e6448b00b84892ccc02e2cc4b8300b96e52dfc02e5be4b7b00ba9e52dcc02e8b04b6b00ba8612d9c02ea014b5700ba9912d1c02ea5b4b3700ba9852c8c02e3ba427300b82712bfc02ea284a8b00ba91d28cc02e310423300b8231287c02e8d64a1700b9f2108bc02e08b4a0700ba409280c02e86649f300ba3d9273c02e8a849bf00b916923fc02e3ff48fb00b9635235c02e820489700ba0bd20ac02e838481b00ba0e51fec02e2e1405700b80550d0c34254147b327387b20e883a66ba47b38839cfd1e7cf568b347076439f151b5c0fe3e546af44b80862ab912e5ce81da81e8f021ab8212290826e8a18b6e2d486d5179c5e623e9d09179c5de1799d391bdc67a73946d744b973a076821228aa4e2235a33600b912e5ce81da0848af2011813a8b088a299493b51abc0462ab912e5cea07a3c082961a646a72058c711a6c02e5ac466b2f0a2fd18ddcc679f85ba797462329f8ed1182e49640685aa1b5458b00b8589181c5ba59543cb0f28699160cad22878a325b4a895128e72e121c96625c98a510ae1c2101404f3a38e961d440470b682d60b7804601392d220a922a1b582be4c592fa15f842a3dd83ce1df86f64bd879e121846675a44874a682da0b7831a4928c66158a4f277884a26dd847a93da91110ac04e0b782da01192d248a86d64c582be4be857e0b5842a154936a3e292f677f9d8a121929910ac04e0b782da01192d248a86d64c593720af92fa1bf8ee620a87b21a987a22a2906643292726a4935a397a64647542bf3a982d60b7874608d8669057cefe977404fa1b80471ab87fa10a8706057852e013802a011803a0af919e8f78f769e4923a482866e31142bf1ab87fa10a8706480815f057863a46d415f2068aea05780fe0b582de30291ba08d8e96198415f013802a1c8a5aa206888638780fe2ba8c0a3dd81e619b815e2258e5e3ab8eba18882be1cc91c218191e90afc0fe188866e3a1860a14b8b760b482be00a82d62da82de00e875215d8d6297783ee7358ede042884658ba0fa4639196085904241a86361e885c616086ea73c9cee466a15d225c0fe0b482de5ce481b03f82d20b7a5911c1c7fa4908aea4ba80fe0b482de47d8c0a964442b1fe80fe0b682de1be86c21c192ea4c8842a4c3a40e49047071fe82da0b780fe1be86c21c4870e1c1928a484a64a4bc47fb4de881a1fe482b1ba93711fed37a1ab852e4b487b24dc86ea3df8ee21e887fa41847b319b87b1206c70e1c1922a4be901a4c547fb58e962e1ecd75e47546af0b682d21ec80fe11f815f0758b762d6815d16fc6ae16f47b34de93723df92d22df82d22d682de1ec9cc25c98e7e08191d51ecc2da0b482d60b787b23e58eee37e8eba097847d05fc6ea05f447f11f81d5057c15ea5d8ce9188c2da0b786c20b592c619b931e1ba86211ecc2d20b5924a7378f95053c14e07547af518863a56547ab0888eae9f682591e3de2607547232ba80fe92346a33a18b451a7cb4a939467f68181d518bc02e0b6a435170da82767839e72445b70f39f9d15cc6f2075404b012878a058c7927d1404b7a4878279c402f00b86a2012928e476404b058802e478804a47c8f8647691f21a88b722de8a6e2ba815e5c8a422a1f91ce46f91fa3c294021c891b1058c02e46840532069b15012cb722d58cee00ba8fe23f91d900bc60e15c85b648187aa94b8b7a2d58e7e00b403f1e383cd00bcb7a1a88b06985805216a804a00b816200f8472097c2925cc403f17082961a88b0626f87b20a18ad23b781e62dea61601485aa15c85b6097804a00b81621eaa52e29f803e5ce845e2cd935e19fa0f28d1a3de3dd91d292086fa1eb8ed23058b7a01485aa1ea862e06d869e7949e861739eb91a7c02e014804a00fa60a48392264c9a66518bd21a7be89521a78fc618b908e)) (q (ReplayFast.packedGroup 6 0x9d7814e2ba80468938ff607d8e960898fce309a0f28f7a96629c8b0226f8bca34081a639880be1998aba269894e1e7a1468bf9add16acff607d8e9689382263f380462baa0f203f8b0205385aa2f285ae06950132bc801e0838fc5403c1769b880553ffe64694b86aaa3d4fe705389fd3f3c2023fd4fc70a7a4c22254fc305da4cd2e1c2622e147371cda725337c5be34843d71cd826e0f58cdd3edc38e71d4cf32398cf13eccfb275883726a54fb30e983766994dbb36e9dc20dc9b1536ec3a636e4f9f7489c860e39a4d3e6c3ce7428e1e7474f8f1c3952d3dedd4a725838e6984f6f8a984e28db43b70e283b668d45bf16f9c15310daa63109e613d0c6ea3d04f6b1ba86de6144f431b794a13cccc1a327cc9e321847d3cbce662b64f2789f93b53c8c12e368824a3c5c0b20154f132e38be21244f0f26e8eff183a3713bac14e0154ee70978b913a7ce9e0768edf5ce8d213aac3ce7fb45cb1728d213a8c3b673e4e9f44b8d2139ac9be29f8a81398e0a626f4e5b25484a282c88c938ec02625c967d388ca7e2de423308c8721380db520679a3d2b9cae69314de7a499e81368c076021824935fc22e891805534dc9be0a74d23a5d89b726d959128cc14a932847d082e46e8b19c0104fd55e18e941d049c20a2b18f8a34d96ba24f812604f45ab10485a90bfcd2226e8a5e9b68eaa3a782fe28c9185358cefa3584257a0f825532fc04632f46070db8605182c73a18244533de84511fdc9761fd4c1b94e847d2fdcd7e2fd42bf0af8c191c9c0729f746cb0b58da1165c726a00882a1b283d616587f90b7c2de39287f9378c38243c413f04f8c55108e80210847031c09f4d329cee21ba8ca5371c04608c4dbb0dd9a752fcd5f255e45ab1c99c3616a8bf21b04db365599523c6993d107d94e36c841e6d34db33c48f1a6d24a23288893d36bca169cd459b6638aae1669739288ca2288c4da304b80c6015426b38d826a3894d9b3a58621362c922326425f0979739360d94a66685ba66a4d6f5bf9c2d358cb0a833a385354de6e35e9e75353c67a2e441cf14281cd351c3926ad4d4329f82111c2c70a9964d2f64b99e9347dd4a71b86028184d177299bfe1809e45344dcc670486027ba4d0f64b875a67a43b372f83b20e99cad340c20226fa7da2de48fb03fa0951acc50a3f745f31aca45917bc5ee6fb9d3a17c9ce917bc8fa71885ee70c48fb17a86027d848db0118d3a23e8cde9e388da3d84cfb0e984b50ecc3b272f4cf774fa04a1809c6533bc57e9548b81338c40627f4cdf23ea3bd1b5cdfa1b545af25f8a7e82e85aea2e86222d4891d2e4c0fe2e49591307cbcea17a8963074b3f2d28b3d2e4c0fe26d4adb2b68b91336c1e20154b7f08389ba28589fe0328915095cea62c28226011a87629f8b7e3e2974e8e38d1e4d9964690182569904bf316480552fbcb720aa47bf1ef8bee36a8bf1335cc0a24d43430d08aea00943430098342a1f9505310c38675c43434ee95020d0949e47780261c882321cca0fe50f901a40d870e3dfa382465906aa5887ad0d0cf2e0098262477872208c8682335875208d82aa04b80862ba80fe2c38e9629b9502931a22a1b8a41a336805631080ca0d099ce2944cdb271a8ea24a8915335c0261c88086477a64a40d814e27f840607f94ea1eb93265404bbf04b89bd075cbbe075404301081d5286ca1a0754cd392081d520cc832075442310881d5313cc4e0754c4731181d5333e5f60754ccb97a81d52e0cb820754cc79ed81d52bfcafe07548b796b81d5212d922075474764d81d5118c46207542fb0be81d5116c45a075447b11e81d511cc472075444b11281d5117c45e075446711981d511bc46e075445711581d5055c156075443f10f81d5111c446075444311081d5106c41a075441710581d51bcccd2075456315881d5156c55a075463733881d515fccde075455715581d5104c41207545370c5a3dd07ec3ce7d4402707e98f20099606a2094f5009c1fa63c8636009950e581402753d87ae009874640d8636619960609882ae15f81fa63c8e8e19b8a7e0c5999e4a78536331a7c615d9d8118dc74640d87ae18d98662cb86f21d392c51bcc21e53d463707e98f218d873a581463707586f21d1903618d87ae19b98ee1ba9f351d1d60607ea27e63c402707598ee1eb86ea0f386f261981fa63c8e8e3dd8b0a58194f629fa8828a9821e4a7874640d866e15f8cc622d85769f1995a75a8a52a3585a25498ec6009884a0df4cc729f86c692f8ed60f79e4918dc1fa63c81d61bf870a6199a065ea41fb1eb8f2e3e581fa63b86ea00341fb53d81fa8a9960507ed4f63cb81d63e58ce61bc87ae4da960633186368db98de1d481fa4b64cc763c863640d932663b4637087a64a4a78e96893a1624d98ff65ca911e18d86620f1857516ac7267dd415b87f85aa2d48b623a28c72188415305681510c5c3161c4a96a581471329f90028db812e01189be02ca3650c5c31658593828db8f961c88202) (ReplayFast.packedGroup 6 0xa4972640088f90c0c572034936692f8ee60c080fb0a4824a0a4a37601180fa22584ba9aa8ee912ec5720a48a7e19d43d3810a03a36a9ec90bdc51635c425733980533dda54e5e2a86e2b38ef60f4877e014804623f82f6095a4d618384660a48156053a5269aaa66201542f7011a86e055814e16293b5014c0463dd82f61dfa54e0f488262cc8bce3a3a4465e2881e3cc8dea37d85622b38abe2a98b0a055814e014a82629d893a34d84b9014c77e3dd82f63a3a4465e283d22078f3237da54e2cc88262f38d2237a8562a1b83ce2af8b0a3da837e1da8051209e54e2a98e8e2cc89ee0bda4465e2881e3cc8dea8a28bda183a3b1207e54e3bda86e0b48b3223f8bd28a2860e117a5251dfe86e009881e1df8f763a38ed63d988f91dfcf76a1b877e9538ef60bd8a062eda1b282188f9207e86e3dd978a0f398021b7a7650f4c81e3dda54e0bd8c96183832a33a401300483ea0f4481f3dda54e3bd82f60118d2a2e040530149b127fc88227ff40530149b0e2099ff5014c81e014497f67f92ba6618d7a664490f3688b791eacf5635a471b1c68db62bb471b7ed8daa7a246db7a49fca3649fd916bc0c63b64353816829e07690390bfce7649742a77a982a636a8d8680542a725fa011034c3520348379091c14e162421731f8de1051c04633840d309882169668f7616b835205182a603f8246085871a03482360988b921b682ae1be94fa53f94e650e8e662b6853a86840d33a582362c38a6224da64a6b78e7603482fe92ca0ed0bfce96a0a8236011860e0bf82928cda621034c036034a6991c6d01a085c24603f82a60d48f7653f87aa2e480fe1b68ee251f962e1c38e864639192465904242d906a1e881c206a853a15c943a526871a8248a920858a0e83b890e06194d5091c0fe0d4a4ee11c82450ede5120e883b5091c466903872a08d82462719d6e05586ca83b42470a4a40e1cf82a63a582362c3835216b829a055860e83b8b6a04a82452daca76a7b8a8d091c2460d48b921b68f7635393d24fa93de4f5830e4fb42a73e28147051a0ee01181560538b71051c1460a9804604b8b2f05585892a2c93e1c0c60e12841471c080fe3e582623a38b0e2bc89368218f4e1d2814500bca62300802d1c0c0fe3e583523dd87021eac0fe53e470354380fe0098b92539949a49c917e41a826203f86da82191221be874a93ba7ca50e43533dd87024a087aa0c58a8a03f8b6a45f906a0d495b62e480fe154a9621bf8b2d2dacb9203f92722cbc57257247ab3e287024a082922e480fe3fd960a583932656d47034a0870203f95f603f8f962c28a7e01189ba99182062bca81664787aa45b821a3ba4a8b03f96091c0d2823e285721c080fe2cb47032e48a8a9918206a3584721c04b2f86795f52a2c0fe57d4a731839331090dae20909a45093ca1e093497f364a01d236e5a654548af22b8da63639d4d22bdd3235e9d351ebcdea0c8475f2c28b0e96c875636045f315c85ae01185a61688b2e17c8b522d88b6e39580362a288da1d7a4b20aa475f1698e529fa470396d875635b45af3ae85ad1b5c04603f828e0558292053860e2b488a24eda1c2190cc5e27f45af16b84723b945ef0dc9ae516bc5ae19085ae15c8ec288d86760de45af15c897e3b08eb617b8b0a1b585ae294826282182aa1d28f4e0a6814516bc1de2cb85ae694a8911b5c5ee3d585723b080460a48676055814e162837919dc2520898b2d190c3520de45ef0a485ee03f8ec23e58c6231981568f0837917bc5ee03f8e163e545ef3ae86d60118b9203f84720558292053860e27f925e40b8f964368e1231985ee61681c206e9aba6ab9abe68a9a3e22ba8a9181c8ca17b45af1908b2d16acd221eb455f2daa63914dcc8a3c244278078f1a80943ff0118055096c25a74985ce734425b17e85c67c941a70699a4a69785ce69041a70699ad217e9ac5069c5c61759b05056c6b248f40ef0b482da11f40bf36e8f9d013c0fe18187721be8da216b81f6013804615780323388a72069825a02c80ba03c80be03b8286a5a8aea83c8536120a3de3dda9662548b0218385aa056875610986d23c1a5e22af97123028cfe1ea8e823ad8b8a1d7856a2ef85520ff951a19d867a5ef8cb65f243ff1c09b7a7799e4a7988f1a0ff4bbf03f80491d7c47e3bb973a32b965a598966615498b1181e966011855e00c8a72069825a03c953e36885ae07d804e33880b202e80be03b82862baa0f28f7a96a03f8b0211b8442117860e16a89a6056860624e87aa4508eb62f68c09181caba2af894e1b484e696d9996659994618199a5069cda216b804629c8b0228d8a4e06945af0118aea03f829e6478222225404f01385ad157c046368814e22589be15745af0118a722c0a36a092a3f2069c14e340404f011804e2baa0f2a5a80fe069826e1d6877215d80ee03e8895069c0fe011804e8f7a966a5a855e0538bca84087721d7860e069404f29ca96a0988722894a366a68804e2ef41a789385aa))) (q (q (ReplayFast.packedGroup 6 0xa6c0120a29db209a80b207a9e920959e16320804a01f8cfe189a32620588567f286da0a3dfaa2e58de10a2c01201282d207a826a1c2807e7a499c667283be18aa6c629e821a7d1a5d2141876e7e4426b00481ea0959e16012807e7a480ae6ea812209a9db20efa6c62ad88162159fca7ea8b9696390f639b911909ac0126ea9e1632080ae2f98b41095c44a012424b0679ba907ac45e01240af004804a0d9845e7a481ea02b9fc907ac0120eb9f4502bdf32012c012744825602b804a07a9afe02c80120d9a3267f283a27d141eb00483a60e5837207a404b004824a012414305082a21ae8af5092c0120a3824a6bf80ae0959d1209a84423f78ff278590e21429db20b580c688f865a7f28b9a2f7828a1588c32004812e20588227ea88e602387e236b89b10a2c01215da1020a2428f0049d120929afe02b825612084da76ca5a23fe8fe209a424b00482567d1829209285a90a2c98e32a424b004825602c80ae0929fca0f7a325092cd760049d122e682567d182920ba8fde09285760f19db2142828d092c01213684ce76c850a78540af00482567449f4602b83920e8836e07ade927f2a23e76c40af00482560a29afe7d1829202c9d1202b9c4a011806a092829a07a8baa0bc9fde2eb9faa218a546020a31a278862e086825107ac0120a29afe0959d12712806a0a48fea3f6870a00481ea712429b00482560a29afe7d1829233f8299092c01274480ae712806a095828a6bf9f460a48cfe092829b82285a9092c29e3f7824902bc0127d182560a29afe02c9d1201e829a7f280ae3f782be11f83de04388620bb42bf004828a6bf82560a49fba0af9e9236785a90afc4ce348832102bc0120a69fca0a29afe0959f460a49fba744a1360a780ae76ca2127e484fa16a8d2236783227a4429f0048e6e84d8256785847e88f8e3e76c429b00482560a29afe7d182927ee8d8e16a42930049d127c385ea0119c4a0768709092c0127d19d120b0a1da0b99faa7f29f7a17a8862092428f1109e150a2c012258426b004a4560b09fca6019fa9054c0120544257004825616c9e91095c0126ea9d120959afe01d8442785a1f6405a0523e9826a7ee828a76ca33e9b29fca2159f462e69faa0e8807281d428b004828909ac0126ea8442785a1f6407905e12c8c820959afe241a09e7f2826a35d855a346845a2f99db109ac0120959afe1109e166eaa1f6407905e8279fca4058fa601d9d1267199ca09a8d967f8828e65ca6ca909822621b87e50a3c0126ea9db20a2c42e961426b0049baa2418442785a1f6407905e12c8c8233f8d1a2f99db2183a4260138e59095c0da0049baa0679afd092c33e71242432ed82dd00fc01200fa691042c0123b740ff004829d03ec03e004c47200440d3299a4c21a6401318383e203f801203e8289004c24a090801201180d20428c522d182be17c8c39090c0120f880d22e480fe339a22229d8292a3c8605042c0d20048ec900bc3b600b40530ec824100be51200b97ba691402f0e99319004c46603e80fe184828e0a680d20048aba2af8581004c47a15c83e203480fe00b92fe004a7063bd805239f8f5a2ed82e2389802500bc28e0a4829a18383e201180d203fa62215e8e7aa3d89d21fe8d623398c6200b4013034847a0a3829a160814e183815615c80fa0f8804603fa6f64bf86d6228a8d682ea2fe0758e9600d8bb6a7b810a09aa35609588ca18f80110f8c29215c848a01180d22e480fe11984720a384aa8f89bea5c9a8d64ed81d690382aa4a883e24f847532dca63d122c29203484722e49bea5c98e4a01d8572169a0ba00d80fa034848a2e981091c2c07604b8f15122c04603f93b69bf8cb9116c0baa5e42e34a48dbe0b8437b23ea05e8158d867b642f72c38b0a1d6428b53f8f7e53e41332338d8900bc0d2113857200b89ee16987521d582922bc8a629308046870814e338402f29880d289580d200b847a0a2a022806813236a84667ac413303f802611981310a2c57203f933d092c0fa0de413315c80d2113802e11e804604c8e7a2bf824a2c38d0d092c47a034844e38985722bc89ba0a3860e053a0ce09a8f0a8a1413311e80d23898e3615c8af2298844e26e80463b1925e28f828a04c402f034802e3b24133833848a3c287da8a18132362402f03f857229880d21138ce611e89ba0118e7a2bf879627b87521c2a65a00b856211684b60bd824a0c69d9100bc0fe39e847a33980d23898af229880fa26e804603f82920a3814e055802e12289164ed49ef0348a62895424b03f84b615c8af229880fa2c3992e1d699e2652824a0dd916e662996923ed52a7b88d7a36a9ee5209de8a3a69e95207cb5a2dd8cea03b477f80387667f1476b3928cdd19dcc662a68bd28e745170538a163f144bb29b8a990c0cb522d88c710bdc0fe35384b500bca3a00b40fb12e80f909fc7560bd424b03480fe34b99e26528cfa64540fb0a480d203e824a64797d602d827d03ec4aa0c080fa23a8a7e0348b92) (ReplayFast.packedGroup 6 0x3148eb2268a8962c1837d19dc55a04a88ea04d914e0498d220118e2685889ca34f84fea35a36e268a5b603c89be35b466304a914e044855a0118116318867638945bf113a62e39e8afd044c6f20118c4e04a85be37f8ed6298811116fc5be1988dd6858804619d41130448ec9198c6f20118c4e04a855a38c8c6230f972a2e08a1a4d98226090876aa698661286cc6204a811516fc12a15685be38c8c6265c866b115a68214745bf15f86f20118c4e04a8dd67078eca113811319a88ea34880462c9811216f47f327f93b519dc07605393b627f851214f44bb09882b90f9c896336412b1fc8d32319855a011a39e04a8a1a0f98bd212e86750f9c3e623fc4f611f46771fc8d32011a39e319812a286855a38d8d3e19d8a761d8c60e268412b01187f23498c661568b261d8855a15a81291fccc661568e2623f87631d8832a319804629f87f28e98a9a3a2a52e30aa55923fc55a3198e268e78c66011856a0fd83e601d80ba9b388965918b2628f8e8a322871f323a286a1146f717e85f671c45ff756871e17f9bf9049ce8e3e286f68e88b5601186f63e28e8e2c28d228e38ece23f8b362d18dd62708b6e3918e4a0498d3a84a85be310826e0a58cdf183a721334c6b6555866a11f4b573e286f63a380462d58ed5206c26e20646f73e2a86e3488a7e1bd856253e8f261ba81f91bde86e3e2803d07ec6f607e4ccf1baa7d11c1c9c22d887063ce424f0118a7e0934ccb59a804e4f34cbb053818605589fd32bd7ae0139441209c08627f411395981111e9caa62b380fd0b2c04a0af8d7a1e9405f0b2805d004c012209408b00480891c6c0121c6477f004877d1dac0121da481f004881d145c0121454353004835132ac012404405f004805d0b2c0120b24c9f0048ea907ec01207e490b004890903bc01203b42b300482b1325c0123a741a700481a5320c0123374c430048f3130ec0123104c330048f99172c0121724c270048c9d306c0123f1473700487350f5c0120f5409f004809d107c0121074c030048db1165c0121654a330048a3106cc01206c459b0048599057c012057448f004848d1abc0121ab45b700485b5179c01217946ab00486a92f9c01266340030048001174c0121744aaf0048aad2f6c0129c9404300480412f2c01233448df00488dd20cc01220c43cf00483cd0eac0120ea42c700482c5066c0120664bbf004a6952edc01284346170048615108c0121084baf00498212eac0123334ba70048cc92e8c0123ca4b9700497812e4c0126124b6b0049f552cec0128224b33004912d2cac012a0045bf00485bd2bbc01277e4adb004a6791dcc0121dc4ab7004a48d22dc01222d474700487452a4c0123064a3b004a4d1283c0128fa4a070049bf1206c01220649ef0049c81278c01276b49d30049f99263c0126bc49830049e8525bc0127e949630049da5241c0126e848fb0049fad233c0127ef47e70049e951f6c0126c047af0049fcd1e9c0127fa47970049bad1dbc0127e5471f0049d1d1b6c01274146d70049d011b4c012692447f004847d1b3c01270246c30049f091aec01265d469b00499bd193c01266e462b00499dd189c01271446130049f01181c01271045f3004991117ac01266845e300486cd16cc01266c45830049aed15cc0127ed44b30049af912ac0127a3448b0049fd111ec0127d044730049e99119c01275c445b0049cb110bc0127a243e30049da90f7c01274243db0049af50efc01276343b70049a710ecc0127cf43970049aa50e4c0126e9437b00486d10dac0121b0433f0049e0d0c8c01277a43170049a8d0bcc01268442ef0049e610b9c0126df42e30049fc50afc0127f542a30049e9d0a7e282616803a27f429b0b8837909ec01209e87321b34293004896d003c012003428f37c84e61ea428b004828a73a85e2742428b00485f62e8426b00da63a92c825798e84e2925424b0048de675c41eb004a51a7a3836a743406f004806d073c0123ff416326fa6a9012c01201281627a440af0138341012c01202b9db20129fda0739afe07a9fba06b9baa02c84ea92c824a1588df29a08b2a32a424b00480ae76c804a7f681ce6bf81ea7ee81ae6ea82567f28be21179d122e684ea09280767d182929478ff2438826a20589768c4831640c802509ac01230c9fc9095c4ea1eb424b004804a7f683660dd857637a9fc907ac0121179d120129fda0479e1607a9baa0928256045953e7ea842e1934257004886a2159fca1c79fa9092c01274483662cea2027d18fde7de85ea0b09c4a7ea88560cf41eb02c84ea24ba4b1073c0120129fda67199ca06e819e7ee9baa37d860e922a47e260a29d02bc0120129fda4a99afe02b974209240af004804a7f692a62589afd012c1ea0049e921e980120129afe07a81b67a4404b004804a01f81ea02b8cfe0959e1609a828a76c8be60a683da7f286da0a3a31254f9faa2e581cd0a3c01207a8cfe012829a0f686da7f2828a76c9e920959e163208816215828d)) (q (ReplayFast.packedGroup 6 0x15d406b153838e06684aa35e806a14387e50e3c57611782b213684de0e38d7a1f6819e1e5438f12c819e0e4406b36a83960e38465019c06611b806a06641eb208898101ac46e0c1806a8a0811602e827e07a82c321a886ea4f80760a7a2324ed427fa4f80760a7938d07ac1ea09f89e101ac04e019a36e01a8306548a7aa0b981f206b8afa10b41f307c8459019c06611b812e01a83060b0985a0b1806e031a5e62ffa5be1c19b32992a37e89c42c3019846e01a830601385829ea86ba0b0802618084aa004850e09f46032eca68229ea56a24780460868709160c2c601b80c6893a5e50b0c45a02ca32607cc9ca12a4067019985a013952208780b204b924a1c2818f26f9705019c06a019a16623d808e2f19836063a8164e3418f26e8b0e0989149019c06a0c1896223b845601981b61b4898e0c582c23f781b69c4818e1de8581063d8da90683b614287d9019c96223b8456055806a4aa846e04b8306116839626083220b08fde3fa8fda207a712019818e2dca086636a41a119850a1f9406701a86ba0c1845a87c8eba3228c8e10c8065063c9820e584aa20882b68d5a79a2c5a71e063406711c898201986ce2ef860207c496311b806a183896127ac42e06e8395258e27238ea7aa10b439b07081b60f6406b2588e0a37e8dda0c1839a07081ba11684aa0e5806a272c3a20bb406b9a0881602c985a12a8b9a1f98bde04b8d7630b90fa3f8804626f806a1b3439b258812e3828e0637e8dda0c183de10b88ce15c839a06d8b9a0f6985a02ca682205a58e43e8fe201189be181806b01aa1d9258ce0a381890725881c206a8905258c42e06b82e50e6ce0637e89620e681c215c49630c18e0607083dd246cd8635e84a923ec7da23e88221eb490f0ed896220889e121ecf96803408b21e808a0ad48eb23387827d748336e5819e6b6482f0138b022e48431202ca7e5af8a511fac2621fa82a9108c26e108880a1e38ac6a1640f703d82b51ffc26203f8aa61ce815e20c8b2d1fac2622bc8a6203f812e2df47931cc82311dac7fe0ad475f2bc875d1d8c26e1838bb51d7c206299a3b6306470799293b51bfca6a0ad444f254896a11346f70b5801e00c80c60ae46777d6836e771467385a82b5198ca761fa465f27a80fd145caf2145465745389b518dc87a0ad462f26f824d18ac1de0748c81189c1020ad444f8ee82b711382b516fc14e28c444fa1b844d0adc2b6113804e52e45a335d857b3e5800d157ccb6012445305e89fd0adc44e1578452013857a12d94521ba860e52a8ade32d82b64e9901a51c455f3df80fa3e0a9766274453113845201393a5114c57a113855e2baa4c601384b652391c618394aa269845232e942915ec44e01394b5157e97611344b7a5d80ad113c55e62695da113981a52c92de62384b65f6444f113984e40695d9157d5da113984e1cea2a652c444f576844e62681260098552113989a5f69896157981a04980261bf86e20f3a96241990ca91d860e61f455f113a27e626444f57697da15794b23bc92de623844e4599272625444f8db81664ca90aa58e962e606a64a3fd8fce5e481f6317891a113455f0f386de5f644bf0558ee912dd326625444f621804e52b437f1e483b10b7e86a0e542b712f8a9509fc1ea119839a27b42433958e4617241fb09ba74904ac55e33841131898602327403f1bd85fd008c04609086f22c9803e090857e1bc80463138636044812a156812634882b607e8d3234f8dde70782dea30837e29fa162008870612d835a74f82e21719f2d008c2de011a15694ca7fe00780222069e5a642827d0dfc636011857e7078e461bc8d320b78d3ea258d220c18046115814e2068c9a3d083ce18a84325c941fb090857e01182b600f8c4e18d812a1568d2238c837e2d88e4a9598456206a97607e844e26841fb3d081f9113e90e4ed437f090857e01182b600f8c4e66b42b73b2803f0908dfea30855a00f424304a82427cc855a04a8046044837e2e98416090841a30f8c521fe82b615e8ebe1da81560a5821288a855e4ed42b70118ebe2434243156812a0df8ba61058412090811201181263488e2634f850213f84f6a5d844e16f82b68db865e96da8d6183844a2688d6e927a68e26f444f0118bce2398afe113a6f50adc55a04a8112090837e2e98e2634f850213fa9761d8a49e0ad437f3b2855a04a8baa0118c521068c0a09084120df914e31887620609f320558c9618b437f453812a348a8ba4ed82628a49f322ab4243011812a1568e3638b8c523498c0a0908baa13f8502a30a8ba86c82b5090c55a38b812a38d8baa13f85021048c5213d8d26709a8c20498242195837ea2ba5b50dfc65638d8d222da84b699686727cca9d9044c04604a855a348914e044866238d8e2e3188c522ea972a3499c1e10484fe30289c201d860e8cd837e045882e94b865e168875d198c12a453811219886764d98eca1568d222ea972a1048aad19dc66204a914e044855a2e9841201d860e19d8c62) (ReplayFast.packedGroup 6 0x3f4a3cd086c03695d8a228ee80fa3e5857a232878a7b2411b11f86f211f88ee30992aa053823a992821a147851a088818226a89a629a8e9604642234aa8b760758c8a323843205588ee95d83e624aa8f2191421b2dd847e055814e4aa88ee3238c260cc8222086423b2dd847e055814e08e88ee3238c2627184be2e1900e26a804e978a3f64e3423b092854608e424b1bc847d08ec36611f88ee3238c262dd92aa0538156075821a088851a08e866a978a2828c1870a2118a7a2258646058423b0d98b5e2d38f3a31c8e96210995aa2f9905088cb6e2d78b4e2dd8c5a3228c8e0d186ca22589c68a18ad2a118aea3e5859a195421b0758156147852260e834618f804e0f9805b0418059014c0523a89cbe3519a55085c26e0de4213a2c849e14c41eb71582b5022c08a01241e3298a23a285413b013821104cc13a04c405f01782c906fc87e0ad41b326582b5001c06a086844a15a804a02281b20e584aa11983220298be231f8b420b9a41a092858e3fe90063ea8fba9758006183a47e20580e906cc21a15a804a36a81b612c408b24687e636a87ad01ac08a387821a3e4806a06c81e206d844a0c541b301a808a3878e060128dee35da82e06c881606d81bd01ac08a3878e060128dee35d839612a84661f9806aa0b8322129856d01ace1e2398069078c08a23989960ad890e37b88fa12586162298e060128e1e35d83fa124823a15b8b9e25b41bf0e583b612c83162e3821506cc2b63f589a224388fa2408c7a18581b20e58316125a6be417900906cc30a27d84a60c8408b07a808a06c808e04b822215a82d22f58e2a06f8fd68dca4de29788828758a4a201826607fa8ea0788b663929c1d06fc56a0128d76229844a08e81be12a846610b849a0c841bf06f83e215c8f120cf423b0e583b612c8f120c5422307a821b0fa803107acdf238281ea266a16a08641eb012822220581ea01281ba35d83e223385722e3823a5fa90fa0cf8fe210f923e30c4223183821b088856202287e20949156086425302282221f885623cd855a37c8442221835a0f688de4a142230238089086c3ce0d682e107ac3b612c87da08e90f614284420c5412315485a9016c046053808601581da28589fe066805a0c1a7fe4e3812216181ea0679a9e6af82de173946507ac1226dd9b8a1739399048c1b606a854e6889a0e17385a9016c19a11fa166072938e01681b606a854e6829a0e17185a9016ce0207a819e6a79aae6a2868e1718072048805907adb761719399063c9f225341175308f95027cbe20dda49901bce8e3e5406728a822e8ae403318381160138032019809e03b806e066a36e24180765488e120e4818e29e80f222581ea09482960c041eb08684bd063ce12066a6c60b0406f045806602780ee073804e00c818e54881ee07aa75e06585ae07c806e384898a8dc82b6039890e0e5838212c41ef086822212f41eb019809e03b811607a97063c841eb04b804e07d89be398870aa2981f1063c12e019809e03b81168a9821e098818e992a65605e84fa12f847e1868161063c11604b806602780ee013803206381f238481ea17c81ee26881568cb862d07ac032027811601980ee06381f238481ce06d86ba12a81ee0ada3b207a41ef2c38a7a914a36a2a341af26f9001027c1160138032387855a37c8e161178156053809e06b92de09881ee9a080b2a448a7a60b91862a8a14e2d6830107bd2de0228f368538a7a9148b5a09aa1d506bd5229d785ae0ac409f00c845e3858e1e045804e8db952209f809e0f681ae0bc409f0538156045809e02d821a0ff409f045804e8db952200c845e38581ee02e809d07bc116053804626f991d045c032055814e07b81160a7a16a4ed41ef00c825e07b8e16117848d09fc1ba0f783a615c425fa5d93e107bc1ee07cc39a27a41ef384a9760ea93e101ac39626081ba10b899638482b620884a900cc046019804a07c803209781ee0d0854e01a84762ff860e0d0827e4ef8cb64ea427f053815608c98da27f425f0d093ea32d860e4f5403307c93e207c93b607b806601280269ea806a11d8bfe097a5e60d5801e00c8451097d3b61c1a11a0e341f307b8066012804e0098a7e893a366548959201a86c63ae9f321ab41ef07b827e013825e07c85763db9522011809e053807602e805626f821a5c141f307b827e013825e0bb95229ea81f10bbc27e011a36e063c21e04b870a02c818d07bc27e013a7aa39c82d209f807607b810e1aa82d2054a82e84b8896013814e12f89be0588ff69b9861a2ef859e3e5860a57d41ef01380f207b845e26c88ca10b427f097985a8a0827e02e809e11783920b0c2ee0b0439312a81aa0e442ef0eb838a11942c311e82ee0e083bd097c25e0b08115097c0760118ec23ae825e03c88967cc804e0c082962cc9002564430303f814e26f425f3ad8eba3b08046013807617683029a0a3c227f972a5648f960978be681e872e199450f89888869a2447730e8476174438f066a296)))) (q (q (q (ReplayFast.packedGroup 6 0x13938d08fc23e0748a4228d82da3718286021829604d84322bd822e0158ca2156844a033852634ea70696d823a348423f08f860e052423f07482da08f8bae873855a34f852603384bd08fd28e03e8a4a250894e9d88df63778dc604e832208f9ac21de9b19181cb96166c6061664573004857236488cd186ceae04246170e683fa14246131b89465182c4a226a8009181c8c61a2868677f46030118a1603d83f1078c04626e8e8e07845cf6f09bba35e9bbd12ac4aa7b585ce795448b281848a71a85f675145ff317894117cdcb60bd45ef10482f517ac2f218843430d082b5097c0fa00981be25d89ae09745db0a68e2600945d71be868a2f682f5174c8f611f45c70d1893a0ad45c3139879d147c08e147831e2d681cd16bcaea1bf8b1d01dc0760898105169c6e20bd459f1ef8e2a009459b0da82f5165ca160bf458f3a5a23a03545830e680250b2caa20b2456f3a98b0a35f451f02084750bdc51e01382f5153c0ba043453324ea83a2944453009839a114451f0bd84b6528944e0bda86e1ba851e1839491147d4a62b78cb60c98742459946e58e9216509a64a4e844673e48021049c12600943c334f80250c6c60e0c742f74c5851e0c696720f098125f4866e3a3949a29f8cce17a84662cf95caa20a36e8a9821e40b86c62a08e6a0bd862605c8811119c31a59c949a4c5875d0f0d5ca89f851d0c6d49a151836614795ca8db83c2a20995e604978e0c6812615d846633397d1114c3fa1da8451147d49a61b95ca8a992de1be98625f4902e07983d661a40af1da8949009c0ae009450f26e81e1142c3321da82b5129e32e2c8449f0ada68610f449b1e487322ca44973dd86fe8f242f70bd8809050c4fa05041630998161109c4261db43a70e99939124caf230643d73df8715057c15e0f5425b023825900ac02a32a410f205810d11ec8161f7447720587e10adc8820ad445321c82b510fc8760ad440f1f482b50ffc97a0ad43fb26282b50f9c8520ad43e321582b50f6c7ca0ad43cf21682b50edc83e0ad43af20e82b50eac8360ad439f31a82b50e6cc620ad43971f382b50e4c7d60ad438f31282b50e1c8620ad438321a82b50dbc84e0ad435b21782b503cc0f20ad435729782b50d1c8060ad434320082b50ccca760ad432303b81d50c5c0462de43131ba85a90c2e0521c9425f0979b350c1cf7a2fe83a60c442ab31782a90c0ca2e9dd42f331b82b50bbc5c20bb9a5a0e19cf50bbc36e17b42e726782b50b7c9920ad42cb2b280fd0b0e0da03f42af1c680490a7e0fa0338c190a2df6a3548d8636a9f6d09fc28a09f9bee177860509fc28a70c427b22b83767728d7a773426b238a811097e03a208a02d096c8e6853425328d8ac1093c24e722838673a424f0e78372765424b26182b508ec25a27486d61758611040c41a005407f0498c66156822636690863a5934e8fea51601f8102555860e9ab421b53e86e252641db5e98ca65ec41c307681c23b49ade91941f338081b606a9a09044c11206d819e6e2411368881aa6af403f03e85fe00f8111070ca62350413b06d819e6e3411b29f8a1e9cf89cd032c55a9ef405b29e82b5005cb5e2dd8b6e11f8b8230980160468c8a97884be2718c8e01680ca311813a2b48aea05381c24ed85a605841c30708b5e2dd8b6e11f8b823098016322a5e212f89c6323805a0328c4604e815610c85a610a41c32d78b762db847e2e08c26005811a322a5e212f89c6323805a0328c4604e8ad22ba8432055814e27fa9ea4ed413b2c38b022c292aa96ca56a03e8e5a1d58879005cb762d78b6e11f8c462e08b4e07082860a5813a00589c607c8b0e4524017086813a2dd8b5e2db847e31181560538b823238c2640386ca12889aa005421b11f8c8e322882e070413b2db80ca01681c29488b762d7847e31182860558b823228c8e309852222d84328a189c604e983a396840e65f41c32dd8b5e2db847e3118b823238c260708aea086983a396800a088c3ba06d9b81086c1c2055814e088824e08642232d78b762db847e2e08aea2aa81560538c462dc81860ab84a226a8506005421b0708aea4ed41f300d89c695d8b0645241c3055814e03f826609881c209393b5070c156032805a30981f21b281c214641f3032805a3098522070e86e1d5411b01da5e222540cb183873611f8c8a09e82922d38b5e2dd881a1a08c762db84822e081560328af22ba829660d80fa3e58cd219595f634585fe344840271781c206d901633d889e81497869508d1d032cb5e2dd8b6e2d3881a016a07a331405b2d78b4e016826e165405b1838c262dd814e05581d6032851e14883460cc863e12f88960f9816201640cb2dd847e0558c8a3238c262db80ca978a3061c2a56a22591028a1a59a2baa8461669591032c24a2d3847e055811a2db8b5e2dd8c5a3238c26992821a12f8fc21b280ca00598761288a6a143401707c847e3228c8e309800a06d998265f9ec677c9cba75e84320188372412850a7038016) (ReplayFast.packedGroup 6 0x15e404300088e60178042155809d010c05e00088e6028804202f802a06a839607084e602740a315680a1070c9ba03e89aa4928b062488d4a3558d5a1fe8f9616d859a3958e4a10c90c506ac0be00088e6017810a05d84e60538046023818312e952105de16611f410b922a21e028cdde11f405f02f80a2155855a01782ae548405f02880be155924a00a83aa23980a215689aa2538aca2a880be155805e09680d30b081a9017c0d214a802a00080a2156802602f855603e83e60f88b8a2f18bce5a4805e1e68f95017c05e7118f1a1079d566f59dde81a806217e9cd9034c02a0ea88e6028855a26a894e2b1802601080fa0f984d60348bc6045a01a80a8d7a80840d300a83aa23980a215689aa2538ac62a88302a3b8b0602f85560db825a4f8a646034832e2948e421fe40a3028800211f8bc604088e603e802a0f8a3d600d40a3000847e8598bc601088e602f802a0f983e202885060fa924a00088e600a836e0f8847e2f1a1660f9804202885060fa851602f817a54840a304b847e04080fa14698820318a168f585b67ac9c5a806a02a05d9d29010c0022398042028810211f8bc68f5800d028c0be01088e6155855a26a857a3d19521010c0022398182010809f042847d010c1820108002239848203e802a0f983e215684ea13789aa3568f967299a9a78f9b727598062028809d060c0421be80fa0608046239855a26a855602f86fa023952215682ae276418300088e600a83e6040847e148851a620814e2f1a1660318a168f59df67299e426ff9e3e05dc5f6929404301086fa1a282f62ca8a3a1d18bca00088e600a836e175826e0a48abe3c0817611f8522146a72a02386ca0778ced05dc6fa0a48ac62ca8bca23980be00a83aa155855a26a894e061818212f85923e38cc9010c6fa1a282f62ca8002239802a09b82923c0810a11f855a13a89aa108814e0e482ba02f86fa0109521042cbc610240432ca800200a83e60f885569e9a7820fa847e3018bc6023804102fc0fa00a83e60f880020d9810a3ce8306387857602f88e626a8d5a3e540bf00a83e60f880020428f3a0d980fa0c18e1e15d82b205d81c213384e202f82ca1a282f628e8cc50b2cfb268e8fb672841c300a83e60f8800204281760ea8f3a03e830638781c10abc1860a7c8e626a410b0a7800200a83e20ea83e603e810a13784da1568176070c60e26a82ca253410b0d9810905dc36600a83e60f88002070817615d805105dc1c205d802a0f983aa0a784da13784d6183a0da26a894e2b181163b2429f00a83e60f8823b0008051070c0fa00a83e60f88002070421304485fa16a41c31ec8e1e014417700a83e60f8800200b410b15d8e1e1ec40cb1b780c903dd9e665285fa16c40cb1b8966100ac00203d81322bc802a09b813a2f380fe601808e070810900ac21200a860e22480f6000808e053813a2d38b522d6857e11f8a9204a808e34f821660180ca2bc89ba0bd8b0635d80fe27981fe285a74216a817658286e6066861a24e42172b28266403421303d8e1e386813a2f38ec906ae6464f8413f2b3826e0989aa103dc02a18389ad00ac0f62f188e20c7847a296802903dc0f62f3813b023831903dc0f604cc08e048c60e11d40f71838046a1b8a5a58c80960c780f604887c6845802607f89ba0138b020008cf2053828612fa50619081c204e82f69d1a28604c813e155a35212c938d04fc2f6084875a08e8aee04f93be1098cb634197ed04ec80e085836a2b185c2253900e4aba239048ce1e94140f7a5da86e00088e60238476296831e2f3963203b814e28581fe601804e03da34e8d440f703b814e1f1864200980f68b3808a4ef86ea4e640f705380ee3388176044819a07c85fa0488585026c5720048dc236787ad00dc13a244400300d8bd6026860e0c7866a00086720b4814e1fc403784b8bd6026860e0c780020e7845e8dc83560b48036955851603183f100dc39e0d582d2145834603d82b5000c0360008f963a38b0a1a1860e8dc8bd6026831e0d58f0e0b481aa171851506ac0360008f963a38b0a1a1845e183a3722f5809a0c7835684b8f0e0b4a5560ea8a5214580ce0fc41a353e858606a81b63c69a19000c0361a18026117856a183829a068a48a00041a303e82ae19b83d1000c03603e8686009856a1838002068804a0a7866e955a041068cdaa36da03a6f4a5560689b41000c03603e8026117860e000866e7b2a55604e9ac100dc036453429f0a781a26d28dbe6ce429f6f58dbe6f240372f5809a183831e84b866a60da372009868689c824a0eaa556053845e15a83560b4851600d868e022860227e8eae0a783f1180e0da180811227f855216146031b286011a3e86e117a5720cd83f1161c5863c693bd001c0065d081991a1c09a183a31684b466f25c97e61ba98c1184c2f63d0861119ae12e0b4875e3bf46670fe8025191c73a0bd44b330880e66b384b21a39a9518fced20eb8a5118bc55a0094623183a14d112c60e8364323)) (q (ReplayFast.packedGroup 6 0x802e00a83e60f8800201480061358002136802a0f983e201a863220c406b000802a0f983e21d9848d017c02a00d836e8f2403f00a80360b78bc60018002859845611ba506005a3d5001c02a0db80362ba814e00e824a0b982de2c083e20008006017846e00f405f09ba7ee859403f2f182f69d4817626e914a098819606686e24ef400700a836e00d8aea88a814e0b9802609282de2c083e60f8800200f8a32001805e1e08289017cc4235a869e09b8f4a8a18259001c2c6001808900fc03a2e4803d010c6e2157403f00a80360b985760db814e00e802609282de0f983aa0f8800200f93aa010a0c206585524eb93969ad8d0a42f9bce6879b5e1e590260e9876602984c1010caea88a814e0098b026288d6a8b78d8a0a3811e1d88f523d282f62948ad207581fa0308aed00fc722025804627f865a0fb403b013803702f803600e93e24b7952100ec14e00d8af200a83da103839626e803a01083e60ea83e20db80020fb83f682d844215889aa2c1803e0178b5e450a0ce03186ca226818a0d8822a0279711017c0362bc802a0e583e60db865e32f403f2c189ba03e8aca09b82660a1826222582f61b290c60bf858e87f818e1d38f96181403701a805e00d860e8cc803a010802a0f8895200087b653195f64ef8ad600f804a22f909e40a806e2779d5217d945d01bd3be399959100fccb600983fa38781960668f1a04440370968b528cc800200d83520a5803e19540378cc803501ac25a2d6814e023802a0f88e2100dc04201a803615d805e00a83e60f8800201b814e06280c60fb406f01a829e010806a00d8576017803a00a83aa0f8836e0ff806e0bd808e096814e1108b5a034874e1d680d615b40d300980fa1818aee3e58e8e17a80cb53180c332d93bd01bc04201a803609b802a0ea825a110837a0da8ac693a893100dc06a017803a010802a0f983e20db8002239847e26a808e096814e2d3843a00d8b06009892e062897e0a6806e88e40372c180ee03e803606681123e58a0e3a3879e0c0811a068406b017804202f802a0f880020fe825a0658bce01a80c207c406b030806a06640c3158952101acd76084405f00e804202f802a0f983e2000805e0968b4e2d48b5a2e28bce0e4806a0308d2203e9cc20698e1e06d84a9030c0c2122a742371872a81e40c303e80ca35d82ea3fa905a030890a9c3a0566d086ee5c086828178df62a440cb75280c3387847e0288136162406b000802a0f883e602f804200e805e0968bce0e480c22e28b5a2d38b4a0fe81b235d8b0e05388a206480c6032847e2a4868209180a21af873a172843235c85da01a8c3643e8fe241580d206981b69159931034c2ea30086ed032c02a0db83e202f805e096839205385620c593e1030cb5a3f940a311f86b62a4405f017860e26a405f096826200a8b5a0e4805e28d89c60aa405f017802a0e48bce2d683e2098803a01083e60ea836e00080a2030a2ce05389163d782b9030c00200a836e0f883aa0f9804200e805e2f383920288b5a098a59e2fb40a32d68b5203e892e3178172176891615d809e195803e81e9cc1027c3ee194864a371a1c1017c02a01083aa0db825a2d68392017814e01b8915017cb5a2718aba31782521e7894d00ec02a00e83fa2c188e22f1808e096983626e84ae0178bc6023983611b802a02f83e60f8800233182f60fd80ca00c405f859846e00a840e26e803a0fe80262c188e22f180be03e83e60f880021158af2017810a02786ca0999149027c55277d9eda6b09cc67609ee61aca45500ec04200a83e20ea8bc623889aa3838e06023826a01781962c386f204b819200e80c2335405f03e8035010c002034808e00a83e6010805e0f884f20fa84fa0b680be14f9521017c002034802a0f883e60fd80d223980fa00a83e203d89aa027804203488e603d89aa017802a02f8412023826a0bd83e60f885da02884ee08f40a301080be02380a103dc0d2017802a02f8042104808e09a82f60f983fa00980f6032808903dc0be010808e10582da13f8181034c05e00a80d20e48259034c0be155804213384ca028c4160b68181017c042110802a0f980020f880be0108416104840e0f6805e0b680a226a80f60858af20fa80d103dc02a0f680a226a80020f883e602f8042104805e03e83aa13c84ee2538ac60458035028c02a0f6840e0e5804202f83e60ea83e20db80020fe8412017814a15689ba104841610682da02881aa13c84fa0fa81c21fe8c0a24580f506ac0a2115814a104841610682da07787fa06a8c0a30441ab0b681a9077c55a17682f60b681de13b84ba03da78216540f726e8c0a3dc88da0bf8e7634880f610c41df1568241028c55a11585da10482f607780a213b82430fa823f0328069077cab2105841a0b684f20778242393850d077c7fa070ce9230440a3156841210682da14980a21fe81ab0d38515028cab20908e4e395823e24d405f03e84d213d85020fa805e027cdee00d405f0bd89aa35680ca) (ReplayFast.packedGroup 6 0x35d87c5009c616009414b35d89a9051cd76097407f01f802504ec7fe0bd413712682f504cd3060bd412f1a08219008c022009411f1d482f5046cd760f2411735d881d044c68214d410f35d869d042c15e0bd410733182f503fcd7615d40f735da7ed03ccd7645240ef49682f5039cd7687c40d7a5682f5034cd769c440cf35d88d1032cd769bb40c71a0a745030cd7683a40bf19f82f502ec68244740b735d8d6902bcd76359409f35d8d5d024cd763e540771cc82f5019c72a0bd40572c2a63500fc74a08c403b582804e4ef40371ba98f500ac2a20af8dc20b8400b001802a156802600d897625c800a138803a18384a21da893e11b8ac66308b3a1e385a500ec03a00a855a009803625d838600284ce138878e0bd811603e800e06e9a9a1a29b1900ec02a156802600d89760eb80062b18a8900dc03600a800a13384e21568026001867e0bd803a2f18bba00f403b00d800a00e8b0a05381e2183886500ec02a00284e21e994c100dc0fa00b802a1568f9500bc02a00284ce138802e001800274f82e2774a0468039e3a81f90163e9a2127d9400b00b802a15680360028066015803a03e80060008f9601b8bba04e838501bdd3e774837680e403b00a803600e8556548405700a803600e85565488056019800600e802a00d800a155a3520e1802e1568026000846e183827a032a031015c00a015860e1474057002835a0ed80f2011814e19f808e1458152015856e853a4aa058403b00a8556023800a83b80b60878105002c02e001800200e8066002806e0679b666d69bc26ef9b6e0dc815901bc44200a406700d802a1568026001897625c896602b805f18398a500ec46e00a4037001809200a85560c8803600b808e00a855a0098556001800200e8a6e093800a017806601b86760e88376765406f74b9c8a0e29ce9019c3869518eb61dd810d017d15674f9dd28118b1a95183762fda3aa80c403b3dda8c100dc02a156803500bc02a1368006156802600b897602b870200dc02625d800616b402f00a84c613582d6023855a0098556001846e00ba42602e854e01683860ed803e0bd87460da8a021788abe00da5da01da21500de4260b581ee0cb402f00a846e13184d61568026155800600b82f600f8bba2ff86a6001802a156802613584c611b802e0bd803e0f382d600d803a23594c100fcb3a800868a78c9e2e35e9e3500ec006023802a15684d6131802e0bd803e3e580fa1fb800d00dc332017402f183802a001800a00d84d60b5808e00ea14e0d5805e00b403b00a84da001846e15680262ee83ba173403700a84d6136855a009855614b8006039860e04e81321e3867e2f38ac69918946a2693d64f6a1864fa402b023806600d8002284800201980363bb8006019859e02f802a19880360d9800204082d602e803a2d8834a027a77211585d233a862a12f403b001802a00d836619880be00081020b58c0a03080ba1fe835e2708a5201b803a08b40c32928a2e14c40bf019823a00d409f00089c626e884a05d406f001802a853831e0d5800204082d61fe89c201980360d98a422928a4e0339f1601d82b5019c60e023800600a866200d8002040a536853831e26e838e01b82d630287fa39d82d60d9800263f863e053806501bc08e001802a0c7839a85389ba94d866201b80fa00d800264082823ad8eba0119e6a18f925e0748fc2128406f023800600a806e2b9831d01bc00600a806e221a14d01bc3ae29b8002040800600a80360d980463028b020e387fa2708a5211980260e1a86e17484161048916019822e0bb9e6a1d5a5b63679aa900fcb1e23c8ae2853403700d806e146800600f8456167403f027806e620800600a8002040860e9bc813a023a3160e3803e0bf87f9027c03601b851a10598822cb406f001802a01b814e02f808e04e8356027a17a27f409f05e809d01bc06e02fc00600a808e188406f001802a01b860e04ea5360d5859e115a5e2027c046145406f00d806e027804e548409f00d938e01bcaf2001802a00081020fa806e11f85d204e83560e7971501bc00600a84fa183813a02b839e221860a128822100dc08e00d405f2ff834100fc2064e3403705380360b5800600a860e853803e28582060cd938d00fc00600a860e853813a0d582d600f8336124403f001802a183a14e00d888654840370b5800600a8002040826200fa2a600d86f618387fa2ff833a023813a041a14e0d5834100fc14e0b5850602389fd00ec41617440370b5814e0988dc6183808e43182ba392842900bc82a1e3402b2f18bba1674007000802a0db83e20ea83e600d82de0b9824a009803a001803e0178b1200b814e01b809e03b847e25f85be023841204a938e9e9a7820fa889612f84ee03f82a607490ba96d409f001855600d802e053803a4e387220958096051406f00b800600e806e155a3024e3406f000800600f806a014803600b803a00a83e60f880ee0fa82324e3406b13984fe11f405313788fd00bc02a0f983e2))) (q (q (ReplayFast.packedGroup 6 0x4c012010811f1ba89b5010c012090805e004819607682622c3813a1b8804208880ca305811e056833209e821a3be871d047c05e06581da044c46e10b4013017811e06581da0988b0e05c8aea1c8814e371815604481321b88042088846e30581160a880121ae8bee3d391025a78cdd044c05e055814e1c8804e06e81aa07481ae069811204d91ae00d9435044c05e06a81ae2baa4c60558722371814e07682621b88042032846e04481161ae969e2fb41af01781d2076817206e872237186fa08d804e2b79432992813651e86e21d041ab0178156053804e05c8ade06e81aa538888a081825a51190a204d917607841ab01391f61c881a600d94f1047c05e06581da05c81ba33f81f244d913a58e909a43281e204e81aa0138aea1c88136053a4c6371815602d892e1be8a860478f3e47d41ab01781720768cfe07c913a43281e204e8082017817206e82760ca81dd069c0661c841a30099001019c05e079820a019418fa11a04904ec646371813902be0ce02b4183056818105bc046073415f03f81da7b2412f0ad800606f4127054a4c5019c24a16b405f017806606340d7016824d019c05e013812d017c05e049805e06ca272001a86e05b914e29b814e06982321c886fa079806629c83d606a40672df8eae09b405f01381a205c80d60a086ea07d820206ba36e8a980261018252017814a01980ee0b8815e23a428301181ee647417705d819109eced23b28e8e02042777df878201241472898a460ad8006051412306e8565025c096048426f938a1de056835509adbc674f9e3a8809dd107ac15a07a421b2f081b5074c17207681d207ca1d208641eb05280061da81e9060c76a0524023060802100ac02a008426747f8021057c15e00840430108021097c60e9bc425b2308021056c60e0568021054c0221838151026c09a008414b008860e05242531838486008424f183849d051c60e0518021091c44e00842431688021046c11a008408b0228021004c0120084117008860e045420b0828021043c10e00841cf18381cd08fc7f6008423b0c9802103fc0fe0084237372802103dc02218380f508bd7a2008422b3c78021089c60e8ea422311a802103cc02218380f1086d21600840e718380e600840d3008860e03440cf0338021032c60e0328021084c28a00842077fe8021030c0c200841ff183a47107edd7e00841f38ad8021078e63200841df008860e95e40b702d8021076c55200841d71528021074cd0600841c332c802106eccb600841b7183a1b600841b318394c506bc60e57941ab1839455069c60e47241a31839339067c95a008419b25a8021065c97200840af02b8021027c09e008417f25d802105ccf86008416f18394d104bc60e533412718393a903bcd0a00840d718397e502acdce00840931508021020c092008407f3748021019c60e5e6403707f8641009c21e09d84a5008c4b6008802604994fd009c60e12d8022009947e53194fa2b78a96462909a06a803645c94d6397888a25785aa4c994e62bc8a628d0403718384b600894c653e802651f80360698ade06a9172397a62e539932616a4037066802212d94fa009947e2a5919641a870e50e853aa5885a9009c07e098a94e18384b6008803653994fa01f812653f8ee208d8e9653191d62c3819a1be873e019943a04b8cc253580aa1da833200981961998a5202089c62ae85fd02ac19a0c385a900dc02212d807e08d8e9647587e9008c60e01f85aa0118a7e04984b68a986fa4b7a36e066802200d80d663893325a280aa3b88a8240089be079817205b81da33098c9035c07e008803616a804629f84b68a986fa8dba36640081e608081f60f58c5e101818e32b969263489d61894037183804629f81268db81664b7821e12d98c663996962a086c640089be036862605c8956635402301f85aa29f812612da2a61be92de087819a0d9854619e8022035803663d98e61e89066432927201987869ac83bd035c07e00885aa01184b68a986fa4b7a36e06680ee05f819e32b983e3fd80d63f381f63bc8c5e33098d1067c4b64b7a2a61be85aa05f867a151a36e059826206686ea1e8906241990aa58e90ca8af8f2e3a08a0a60ca79e3fd8fce63281f6187417f18398c24cc98265c683d503bc07e00885aa4b784b605f819e06340230d985aa00880ee1b78031067c07e16a804629f84b64b7a36e066817e32b86a2634a32e05c81ad05fc4364c997a501fc5aa068807e397a64612d95f6399960901fc60e01181a212d812605f960a579960e1ba8ade303917a434819e18b807e2e89521067c60e12d8126583960a3b895e6066a08e55c8cc257b81ce0679c3a57d417f04984b6183960a579960e05f95b5067ca7e199819d06ac4b60c494f9069c4b60f08009068c4b64ed419f089876a2c18582065850a3a59ade24d8c1d066c4b603e41970cc8451063c60e630418b007a755060cf56024417b0bc81770d181bd058c682184415f35d87a9056cd7626b4153) (ReplayFast.packedGroup 6 0x7289c6059892603d81c605080de038801a3eb90163fba562007845e260801277b401f72786da004c16296e400b1c480a20018722021814e00d40071c48015000c0460048002002804e00e80a20014013000800a00a82621c8813600485ae0538dc601e81160e08bee1d2851202c802615a801e02240071c8814ea448825000c00a0138002010800200b800a07686fe013803a01580a200a816a03b872204485ae0538826305800605d402f1258009000c0020118013002804e095814e05580a23384003000800a1bf8116040814e004812e039847e055812a00ac04a002401300080120d1800a0098136011402700e800a2c08aea040811612f81fe055814e03181b611f812a01140130458012002400300286fe2baa22a117800a00e800200c845e007c00a01380461dc816201d4003a1b80020b486fe2ba8b020be8bea0bc817a04b889628b856a030808a1e08211004c03e011400b04c845e26d800a00e814a09480120078eba18d827e00986de02e83de0ec85ba1b04027002808204c80be009401f00e814a094801d004c03a0528252004801f179801e0ec803a052825217e9f61007c03a094814a1799ce9004c44a09f400b00e814a04c825203e82e21179d3e004800a17ea54a812844a719400b007801203e813200e814a117825200a835600b8052002806a1df4053774a04274f80fe0d9a50e3fb8fba01482660e19b3601880a603a405303f836611080b60b89d3e810a50e3fa905a02799f267e826a1fb814e0648f5e88e402f00483960d58af200780fa04c803a052845e09499f267e865a6f1802e03f811a04883c609982620d080ad00bc052002402b05280fa00a8156097862209984de043402b05280fa11081560978622099806e04384ea09a401f004803a05280fa09481321179d3e67c99fa11180ce2f181de06d802e8118b7632280fe0478c560d98f6204f80f28a19836089802a007818a051a97a09a401304c846e004402b03282e217e818d004c03a05280fa09481321179d3e80b80720b899f667b852e8108106026844200a9e3a1c98fde3faa13639b905a0278ada1fb86961a48fa23ef913602a80da00481c6a4e9dd102ac52e6cd8636305a24a02a9dd20dc8e3d04cc03a09480fa076814a10b9eca1d9800e00580827a886461b78639012c04e012400f0039609048c00e2fc411f003822d017e46e017411307e805d042c7ba017410722a805d03dc88e01740d72b5805d034c00e47940a300391e9027c00e1bb409b22c805d023c1c2017407f22e805d019c00e47b405b00394ed015c00e537404b00393bd010c00e510403b003803a008824a0cc81a2005402703f86260054023008800e00e805e010876a016804a10f862601380fa0658b06009a36e8a9821e2ad81862a78aa20578a526fd8081012c00e010876a05b8efe023a16603586221898b4e2d6803a009a36e8a9818609c80fe0284043010802218e804e56440470038039010c00e017802201380fa06581da00a808201080461b7800211785f294ba9c27ad4047117842d010c05e00881da065804e03e802a29f80820118042193814e07b805620389be09f4043017800e01381da06580fa00a80821b785f200e402b0b89eca1179d3e1779f65008e272005c00e53e401313583c603f400f017800e01380160748012a1b93c1005c05e065805e00581ba01f8049005c01689c800d005c02200a800601085ee15a846e005821a019807f1ba800e01380124e640670038aea1bf846e15aa22a01381da0048032116898211c83661f08e664e64043017800e013824a0048ade078917a429825a22293ad00ac152017802200a8006076804201f87ba01986e211b8981019c05e008802a0038006010807e06e80660038aea041407f003804e00493b1010c14e0038aea2c08a5a97f820e011821603d402b00180d2003801233f81de3218bc2877804200a807e580805e05c81da07c913a432913658ea8321d9823901fcd5a05440430178cfe003817209281da07c809e02f913a43281e100ac05e33f817206e87ba07681f244e909a22f4023003804e0049395003c05e05c81ba047804a0038042008802a3058bb203981de31d8c92323809a04282e210b822201f833e0ec8eba118840244e85e60f790160c28121042c05e06782465e7409b01781ba047804a00a80e63248bb20778022010800e065864e1a6842e04688dd008c00e047817214b8022010800e047837e0178092075819a0bc9649010c05e06e811e012804214b802a04c80e500ac04214b8172003811e008c09a00a80221dc4043017800e06e811e0128196044400f01781ba047804a254804207781da003813a3058222042824104ec05e06e811e012804206d8c8e0778182052894e059815a0cc81da25481ea09e80da39782ce08a400f017801206e811e012804206d8c8e0778182052894e003a75e07a400f047815a0bc8032003413315a8101010c05e06e811e0128bb22f0815a0cc8279)) (ReplayFast.packedGroup 2 0x118006002804e2ba800293181520288cb9001c00a0138006010400b0058712003400701180020018aea04980461c480a2034806600187220218dc60798aea0988b0e024800205f8022002809601680d60698a56042805e02390ce05390923f290a21908bee08f807e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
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
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  intro h8 h16 h22 h32 h70 h78 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u32 (R u16 (R u8 (zu 15 0 [14,7,31] (by decide)) 8) 16) 32)
  have u12 := (R u32 (R u16 (R u8 (zu 15 0 [11,7,31] (by decide)) 8) 16) 32)
  have u48 := (R u32 (R u16 (R u8 (zu 15 0 [7,31,47] (by decide)) 8) 16) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30250 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u12 12) u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u90 90) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 51 3 (by decide)),Z187,Z187⟩,⟨Z1190,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u12 12) u126 126),Z1190,Z1190⟩,⟨Z1996,(zp false [3,18] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2795,(zp false [17,29,30] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [14,25] [16] 1 0 (by decide)) u15 15) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1327,(R (zp true [14,41,62] [] 0 0 (by decide)) u15 15),Z1327,Z1327⟩,⟨bk43.2.1.1.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2879,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R Z930 u90 90),(zp true [26,55] [16] 1 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u32 Z1574 32),(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨bk109.2.2.1.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 2 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u70 Z1124 70),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1869,(R (zp true [26,47,62] [] 0 0 (by decide)) u48 48),Z1869,Z1869⟩,⟨Z2660,(zp false [9,29,39] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 9 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u8 Z1211 8),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u15 15) u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2044,(zp false [17,29] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2827,(zp false [17,51,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z593,(R (zp true [14,62] [16] 1 0 (by decide)) u15 15),Z593,Z593⟩,⟨Z1398,(R (zp true [19,21,62] [] 0 0 (by decide)) u22 22),Z1398,Z1398⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z971,(zp true [37,62] [16] 1 0 (by decide)),Z971,Z971⟩,⟨Z1616,(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),Z1616,Z1616⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3236,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1148,(R (zp true [11,26,55] [] 0 0 (by decide)) u12 12),Z1148,Z1148⟩,⟨Z1888,(zp true [35,37,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z345,(zb 62 0 (by decide)),Z345,Z345⟩,⟨Z1258,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u15 15) u90 90),Z1258,Z1258⟩,⟨Z2078,(zp false [23,39] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2843,(zp false [18,23,63] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [21,61] [32] 0 0 (by decide)) u22 22) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1466,(zp true [19,37,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2999,(zp false [23,29,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z996,(zp true [55,62] [16] 1 0 (by decide)),Z996,Z996⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk113.1.1.1.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u32 Z3273 32),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1173,(R (zp true [11,37,41] [] 0 0 (by decide)) u12 12),Z1173,Z1173⟩,⟨(R Z1967 u6 6),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2757 u22 22),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [11,28] [16] 1 0 (by decide)) u12 12),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1311,(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),Z1311,Z1311⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2859,(zp false [18,30,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1513,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u126 126),Z1513,Z1513⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 Z3095 124),(zp false [23,39,53] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1019,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u15 15),Z1019,Z1019⟩,⟨Z1755,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u90 90),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3393,(zp false [29,39,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1070,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u12 12) u22 22),Z1070,Z1070⟩,⟨Z1833,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z1833,Z1833⟩,⟨Z2626,(zp false [9,23,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z191,(zb 53 1 (by decide)),Z191,Z191⟩,⟨Z1194,(R (zp true [14,19,26] [] 0 0 (by decide)) u15 15),Z1194,Z1194⟩,⟨Z2020,(zp false [3,29] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2808,(zp false [17,29,53] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [14,28] [16] 1 0 (by decide)) u15 15),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u15 15) u126 126),Z1362,Z1362⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2883,(zp false [20,29,51] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R Z934 u90 90),(zp true [26,62] [32] 0 1 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u32 Z1581 32),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u22 22) u126 126),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2475,(zp false [3,30,39] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3171,(zp false [24,29,54] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1130,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u12 12) u90 90),Z1130,Z1130⟩,⟨Z1875,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R u124 Z2665 124),(zp false [9,29,63] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 57 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u32 (R u8 Z1221 8) 32),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u15 15) u22 22),(R u32 (R u8 Z1221 8) 32),(R u32 (R u8 Z1221 8) 32)⟩,⟨Z2049,(zp false [17,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2831,(zp false [17,53,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [21,25] [16] 1 0 (by decide)) u22 22) u90 90),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1404,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2241 107),(zp false [3,17,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,24,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z983,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z983,Z983⟩,⟨(R Z1620 u96 96),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u22 22) u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3242,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1154,(R (zp true [11,28,37] [] 0 0 (by decide)) u12 12),Z1154,Z1154⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u48 48),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 62 3 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1292,(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u15 15) u48 48) u90 90),Z1292,Z1292⟩,⟨Z2086,(zp false [23,54] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2847,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [22,37] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1474,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1474,Z1474⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z1000,(R (R (R (zp true [11,14,21] [] 0 0 (by decide)) u12 12) u15 15) u22 22),Z1000,Z1000⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp true [22,35,47] [] 0 0 (by decide)) u48 48),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u124 Z3307 124),(zp false [29,30,53] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1178,(R (zp true [11,37,62] [] 0 0 (by decide)) u12 12),Z1178,Z1178⟩,⟨Z1975,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1975,Z1975⟩,⟨Z2764,(zp false [17,24,30] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,38] [32] 0 1 (by decide)) u12 12),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1315,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u15 15) u126 126),Z1315,Z1315⟩,⟨Z2176,(zp false [29,63] [40] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2866,(zp false [18,39,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1517,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u22 22) u90 90),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(zp false [3,24,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(zp false [23,51,54] [] 0 0 (by decide)),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z1027,(R (zp true [11,19,35] [] 0 0 (by decide)) u12 12),Z1027,Z1027⟩,⟨Z1772,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u90 90),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,51,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3412,(zp false [29,51,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 22 3 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1077,(R (zp true [11,22,26] [] 0 0 (by decide)) u12 12),Z1077,Z1077⟩,⟨Z1853,(zp true [26,37,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2647,(zp false [9,24,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1198,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u15 15) u48 48),Z1198,Z1198⟩,⟨Z2025,(zp false [3,51] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2816,(zp false [17,30,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,38] [32] 0 1 (by decide)) u15 15),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2887,(zp false [20,29,63] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z958,(zp true [28,62] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1590,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Z1590,Z1590⟩,⟨(R Z2484 u80 80),(zp false [3,33,63] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3181,(zp false [24,30,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 0 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1134,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u12 12) u90 90),Z1134,Z1134⟩,⟨Z1879,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z1879,Z1879⟩,⟨(R u124 Z2671 124),(zp false [9,39,57] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(m.conC 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1240,(R (zp true [14,22,26] [] 0 0 (by decide)) u15 15),Z1240,Z1240⟩,⟨(R u8 Z2056 8),(zp false [18,29] [46] 0 1 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2835,(zp false [18,20,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [21,41] [16] 1 0 (by decide)) u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,17,63] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z2952,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2952,Z2952⟩⟩,⟨⟨Z988,(zp true [41,62] [16] 1 0 (by decide)),Z988,Z988⟩,⟨Z1624,(R (zp true [21,41,62] [] 0 0 (by decide)) u22 22),Z1624,Z1624⟩,⟨bk113.1.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3258,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 37 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1160,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u12 12) u126 126),Z1160,Z1160⟩,⟨Z1939,(zp true [37,38,41] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z359 8),(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u15 15),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1301 u90 90),(R (zp true [14,26,28] [] 0 0 (by decide)) u15 15),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2097 u72 72),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2851,(zp false [18,29,30] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z764,(zp true [22,55] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1488,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1488,Z1488⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,30,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z1004,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u15 15),Z1004,Z1004⟩,⟨(R u32 Z1647 32),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3321,(zp false [29,33,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 44 2 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1182,(R (zp true [11,38,62] [] 0 0 (by decide)) u12 12),Z1182,Z1182⟩,⟨Z1981,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1981,Z1981⟩,⟨Z2776,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z455,(R (zp true [11,55] [32] 0 1 (by decide)) u12 12),Z455,Z455⟩,⟨Z1319,(R (zp true [14,37,41] [] 0 0 (by decide)) u15 15),Z1319,Z1319⟩,⟨Z2195,(zp false [30,51] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2870,(zp false [20,23,24] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z883,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z883,Z883⟩,⟨(R u32 Z1523 32),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u48 48),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1779,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3489,(zp false [29,53,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1091,(R (zp true [11,22,38] [] 0 0 (by decide)) u12 12),Z1091,Z1091⟩,⟨Z1863,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 54 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u32 Z1206 32),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u15 15) u22 22),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2035,(zp false [17,23] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2820,(zp false [17,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,55] [16] 1 0 (by decide)) u15 15),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1382,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z1382,Z1382⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2891,(zp false [20,39,53] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z967,(zp true [37,41] [16] 1 0 (by decide)),Z967,Z967⟩,⟨Z1612,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1612,Z1612⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3220,(zp false [24,57,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u70 Z1138 70),(R (zp true [11,26,35] [] 0 0 (by decide)) u12 12),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1884,(zp true [28,55,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2677,(zp false [9,57,63] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z341,(zb 61 2 (by decide)),Z341,Z341⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u15 15) u48 48),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u8 Z2065 8),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2839,(zp false [18,23,29] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [21,55] [16] 1 0 (by decide)) u22 22),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1415,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1415,Z1415⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z2972 u60 60),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z992,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u126 126),Z992,Z992⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u22 22) u126 126),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,20,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3263,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1164,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u48 48),Z1164,Z1164⟩,⟨Z1960,(zp true [37,41,55] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨Z2746,(zp false [17,23,29] [] 0 0 (by decide)),Z2746,Z2746⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [11,22] [32] 0 1 (by decide)) u12 12),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1306,(R (zp true [14,26,41] [] 0 0 (by decide)) u15 15),Z1306,Z1306⟩,⟨(R Z2101 u72 72),(zp false [29,30] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2855,(zp false [18,29,53] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1498,(R (zp true [21,22,38] [] 0 0 (by decide)) u22 22),Z1498,Z1498⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 Z3080 124),(zp false [23,30,63] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1008,(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u15 15),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,47,62] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.1,(zp false [6,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3328,(zp false [29,33,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z176,(zb 48 4 (by decide)),Z176,Z176⟩,⟨Z1186,(R (zp true [11,41,62] [] 0 0 (by decide)) u12 12),Z1186,Z1186⟩,⟨(R u70 Z1987 70),(R (zp true [47,55,62] [] 0 0 (by decide)) u48 48),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u126 126),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u126 126),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1323,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u15 15) u126 126),Z1323,Z1323⟩,⟨Z2203,(zp false [39,63] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2875,(zp false [20,23,39] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z907,(zp true [26,28] [16] 1 0 (by decide)),Z907,Z907⟩,⟨(R u78 Z1553 78),(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,29,33] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z1040 u92 92),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u12 12) u22 22),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1784,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u90 90),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3496,(zp false [30,33,39] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z188 u72 72),(zb 51 4 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1191,(R (zp true [11,55,62] [] 0 0 (by decide)) u12 12),Z1191,Z1191⟩,⟨Z2006,(zp false [3,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2796,(zp false [17,29,33] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [14,25] [32] 0 1 (by decide)) u15 15) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1330,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u15 15) u48 48),Z1330,Z1330⟩,⟨bk43.1.2.2.2.1.1,(zp false [53,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2880,(zp false [20,29,30] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R Z931 u90 90),(zp true [26,55] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u32 Z1576 32),(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨bk109.2.2.1.2.1,(zp false [24,29,33] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 27 0 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1125,(R (zp true [11,22,62] [] 0 0 (by decide)) u12 12),Z1125,Z1125⟩,⟨Z1870,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨Z2661,(zp false [9,29,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 55 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u32 (R u8 Z1218 8) 32),(R (R (zp true [14,21,38] [] 0 0 (by decide)) u15 15) u22 22),(R u32 (R u8 Z1218 8) 32),(R u32 (R u8 Z1218 8) 32)⟩,⟨Z2046,(zp false [17,30] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2828,(zp false [17,51,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z606,(R (zp true [14,62] [32] 0 1 (by decide)) u15 15),Z606,Z606⟩,⟨Z1399,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1399,Z1399⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z979,(zp true [37,62] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1617,(R (zp true [21,38,41] [] 0 0 (by decide)) u22 22),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(zp false [3,53,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3238,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 33 5 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1149,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u126 126),Z1149,Z1149⟩,⟨Z1889,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z1889,Z1889⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z346,(m.conC 6 (by decide)),Z346,Z346⟩,⟨Z1276,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u15 15) u90 90),Z1276,Z1276⟩,⟨Z2080,(zp false [23,51] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2844,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [21,61] [32] 0 1 (by decide)) u22 22) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1467,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1467,Z1467⟩,⟨bk45.2.1.1.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z997,(zp true [55,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R u32 Z1638 32),(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2521 113),(zp false [6,23,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3279 32),(zp false [29,30,33] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1175,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u48 48),Z1175,Z1175⟩,⟨(R Z1969 u6 6),(R (zp true [37,47,62] [] 0 0 (by decide)) u48 48),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2758 u22 22),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [11,35] [16] 1 0 (by decide)) u12 12),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1312,(R (zp true [14,28,41] [] 0 0 (by decide)) u15 15),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2860,(zp false [18,39,51] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1514,(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),Z1514,Z1514⟩,⟨bk109.1.2.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 Z3099 124),(zp false [23,39,54] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1021,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u12 12) u22 22),Z1021,Z1021⟩,⟨Z1756,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨bk113.1.2.2.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3394,(zp false [29,39,63] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 2 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1071,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u12 12) u22 22) u126 126),Z1071,Z1071⟩,⟨Z1837,(zp true [26,28,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2628,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u72 72),(zb 53 2 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1195,(R (zp true [14,19,28] [] 0 0 (by decide)) u15 15),Z1195,Z1195⟩,⟨Z2021,(zp false [3,30] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2809,(zp false [17,29,54] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z512,(R (zp true [14,28] [32] 0 1 (by decide)) u15 15),Z512,Z512⟩,⟨Z1365,(R (zp true [14,55,62] [] 0 0 (by decide)) u15 15),Z1365,Z1365⟩,⟨(R u43 Z2225 43),(zp false [3,6,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2884,(zp false [20,29,53] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨Z936,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),Z936,Z936⟩,⟨Z1583,(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),Z1583,Z1583⟩,⟨Z2478,(zp false [3,30,51] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3173,(zp false [24,29,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 29 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u70 Z1131 70),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u12 12) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1876,(zp true [28,37,41] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2666,(zp false [9,30,54] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 2 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1228,(R (R (R (zp true [14,21,61] [] 0 0 (by decide)) u15 15) u22 22) u126 126),Z1228,Z1228⟩,⟨Z2050,(zp false [17,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2832,(zp false [17,53,63] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,24,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z984,(zp true [38,62] [32] 0 1 (by decide)),Z984,Z984⟩,⟨(R Z1621 u96 96),(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3246,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1155,(R (zp true [11,28,38] [] 0 0 (by decide)) u12 12),Z1155,Z1155⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 62 5 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1293,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u15 15) u90 90),Z1293,Z1293⟩,⟨Z2087,(zp false [24,30] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2848,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [22,41] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1475,(R (zp true [19,47,62] [] 0 0 (by decide)) u48 48),Z1475,Z1475⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z1001,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u15 15),Z1001,Z1001⟩,⟨(R u32 Z1643 32),(zp true [22,37,41] [] 0 0 (by decide)),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R (R Z3314 u96 96) u126 126),(zp false [29,30,54] [] 0 0 (by decide)),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z139,(zb 42 0 (by decide)),Z139,Z139⟩,⟨Z1179,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u12 12) u48 48),Z1179,Z1179⟩,⟨(R u70 Z1976 70),(R (zp true [38,47,62] [] 0 0 (by decide)) u48 48),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2770,(zp false [17,24,54] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,47] [16] 1 0 (by decide)) u12 12) u48 48),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1316,(R (zp true [14,28,62] [] 0 0 (by decide)) u15 15),Z1316,Z1316⟩,⟨Z2177,(zp false [29,63] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2867,(zp false [18,51,54] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1518,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u48 48) u90 90),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 (R Z3103 u92 92) 124),(zp false [23,51,57] [] 0 0 (by decide)),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z1028,(R (zp true [11,19,37] [] 0 0 (by decide)) u12 12),Z1028,Z1028⟩,⟨Z1773,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1773,Z1773⟩,⟨bk113.1.2.1.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3413,(zp false [29,51,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 22 5 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1082,(R (zp true [11,22,28] [] 0 0 (by decide)) u12 12),Z1082,Z1082⟩,⟨Z1856,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z1856,Z1856⟩,⟨(R Z2649 u60 60),(zp false [9,24,63] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 54 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1199,(R (zp true [14,19,55] [] 0 0 (by decide)) u15 15),Z1199,Z1199⟩,⟨Z2026,(zp false [6,29] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2817,(zp false [17,30,57] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,41] [32] 0 1 (by decide)) u15 15),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1374,(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22),Z1374,Z1374⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2888,(zp false [20,30,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z959,(zp true [28,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1609,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u22 22) u126 126),Z1609,Z1609⟩,⟨(R Z2485 u80 80),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3182,(zp false [24,30,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u70 Z1135 70),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u90 90) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1880,(R (zp true [28,47,55] [] 0 0 (by decide)) u48 48),Z1880,Z1880⟩,⟨(R u124 Z2672 124),(zp false [9,39,63] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z300,(zb 61 0 (by decide)),Z300,Z300⟩,⟨(R (R Z1248 u72 72) u96 96),(R (zp true [14,22,28] [] 0 0 (by decide)) u15 15),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u8 Z2059 8),(zp false [18,30] [40] 1 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2836,(zp false [18,20,63] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1411 u92 92),(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2965,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z989,(zp true [41,62] [32] 0 1 (by decide)),Z989,Z989⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u48 48),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3260,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1161,(R (zp true [11,28,62] [] 0 0 (by decide)) u12 12),Z1161,Z1161⟩,⟨Z1943,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [11,21] [16] 1 0 (by decide)) u12 12) u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1302 u90 90),(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2098 u72 72),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(zp false [18,29,33] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z767,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z767,Z767⟩,⟨Z1489,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1489,Z1489⟩,⟨bk109.2.1.1.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,30,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z1005,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u15 15),Z1005,Z1005⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,41,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3322,(zp false [29,33,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(m.conC 4 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1183,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u48 48),Z1183,Z1183⟩,⟨(R u70 Z1982 70),(R (zp true [41,47,62] [] 0 0 (by decide)) u48 48),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2779,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R (zp true [11,61] [16] 0 0 (by decide)) u12 12) u126 126),Z459,Z459⟩,⟨Z1320,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u15 15) u48 48),Z1320,Z1320⟩,⟨Z2196,(zp false [30,57] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨Z2872,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z904 u22 22),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1526,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),Z1526,Z1526⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [23,54,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z1037 u92 92),(R (zp true [11,19,55] [] 0 0 (by decide)) u12 12),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1780,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u90 90),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3491,(zp false [29,54,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 3 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1093,(R (zp true [11,22,41] [] 0 0 (by decide)) u12 12),Z1093,Z1093⟩,⟨Z1864,(zp true [26,41,55] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 55 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u8 Z1207 8),(R (R (R (zp true [14,21,25] [] 0 0 (by decide)) u15 15) u22 22) u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2038,(zp false [17,23] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2821,(zp false [17,39,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,55] [32] 0 1 (by decide)) u15 15),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1383,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u48 48),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2892,(zp false [20,39,54] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z968,(zp true [37,41] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1613,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u48 48),Z1613,Z1613⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3232,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 33 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u70 Z1140 70),(R (zp true [11,26,37] [] 0 0 (by decide)) u12 12),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,(zp true [35,37,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2681,(zp false [17,18,20] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z342,(zb 61 3 (by decide)),Z342,Z342⟩,⟨(R (R Z1252 u72 72) u96 96),(R (zp true [14,22,55] [] 0 0 (by decide)) u15 15),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u8 Z2068 8),(zp false [23,29] [40] 1 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,(zp false [18,23,30] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1418 32),(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,18,30] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 Z2975 124),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z993,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u126 126),Z993,Z993⟩,⟨(R u32 Z1632 32),(R (zp true [21,55,62] [] 0 0 (by decide)) u22 22),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3264,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1165,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u12 12) u126 126),Z1165,Z1165⟩,⟨Z1964,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1964,Z1964⟩,⟨Z2748,(zp false [17,23,30] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (zp true [11,25] [16] 1 0 (by decide)) u12 12) u90 90),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1308,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u15 15) u48 48),Z1308,Z1308⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2856,(zp false [18,29,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1503,(R (zp true [21,22,41] [] 0 0 (by decide)) u22 22),Z1503,Z1503⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 Z3083 124),(zp false [23,33,39] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1009,(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u15 15) u48 48),Z1009,Z1009⟩,⟨Z1731,(zp true [22,55,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3337,(zp false [29,39,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z177,(zb 51 0 (by decide)),Z177,Z177⟩,⟨Z1187,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u12 12) u48 48),Z1187,Z1187⟩,⟨(R u70 Z1988 70),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u126 126),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [11,62] [16] 1 0 (by decide)) u12 12),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1324,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u15 15) u48 48),Z1324,Z1324⟩,⟨Z2204,(zp false [39,63] [46] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2876,(zp false [20,23,63] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z908 u22 22),(zp true [26,38] [32] 0 1 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u48 48),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,29,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z1041 u92 92),(R (R (R (zp true [11,21,25] [] 0 0 (by decide)) u12 12) u22 22) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3498,(zp false [30,33,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 5 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [11,21,41] [] 0 0 (by decide)) u12 12) u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z189 u72 72),(zb 51 5 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1192,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u126 126),Z1192,Z1192⟩,⟨Z2017,(zp false [3,23] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2797,(zp false [17,29,39] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z500,(R (zp true [14,26] [16] 1 0 (by decide)) u15 15),Z500,Z500⟩,⟨Z1360,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u15 15) u48 48) u126 126),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2881,(zp false [20,29,33] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z932,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z932,Z932⟩,⟨(R u32 Z1577 32),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u48 48),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,29,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3153 u126 126),(zp false [24,29,39] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 27 3 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u70 Z1127 70),(R (R (zp true [11,25,26] [] 0 0 (by decide)) u12 12) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1873,(zp true [26,55,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u124 Z2662 124),(zp false [9,29,53] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u32 Z1219 32),(R (R (zp true [14,21,41] [] 0 0 (by decide)) u15 15) u22 22),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2047,(zp false [17,30] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2829,(zp false [17,51,63] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1401,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z980,(zp true [38,41] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1618,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u48 48),Z1618,Z1618⟩,⟨bk113.1.1.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3239,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 35 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1151,(R (zp true [11,26,62] [] 0 0 (by decide)) u12 12),Z1151,Z1151⟩,⟨bk45.1.1.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z347 u72 72),(zb 62 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1278,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u15 15) u90 90),Z1278,Z1278⟩,⟨Z2081,(zp false [23,51] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2845,(zp false [18,24,63] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z703 78),(zp true [22,28] [16] 1 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1468,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1468,Z1468⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z998,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z998,Z998⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp true [22,26,55] [] 0 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨Z2522,(zp false [6,23,57] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨(R u124 Z3295 124),(zp false [29,30,39] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1176,(R (zp true [11,37,55] [] 0 0 (by decide)) u12 12),Z1176,Z1176⟩,⟨Z1970,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),Z1970,Z1970⟩,⟨(R Z2759 u22 22),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z406,(R (zp true [11,37] [16] 1 0 (by decide)) u12 12),Z406,Z406⟩,⟨Z1313,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u15 15) u48 48),Z1313,Z1313⟩,⟨Z2155,(zp false [29,53] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2864,(zp false [18,39,53] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1515,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u22 22) u90 90),Z1515,Z1515⟩,⟨bk109.1.2.1.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 (R Z3100 u92 92) 124),(zp false [23,39,63] [] 0 0 (by decide)),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z1022,(R (zp true [11,19,22] [] 0 0 (by decide)) u12 12),Z1022,Z1022⟩,⟨Z1768,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3395,(zp false [29,51,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 3 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1072,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u12 12) u22 22),Z1072,Z1072⟩,⟨Z1849,(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),Z1849,Z1849⟩,⟨Z2634,(zp false [9,24,29] [] 0 0 (by decide)),Z2634,Z2634⟩⟩,⟨⟨(R Z193 u72 72),(zb 53 4 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1196,(R (zp true [14,19,37] [] 0 0 (by decide)) u15 15),Z1196,Z1196⟩,⟨Z2022,(zp false [3,39] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2810,(zp false [17,29,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u15 15),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1368,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u15 15) u126 126),Z1368,Z1368⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,6,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2885,(zp false [20,29,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z941,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),Z941,Z941⟩,⟨Z1585,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z1585,Z1585⟩,⟨Z2482,(zp false [3,30,63] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3176,(zp false [24,29,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z35,(zb 29 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z35⟩,⟨Z1132,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u12 12) u90 90),Z1132,Z1132⟩,⟨Z1877,(R (zp true [28,37,47] [] 0 0 (by decide)) u48 48),Z1877,Z1877⟩,⟨(R u124 Z2668 124),(zp false [9,30,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1231,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u15 15) u22 22),Z1231,Z1231⟩,⟨Z2052,(zp false [18,23] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2833,(zp false [17,57,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [21,35] [16] 1 0 (by decide)) u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2942,(zp false [23,24,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z985,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),Z985,Z985⟩,⟨(R Z1622 u96 96),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u48 48),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3252,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1158,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u48 48),Z1158,Z1158⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [35,47,62] [] 0 0 (by decide)) u48 48),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [61] [16,32] 1 0 (by decide)) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1296,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u15 15) u90 90) u126 126),Z1296,Z1296⟩,⟨Z2089,(zp false [24,30] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2849,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1477,(zp true [19,55,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(zp false [3,20,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.2.1.1,(zp false [23,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z1002,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u15 15) u90 90),Z1002,Z1002⟩,⟨(R u32 (R u16 Z1644 16) 32),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨bk49.1.2.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3318,(zp false [29,30,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,(zb 42 2 (by decide)),Z141,Z141⟩,⟨Z1180,(R (zp true [11,38,55] [] 0 0 (by decide)) u12 12),Z1180,Z1180⟩,⟨(R u70 Z1979 70),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2772,(zp false [17,24,57] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u48 48),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1317,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u15 15) u48 48),Z1317,Z1317⟩,⟨Z2178,(zp false [29,63] [46] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2868,(zp false [18,51,63] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1519,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u22 22) u90 90) u126 126),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 (R Z3104 u92 92) 124),(zp false [23,51,63] [] 0 0 (by decide)),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z1031,(R (zp true [11,19,38] [] 0 0 (by decide)) u12 12),Z1031,Z1031⟩,⟨Z1774,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u90 90),Z1774,Z1774⟩,⟨Z2574,(zp false [9,17,23] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3417,(zp false [29,53,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 0 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1083,(R (zp true [11,22,35] [] 0 0 (by decide)) u12 12),Z1083,Z1083⟩,⟨Z1859,(zp true [26,37,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2650 u60 60),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 54 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1200,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u15 15) u126 126),Z1200,Z1200⟩,⟨Z2029,(zp false [6,29] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2818,(zp false [17,30,63] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [14,47] [16] 1 0 (by decide)) u15 15) u48 48),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1377,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z1377,Z1377⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2889,(zp false [20,30,63] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z960,(R (zp true [35,47] [16] 1 0 (by decide)) u48 48),Z960,Z960⟩,⟨Z1610,(R (zp true [21,35,62] [] 0 0 (by decide)) u22 22),Z1610,Z1610⟩,⟨(R Z2486 u80 80),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3184,(zp false [24,30,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 5 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1136,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u12 12) u90 90),Z1136,Z1136⟩,⟨Z1882,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1882,Z1882⟩,⟨Z2673,(zp false [9,51,57] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z310 8),(zb 61 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1249 u96 96),(R (zp true [14,22,35] [] 0 0 (by decide)) u15 15),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2061,(zp false [18,30] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2837,(zp false [18,23,24] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1412,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1412,Z1412⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z2968 u60 60),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z990,(R (zp true [47,55] [16] 1 0 (by decide)) u48 48),Z990,Z990⟩,⟨(R u32 Z1629 32),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u48 48) u126 126),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk113.1.1.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3261,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1162,(R (zp true [11,35,37] [] 0 0 (by decide)) u12 12),Z1162,Z1162⟩,⟨Z1949,(zp true [37,38,55] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2731,(zp false [17,23,24] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [11,21] [32] 0 1 (by decide)) u12 12) u22 22),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1304 u90 90),(R (zp true [14,26,37] [] 0 0 (by decide)) u15 15),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2099 u72 72),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(zp false [18,29,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1493,(R (zp true [21,22,35] [] 0 0 (by decide)) u22 22),Z1493,Z1493⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1006,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u15 15),Z1006,Z1006⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,47,55] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3324,(zp false [29,33,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(m.conC 10 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1184,(R (zp true [11,41,55] [] 0 0 (by decide)) u12 12),Z1184,Z1184⟩,⟨(R u70 Z1984 70),(zp true [41,55,62] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (zp true [11,61] [16] 1 0 (by decide)) u12 12) u126 126),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1321,(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),Z1321,Z1321⟩,⟨Z2201,(zp false [30,63] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2873,(zp false [20,23,29] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R Z905 u22 22),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u32 Z1532 32),(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,57,63] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1038,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u126 126),Z1038,Z1038⟩,⟨Z1781,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3493,(zp false [29,54,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 25 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1094,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u12 12) u48 48),Z1094,Z1094⟩,⟨Z1866,(R (zp true [26,47,55] [] 0 0 (by decide)) u48 48),Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 55 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u32 (R u8 Z1209 8) 32),(R (R (zp true [14,21,26] [] 0 0 (by decide)) u15 15) u22 22),(R u32 (R u8 Z1209 8) 32),(R u32 (R u8 Z1209 8) 32)⟩,⟨Z2041,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2822,(zp false [17,39,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u15 15) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1385,(R (zp true [19,21,55] [] 0 0 (by decide)) u22 22),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2893,(zp false [20,39,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z969,(R (zp true [37,47] [16] 1 0 (by decide)) u48 48),Z969,Z969⟩,⟨Z1614,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z1614,Z1614⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3234,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u70 Z1141 70),(R (zp true [11,26,38] [] 0 0 (by decide)) u12 12),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1886,(zp true [35,37,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z343,(zb 61 4 (by decide)),Z343,Z343⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u126 126),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2076,(zp false [23,29] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2841,(zp false [18,23,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [21,61] [16] 0 0 (by decide)) u22 22) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u32 Z1424 32),(zp true [19,37,41] [] 0 0 (by decide)),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u124 Z2986 124),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z994,(R (zp true [47,62] [16] 1 0 (by decide)) u48 48),Z994,Z994⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u126 126),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3266,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1166,(R (zp true [11,35,62] [] 0 0 (by decide)) u12 12),Z1166,Z1166⟩,⟨(R Z1965 u6 6),(zp true [37,41,62] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2751,(zp false [17,23,39] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [11,26] [16] 1 0 (by decide)) u12 12),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1309,(R (zp true [14,26,55] [] 0 0 (by decide)) u15 15),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2857,(zp false [18,29,57] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z776,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),Z776,Z776⟩,⟨Z1506,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u48 48),Z1506,Z1506⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 Z3089 124),(zp false [23,33,57] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1016,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u15 15),Z1016,Z1016⟩,⟨Z1742,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3357,(zp false [29,39,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z181,(zb 51 1 (by decide)),Z181,Z181⟩,⟨Z1188,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u12 12) u48 48) u126 126),Z1188,Z1188⟩,⟨(R u70 Z1989 70),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u126 126),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z489,(R (zp true [11,62] [32] 0 1 (by decide)) u12 12),Z489,Z489⟩,⟨Z1325,(R (zp true [14,41,55] [] 0 0 (by decide)) u15 15),Z1325,Z1325⟩,⟨Z2206,(zp false [39,63] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2877,(zp false [20,24,53] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z921,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),Z921,Z921⟩,⟨Z1572,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u22 22) u126 126),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1042,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u12 12) u22 22),Z1042,Z1042⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u90 90),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3500,(zp false [30,33,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 0 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1068,(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u12 12) u22 22) u48 48),Z1068,Z1068⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 53 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u15 15) u22 22),Z1193,Z1193⟩,⟨Z2018,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,⟨Z2807,(zp false [17,29,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,26] [32] 0 1 (by decide)) u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1361,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u15 15) u48 48),Z1361,Z1361⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2882,(zp false [20,29,39] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R Z933 u90 90),(zp true [26,62] [16] 1 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u32 Z1579 32),(R (zp true [21,28,55] [] 0 0 (by decide)) u22 22),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3169,(zp false [24,29,53] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1128,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u12 12) u90 90),Z1128,Z1128⟩,⟨Z1874,(R (zp true [28,35,47] [] 0 0 (by decide)) u48 48),Z1874,Z1874⟩,⟨(R u124 Z2663 124),(zp false [9,29,57] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 57 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1220 8),(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u15 15) u22 22) u48 48),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2048,(zp false [17,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2830,(zp false [17,53,54] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,(zp true [19,22,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z981,(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),Z981,Z981⟩,⟨(R Z1619 u96 96),(R (zp true [21,38,55] [] 0 0 (by decide)) u22 22),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3241,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 35 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1152,(R (zp true [11,28,35] [] 0 0 (by decide)) u12 12),Z1152,Z1152⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 62 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1279,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u15 15) u90 90),Z1279,Z1279⟩,⟨Z2083,(zp false [23,53] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2846,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [22,35] [32] 0 1 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1471,(R (zp true [19,47,55] [] 0 0 (by decide)) u48 48),Z1471,Z1471⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z999,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u15 15),Z999,Z999⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u124 Z3296 124),(zp false [29,30,51] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1177,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u126 126),Z1177,Z1177⟩,⟨(R u70 Z1973 70),(R (zp true [38,47,55] [] 0 0 (by decide)) u48 48),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2763,(zp false [17,24,29] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,37] [32] 0 1 (by decide)) u12 12),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1314,(R (zp true [14,28,55] [] 0 0 (by decide)) u15 15),Z1314,Z1314⟩,⟨Z2175,(zp false [29,54] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2865,(zp false [18,39,54] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [25,47] [16] 0 0 (by decide)) u48 48) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1516,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u90 90),Z1516,Z1516⟩,⟨bk109.2.1.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 (R Z3101 u92 92) 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z1025,(R (zp true [11,19,26] [] 0 0 (by decide)) u12 12),Z1025,Z1025⟩,⟨Z1771,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1771,Z1771⟩,⟨bk113.2.1.1.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3397,(zp false [29,51,54] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 5 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1076,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u12 12) u90 90),Z1076,Z1076⟩,⟨Z1850,(zp true [26,35,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2640,(zp false [9,24,30] [] 0 0 (by decide)),Z2640,Z2640⟩⟩,⟨⟨Z194,(zb 53 5 (by decide)),Z194,Z194⟩,⟨Z1197,(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),Z1197,Z1197⟩,⟨Z2023,(zp false [3,39] [46] 0 1 (by decide)),Z2023,Z2023⟩,⟨Z2815,(zp false [17,29,63] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [14,37] [32] 0 1 (by decide)) u15 15),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1369,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u22 22) u90 90),Z1369,Z1369⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2886,(zp false [20,29,57] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z957,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z957,Z957⟩,⟨Z1587,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u48 48),Z1587,Z1587⟩,⟨(R Z2483 u80 80),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3180,(zp false [24,30,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 5 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u70 Z1133 70),(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u12 12) u48 48) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1878,(R (zp true [28,38,47] [] 0 0 (by decide)) u48 48),Z1878,Z1878⟩,⟨(R u124 Z2669 124),(zp false [9,33,63] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1234,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u15 15) u90 90),Z1234,Z1234⟩,⟨(R u8 Z2053 8),(zp false [18,23] [46] 0 1 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,(zp false [18,20,29] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2946,(zp false [23,24,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z986,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),Z986,Z986⟩,⟨(R Z1623 u96 96),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3255,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,(zb 37 2 (by decide)),Z88,Z88⟩,⟨Z1159,(R (zp true [11,28,55] [] 0 0 (by decide)) u12 12),Z1159,Z1159⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u15 15),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1299,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u15 15) u90 90),Z1299,Z1299⟩,⟨Z2092,(zp false [24,63] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨Z2850,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1487,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u90 90),Z1487,Z1487⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,29,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1003,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u15 15),Z1003,Z1003⟩,⟨(R u32 (R u16 Z1645 16) 32),(R (zp true [22,38,47] [] 0 0 (by decide)) u48 48),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3320,(zp false [29,30,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 44 0 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1181,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u126 126),Z1181,Z1181⟩,⟨Z1980,(R (zp true [41,47,55] [] 0 0 (by decide)) u48 48),Z1980,Z1980⟩,⟨Z2773,(zp false [17,24,63] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u12 12),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1318,(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),Z1318,Z1318⟩,⟨Z2180,(zp false [29,63] [46] 0 1 (by decide)),Z2180,Z2180⟩,⟨Z2869,(zp false [18,53,63] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u32 Z1520 32),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u22 22) u90 90),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3105,(zp false [23,53,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1034,(R (zp true [11,19,41] [] 0 0 (by decide)) u12 12),Z1034,Z1034⟩,⟨Z1778,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3488,(zp false [29,53,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1089,(R (zp true [11,22,37] [] 0 0 (by decide)) u12 12),Z1089,Z1089⟩,⟨Z1862,(zp true [26,38,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2651,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1201,(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),Z1201,Z1201⟩,⟨Z2032,(zp false [17,18] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2819,(zp false [17,39,51] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,47] [32] 0 1 (by decide)) u15 15) u48 48),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1381,(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2890,(zp false [20,39,51] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z962,(zp true [35,62] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1611,(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),Z1611,Z1611⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3211,(zp false [24,39,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 11 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u70 Z1137 70),(R (zp true [11,26,28] [] 0 0 (by decide)) u12 12),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1883,(R (zp true [28,47,62] [] 0 0 (by decide)) u48 48),Z1883,Z1883⟩,⟨(R u124 Z2674 124),(zp false [9,51,63] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z340,(m.conC 7 (by decide)),Z340,Z340⟩,⟨(R Z1250 u72 72),(R (zp true [14,22,41] [] 0 0 (by decide)) u15 15),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u8 Z2062 8),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2838,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u48 48),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u32 Z1414 32),(zp true [19,26,55] [] 0 0 (by decide)),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R Z2970 u60 60),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z991,(R (zp true [47,55] [32] 0 1 (by decide)) u48 48),Z991,Z991⟩,⟨(R u32 Z1630 32),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u48 48),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨bk113.1.2.1.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3262,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 38 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1163,(R (zp true [11,35,38] [] 0 0 (by decide)) u12 12),Z1163,Z1163⟩,⟨Z1955,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z1955,Z1955⟩,⟨Z2734,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [11,22] [16] 1 0 (by decide)) u12 12),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1305 u90 90),(R (zp true [14,26,38] [] 0 0 (by decide)) u15 15),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2100 u72 72),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2854,(zp false [18,29,51] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R Z773 u80 80),(zp true [22,62] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1496,(R (zp true [21,22,37] [] 0 0 (by decide)) u22 22),Z1496,Z1496⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 Z3079 124),(zp false [23,30,54] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1007,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u15 15),Z1007,Z1007⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3325,(zp false [29,33,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z175,(zb 48 0 (by decide)),Z175,Z175⟩,⟨Z1185,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u126 126),Z1185,Z1185⟩,⟨(R u70 Z1985 70),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (zp true [11,61] [32] 0 0 (by decide)) u12 12) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1322,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u15 15) u48 48),Z1322,Z1322⟩,⟨Z2202,(zp false [39,63] [40] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2874,(zp false [20,23,33] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1544 u14 14) u22 22),(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨bk109.2.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z1039 u92 92),(R (zp true [11,19,62] [] 0 0 (by decide)) u12 12),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1782,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk49.2.1.1.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3495,(zp false [29,57,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1122,(R (zp true [11,22,55] [] 0 0 (by decide)) u12 12),Z1122,Z1122⟩,⟨Z1867,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(zp false [9,29,33] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u32 Z1210 32),(R (R (zp true [14,21,35] [] 0 0 (by decide)) u15 15) u22 22),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2043,(zp false [17,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2823,(zp false [17,39,63] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z559,(R (R (zp true [14,61] [32] 0 1 (by decide)) u15 15) u126 126),Z559,Z559⟩,⟨Z1397,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u22 22) u126 126),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z970,(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),Z970,Z970⟩,⟨Z1615,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u22 22) u126 126),Z1615,Z1615⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3235,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1143,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u48 48),Z1143,Z1143⟩,⟨Z1887,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1887,Z1887⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z344,(zb 61 5 (by decide)),Z344,Z344⟩,⟨Z1255,(R (zp true [14,22,62] [] 0 0 (by decide)) u15 15),Z1255,Z1255⟩,⟨Z2077,(zp false [23,39] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2842,(zp false [18,23,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [21,61] [16] 1 0 (by decide)) u22 22) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Z1437 u12 12) u60 60),(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,18,51] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z995,(R (zp true [47,62] [32] 0 1 (by decide)) u48 48),Z995,Z995⟩,⟨(R u32 Z1634 32),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u90 90),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u32 Z3268 32),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1167,(R (zp true [11,37,38] [] 0 0 (by decide)) u12 12),Z1167,Z1167⟩,⟨(R Z1966 u6 6),(R (zp true [37,47,55] [] 0 0 (by decide)) u48 48),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2756 u22 22),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [11,26] [32] 0 1 (by decide)) u12 12),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1310,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u15 15) u126 126),Z1310,Z1310⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2858,(zp false [18,29,63] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z830,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),Z830,Z830⟩,⟨Z1507,(R (zp true [21,22,55] [] 0 0 (by decide)) u22 22),Z1507,Z1507⟩,⟨bk109.1.2.2.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 Z3092 124),(zp false [23,39,51] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1018,(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u15 15) u126 126),Z1018,Z1018⟩,⟨Z1754,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3392,(zp false [29,39,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z182,(zb 51 2 (by decide)),Z182,Z182⟩,⟨Z1189,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u48 48),Z1189,Z1189⟩,⟨Z1990,(zp false [3,17] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2787,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [14,21] [32] 0 1 (by decide)) u15 15) u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1326,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u15 15) u126 126),Z1326,Z1326⟩,⟨bk43.1.2.2.2.1.2,(zp false [51,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2878,(zp false [20,24,63] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z922,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),Z922,Z922⟩,⟨(R u32 Z1573 32),(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z1063 u22 22),(R (R (zp true [11,21,35] [] 0 0 (by decide)) u12 12) u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3501,(zp false [30,39,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
