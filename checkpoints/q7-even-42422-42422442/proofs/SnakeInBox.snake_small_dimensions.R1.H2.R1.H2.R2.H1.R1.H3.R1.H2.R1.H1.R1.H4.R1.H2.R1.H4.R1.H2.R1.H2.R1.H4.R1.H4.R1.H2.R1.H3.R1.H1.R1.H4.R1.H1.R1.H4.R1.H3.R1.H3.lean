import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s20321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963977066709046) (lf 90117) (lf 90117)) (node (lf 12819243179) (lf 131956428636256) (lf 12819243179) (lf 12819243179)) (lf 679959) (lf 17248985273)) (node (node (lf 2885902347) (lf 1144008873553674264) (lf 2885902347) (lf 2885902347)) (node (lf 106115288719513) (lf 7822347334334842257472) (lf 106115288719513) (lf 106115288719513)) (lf 16980353229) (lf 9408965512754617893054)) (node (node (lf 10330573011789929414664) (lf 7379517371482252951582) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 1062937482117349384) (lf 17114325179) (lf 17114325179)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 352291) (lf 1080973873275338824) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 140750106132540) (lf 128106595131529) (lf 128106595131529)) (lf 16040943823) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 927851487487967304) (lf 1597587) (lf 1597587)) (node (lf 1071953479747289230) (lf 8855301946572114755638) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1630359) (lf 8523833451)) (node (node (lf 2080497671) (lf 9297978751853001097240) (lf 2080497671) (lf 2080497671)) (node (lf 105016045559979) (lf 8855446071655795523656) (lf 105016045559979) (lf 105016045559979)) (lf 1013431976714764448) (lf 17248952513)) (node (node (lf 1269787) (lf 9372026940224896368670) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 8781478916191355863048) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7181262891) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 102266795671606) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980293) (lf 1153025970023153712) (lf 13758980293) (lf 13758980293)) (lf 132507192107241) (lf 954870334661230632))) (node (node (node (lf 13221798021) (lf 1080977171206242382) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 7600923351756606799930) (lf 132504104607913) (lf 132504104607913)) (lf 14564270233) (lf 14020088513050675347548)) (node (node (lf 3422724115) (lf 9298077831044803428376) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021037) (lf 9372026966613175435342) (lf 139100906021037) (lf 139100906021037)) (lf 1925283) (lf 3522847)) (node (node (lf 12684845205) (lf 9298023796645367906344) (lf 12684845205) (lf 12684845205)) (node (lf 614467) (lf 846764700808478740) (lf 614467) (lf 614467)) (lf 139104127639757) (lf 3449251)) (node (node (lf 57728186064937) (lf 131953878499386) (lf 57728186064937) (lf 57728186064937)) (lf 647241) (lf 9224480056519836713138) (lf 12215148598))) (node (node (node (lf 2751668233) (lf 6715326495137909162008) (lf 2751668233) (lf 2751668233)) (node (lf 105015777091763) (lf 9371873833230728282170) (lf 105015777091763) (lf 105015777091763)) (lf 2056395) (lf 9335178535360133824700)) (node (node (lf 3691192343) (lf 900814494077878302) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 1004406083345154104) (lf 69823216705567) (lf 69823216705567)) (lf 15906676933) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 17047060606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 846773497706807344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 107213927677976)) (node (node (lf 12550774955) (lf 139651399532616) (lf 12550774955) (lf 12550774955)) (lf 1990867) (lf 8523800691) (lf 15033983072)))) (node (node (node (node (lf 1138821) (lf 864793393975787578) (lf 1138821) (lf 1138821)) (node (lf 16040583345) (lf 139654083887216) (lf 16040583345) (lf 16040583345)) (lf 1777875) (lf 17248755897)) (node (node (lf 1400971) (lf 109961363914776) (lf 1400971) (lf 1400971)) (node (lf 12416639129) (lf 9371900858127027437632) (lf 12416639129) (lf 12416639129)) (lf 778319) (lf 141304359002305)) (node (node (lf 88520954929289) (lf 8855274911780210950174) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833759) (lf 6789167505832317108232) (lf 140200551833759) (lf 140200551833759)) (lf 16175145189) (lf 3342667)) (node (node (lf 1400995) (lf 1080976072298594380) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 1098982773421408318) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9372026984762366017742) (lf 900827138461597726))) (node (node (node (lf 2483200005) (lf 1080973874818842696) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 7600977392753112088630) (lf 1450033) (lf 1450033)) (lf 5973385241) (lf 16980599019)) (node (node (lf 10671480971) (lf 7600896311467144855576) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150620029098) (lf 8855365009061525962828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 942187) (lf 3285391)) (node (node (lf 1302683) (lf 105564391079976) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 1153025967338799112) (lf 141300197744825) (lf 141300197744825)) (lf 16846282987) (lf 3342691)) (node (node (lf 12282290311) (lf 113261912113206) (lf 12282290311) (lf 12282290311)) (node (lf 15906611405) (lf 8707908139066776682552) (lf 15906611405) (lf 15906611405)) (lf 132507057856689) (lf 1409187))) (node (node (node (lf 4765048839) (lf 1080980471888609364) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 7600959380553625829434) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 679963) (lf 14020088509751603462204)) (node (node (lf 7748434236364146507923) (lf 9371900836136794882072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 9298240000213807661152) (lf 16980123837) (lf 16980123837)) (lf 8929278100447367282850) (lf 3326245)) (node (node (lf 1810593) (lf 9371864816135868874792) (lf 1810593) (lf 1810593)) (node (lf 1613893) (lf 1153025968144105492) (lf 1613893) (lf 1613893)) (lf 132507057823949) (lf 3391869)) (node (node (lf 97318121808009) (lf 112163071557696) (lf 97318121808009) (lf 97318121808009)) (lf 6510190665) (lf 1675407238955417700) (lf 12483584058))) (node (node (node (lf 110511187370119) (lf 7084306412609045069848) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015642841255) (lf 9371954898024021098554) (lf 105015642841255) (lf 105015642841255)) (lf 6510321749) (lf 14093884496544902398014)) (node (node (lf 10671562903) (lf 100066161770526) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 140752455188542) (lf 106115691405471) (lf 106115691405471)) (lf 15369543845) (lf 3391803)) (node (node (lf 10805829785) (lf 954863188104085558) (lf 10805829785) (lf 10805829785)) (node (lf 13893181639) (lf 1062946279820984368) (lf 13893181639) (lf 13893181639)) (lf 69826438291535) (lf 1008913529116033048)) (node (node (lf 8633913990596238000266) (lf 131955086458956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 102762974726248130400632900) (lf 2089207) (lf 16107724912)))) (node (node (node (node (lf 1138823) (lf 1135014320964337722) (lf 1138823) (lf 1138823)) (node (lf 12819193999) (lf 7822257256844736544822) (lf 12819193999) (lf 12819193999)) (lf 1777815) (lf 1153056760913395896)) (node (node (lf 1417355) (lf 123155503644696) (lf 1417355) (lf 1417355)) (node (lf 12416524441) (lf 8265060189303468556360) (lf 12416524441) (lf 12416524441)) (lf 1827023) (lf 141304358904033)) (node (node (lf 101715631349897) (lf 9371810767442782191646) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356260921) (lf 8707655911099364409352) (lf 35738356260921) (lf 35738356260921)) (lf 16175145129) (lf 3391835)) (node (node (lf 1315106069256880132) (lf 1135020367338766414) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 140753058922600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856946225) (lf 1008895937332641822))) (node (node (node (lf 10000343173) (lf 927853686511222860) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 8855364996966898057270) (lf 7583834161) (lf 7583834161)) (lf 15101272277) (lf 17114816699)) (node (node (lf 13892837519) (lf 7527136356769936703512) (lf 13892837519) (lf 13892837519)) (node (lf 1548349) (lf 9298239989218691383372) (lf 1548349) (lf 1548349)) (lf 1990885) (lf 3457297)) (node (node (lf 10671579283) (lf 123156577386536) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695649) (lf 801728704132038670) (lf 141300197695649) (lf 141300197695649)) (lf 15772246187) (lf 3342701)) (node (node (lf 26940786663461) (lf 138550679928886) (lf 26940786663461) (lf 26940786663461)) (node (lf 999912930287337614) (lf 1153029269497610302) (lf 999912930287337614) (lf 999912930287337614)) (lf 1085498367919587504) (lf 107214867365946))) (node (node (node (lf 13355786375) (lf 1144030866671910996) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 9298059835337991585850) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1810635) (lf 139105067245757)) (node (node (lf 10268876947) (lf 9372080980121890029592) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244535) (lf 116011094507580) (lf 35738356244535) (lf 35738356244535)) (lf 7852564549) (lf 3244331)) (node (node (lf 990895282853200020) (lf 12886310976) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 117111747322053) (lf 1044925284241702948) (lf 117111747322053) (lf 117111747322053)) (lf 132507057627309) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 131954281152576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 925773) (lf 16443662549) (lf 13087801408))) (node (node (node (lf 110512261243017) (lf 837764098891923480) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076626847213796245654) (lf 7822320312737077985344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369933) (lf 141304358985975)) (node (node (lf 12282159251) (lf 112160789856286) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 6789068426640514777096) (lf 140200686117047) (lf 140200686117047)) (lf 16040927463) (lf 3244349)) (node (node (lf 123705863954585) (lf 918836590108311610) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165191) (lf 846777895753318456) (lf 13893165191) (lf 13893165191)) (lf 16175194347) (lf 1144021517937393688)) (node (node (lf 11879686309) (lf 123159127523406) (lf 11879686309) (lf 11879686309)) (lf 9003002018649834406084) (lf 16577880247) (lf 17047249022)))) (node (node (node (node (lf 1204363) (lf 954870336271843392) (lf 1204363) (lf 1204363)) (node (lf 16040386703) (lf 7379562420672666271798) (lf 16040386703) (lf 16040386703)) (lf 1827015) (lf 2056315)) (node (node (lf 1679533) (lf 6863008534118911098904) (lf 1679533) (lf 1679533)) (node (lf 33539064487979) (lf 9298086864632337252424) (lf 33539064487979) (lf 33539064487979)) (lf 6510321753) (lf 17249050817)) (node (node (lf 7969822190145161576596) (lf 9371864810638310735902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11806208975238779568176) (lf 7010591485112017682440) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449976939) (lf 3408225)) (node (node (lf 1026915284316102818) (lf 1144030865128407124) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893197963) (lf 1153018273038991402) (lf 13893197963) (lf 13893197963)) (lf 7584194665) (lf 1135014319085289502))) (node (node (node (lf 1351813) (lf 1144026466477916236) (lf 1351813) (lf 1351813)) (node (lf 12953460905) (lf 9298167919530025418806) (lf 12953460905) (lf 12953460905)) (lf 15101272265) (lf 2072701)) (node (node (lf 401423) (lf 9371846792941266337816) (lf 401423) (lf 401423)) (node (lf 106115557187757) (lf 9298113889528636407886) (lf 106115557187757) (lf 106115557187757)) (lf 1892547) (lf 3359007)) (node (node (lf 10805797013) (lf 6863008542915004121128) (lf 10805797013) (lf 10805797013)) (node (lf 9445602264933595480224) (lf 1098966279539032078) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13429734148749317144652) (lf 3482023)) (node (node (lf 26940786647049) (lf 112162668904506) (lf 26940786647049) (lf 26940786647049)) (lf 6510207053) (lf 16577896691) (lf 123158389948512))) (node (node (node (lf 11208417415) (lf 1144046259834699888) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 9298077849736501100602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1826971) (lf 9445872513900345131228)) (node (node (lf 14295408773) (lf 7822176178857304195102) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 1004403883784994864) (lf 69823350956087) (lf 69823350956087)) (lf 16443580645) (lf 3227955)) (node (node (lf 10551960982613777399822) (lf 14228488276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 855777398426681386) (lf 117111478853765) (lf 117111478853765)) (lf 139104127393965) (lf 3539327)) (node (node (lf 1342104577679573002) (lf 116561655005256) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 925793) (lf 16443547861) (lf 13826023502))) (node (node (node (lf 900812294652502150) (lf 954857689203769368) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737953558553) (lf 7600977398250670227520) (lf 35737953558553) (lf 35737953558553)) (lf 1843421) (lf 9445881521099734106334)) (node (node (lf 6715326495144419672198) (lf 131951999451166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 801728703729385480) (lf 12819325111) (lf 12819325111)) (lf 16040911047) (lf 3408193)) (node (node (lf 1008911880453079192) (lf 1144016571477246010) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147973) (lf 855787294031331388) (lf 128106595147973) (lf 128106595147973)) (lf 140203907735759) (lf 10603487262)) (node (node (lf 15906218149) (lf 123159530176596) (lf 15906218149) (lf 15906218149)) (lf 729171) (lf 17249001717) (lf 918841538581725238))))) (node (node (node (node (node (lf 155659) (lf 1080971125167358006) (lf 155659) (lf 155659)) (node (lf 16040468651) (lf 138553498501216) (lf 16040468651) (lf 16040468651)) (lf 778263) (lf 16443580633)) (node (node (lf 5033517067) (lf 100065759117336) (lf 5033517067) (lf 5033517067)) (node (lf 12953526455) (lf 8855365002464456196160) (lf 12953526455) (lf 12953526455)) (lf 1810637) (lf 17249067261)) (node (node (lf 10330573028832560988180) (lf 7084387480700872769566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200551866527) (lf 1098966279136378888) (lf 140200551866527) (lf 140200551866527)) (lf 16175145191) (lf 3547567)) (node (node (lf 417827) (lf 1135017068803883080) (lf 417827) (lf 417827)) (node (lf 1044953874296258756) (lf 882809991307231294) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 17114718439) (lf 878301993499017246))) (node (node (node (lf 7158066364012550996100) (lf 954873083104755784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731369614) (lf 9298023804341949300790) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2023575) (lf 8523833403)) (node (node (lf 5301854223) (lf 7084387477402337886232) (lf 5301854223) (lf 5301854223)) (node (lf 103916399648939) (lf 9298239987019668127816) (lf 103916399648939) (lf 103916399648939)) (lf 9445746397716005191840) (lf 17248821441)) (node (node (lf 2080595987) (lf 11544100904) (lf 2080595987) (lf 2080595987)) (node (lf 1441187618913452080) (lf 9002839845076273135624) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16040960235) (lf 3162467)) (node (node (lf 12282306727) (lf 105565330604086) (lf 12282306727) (lf 12282306727)) (node (lf 15906480331) (lf 8707908134668730171440) (lf 15906480331) (lf 15906480331)) (lf 141303419363561) (lf 1135014319756378152))) (node (node (node (lf 1006706695) (lf 1080977173353726030) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475564863656) (lf 7822284280641524072506) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1777817) (lf 14020088513050675347516)) (node (node (lf 10134659219) (lf 9371864807339775852568) (lf 10134659219) (lf 10134659219)) (node (lf 16980091067) (lf 9372081009808703979598) (lf 16980091067) (lf 16980091067)) (lf 1990851) (lf 3178789)) (node (node (lf 1319061) (lf 9371810772940340330536) (lf 1319061) (lf 1319061)) (node (lf 1614019) (lf 855771900063236116) (lf 1614019) (lf 1614019)) (lf 139104127639725) (lf 3187075)) (node (node (lf 57727649128457) (lf 138550948364346) (lf 57727649128457) (lf 57727649128457)) (lf 7584096335) (lf 2007157) (lf 12214362166))) (node (node (node (lf 4899151881) (lf 7084261376612771282968) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957927) (lf 8855392020763685584954) (lf 101717107957927) (lf 101717107957927)) (lf 1663131) (lf 9445872510601273245884)) (node (node (lf 2080563219) (lf 927836091842150430) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 1004407182856798264) (lf 69823216672799) (lf 69823216672799)) (lf 15906676901) (lf 3506487)) (node (node (lf 8191210140627843104910) (lf 837769597792239670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 855780696961564720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574823) (lf 10939990040)) (node (node (lf 15772000427) (lf 113263388508236) (lf 15772000427) (lf 15772000427)) (lf 1728659) (lf 8523800679) (lf 16107044899)))) (node (node (node (node (lf 1204357) (lf 918841538850160698) (lf 1204357) (lf 1204357)) (node (lf 16040468623) (lf 139654889193596) (lf 16040468623) (lf 16040468623)) (lf 1827033) (lf 15638143161)) (node (node (lf 1663115) (lf 112160387203096) (lf 1663115) (lf 1663115)) (node (lf 106115288604825) (lf 9372026958916594040896) (lf 106115288604825) (lf 106115288604825)) (lf 1040479) (lf 17249067249)) (node (node (lf 101715094462601) (lf 7527136360068471586846) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 6789194527430081380360) (lf 17114325151) (lf 17114325151)) (lf 15638241481) (lf 3391829)) (node (node (lf 1466531) (lf 1144026467081896012) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 140750240350270) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1974385) (lf 918823944785068062))) (node (node (node (lf 4630683653) (lf 1135017068199903304) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 8265060179407863906358) (lf 4362477609) (lf 4362477609)) (lf 6510288969) (lf 16980598971)) (node (node (lf 13892706443) (lf 7822257240352062128152) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 9371873843126332932172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 106994141370981130044981282) (lf 3293443)) (node (node (lf 1269907) (lf 109962437656616) (lf 1269907) (lf 1269907)) (node (lf 106115557171377) (lf 738678309348737038) (lf 106115557171377) (lf 106115557171377)) (lf 16040943819) (lf 3178861)) (node (node (lf 15503646887) (lf 116560447045686) (lf 15503646887) (lf 15503646887)) (node (lf 1062970472097464516) (lf 7231979464182001549372) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 141303419314353) (lf 1409091))) (node (node (node (lf 9597689991) (lf 1135023665269669972) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 7822320309438543102010) (lf 102816619585683) (lf 102816619585683)) (lf 1007643) (lf 141304224768245)) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 828737103797354504) (lf 16980091053) (lf 16980091053)) (lf 7852630117) (lf 3211559)) (node (node (lf 14832607393) (lf 9371873823335123632168) (lf 14832607393) (lf 14832607393)) (node (lf 46734412161093) (lf 792723705108496420) (lf 46734412161093) (lf 46734412161093)) (lf 132507057823917) (lf 3416479)) (node (node (lf 128104984289445) (lf 113262583201856) (lf 128104984289445) (lf 128104984289445)) (lf 630857) (lf 1675403390463279188) (lf 12482797626))) (node (node (node (lf 110512261111943) (lf 7600815246673852039192) (lf 110512261111943) (lf 110512261111943)) (node (lf 7010591510958326464662) (lf 9298239979323086733370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 14093884496544365527102)) (node (node (lf 10268893319) (lf 102265185058846) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117051) (lf 720654014831771656) (lf 140200686117051) (lf 140200686117051)) (lf 7449927751) (lf 3506491)) (node (node (lf 12953329823) (lf 1080963977670688822) (lf 12953329823) (lf 12953329823)) (node (lf 15503794375) (lf 1098975076840013872) (lf 15503794375) (lf 15503794375)) (lf 13503521126143666995278) (lf 1080953530968047640)) (node (node (lf 11879686315) (lf 138552156323916) (lf 11879686315) (lf 11879686315)) (lf 102762089264516544363790356) (lf 2023655) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 1144021520219095098) (lf 1204359) (lf 1204359)) (node (lf 16040583339) (lf 8264979114614571089974) (lf 16040583339) (lf 16040583339)) (lf 1728711) (lf 1108019664322756792)) (node (node (lf 1679499) (lf 131951596797976) (lf 1679499) (lf 1679499)) (node (lf 864792845495894168) (lf 8855355999663247949896) (lf 864792845495894168) (lf 864792845495894168)) (lf 2089183) (lf 141304358904001)) (node (node (lf 119307817394313) (lf 7600977379558972555294) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356260913) (lf 9002803816279254106120) (lf 35738356260913) (lf 35738356260913)) (lf 132506789159081) (lf 3473755)) (node (node (lf 95119098552453) (lf 1008922876307046484) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893214411) (lf 140753327358060) (lf 13893214411) (lf 13893214411)) (lf 7584211049) (lf 1008913529518686238))) (node (node (node (lf 11074084997) (lf 1008918479804039244) (lf 11074084997) (lf 11074084997)) (node (lf 11879686313) (lf 9298086854736732602422) (lf 11879686313) (lf 11879686313)) (lf 14564368585) (lf 16846315707)) (node (node (lf 927828394254614662) (lf 7600923333064909127704) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 68723839311931) (lf 9372026965513663807564) (lf 68723839311931) (lf 68723839311931)) (lf 1876163) (lf 3375385)) (node (node (lf 10671579275) (lf 131952670539816) (lf 10671579275) (lf 10671579275)) (node (lf 7121298999747529801888) (lf 846764700405825550) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1941613) (lf 3211631)) (node (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998050958) (lf 1153051259730493502) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153054011731804336) (lf 112161730093132))) (node (node (node (lf 10134610055) (lf 1135030264486920288) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177395601554) (lf 9371846811632964010042) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2056413) (lf 139105067180221)) (node (node (lf 14295408787) (lf 92369580261406) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 122608164274236) (lf 35738356244511) (lf 35738356244511)) (lf 7852564517) (lf 3260715)) (node (node (lf 1302559) (lf 13423181896) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 140748495519780) (lf 125907840344261) (lf 125907840344261)) (lf 139104127590605) (lf 3408255)) (node (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7584096329) (lf 139104664576213) (lf 13423370312))) (node (node (node (lf 756688309476966532) (lf 900814493675225112) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9076653869361651826838) (lf 8855337980866691924032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 141304358985919)) (node (node (lf 10671546503) (lf 113260301500446) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 738678308946083848) (lf 12953575583) (lf 12953575583)) (lf 16577798375) (lf 3277117)) (node (node (lf 12953329817) (lf 927843789363068986) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 855785095008075832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735783) (lf 878294296917508126)) (node (node (lf 12685025453) (lf 131955220676686) (lf 12685025453) (lf 12685025453)) (lf 8117540287063797563540) (lf 17114783975) (lf 837769597188259894)))) (node (node (node (node (lf 1335435) (lf 1144019869408149568) (lf 1335435) (lf 1335435)) (node (lf 16040583311) (lf 7527136373262611120182) (lf 16040583311) (lf 16040583311)) (lf 2023647) (lf 8523849851)) (node (node (lf 112161729888388) (lf 7379517368183718068248) (lf 112161729888388) (lf 112161729888388)) (node (lf 34638576115755) (lf 9371873840927309676616) (lf 34638576115755) (lf 34638576115755)) (lf 1585320401457348696) (lf 141304224686305)) (node (node (lf 7969822186296669536392) (lf 9371873817837565493278) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806208975238779568176) (lf 7231952413996934955016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315742795) (lf 3440993)) (node (node (lf 1026913085091496068) (lf 1080987067414872160) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634004080183119200394) (lf 1153019372953288752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722695729) (lf 1144021518340046878))) (node (node (node (lf 1613957) (lf 1144026468625399884) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 9371954895824997842998) (lf 16174686377) (lf 16174686377)) (lf 1843417) (lf 68727732019261)) (node (node (lf 401417) (lf 7600977376260437671960) (lf 401417) (lf 401417)) (node (lf 12953559227) (lf 9371900865823608832078) (lf 12953559227) (lf 12953559227)) (lf 1892515) (lf 3408159)) (node (node (lf 1319067) (lf 7084387486198430908456) (lf 1319067) (lf 1319067)) (node (lf 9445602264933327044768) (lf 1153024868229808142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13429788191944845590604) (lf 3178869)) (node (node (lf 57727649128485) (lf 113262180548666) (lf 57727649128485) (lf 57727649128485)) (lf 7583948877) (lf 16846332147) (lf 131952939393136))) (node (node (node (lf 13356032135) (lf 1144052856904466556) (lf 13356032135) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 7822347331036307374138) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728715) (lf 9445872513900345131196)) (node (node (lf 954846693886673028) (lf 11544018974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 1004406082808283184) (lf 69823350956063) (lf 69823350956063)) (lf 15638241477) (lf 3277107)) (node (node (lf 10551960982613777367054) (lf 15033794656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 140748898172970) (lf 125908377247941) (lf 125908377247941)) (lf 9298240007368016167116) (lf 1335363)) (node (node (lf 1342130966965346338) (lf 123158724870216) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 696403) (lf 139104664461525) (lf 14228414548))) (node (node (node (lf 900812294652502148) (lf 1008900884732313624) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772715033) (lf 8265060184905422045248) (lf 31339772715033) (lf 31339772715033)) (lf 14832804045) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 846764700003172360) (lf 105015911309471) (lf 105015911309471)) (lf 16040911015) (lf 3440961)) (node (node (lf 1335331) (lf 918844286689706056) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 882808891795603516) (lf 110514274869385) (lf 110514274869385)) (lf 17114734831) (lf 10940039198)) (node (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 974937) (lf 17249001705) (lf 954863187500105782))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320695902262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637135) (lf 139653010145376) (lf 11879637135) (lf 11879637135)) (lf 974871) (lf 16443580601)) (node (node (lf 1171595) (lf 102264782405656) (lf 1171595) (lf 1171595)) (node (lf 101717107875993) (lf 9371873836529263165504) (lf 101717107875993) (lf 101717107875993)) (lf 2072797) (lf 141304359002353)) (node (node (lf 10330573028832560988168) (lf 7527109338470707314718) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 140748226887688) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 3260741)) (node (node (lf 1351843) (lf 1144024268058640456) (lf 1351843) (lf 1351843)) (node (lf 972888033719779464) (lf 1044939577892864062) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040911055) (lf 837759151492251678))) (node (node (node (lf 2483101701) (lf 954873085252239432) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731336846) (lf 9371810780636921724982) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 9076798002143725928598) (lf 17114833147)) (node (node (lf 43432789794827) (lf 7379535382582227583000) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015911276715) (lf 9372081006510169096264) (lf 105015911276715) (lf 105015911276715)) (lf 876645) (lf 9482770506746634698944)) (node (node (lf 2080595979) (lf 100066832859176) (lf 2080595979) (lf 2080595979)) (node (lf 106115691389105) (lf 1153022668803866632) (lf 106115691389105) (lf 106115691389105)) (lf 16846266603) (lf 3195235)) (node (node (lf 11342766215) (lf 109963377180726) (lf 11342766215) (lf 11342766215)) (node (lf 130306960629957) (lf 8781695110963702595632) (lf 130306960629957) (lf 130306960629957)) (lf 132507192074417) (lf 1144021519011135528))) (node (node (node (lf 2617319431) (lf 1135020368882270286) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (lf 1007709) (lf 14020088513050675216444)) (node (node (lf 12013707411) (lf 8855364980474223640600) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 9372026969911710318676) (lf 12953559213) (lf 12953559213)) (lf 1990819) (lf 3227941)) (node (node (lf 12684894357) (lf 7600977385056530694184) (lf 12684894357) (lf 12684894357)) (node (lf 1630403) (lf 1062937482922655764) (lf 1630403) (lf 1630403)) (lf 130307900154029) (lf 3219847)) (node (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (lf 794703) (lf 68727329415253) (lf 13087719478))) (node (node (node (lf 4899282953) (lf 7600770210677578252312) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957911) (lf 9371900854828492554298) (lf 101717107957911) (lf 101717107957911)) (lf 2056347) (lf 2089087)) (node (node (lf 3691241495) (lf 1008900885134966814) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405495) (lf 1004407183125233724) (lf 106115691405495) (lf 106115691405495)) (lf 16443547845) (lf 3178809)) (node (node (lf 8191210140627843072142) (lf 900819992575541302) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 882802294725836848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574799) (lf 13087473688)) (node (node (lf 129205167038635) (lf 116561923440716) (lf 129205167038635) (lf 129205167038635)) (lf 1744981) (lf 8523800631) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 1080966176089964602) (lf 1335429) (lf 1335429)) (node (lf 12819194023) (lf 7084387493895012302902) (lf 12819194023) (lf 12819194023)) (lf 1777863) (lf 1153056760913527000)) (node (node (lf 11476787339) (lf 113259898847256) (lf 11476787339) (lf 11476787339)) (node (lf 12953526441) (lf 9372081002112122585152) (lf 12953526441) (lf 12953526441)) (lf 778271) (lf 17249067233)) (node (node (lf 88520954912905) (lf 7600923336363444011038) (lf 88520954912905) (lf 88520954912905)) (node (lf 9371810785588751548574) (lf 6936768480020026228744) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638241449) (lf 3424599)) (node (node (lf 1315106069458231330) (lf 954876382243618894) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 140750643003460) (lf 1663051) (lf 1663051)) (lf 62129856946281) (lf 918841536971112478))) (node (node (node (lf 4630814725) (lf 1135017070347386952) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 9371864823832450269238) (lf 62126769446953) (lf 62126769446953)) (lf 6510288921) (lf 17114816755)) (node (node (lf 10671480967) (lf 8855274908481676066840) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150619963546) (lf 8855446073854818779212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892581) (lf 3350935)) (node (node (lf 1269899) (lf 112161460944936) (lf 1269899) (lf 1269899)) (node (lf 106115557171361) (lf 765699907113009166) (lf 106115557171361) (lf 106115557171361)) (lf 16040943787) (lf 3244397)) (node (node (lf 8486322021408760414342) (lf 123157516910646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1153025970828460092) (lf 1695823) (lf 1695823)) (lf 1153054011731837160) (lf 1597612))) (node (node (node (lf 10134560903) (lf 1135023667417153620) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 8265042167208377647162) (lf 133603213631667) (lf 133603213631667)) (lf 104576584825608356753915930) (lf 141304224768189)) (node (node (lf 46730922074131) (lf 9371954879332323426328) (lf 46730922074131) (lf 46730922074131)) (node (lf 1135012671898730668) (lf 828737104602660872) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7315693637) (lf 3309863)) (node (node (lf 1548437) (lf 12215222326) (lf 1548437) (lf 1548437)) (node (lf 97926681079912863791333380) (lf 828752502127525924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104396091597) (lf 3506557)) (node (node (lf 101716168319113) (lf 116561118134336) (lf 101716168319113) (lf 101716168319113)) (lf 7584096333) (lf 1675407238955302996) (lf 13087752250))) (node (node (node (lf 110511187370117) (lf 11543969816) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925158) (lf 9372026955618059157562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 14093884494345342271550)) (node (node (lf 12282175639) (lf 105563719991326) (lf 12282175639) (lf 12282175639)) (node (lf 12953575607) (lf 6789041405042750504968) (lf 12953575607) (lf 12953575607)) (lf 7449927719) (lf 3178813)) (node (node (lf 15100813471) (lf 1144014372453990454) (lf 15100813471) (lf 15100813471)) (node (lf 13490512007) (lf 140749300826160) (lf 13490512007) (lf 13490512007)) (lf 140203907735787) (lf 1080971123154092056)) (node (node (lf 11611234469) (lf 139651667968076) (lf 11611234469) (lf 11611234469)) (lf 102762974726248130400632852) (lf 2023607) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 927848738507571264) (lf 1335431) (lf 1335431)) (node (lf 16040419471) (lf 8855274924974350483510) (lf 16040419471) (lf 16040419471)) (lf 2023635) (lf 1153056760108089528)) (node (node (lf 1417349) (lf 138548666662936) (lf 1417349) (lf 1417349)) (node (lf 1531963) (lf 7822347338732888768584) (lf 1531963) (lf 1531963)) (lf 1826975) (lf 17249050865)) (node (node (lf 6789122479188201341064) (lf 8265060166213724373022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356228145) (lf 6789203534629336137736) (lf 35738356228145) (lf 35738356228145)) (lf 15638012073) (lf 3318163)) (node (node (lf 125905692598437) (lf 1080980470345105492) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 140753864228980) (lf 13758980235) (lf 13758980235)) (lf 62129856913457) (lf 1080971123556745246))) (node (node (node (lf 13221568645) (lf 1080976073842098252) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 8855392018564662329398) (lf 12953460909) (lf 12953460909)) (lf 1777877) (lf 16846250171)) (node (node (lf 3288457225) (lf 7822320290746845429784) (lf 3288457225) (lf 3288457225)) (node (lf 173731159187514) (lf 9372081008709192351820) (lf 173731159187514) (lf 173731159187514)) (lf 1876131) (lf 3424537)) (node (node (lf 12550660251) (lf 138549740404776) (lf 12550660251) (lf 12550660251)) (node (lf 9445602264933595545776) (lf 1044923084010487822) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930637) (lf 3285391)) (node (node (lf 57727649128487) (lf 105565599039546) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978770998018190) (lf 1153055657777070142) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1153054011597586608) (lf 112163273670732))) (node (node (node (lf 11208351879) (lf 1144037463741677664) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 8265060181606887161914) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1810587) (lf 141304224719085)) (node (node (lf 10268876933) (lf 7084306415907579953182) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956091) (lf 116011228725310) (lf 69823350956091) (lf 69823350956091)) (lf 6778560549) (lf 3326251)) (node (node (lf 10551960965571011592206) (lf 13691617356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 140748629737510) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590573) (lf 3441023)) (node (node (lf 8560118009301034123400) (lf 139650862661696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 794697) (lf 16980549861) (lf 13691543628))) (node (node (node (lf 900803497552822404) (lf 918828892184739864) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515577) (lf 9298059838636526469184) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 140204578889919)) (node (node (lf 12282224791) (lf 116558836432926) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 765699906710355976) (lf 17114341567) (lf 17114341567)) (lf 15638257863) (lf 3350935)) (node (node (lf 15100813465) (lf 954865387127341114) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1044936279357980728) (lf 1646665) (lf 1646665)) (lf 132507192058063) (lf 94568940027934)) (node (node (lf 15906250925) (lf 138552290541646) (lf 15906250925) (lf 15906250925)) (lf 9003002018649834406036) (lf 17114783927) (lf 864791194952532022)))) (node (node (node (node (lf 1597579) (lf 1144021520621748288) (lf 1597579) (lf 1597579)) (node (lf 855780697633505422) (lf 7600923349557583544374) (lf 855780697633505422) (lf 855780697633505422)) (lf 1826967) (lf 8389615675)) (node (node (lf 1171471) (lf 7600878297068635340824) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 8855392028460266979400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 141302345441441) (lf 141304224686273)) (node (node (lf 7969822190145161576584) (lf 9298167906335885885470) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047702584) (lf 8560117987306438590472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315742763) (lf 3490145)) (node (node (lf 1026915284114751620) (lf 1135039059036438640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 8560118009296671146032) (lf 1679437) (lf 1679437)) (lf 7584194609) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 954876381639639118) (lf 11074183301) (lf 11074183301)) (node (lf 16174817457) (lf 9372080996614564446262) (lf 16174817457) (lf 16174817457)) (lf 15101272217) (lf 68727329366077)) (node (node (lf 149536802717704) (lf 8265060162915189489688) (lf 149536802717704) (lf 149536802717704)) (node (lf 139101174472891) (lf 8855446074954330406990) (lf 139101174472891) (lf 139101174472891)) (lf 1990891) (lf 3440927)) (node (node (lf 12684894363) (lf 7527136365566029725736) (lf 12684894363) (lf 12684894363)) (node (lf 9445602263833815416992) (lf 1153025967741452302) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104396091627) (lf 3277173)) (node (node (lf 57728185999397) (lf 116560715481146) (lf 57728185999397) (lf 57728185999397)) (lf 647245) (lf 16443662515) (lf 131954482970736))) (node (node (node (lf 7305658333200028598407) (lf 774706007527112728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 8265069188806141919290) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056403) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 819749700785061918) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 950363986791481392) (lf 34638576148511) (lf 34638576148511)) (lf 15638241445) (lf 3326259)) (node (node (lf 105014166282383) (lf 16107536496) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 801737501433020464) (lf 117111747289221) (lf 117111747289221)) (lf 8855504637150434525356) (lf 878288798956634136)) (node (node (lf 1342130965958639626) (lf 131954818023496) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1745107) (lf 1135041812513980628) (lf 14228676692))) (node (node (node (lf 1138699) (lf 1080958478770372632) (lf 1138699) (lf 1138699)) (node (lf 35737953443865) (lf 9298077853035035983936) (lf 35737953443865) (lf 35737953443865)) (lf 16980353237) (lf 9445881521099197104318)) (node (node (lf 31337759285257) (lf 139648580960286) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866551) (lf 882793497022201864) (lf 140200551866551) (lf 140200551866551)) (lf 16577781927) (lf 3473729)) (node (node (lf 303139) (lf 927851485944463432) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 1071960076145508412) (lf 128106595147913) (lf 128106595147913)) (lf 16175194319) (lf 10603749406)) (node (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 729111) (lf 16577798329) (lf 954870335600754742))))) (node (node (node (node (node (lf 1106053) (lf 1144021519950659638) (lf 1106053) (lf 1106053)) (node (lf 12819243151) (lf 138554572243056) (lf 12819243151) (lf 12819243151)) (lf 103367511432038938879508502) (lf 17248886969)) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 9298113881832055013440) (lf 12416639145) (lf 12416639145)) (lf 794719) (lf 141304359002337)) (node (node (lf 10330573028832560971784) (lf 8264979101420431556638) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325175) (lf 6789140484234552836104) (lf 17114325175) (lf 17114325175)) (lf 15638257833) (lf 3342661)) (node (node (lf 1368227) (lf 927853684967718988) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 1062953976402378814) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114718415) (lf 864780749256523806))) (node (node (node (lf 4630585349) (lf 1008916280780783688) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176328683662) (lf 8855337975369133785142) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 6510288981) (lf 16980599027)) (node (node (lf 43432789794823) (lf 7527109335172172431384) (lf 43432789794823) (lf 43432789794823)) (node (lf 7010609527555859234970) (lf 8265069198701746569292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 942181) (lf 3162371)) (node (node (lf 3959676955) (lf 102265856147496) (lf 3959676955) (lf 3959676955)) (node (lf 106115691389089) (lf 1153024867827154952) (lf 106115691389089) (lf 106115691389089)) (lf 15906726091) (lf 3309923)) (node (node (lf 15503532199) (lf 112162400469046) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 8781713125362212110384) (lf 15906480325) (lf 15906480325)) (lf 141303419347177) (lf 1409059))) (node (node (node (lf 2617368583) (lf 1008922877850550356) (lf 2617368583) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 9371810782835944980538) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 761883) (lf 14020088513050138345532)) (node (node (lf 12013723795) (lf 9371873814539030609944) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472877) (lf 9372081013107238862932) (lf 139101174472877) (lf 139101174472877)) (lf 1597603) (lf 3260709)) (node (node (lf 1548449) (lf 8855355982071061905448) (lf 1548449) (lf 1548449)) (node (lf 1663171) (lf 140748226986004) (lf 1663171) (lf 1663171)) (lf 139104396091621) (lf 3375485)) (node (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 925775) (lf 68727329300565) (lf 12482723875))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (node (lf 135802102669491) (lf 9298167921729048674362) (lf 135802102669491) (lf 135802102669491)) (lf 9224371956932425629850) (lf 14093884496544902529118)) (node (node (lf 10268893331) (lf 1080958479173025822) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 140751649882174) (lf 12953575611) (lf 12953575611)) (lf 16443547813) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 927841590339813430) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1044931881311469616) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 918841536568459288)) (node (node (lf 15772115115) (lf 123158993305676) (lf 15772115115) (lf 15772115115)) (lf 64327135043605) (lf 2023667) (lf 16107044931)))) (node (node (node (node (lf 1597573) (lf 1080971125435793466) (lf 1597573) (lf 1597573)) (node (lf 16040419495) (lf 7379535399074901999670) (lf 16040419495) (lf 16040419495)) (lf 2023641) (lf 1153056760913526968)) (node (node (lf 13624500363) (lf 116558433779736) (lf 13624500363) (lf 13624500363)) (node (lf 12953526425) (lf 7600977402648716738632) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 17249067201)) (node (node (lf 101715631349909) (lf 8855301933377975222302) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 7231916385199915925512) (lf 1581121) (lf 1581121)) (lf 16175145161) (lf 3359067)) (node (node (lf 10773348921001831055364) (lf 1080977171810222158) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 1062977066146562152) (lf 5302231115) (lf 5302231115)) (lf 7584211053) (lf 954870333990141982))) (node (node (node (lf 1122437) (lf 1144024269602144328) (lf 1122437) (lf 1122437)) (node (lf 7583703081) (lf 7822347328837284118582) (lf 7583703081) (lf 7583703081)) (lf 5973286937) (lf 17114816747)) (node (node (lf 13892706439) (lf 9297996766251510611992) (lf 13892706439) (lf 13892706439)) (node (lf 9224218816401005428890) (lf 9298167931624653324364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925349) (lf 3547567)) (node (node (lf 1532059) (lf 113260972589096) (lf 1532059) (lf 1532059)) (node (lf 106115288670369) (lf 792721504877281294) (lf 106115288670369) (lf 106115288670369)) (lf 16846250155) (lf 3260781)) (node (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 1153049060572987452) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9445818464107210014896) (lf 102266125443130))) (node (node (node (lf 11208302727) (lf 1144030864524427348) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 8855337977568157040698) (lf 837769598262853778) (lf 837769598262853778)) (lf 1810643) (lf 139105067245805)) (node (node (lf 46730922074117) (lf 9298239960631389061144) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 122607895838776) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 3162411)) (node (node (lf 1810581) (lf 12483657786) (lf 1810581) (lf 1810581)) (node (lf 97926681115941660810297348) (lf 855774099891798052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091565) (lf 3359103)) (node (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 794701) (lf 16980549875) (lf 12886237248))) (node (node (node (lf 110512261111941) (lf 819749700382408728) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 7600959383852160712768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 115457101795695841518534718)) (node (node (lf 10671546515) (lf 109961766567966) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 6493920521460625080328) (lf 106115691372703) (lf 106115691372703)) (lf 6912794663) (lf 3195197)) (node (node (lf 106113677910169) (lf 900822191598796858) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503843527) (lf 140749435043890) (lf 15503843527) (lf 15503843527)) (lf 132507192090831) (lf 1135014318682636312)) (node (node (lf 15906218155) (lf 116562057658446) (lf 15906218155) (lf 15906218155)) (lf 134704470204565) (lf 17114783987) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 954868685058244672) (lf 1597575) (lf 1597575)) (node (lf 12819161231) (lf 9297996782744185028662) (lf 12819161231) (lf 12819161231)) (lf 1728663) (lf 1153055660596461752)) (node (node (lf 1679493) (lf 139648178307096) (lf 1679493) (lf 1679493)) (node (lf 34638710399019) (lf 8855365006862502707272) (lf 34638710399019) (lf 34638710399019)) (lf 1843297) (lf 17249050849)) (node (node (lf 7969714099905612644488) (lf 8855355976573503766558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738222010417) (lf 6936804508817045258248) (lf 35738222010417) (lf 35738222010417)) (lf 8855486620552901755048) (lf 3375457)) (node (node (lf 774711505958748292) (lf 1135023665873649748) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15772278987) (lf 1153024869706203172) (lf 15772278987) (lf 15772278987)) (lf 7584210993) (lf 1134996726899245086))) (node (node (node (lf 1220741) (lf 1135019269370642508) (lf 1220741) (lf 1220741)) (node (lf 16174686381) (lf 9298113876334496874550) (lf 16174686381) (lf 16174686381)) (lf 14564368537) (lf 9372081034555501134010)) (node (node (lf 122889) (lf 9298059816646293913624) (lf 122889) (lf 122889)) (node (lf 173731159212093) (lf 8855392031758801862734) (lf 173731159212093) (lf 173731159212093)) (lf 1925351) (lf 3522841)) (node (node (lf 12550627467) (lf 139649252048936) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 1062937482520002574) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13429788193594314408036) (lf 3342703)) (node (node (lf 31339370061861) (lf 109963645616186) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 8781713156148537688168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219) (lf 123156846370912))) (node (node (node (lf 13355835527) (lf 1135039060579942512) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (lf 2056415) (lf 139104127525053)) (node (node (lf 14295441557) (lf 7600815249972386922526) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 122608298491966) (lf 35738356211743) (lf 35738356211743)) (lf 15906709733) (lf 3162419)) (node (node (lf 10551960982613777399830) (lf 13825835086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 792727003643379754) (lf 125908377215173) (lf 125908377215173)) (lf 130307497500845) (lf 3506559)) (node (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (lf 925769) (lf 16980549845) (lf 13825761358))) (node (node (node (lf 900812293645844612) (lf 927836091439497240) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737953558569) (lf 9371846814931498893376) (lf 35737953558569) (lf 35737953558569)) (lf 16980386013) (lf 140204310388927)) (node (node (lf 12282159239) (lf 123155906297886) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 792721504474628104) (lf 140200686117023) (lf 140200686117023)) (lf 15638257831) (lf 3375425)) (node (node (lf 15101075617) (lf 1080966176693944378) (lf 15101075617) (lf 15101075617)) (node (lf 7047028805) (lf 1062950677867495480) (lf 7047028805) (lf 7047028805)) (lf 16175194343) (lf 107213927727134)) (node (node (lf 12684992677) (lf 139651802185806) (lf 12684992677) (lf 12684992677)) (lf 9003002017000365523092) (lf 16577781943) (lf 878307492667850806)))) (node (node (node (node (lf 1335443) (lf 918844288233209928) (lf 1335443) (lf 1335443)) (node (lf 1071961176731369638) (lf 7822284278442500816950) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 2023623) (lf 8523833459)) (node (node (lf 2080497675) (lf 8264961083723387158552) (lf 2080497675) (lf 2080497675)) (node (lf 94905178124558541550600218) (lf 9298113886230101524552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1153045214564942040) (lf 17248952545)) (node (node (lf 7969822190145161560200) (lf 9298239963929923944478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047702576) (lf 8707691939896383438856) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449960491) (lf 3514795)) (node (node (lf 1368103) (lf 1144046258291196016) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 8707691961886615994416) (lf 130305886871749) (lf 130305886871749)) (lf 7584161841) (lf 918841537642201128))) (node (node (node (lf 13221666949) (lf 954876383787122766) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 7379562422871689527354) (lf 132504104607917) (lf 132504104607917)) (lf 1777865) (lf 68726792364093)) (node (node (lf 1204243) (lf 8855355973274968883224) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 9298239990318203011150) (lf 12685107373) (lf 12685107373)) (lf 1925315) (lf 3490079)) (node (node (lf 1269909) (lf 7600923341861002149928) (lf 1269909) (lf 1269909)) (node (lf 565315) (lf 792721505279934484) (lf 565315) (lf 565315)) (lf 132507057873069) (lf 3252619)) (node (node (lf 57727112224777) (lf 123157785346106) (lf 57727112224777) (lf 57727112224777)) (lf 6510207049) (lf 16846315699) (lf 12214255651))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (node (lf 93696104730988573316399126) (lf 8855364999165921312826) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1728667) (lf 9445872513899808129212)) (node (node (lf 2080579607) (lf 837764099294576670) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705591) (lf 1004407182319927344) (lf 69823216705591) (lf 69823216705591)) (lf 16443613413) (lf 3359031)) (node (node (lf 8191075032088930599054) (lf 16912842876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 828759099197292592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298226494919463764140) (lf 94568939978776)) (node (node (lf 10994736881380117200906) (lf 138551887888456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1728707) (lf 2023543) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 1135001674298916888) (lf 2885804043) (lf 2885804043)) (node (lf 1405154423445192728) (lf 9371864829330008408128) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1810645) (lf 9445881518900173848766)) (node (node (lf 10330428896601853558792) (lf 7084369466302363254814) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 1044923083607834632) (lf 12819325087) (lf 12819325087)) (lf 15503777959) (lf 3506497)) (node (node (lf 319523) (lf 954873083708735560) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 1098981673909780540) (lf 119310502109321) (lf 119310502109321)) (lf 17114718443) (lf 13087522846)) (node (node (lf 11879669927) (lf 139652204838996) (lf 11879669927) (lf 11879669927)) (lf 974931) (lf 17248985321) (lf 1008913531129298998))))))
set_option maxRecDepth 524288 in
private def p20321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbf409a8bcf1995333617082a989160aa2625c48b1895332e24a80f5026a059a664c69d047a0cd265dc39308cd2df6243846d0c3632ea136c56516f909ae135842304d90aa61548156998f035c07684370231313e24a8c4e998b0acc18e4cc382ae30741904cc198360c7a5fac3dd17e91ba63a586e8997f00bc04d46df8ea21b7a62ac47f18a932262bf85ef8bde17cc26446b985ae1ae464446ed8dda0ad25f9c3dd17e5311e2258c528e07123c21c849e8d731ae41598c468e031c0c3804cbd80c6041263ec48d05c631f265dc66918be126a659c48f02da32ca65ac38b196932e617282bb06650bbe09482ee996f0f842334cb585f20aac156824d18a132ce07a8305177532c60548022995f17b43084cad8c36314a650c5091942132264ec2bd1939328629e86290cb12efe24a8bbe98fb186c650808a977f0ba45df43f588fa0fd238fc56104451c7637b86ff0ea21c7c35c871d18fa055a626cc4d01be1c840ab86c18e061b02655c2f904dd1b863a086e099531c6c35ac7410d69329e2f585e70991329623c8c8c99470c7431181270dee30be3a88c2e9943047c6294c9f890a18ac161865c983f307c0ab47498e961d243234c9d8c56197264dc6f70dfe1d4438f86b90e3a055c223849a99330b64624cc4918b1306e60d874e992f15e41d74c9589260bdc5dd4c6f98de1ae2649c42d090e049c5e38156992318bc31684c898cb0f8431685c08d7f1afc632831e991f124c31883030d0132361ee83f499170d441f84c8981ca30da643c46d0dee1d1c18f859d0c8d2dce5b9831716c532161ee83f099071c7c38e4c81890a196236bc4810a46168436b4bc7978e040a63fc0df186d01ee249830b0af619fa03cc079000e01ea615c509185531f61fe849a98f717442ec85838afe160c2644c798af619e22b9c68b0bd2124c2e785d50c4a15ca63bc61509b2177263ac61d05661912639c4850cbd15ce33c856d8ada15cc2644c7188860462636c48b18d931be3a88716985f122c61742ef892a0bbc07a816098db126c38b8751185f1ae43a78c2e9853110c6144c31891630c2635c17508f20542634cbbd063a319e38e8c658e3e1bfa610c48f02ea3082631c43f0a1e185261ac48f087630d2630c61b177a314c62fc71718bb1d443a74c5b8902153432f4c598916179416c866898af1c5c5de4c5581ae0542629c48b0bca0b8c3344c5183ce1322627c2fb01ea2efa61ac17718693136216849a989719a4624c74f188f1d4437b831c988b0b6c2468c3188da305c618874907f61d2c38c849a9887179416c8c30988303540688022987f123c6104c3d86d20e2261dcbdf0c8930e63a58748986f1234169812702ad30d623c86a3094530ce1ed842707da2f845de4c318916186c60b86690e921d2c3a94c2f82ae10143344c2d860219ea175c6310bd2124c34782eb0cf5308621d8c2097bf2f7c3a44c2b8bd2124c28184c90c5e15b433c4c2981da0462613c3dd0bb214a42644c258b9e17542644c238e3e1afa610c4770d2e128a60fc31d183b1ae460dc7510ded306607685f504dd305e30d864497db123c5f64c15886a18420c7c02d031d304e219847f07e5304623d835107e51cd627f84fd08491b0e2fa867a80b7061c27f805a8d6f1adc36146d789ae1572362c6d70d891cc60c5873080a7014c21246f38e6a1bca607c5ed181b10fc28a86129817062c2de82528753062c2df8252832305f40c843a387460ea4233453b8a3a14ea604c36d00450d3e19f83e7069d301e0be807f03b21b4439f86c5032106360be818c980b0b4c16888e88c2f10cc212405b80b606b21f7c03f07dd183e307840f0c2d1bc617382a68d4f1a9c00246d78e7e1bc21b2c343074e0d921d2c3a5073e119a35bc7430dad1abe08286af0d6d198e36c873f0da1196e32d84530cc5066e0c2819a8e7b0d0c1b247058e0a1cd439e4199830a0662601c4e717e3061401c819a8e6303145f846ad8d5a1cc2600c185008213a40cd4bff8e5614e2394cbff0a3a1b5425586ad0e512ffe28e81da97fb156c36dc5250a4e119a354c6a90db52fee36786ec833b06140ce4bf986860104274836086c70d0c02084e906c52fde0c284dd03311b3e3a186ce97eb10cc5f9c47f07e92fc62de8254832f06140cb4bef8e7e1b12014c4cf005206425f6c473086212825f5c7510d712fa65f48beb15260ef454b4beb87a20f1c5474be987ae0f2c1e08aa897cf023c2334be5899215d42ae4bdb891e0f74218842497af123c21d869f09452ea62478bda82bf04a40af4b9f89222f5a5cecb9d0b3e16745d44b9d973a16645cf4be3855e0e2e31a8633099104ce0998022870f0e2c206838687df0d0c1f784e506c914ae0c284e9033914a6295852908cd04b6095812d00452f8638c870b8e961c2a5efc74b0e3119d624984250cea119a201c405080619a25eec49106d22f6e1c983b0858318ac0f082c105592f662478bd786d20ed25eac48f08ea127a5e9c62b0cc12f461c983aa979f124c2fa86310d022f3610a82ac979718c42df8254979304145e3c6b90ea21aca5e2c28908860472154c669023f1afc38f8756822b047c2088114854f0aa423282a6978715042a984c89783150c2aa84c8977f04d40b04bbd890e109c234849a977704a40b0408b81ca055a043c0870116119a5dcc0c504a5) (ReplayFast.packedGroup 6 0x25dc28a8d6312461af4030827b19e131be06f8275051a248c03081050d662fac6b1894e930b31bc5de470792a205dc383498385ea334a4b2c68f050617d463b86aa91c323844b2898318c226126dbc2f50b0e19fa6dac4f1192136ce21181669b63092c0114daf8ec21d7c34785e905d621c46b1886f05e236b61418d958cf619fc6ca8dab8c2a18bc31684f109b213226d4cc910cf1369e17589609b4b14146124da38dc61b846118755011536860d189229b3f049c170862318d936760d181d09b3705ac46d4d998d12189424282c90cb9365e03089229b2b1a3c3554d938c620aaa0f3c1e70559356e0938d5a9b230bb419a4d8f9b1e21e421689929b1f10a4213887a9b1b14d44aa470787b2256a364c7070d91362e27083609a2b039468a4d898d1a1aaa6c3cc830935361607580769b0715342a383609b0318c43404d7f86d20eba32ccbc319da1962033c06701d6359a29ec5470a7935f6221851105221852650c695194135ee0b380a9815202b40114d79813a35de1c98d2897ff12ac5ff4d758d1617a430a4d738d0618946b8c5e90cf1344e2428d129adf09342e04d6d881a108408d4d6b8bca348a6b4c50d0991359e221829102353596274873c9ac70b740938d0c9ac3179c1284d5f8a4615726aec41f076d34f61ee846707e600ec1d08d3c9ab70b846794d5980760d826abc5bf1771058621181609aab11e46a9c439094135460948d4f81ea0c140b04d4d806a01d21abc4330bb20d5c6424d4b8bea0c243404d498a2a14341b04d15824e34526a3c6310cf535163aa80e1080d350e30d86669a830c1464d4d3f889619a269ec087013534ee3598c4797d63174045cc4701151ce621887389a730e5c2b783ae9a6f04d40b34d35806201d25f2cbe508cd34ce1718d2f18a534c61b483b08e6f024c01140f781ee1cda697c7571846056a696c43b0d3e127a695c43b0d2e127a694c57d07652f865de8be107d1194e32984669a4f317c24d4d2581de008a691c61b0cd134861858cd29a3f10440af4d1d89ca0d8268dc393075d346621d8d1788f2128268ac62305ba0aa2689c12f05860542688c0ef0191343e3008c8c99f7189433e4711800a1c4264dc1a304e530ce0d181d49857189433d456d8ada19e2613c1a304d52f961ca80228ea317b4309474b81ee1d1602884248e870d6c642474189be1384306841f07051ce6239849e8e6f03c401147298c7233ea393c5d1184d1c962918be48e470604394471d890e326a387c4870e3914ae3458c2a849311a46194247807214aa0c7c4d5031d00a60be802882b312340ac41838306091a0d0c183049105fe0bf81a083bb06040ee41d9830207620edc18103b5077e0c081de869b0cfc1a643ed87b60fb21f4c3db07d119a6245866882ab12340aa415b891a056a335c48b0cd5199e24586668cdf122c337470d8e8a1c3a377c7450ddd1ac639c86b0880f1d0420347098e961c2237ac7510e191b9e3a886e687231bd41c847138dea1cda383c6f50e0d12ae3a184aa8d4f1d0c35344ab8e4612aa388c72709551c3e39284aa889b1c4c226470d8e1e1132384c7110899101e386840687231c241c84ccd8c46049c6664d0d81ca055e2468156991710cc23d8c8a9a1704a40b480e902c119b6245866c87e311f41f84ce58886339264ac16b192930a61448c2898270f746094c0f850e303a0afc49502bd2f2e0c58bca8b830f842e040c987c603220d6c1870359128e24784a28943123c250449f891e127a1fbc3dd07ed0fce1ee83f287370d1c1cd435f86860d7a1b0c34306c10ec624883b086e70d141b941e9831207a21d9c49107650ebe24883ae876b12441da43b789220eda340c4930d0119e624986788cfb124c33e425583160952129c18b04a5093e0c5824e84a3062c1284bb983162ee25e2c0ed1789059624a8164977712545dd4161892a05820b1c49502c519ee249867a8cff124c33f4d09887211d2177c16b05dd334e3128cd2994318443078cd50bce3282683c12901ea0c140b3c49502cd34162eb86109a070dac2124b938a6a2e4a680c01301b533fe2168bbd0d5f1abc3904c9381be324a2edc50f0c190fc61ee85db07e115b62ed85d30ad914f629e85ee99fb12441b4842499f7199430d86a50c8a143c2e18612985b124c2f48c2c99f31ba435d4475891e11d42504cf78bd21a2c67ac493185b18c4616449b890e126a679c48d01be055a678c6b50209306e60d832099df1bdc18f4ced8c52189c2644ceb88aa11943304c7987f6312a39fc6850c4a1cfa3a7c75109161d3c334473f892631e236cc73f0db133a634a8625092617a463c4ce78c46122c16f85e50cd131b663683fd07f60aa2672c5ed05121852361c49506121b0a1f5c3db07d5330e2468cc299c7148c2f743f5886a0fd236bc6d70cb5338613b822d06411c562eb89588d5717a43084005800a1c543554c4d891a313266fc0df0205022e24682e30115325e1b48c96820f09f4436406580c2019443940ff820e0ff407f4c658c1a31946154cdd8d6a1bea1fac3dd07e9322e1ee8c8a98230f746084cdb8e421c041914cd98822108c3084cd78902153432c4cd58bd6140c30643f186ae0fc2669c4930d0617a433d43f58bae0fd2668c6f70641333e34a8c5a983f123460f4c1d85a6037c18e8c1d186d332e61c86f8979f)) (q (ReplayFast.packedGroup 6 0x10ac1b34de38c3631b2481c4691b3d13b617182df1205011602284ec9bc30b745234ddd80fe0772570c491092a02146ee42a586260c54570407d80fa37720bfc2a50619011e023817e89db13b40bf45458a8a13226efc0850165377602580b29bb710f4251425f81ca0b8c6d1825e9bb3110c30a4a8f9bb22a4c1df8aa887a70f341e183d3151d37661dc83c9152d375e291855a9bab10d423e85d7190915d62ba836f075d0d6e23d83930a920d6c1d54dd389ae137c306450d8a1a184a6e8c03509b60e041b04dcf81ae0fca639c47d09021cf25adc4e109ca196a2a9c4810aa6197a271c62518e50436086807285370b745d041c985362d6a0cbc1c9032d066627181989b9b11cc21884a29b970f3c1ec88be8cfb0bcc0b582c9067117ce33e867f0be63242289c513187937260c3818503a5371e01e804107e5371623f8c8486cf0d9c24d456d8cbe15b432e4dc388da11ac4f54d8d9b1a257a6e0c47f132936fe0c58189054e1f226dec16508c610841db4d919782197a658ccc91b222eec094816301b203cc6584dbb88a611541564db9864e2db21ccc399004530462198c109b5f149c1cd4da58192008a6c9c03700760fca2b6c6250a7a15b26abc2ad1aae0a9a099ccc902ca058c07981329b2311fc5dd8cc902521044079816307e6021401d802292fb00e44be4d8f8c3a1912644cc910cf6322433e4d29885a126a692c12909060542688cb5d16c20a645ab4d01826a058a4c2c9851a1933e634e8c5a99c717945be4caf99f20a72364c16b195d0d36364834c826304c46884cd581de2efa657c485195d33260778bba995f0b2464bc12902a131de2a7865e982707841534be188c219f25e3c0e101be23a24cfc0f31a49058622a845305ee05844cec2f70cf525ae15c896a933714d430e8646933302c40b1499780be0e124cac12f05760542317c0e5178e34320f4c1e9042a18bc3404987932a261c4d94995932a271416e88fc932b0b7c17188ea930f261c4d04993800e34020cec4e70339261e17088e88d8b153c0fe44f5888a126a279c4f509e610922d4c5a907610fb623483ec8b53086c1d742b789b216a20c6c18d0d8a0ada4c0c54d0a9e026a4bec4e303f206724bdc0e1020525d6654849a92d70b9c472c1e10559238e0f082ae91c307942644881806e036a43fc3e7176121ee158815090f30b5c072871d063921ce0978d928f7b0d6406c8c128b6b1b3c0ee42bd857a16d23ddc2830bda1d023dbc4810a9a0eaa392c43f0a1e0e0a383c4df19c5093612685dc8013002403a464f850632ba2dac2e5066916a626b865a8abf1b540ee401992a205dc00c42418bea0e8200cc70712a2090400c82c912ba0a0c1768cc88033363c2af895b02d6006443c885d10de151c4404019803225622a3cbbd06cf311c38b401982d6236c00c8699059212141b38547059e0c9c3dd84610b52170c32787b908d216d435d870b07d20d241d545b581be056c3db809d1a5116a632d860f0a9a143c1c6454780320d9c34c82c90f7a189c2a3864f19920cbc30285b48a8f1a6432d854d0a8e1c9419a85a90c1d1c9619783cf07aa16cc287897a8a8f1a6432d85470a9a0f3c1e287b30f6a1c944c347bd85921eee66787b9879e25521c6c3cf07aa25ea1b3c0df08d20f6c243899f12d625dc2f2862305c6356c09386bb0d7a308c38484070eae0e341b3866f078a15841d7898e8033257434c8c9f0b9e0b24315812f199e006417382aa8033094c00c800b01351ede06f8cf302b6049c05189728d1300d439e4679868e119a2afcd990592121434486250cbe17a46698679064e148c2af897d0f72266c3db85728abf10fc63186150f761ef46d243a18af619fa120c95102d61c1c120887910f621fc43e885d08d21a841d0888118c221bc6cf82830abe21c21d0c2eb10e2049c30e83a11b5e10fc1ea88728743124c234848707b61aec384838d07aa0f144398c9710ed09064a8816b11b61c1c6c788e304820e844a888e5132e264c4cc899508da23846cf897491cb25443838d8f11c609041d088e512b52596141823d1b212396234895d11c225841ea8d9f12dd238635082830abd0e864a8816b11b60e844ad895102d60f54470455f85760d52120c8e312a205ac3838241050617b43a089951336157c47347418d42318a2afc5ed050611a42af88e518c61d02472c6a10e83267c6cf89768abf17b4141843f057604bc2af861518c6142c28287bb0f7a32d22afc6a112b909064a8816b11b6238c6c782410743265c4c98969133217941718b7c8483238c6c7824112b50d5611e8980848310fc383895108d22594350850f04822394631860f083e170c1c1834917c1090628786a1087e0aec097835518c6183c20a841b083e17ac1c183890686139401a873d09060e9c1d085b508ce090463b838a86ab143c350843f064e0cbc14685b30b6a148c3a0855f133a183466a841f0bce0e0c1c4834306aa132463bc01500e526762ee85bb0b7a0aaa4c0c2e7066925964cf899d18c225aa471c9510e0e238c17889650bd21a3c33f895b12fb0f541e289810af225f24b2c5e90d1e0bc433d862d087e2592471c9510e0e238c4ad8c6f87aa254a472cc6f1299238e34785e902d6363c63b88e511ce318c19383c50cfe15e44714c77929a037c21f868f05d617a46378c630c2a) (q (ReplayFast.packedGroup 6 0x2740518d7714650ece1c983b286b70f7424883930aea0d6a65dc49119753b2e6b1888299370e4c64d4e4d81563932377c1ab04491b2e37786ca9a730e4c6bf4c5b811a087a5e8c4850a9a0e4c5e88575028e316c5ad8cec994b055406f889686b70d6c6524cb7872615d424883691a7232dc2a4835317a132de264838b196d3b260a18c109d8f035c08a4ec589c21cf25a9c12f15c506c65a981b116a939ee0d18e7a9d871c3c18f472f856a1bcc3974ec187e634746464e4f85f2393a5e1cd870dfd0c5616982db138906ce5e18660808b06cc022431186220c545b04ebf97d630da75ec09d17b92de65b98b789d77062c0c482a69d732d6c39e403d807a394a75bc9b917ba26ea66bc6850c4a335a75ac4530cf53ace27084df19093ac616e8c4c80a7015c0294c4d88da3132757c04b0045228606f80e511413ab6255873a9c6b068c71a4e9d8966008a35fc6311d39129e118831e8343068425381908737025c07b4087810e0e6a0abc6bf02ad3aae2c18e7e9d53068c2fa830704e53a9e1a88dce9d4b264c69a4ea38826119a750cc11012639ba70dc2310146386a737c7bd1cde38e274fc46d09353a762bd8e7e9d37161c73f4e9985b62df274bc22d06453a5616982d7134128361718a0c9d270afc0a84e5580e2144a0f6c1ed1ca93a4617c8e3086370ac418d4e8f88e231d2746c2b318852f4e1618bd28a6314c41cd4e8b84620c8a652c38b08cd10c62188ca49d1310e41b4838498130d146044e8785f20ab2742ce2500760e122f7c5ef19e93a0e2188d931ce53a0637d83209cff17d41838680874317d418383a09cfb024407b46918d221c0a523c5f5060e19fa3a4c61b0c3a291a39fc0e5183d1b3618e8c1f0df2112c3a4453d8c4a1a1429e873e800b00143664e7b85f20892737c0f71cdd383e26184bf068e383a145c0d71b9e05cc145811500e200d41004d658082359273ccda305c6096273bc0c504a939d62fb85f1178139ce2188ca51a3a37c2738c13f08cd39be1b68616947739bc17082dd147539be53482e31425103e207841104e139b673584e108ce18d42ad4e69851a39a2735c4e10a4e156a734c23906651a4e11a8692968b012c03940fd96ee2d1407e8b009ccf08bc4984e6584d609cc07882549cc703dc01181a904e539862728e5f80761cf272ec5f50cfd102e20584669cb7137c27083f69cb312c425e855a9caf08d4199410385c6040a72ac0890135394e273819a9c832fd4720437186e20eda728c47f08cd393e0f082228d63078410f40bd8d6202f2726c0af0045392e04e8a8e9c9314fc2644e4785ea0e82349c2ed0665090617886930481391611e833890070bd419b453d8a7a197a0f4c1291776058c04281e8900320044018022809f013c03b4be7892618c45f382ac9c8708d419a4e4197f20fda71fc5c31a6710dc6994e3d881e10446d54e3b81be3332629c2b3183918be115892282070384081862f0d66112c62e8c529c73034c06c8022858304bc17c82c09c6f0acc4af4c2b8d0e30aa71ac57b060e0892440c88102a138ce18086311c6304bc15f88e49c5f0d141ef84248403373c21b8d1d1a6507fe10081ff04e538b607380c880bb03ac02e4e2b8316061c1384e29882a0f8412a82709c4f0b6c16a88ea9c4b0e241c28e2389b61cf270fc47f086e387a64dc57d1afd1e0e18385f501da0a1464d47818f021e0c01147978f2e1e640114e2181d601a408b4e1f9b9e34cc2728d9306c134ce06b8bf2951f15f45cf471f813a1c7a0f4c0f30186008a046c08d03d113b60728d3287a70b64276439187a62a3a086c03102190d061a083909c33124c70c41978c3631620c7c033032d05f60be818e82df03a40b74df1886237c26edc1751bb534ae23b8d2a87e310cc1f84e1d8c360b6c6364e0b853a1bac3748c230ea6382a70dc6bf02b10e661da83b306e20e625dfc12902d205420b7c16f177d185e1ee86168deb2fac246861d186e049c20086f49c330f7c1a284430bd210924cdc2b313352dce5b9831106262d7a70bc42d0852211a70ac6a10679384e21a8dc49b9f11fc6e74e11859e0cca707c63708cd383624888309c17049c704c2e11c0f19a4702c40502ad380e24983df068a37de2fa8df6906312141a383df025e18ac2334821868637543ee47b78e4a1edc41883b907922082418c831077e207a3dbc343068e1eda6e7c4371b9d38063128493068e0f7c242812908cd1c961a183450e49072e0e58bf69bff10d46fec47f07e537ee21a83f29bf3110c1ef83450bda37de07684249beb03d41394df38d1635c26f8c47307e536ae0d182f904e536262eb8c9e9ad3141c6b4464988761a342f48d890cfe36ac33d46438c8611143244ddb88f2376a62fcc5f19cd336e222844b18992b9636087590cd515de0b9801886cb00ec27083648ae315dc2b884c895a7068c1384acf959e2b4a571c18b03120aba12fc5e504bd1ade35b81a095af013c0394acf959e2b5a18bc42706cd0a96152831695bf336c5de431795ca2b7c18b8ae29bdf08441574ded824e33ca6f5c5110d4937a625b855c88b3116422b88e489f713ec0d64de195c2088a68ac04f00960882488cde1122128361708a0c95b714740ee4ad98bca3452152c2a515b60c4456c4acf86222b3a6f3c46d1b3d238e22c845709261254471830c9bcb) (ReplayFast.packedGroup 6 0x11b44ef42ab84861c5c5de8153092e05e404582ab021a1eec53288ab03fe2842155c3d50aa62294152842d1d3e2942121cbeb0582153404582ab1936090c5de83c514b5090e0a9849702f2090c06f8349188e0f145304349885a1c6c35a87190e160d2413a828d050604140308938869310fc28786a10e82183c20f85ed0b860e0c1a48a108aa72ef41ea8a4a8a9b2fac0a9849702f2043415582c1824e06cc1608d77013a32922a0c3d5117215d455242c197d606cc44b812701be055405189f6821b10d4350850f06a230441c38383083e014430a828d02190aae0a9849702f2022c0a383d514a6311c3508965141d0a9635082c90a9a175c32d424d878a0f545244243878a22a20d9c12718ba2fac3118e0881170934045849310620b0c097862b15c6120c3418c9f0aa6150432f408b849a0b0c315808b02e620740d98ccf048506ce152812f049a18ac1618ae30116120c66787f70bde124465d883107c216142c08c2503650a9612682c30c56022c0b98815199e0aac121c5ed051203b416182f9058236ac4158243054a20c2155c7f7058618ac667812f09060aac2f7c5ef177a0f1442245ef8e2e0f144d48c4713ed0aae2488cbb055617ba40ac24d058618ac0458173025e120c40a8491197617bc418841505560a2441542ab84a637bc15548158fee0b0c3158ccf102e17b414483c5102a20ae097862b05862b8c41548179df21c5c1ec8a8b188e28823fbc0d707e90d763fb8ea715710936126835d0bd21cde2c38eee86bb09341e28e3312ad093604581730e6e3b7c24b86a5078a110c1ae824d102e26c46238717177a27f240bcea707aa3b4a1aec443092e1a94126835d102e212c2138e9901323bda425c61b108a0f641ea8a35153a3af4276484587b22ada40bcea71de10d767798ea714e5093607685ed0512339430884d9049a03b41ae424d849a32aa39bc08b02e61cdc40b808b078a110c07682890bda212c71784911089212e715882b85f236c240ec08b02e602644a8481b85b630ba40bc12f0906205c40d8a8d158e28f45de80e505ae1c5c1e28beb158635e40ad481b878a206c38b8bbd1096213455c8cb707aa2a7a40dcbeb18ba311c5118a3305b620660ac815b0896100a40bc12f09063a9c1e287f707aa20aa3fbc3d515311cde04587f702860a242f680ed1c56110c0978ecf0236205c392806900da1cda40bc097102d0d766e780d71d4e0d7408d881785f236ac13981a900ed1fde0458173025e120c751861908c22a1c76687f71dbe11b440b8c6106ce13b4215809d01322634698897e902f0b6c40b8427177a3a6438b840517d631740ad866b013a15841d9809912cd205e04c89688fef1fdc542881d103632dc1ea8a768fef11b477a87f718c2205c40c8cb71bc91fde3fa87f7196e0f5450c4ecd811605cc5438edf1de6026476d4a87825e120c6e78ea706860f147668ef1150d3b3609784831df63b3423683670856271a77dc7f506b62872778c0991dee3a6421589529d47022c0b98ef11d453bd677a8a809df32ef47684ea38132120c0978ea31de6258477b8edb1d32109c4f74edb8c363bdc74c84271db626aa77bc5e512993bd66308a1c9bcb287c6f28a709de727544d18c6113993bc60458dcf06860f140a38ef09d4715f47514ef1825e120c571809906b6255a415c82b105a0d6a54dc3d5078a2a6a777c3011b013bb628886148e9f1d3c37b4eeb97d63174335866d08963812774c5bd09ce177227ac2db0dee1bfc38e8c5d190613d4201423d850e08f2773c021001e036a772c6991b113b8e28286149dc332a408044df89be177276ec61b0c8d3b3640d835b1509094e1f183e104a533e613b8320993b1a2c2f486ab0c1a14441494c338af637ca605cc831d3d2ba62888c3290f310b413c887887471acc35a8beb0e360e8a1a4c3491d9928c61c983708117022c24b815305d605e22a4c0610a9110766418c23074734a42238cf283ff10b406f82e30bca0d9c66d84470551022e04582c30c56125c0a9817919f207fc15ec3d9141107fe0458153092e05e431582c319f204bc24182e7055a1a6464e865f14620a0c2f682bd03fe105c20e83a2946318ac161812f0556120c32f8c0b07c60e8c2488ae905c628c2394cc63087e1ca211ec5ed0a2238f4309408b847a022c0a9849702f20f642f6828305760b9475d87e91b63024c04b80f704e609bc0d48db0811708f404583d91125022e11e8edd01163b7e04c89609dbb10b41ec8e9f140d022e38b8beb18ba022c656c3d9135d152613d8104847b054c24b8179057608f41aac6a105060d5211ec153092e05e415d812f090608f41738ebb0a9232b438b83c513ea15d44464cad98ba0f144fa89a9195a27da76dc0a309d93b6606f815a8a9315f42a48ea28aeb10b474f454988c2346c2ba8345071615241d584db0b613a8e24883931d46346a2b4c46913c9029605285690e2107b620f83b4807300e40f64be581da17d47158493060e3064139825503520f845f24ed787b2298a33cc3df0cf13b5674f8bbd158d3b4e1ec8aa2950f1fbc1ad89f694eb2a1c1ea8dcf06a229d2539c3d507b229ca768c3c515010a16076828515a5305e2368c169d9f092c7164bdf8c3a11b474f8bdf0c8d3b3623483e88bdf0e4c75183b68a83150432a85ee94630f641e28a309467)))) (q (q (ReplayFast.packedGroup 6 0x342c4f889cf126208ac4d682cf05fe26fc67387590e020c6c69283bd13cd25ee0b4897a951305a407480b102bd2a1e0ba897a9507337407f42ab97c20aaa53bc51506f9288e17a828f0886288a0f4cd13006e0bfc0f44a758d6a3a02539c27d146d29c621d84a094df049c626437d887e0e2208ec42506fa0472532c5e91d6a0b02531c18b030e09aa530c16902bd297e1818cd28b5b14ac2d64a5b861602c4340846108ca0edc210816694a730546f5861294a3068c71a857b18b5293e47d82b311d5190e2c88642949704bc7494a49892637da521c0eb0e8929060438466947f061c0c48220946f01842148bc91bd915be2b78d7e915700dc4554a35885a2df2519cc0b0e9928c61798e44945f0bcc0b58332944f188c09382e11c15288e3478d94867b1a6411a833c94432f0c18f4a1f87f6361a2e5cead0b9528662f4868d19e928560b68c4e942310ec34b8998933710ec4ccc47902da128a295c52b0c5a37ca49cc46d085a2f0c49c4997860e19224c8c30719a526363468dda92ff0c2c685497b887a345a10dc207043616ca27ac6f709ea1c3c62e88b787f634fa382c0f50a351ade18288b68cff0bcc68544a984f23262188cdb30d01076e5bc8b7306222dc20ecc5e90cfd000e0ec81db0002000c252c4a509521adc0c843f79cb60fdc64683a7086635621a7c4d1069d1b6628586808b9b14746ee434f87ce0d3c38285cc83431b445f786d9034125a626d8e5e92cb14740ef44dd89ba2fc202cc05b035a016421245b78b6e060a49cc27906a5232613c897a885f10bc65e48b985e6266245bc0f5016222d60948166844b067c11241198232361408a48ad81ae05cc6e0480d8bca39e20e4cb8b03922dba0e0c2e7101906de0db81c08caf061474e819a8ca7195c32946c38c4a1a1436148ab828607a2454c3cf07aa275a452c1350c622f34647489b892a04a433c484f880a1d3a425c5ed050e36aa08fc2db0c3619ac08f8cf2908b05cc1408cc690870bc42fa868f086a36b2420c43b08f2127a41fc4430c2120f66fd85dc83832d2c5a681c116a120ae0948162836f20ac0dd81b716e920ae5b381bd16bd207631284770d0e197212ec5e504b9205e11b88158ae216ba406c23505720cca1f0c3dd07c217723fdc2fd0c911d0e09482e919aa0aec4ca888101b207a22afc5f50d01146e0b68bba87f30b64660819686a70b4466242c188761a3425142558bd21a2c6be415985b61fea086c15904aa04340b9808b07aa2ef41a983f91b3e2b64236851b0fee287c53880ed0bda0a24160451b977a29d21fcca771d4e2a221a9ca3f1d4e290a1a0c6250d06161c6b8425582b20d4c2f4874301160d0407682890582110c701828901da161c3c183071cfe0fe460c862d102a046c03b800b04a90d0638b8beb06821d0c0b9848d9ac6268a1fcc0af14610d7607685ed10390d4e38b83410e8605cc0d989d48683022c3a1817313690b065ee8d390432086c139424d8d1e17a46db415981160d4c1e283d507b220340ac824d073a2ef41608341102e0d721a0c2d3024e1234236861d05663a7c1fe83f9186e1aec3748709053e020c2908340858305645de808b06a60f141ea83d9101a0934093851b06ba1fdc41f8abb156e2a5456c86950a1e3394160451b977a0f142a68a9b1d4e2aea126c3c5049a3a9c5de8a5a82b30d4c1e283d507b220344158717073a05642af851b19d227ca415c08b10470f144dd480d82e6022c5208a6f15063a9c2878ed118ae110c5f58d63143a0a246ba880c902f1fdc41f883d102e2ada40ec2891c55146e04c899082b3049c169871717d6056404f87191872146a40ccc911d55205e2b98cd6902b120c06a8139018a2f2c5f2450b8a161414648455f836627da28dc1270dce11b430e82b30dea191c14f851b06830d042af480d83662a123fdcc5d17d620623ddc0fb0e87043424b815302f21a3c2f48db706a517c62ec84350e850fb621383ec8bdf17c46b74583873e39aa2c0c4411c41154e23f8d3c8a9b11b470e439b88e2266a1a9c10d02a6125c0bc8483073615341e2843f0bd21a3c17a867f0cf6118431683d9108621042c183531ba60eaa2a6c39b0a830f141ec83d5152d0e6e0a9849702f204341a4c5e90d1e391a155cd5d0cfd090e282860c82ab0d443de8c110866024c06580d31812265c080410d821a090c1558349112e043412182ab0692049c06f8ec907b22b145de871717d6055404e80a317ba2b021a4cd9f0c460b842368469078a0d24764888e869310741ec87570cd6158469c8ab7157e175c64542ab82a6125c0bc810d04863b7c56c8d9f08da11a41ea82ab116a226c45b82a5886a0a92155c3d51b3e11a42368ad901be0f646668a27153a2a8c2ef8283086a1a646824243821a022c12189c501160aac1ec88ac85573b240a9849702f2022c0ff83d90556203c4068a1514c62f7469c82830bda2ef42b087171dd60b3c0558219073609ca155c3d9078a297a121c10d0116090a152c6990bae193a121c3d907aa293a086c153092e05e435082430e2e2ef415582a50e4a04343dd834907fa0fec2168ccd11910d265de8e9f078a0b0456c884f1daa2f4455d42c1946e1fec5e88a2e854b0aac121871707aa2ef40a9849702f21a8415288b5104620942168e9f078a2a7c5e88a94854b0f5415285411b3e) (q (ReplayFast.packedGroup 6 0x11e4094899914221a34707426d85521f841368295097e130c0b88c3f0c6e11e444d438f85521e4c09e8a870eb90aa61e287d884db03a470c414b8e4a20b209ec3910fb21e640a587f105aa0acc30e84a90f0204f41368127189a1f82136c26d04fa187415984a90f020b543c987731862170c60783bf0f1109b616a82b30c3a314c18e8c4b0f261bfc1fd8c0a827b0f7c3cc8639052a0e4424787d908f2383c090814b0fe20acc30e80fb0912003c00b826d071e11c41dd82a90f2a1a7c2858bd70ee601cc09e8061164d0aa616a840305521c22136c3df0f3218e414a8391091e1f6423c8e0f024210ec0a587f105660d0c25f84b908de1e6c3c6878f0f420fcc2c4879502720504136479b98a6047c13e85650fd2142c3d0879e8f03003c010801d002e1ff43c085df1c7511be237879b0f1a314c654827d106a142c3cf479b8f361e8621d869f17a91e6e3cd87950aca08c45ba479b88de32a43f4414b89860e4414a84bf0f3218e431b87d9113611e4241814b10aa0ee441d414b8fb20e442618295097e1e6431c8637113611fc23c8483056618741a182d50f36211c41984a90ffe323c21f882706960c146a8814b17551e6e16a84c3052a12fc31c8637113611fc23c8e1709060acc74f89390f360ee43fc479b8e421c0418e827d0e421c0418e827516de0ef43cf47998fb20e4414a84bf09861e843cd87990c6e226c23c848310a60ee441b479b8f421e6c3bf47a3850e08ec574479b8fb20d0c6ea879b05aa1e8c403882f104a2ef438b8c5d10421edc414482f877e1f62403c79b0f461f6450883c1104d1e8e508843f191e1f841a18dd505aa1f643db87a30eae320c5de83c310911e8e6738821135d1e6e3d083910f36216c4c88a1110aa2ef439087010f461edc42c47a5850e2dba3d1c391142221543d182d1100e323c21f83d5105d1e8e1c88231064209d413c827d100e2dbc3d247a18fb20e441698c7f17d61b0438b875913361e843d1882110aa2ef442848218c46159433547a398fe2fac38b899b0f421f845de884d0f6e21223d0c7d907221fc421d848f133631fc360875905a6054c07d862315b219ac410856515c61e8469582d301be215c2858a730f45266e1a18dd50fd926461a188511baa216a410c5df0bda201c16a86688f432084426439187221e844c882d3024e31343f087d9003a005c3468479058202cc15980a3028e2cea4c8c3910efd1ff607d800f0042007400b80f919221ff43c089390f251ff615982d3024e307462682790ffd1e861c885e9092603ec01080170f4203e45718c91086a1f1416887fd0f32214c4268985824e26123fec2d109260d1c1ef8625090a119c3f081210efe26143ee47a193221fb21c8c7d90f420e4470083c510a518261848cd287231e843f082b30fb21824237861d177a1c6461c86470a661ff42f4807b195a31dc21f839106860d1c24183aa80f717a403d47fd8f4232dc3fe407b8d1601ea3fece010fd91e8621d868d13311826304899b197a1e84700884c8f43211c2f489390ffa31dc21f83bf1049182665e85e90d061a2c346884d1092211c70b82b312723a7c3fe872118ee1c043048b6f0f42330613e8e96997b330434685e9086a31dc1a18dd5197933062f4843518ee10d41a18dd5133232f63f687c5196f24e43f04cab8bda3242654c2b303662a240938747023e164476e4ca5825e0c3264cc48f10613246247843b1c5d323e2f68c77892a03d47174c7188ba115c2124c6585760a9a536c2d314d9316e2a58e4898af10ec346860c95f32bd457c829915f5314674f83fb1a4530be1678ce2982b0b2424288809813175c32e4a7594ea04125f2c0df188e09e45f24bf59a56257a5e6c16d11b5142e2f682871799072617885f505061a3c285867a811b02340e44bf187fe315a5f2c6b3085d2f860728da304b90e8634583a097a30b64623827919a12f3621d869f1dd92f260d98cee971b10d45f94b8b986a2542530c0e914c12de623c8bd696eb186c15982d516e12dce6aa895296e333043354b6f81ea17b46a0437d88761c0c2878c6308e6183c20f837c833b371c0ce437d87060df4344c4e50d112d7e2f585030c292d366288222958b13645624ae3802e008407c8e2e958f10d430a450b8bd210fc2858614958b17a40ec8db50cf52b0e2f4852b1bb1288e2f48a2295830f8c1ee845f11012afe216854981c215221adc47b06b511960b582f31961058e0b28163084611944ce46a79c6e253a2b6c47d0c4a15b20c0cca91191010e0c0807f00861a9a55dc3e717192ae601d836117ea1cf255bc0351b1510061158cf887ff0b6c775420184020d7a154c40107fe0aa2201c7530d76188c2018c36954b0b6c7758cd095470f444f34a9f816227c254ec3fb02092a6e0178074953338e41fa4a978d3a0b1c63b4a95933e1092544c2db03660acc677497b824e0acc0ab47d781ae10dc08d429182d203a40af897b0522035406887d70fc21f7c05447d7878a0a4406880d5151205a4074815f0fb21f5c0544a8d8bd2319233fc4430bd21a2c295860c852319fc148497f88d211b44fe429192f60a44546897f14092a361488a8912fe0c6e1e289f6852303a40b48c71052209d46148a891a160b3c17f831b139626a449789bb0456306c673431b878a03a40b48c71052209d46148a8912f6) (ReplayFast.packedGroup 6 0xab22c6c2d30b1916b61718be0889f1a2c2d6411782de045a1ccc813073111062278ac086fb179c2e040a78f420df2052c0a701490476220811c902b1a2c56145ad902616b239ac68b15191b662f486d8822f05ac08b440385c2100a377c1b50dde266a342c73510290aa62fa82a88adb1a142b64a3184620a821dbc345068e0eda50fc2d302ad283656c89be933706d45a6483b8d1620ea4ccc231087b0b6421e43bb84620eea4c8c06104fa04124bdc5791be5251e2f68435050e294a472c3dd1d662ff2429c6050b65169e1d8813c8a07061c0c4821c8547110472a41e585120d742f6844310620fcc30985090a0616ac2d384c903ca214a150c2db179109be15082a304dd216e16c885a909321244d648cb8f4a24c232cc3c913c1120624086588e873adc4db45b584f21d0a290c0830a4216d245ec22b126522963d288da913709f4491485b85aa26821fcc23107f1216609a82ff11c9215e62f8bbc8aaf061c0c281ce8a8b155c2a243098bea0c246fa416586160aa4058842302c921565a08b7b07ce2dfa429c4dd03f9214660181fc909b30ec74f484984ee24c2423c3fd1d7d20fe16b80e502ad20ee2498ce506ba37e41838ac5106120de37d840519e120d635a854885eb1a3c17a446388c2118c4b544f189e21852419c2d50566172a418c2890bda20fa417c2350d320a0c17682c9066920b62b086b0876f0edc09e48298aa216ba3a1c2d9085a0c743a184a8904f10b462c8279087a03843aa86b5017604123a1c4451785097e276825f013a067c10e45cb8c3611b42168c311d3e2df438b87190bc2178c62e8c390cd63b7426585190b9510f662c8279183505c6115827d00c20c7c62586fb080a0fec67841178e860aec1748eba81d310f40b880e9022d1bc60c4818b0de120965938b97037e2eba33cc13d092219e2410c62b055d20560da821e90270d141a383af0279174e0c481b48ae311f431385d30cb906d62be813d0ae106c64918b6d16aa06c40da8bf7172106c60d88b6c826702a4099481192c2253c56c88da833b0674642480f8bda3364139480d8c46049c1708caf1ab5202e2818c24900f173c2ea851110290ea615383a9055920161ec83cf128d20062658bfe8fff0b7c67145738ae6176a3fec31f0dee1bfc3fccc5d190631423ecc12705a61c3c18e45db887e17a434585da8f6f12145e9479f81ea0c146bd4415882a14a465340b7816e02e405d8aea816f2bdc05b8b2e895b12b46f445c18b9e170223dc47b19751e6e21a84248f33186c2764589827a32242c44797830e062410f47959d96217a273c03d09cd1e4e759855a80ef10d403b85d90c1913660938eb080ef136c26c8c848017002c03b478f980a3a54475478d98f6180472e410f821e343a273cc0109ce20f23c4c28918311e06706813c8ee7381469144a585fe35ea0efc62305aa0c746258a1f0dfd068625281a103bd1dc601a8ec48edb0dd403c440b805e0f7c1f180851d5d1026204840a8ed30f541ec8a928ecf0f74728475d87a20f645484677883e19dc1d745f193d20f2c4ee44f585b613d21a7c02b069d15be18188a482fb00b40be437d8d3e0df20b1c2f702c514ee267853a882f0f8c20b45318bd2315a1cbc68d14c907e61cb856e839707c40e5419983f20662047c08f0a61159e23d85f0814b159c05247298e821ca2396c0e510191cae1ef8e0e826f04dc5f34417882e38a2239c4731d051b3e16d8a0c8ce32b1c2ee45ef85a625ea2cac17305020cca2c6c12708da0acc76141ab835609ca1f9c6330bdd0d36241847f0e7905f626a834d02f90e46395872d0d9e2fbc56d800103210c466e588cb07a222f2155c2ab0b2216545c742ab96d216345b3406d888201b408b42a98b0e296a0a5c30b0b0e02c41558a5b0ce20c4209ec13d05521dfa09ec13d0fa230d41c8413d827a1f640a583f30eba204c1e383a1101d1d761f987670fe10fce1c8848f027a1f643ae83f30f9a1da441888568ed31e8464c83bd106d0fce3ae8391027a1f641f9880f0f420ef440543f38c360b6c3328391029632ac06e82a90fb2007400b80b30146056c36087590cd60be459e869f07e51d761e387d882970e443ec800f0042007400b814b0eba0f1c400476794320e423aec7a1077a1fe20a5c391055204f40a5875d0ece34ac408476790260b5c24783df0c72065c3ab8c2308f2383c0908d0c8ebb10ec24785e90d1a376c571414b872228641c887d90eba32641e383c10296215a3aec7f1032e1d5c61182d701ca1f64051815a85530aa43f0816d0fb20f1c23c8bd70fd11c2635a88c88a1708dc72744b98d4228c2244c2f3067111be06f8a3687e71fa42b287f0877f0b444c243bb8aca2dc21c7c3070bea08ec52842f585ea390a09ec7d9027a0f143f041d98d1e0762136c343001e008400e80170f1e37543cb413d827a30d43e8413d827a1d9413683bb0722123c6fc8c21100909b61dd839104da0e3c09e83bf131a308456c885a877f095c21d848f15c617a456c877087770e44136838f027a1f641dd82b3024e0b4c1de87670f42386c3b643bb872209b41c787d907760acc09382d3091e37e46ed869f1c3626ba1ddc39104da0e3c09387d91bb60efc63e83ba877f0acc09382d31c350eee346869f10b10e4615487e084db0aa409e829504da1da421d849507be))) (q (ReplayFast.packedGroup 6 0x23121c9c2db07250eee6938ce6875b15f44cd43ab8e8e1fe43a643938dee13d45f58c5d088e111470342ab883a1bfc18f427b8b8633620eec5c3009731d402581ce83af0f9c5b241d588da21320e7c46d1466363a074c587148d00260048479087603a20c1cb4715762e52074c147094500260c183d101d2002435189c883071a8c34f800913a1047e67389ae81d310ec23a40c18d1a2822004c68d001102ae0a68c2880132a1c004404b908e1d1a004c69f00960ac400480ab1412225c47e8a95138902ae15f804b12c1002607480c1001202ac0b680071a12012c15889c513da0f0442d40e98d3e012c50440c180961a5c505407d8cd619b430d86230bca285a025c697150e1a7c155804b018201f4442885f151208c4449407d81821a8c34f82ab00960b34158861b095202ac02f818305aa09ec13e80e901be049c33b8e3b101a06cc2018a31023e08a41fd85e10bc61acc37489af00fa24ca074c0ab00be186c158818305aa09ec13e8275095210ec23c848f11d223e446985ed03aa08c42538b710df2068c2b08c39082e14d43a588f11a720e4c074418388760ac40e789c081831a7c155804b05622b04503407d83461584080829f0182075c28f818304421b7435487130da615ac0ee83ad00f90aae0b684790156354c003404b95861a7c00482bf11b60b6c15f82b112ba08c420283ba801305b40558007057e0dd45b94007800e005c54d400795360024003801500962a2a13dcc79063a20dc62540fd943609ec49e40e99a9a07ec1d540ab828e1a3461a80ab0d3e27440558c3507a603a43b98d5105620b2c15f89d313aa23844e485350e8e31746b589a281d330d4055869f13a21a343b983d3186a0b2c05589d3015630d44ea80ab01d230d413a84ab055628dc07481fb04ea03f2155c2bf0562228c155886281fb053407e44ab829a04521e9c0990ee50aae0d988b10e8e14d20fbc4b50976155c28b41f38ac612aa074c68d01d202ac34f8193986a2742074cc3503261a5c1e98607015603a40f9895081d31b3c0a680e9025211e424782cd0e56024404a81f702da32cc1498dc903a604cc10b8a8a83271a5c1e98c350c0e02ac3b982bf028e07ec0f981f703260a2414382ab037e24a20c9c30d03262e1c2ce8b62837f2bdc5b381bf16950aae114822f10d223544a0893b12861d241708d5b05562b923b9cc35015625421e9c0ab186a0f4c367c2bf12a10f4e34b8147186a02ac4e98c3501560b3404c81fb146e2dda0c9c193122228920c9c6cf032504ce664813283270f4c47f40ab8156264c31c830f0d3e0ac43468a090ee6064c16689c510b61be461c839b013227b242dc291112e3a2c2538279059e1c144d9477381561a7c3468a0904620ac447e885b0ee6271242dc127143e20fc06f89b310b6225a3b9c68d0156064a1fcc9c503270afc4b040ab81560afc4c9869f0c360ac43b9816d0522064c62783f9129914d629a8a4490b705d45e2477385621a7c4c980ab057e25741dd823110b6101615f861b05620c7c5b886f70df215845f58c5d1872101446d4475828e11d2202cd23080a18e43b9815b088e027476e83b31b190eee11883bb10b70b6c46d43bb8c362dc42b289568157264c47980ab05620eea2fbc0b110550eee0b6843b08ea216c1dd83f9196617dc4d3485b859e1c1442d48f38156264c21d82b1039f051c71384750776073c47885f7894e0f06665839a877726e425385350df230e452241d59c4e186c0ea83bb039e23ca0eac3c71375073e1188a8881571a7c0558175178a26bc14888f915b22702055c9930d3e186c15880ab03272b1444940ab861e264c31c82cd0d3e0ac447c89c10fd22a24114830f0cca17dc30d889311f227043f284a9101a314c2018e3b024e08ac4d7824504ea1ba42ef811f12660a7c2b081a303aa075c0e785150442064c4ee8a73078202ac4f949938d2e264c23c816d14e12b162548cb3135d264e346899315870afc5fa49939416264c1588ac18462270c15088fa952b08c433b49938d3e281a33bc0df143d122e24585e51a8a065a28dc47902da146c20884a0883f11e40b68d1f09411036048812d02863692127c40d083e374a063c0c7049d00ce019819a8b4f04a46524501868a0d1c2d3401188421402004c011001102260448cbe86df0ebc33b836f1b5100c601889929527018c57d460b8c162d823a2c04d0e892a460198e52907b09e4445475d87ae1d723cdc3dd0f35044e089810908490f860a1814907c220f42dd8a52951b125454a4a8b933e057a043c149010e294a305c60b166511ce6e6814308e529ce07b82709327264c03946718c1e35c42f4862d0ce129b60ae81788c1702d457d45fd89ee182c2fe4a6586ea0d82529c14914a51da61e787688bfb17f402c4a5b912209e44d6437387320dca0a5c1290295294e09d8466943f049c50f433785da0a0c19b4a4588e23b72487c5ed0e962a6a2fbc90f0bee29b4545490f921e248416a89088bef0b6c1708a448abb10d4472452f8a5e18da1d2c4e1074a15720d5c5f70355157636d855c94a32b644e14a378a6a27222e0c38b0b8120b66c6895c833f067c416499b85e622e40588dbc91c3268c16f89b4905308fc35083348d3708fc70a46878ada25da252c237105104d609a84a48aa315442d845e78d361a1c50445c191c2) (q (ReplayFast.packedGroup 6 0x16c18781150d3605cc133411585c608d415c82c500b60c3c04c811504ce38441404115813211b4162805b02e6110c19982cf022a04646cf8c611dad046617a89fe822b016c0b980951a660a2c08c8115036e201217ac98513890b8e02d80990382090c0b986a106210b765288a0a84cf0c9413342b9858a06fa08ccdcf01ae3b1c1c0811885370b1402d8235145d0a2e04c828a84db0d141a1838284c713ac203424380b612ea11fc43f0a0508962f5843f1dc506fe02d82f48377395c02dc1bb058a016c34c8095037e0a3c09486c902d6175c60a8ee7003e04ca10dcb9b05322e620dfc65b03ea19f202dc1bb090a0b1402d823f0d3a153c54b865b0c4e0a3430285d5037d067e235856880b70a3c0dd8639058a016c10d8283051a30d434c8099044a067c1f284350bae37541fa857104da196c5ad803f06c2090c3c883cf0f15067e47b82b90cce0c44474842d0776067c23488d8844b0a3404c81bb0d3230d4141821b051e0b1402d8275044a10d42eb8dd507ea15c432d834316b600fc1b080cb04861f7c131829b07b20b84649876a85370f3c41c42438a862f04653824284c70f3c1ec8a56844b089451d89bf112227e42378930844b0f641e789e88437260c0ddc2c5037608fc10d816b0d42122210dc26300b609d4141828f186a086c112829b11f6280c450889500c210b408286b317d6356c6b18a3c8537299c04c84a6844b0d240dd421b986a06ec10d8349044a23dc04c82dc844b1a8461a828f050608fc02d8275061e089430e832501be026414d8a3b1bda1af436089ad140a1ad43ac85e5085e19bc4ed856105c50a6e1e7829b05c227b2192c891112e04341708280844b0c9c3508c35051e0a0c11f805b04ea0c3c13380df01321b4c5348a3b14aa284c1de8a5d0afa0894359842f149a0b8e28785b2844b2fac36f815b04ba0274112426791220434133421b837630d411f82c500b6026410d88f705bb0f3c47842b9920e0f3c482421b8d420ce41678c35051e0a0c13a83490536224406f89bf0c3a37b435e86c113ce26b450286b50eb20ef42f2842f0cde27c44ed85610a1e086c5cf429b88da1abc140c46d04ce18740938c6d112d099e1e788a6843b035c3de821c84cb34ec2a441bb851a06ec04c8c35100a24c2131c05b051a24d41468c3512620a0c147828d10ce249c49284d911a506ee0dd8c35140602640dd825b879e27aa0b0c68f02c106ee0dd825b186a28040b58c35078e0bcc2fb89f084b70a0c65681bb01320b1412d8263085a0f6413287ff07a50996094816b05ee1a3c0b081510fd21f944554263851e0bcc0b58bbb01e620ac66480850eca1d8c04a802284b7016c27a41bb986a0a3c141805b04c60cc4197825b037626bc1ec8a3883770a0413281bb07b22472132c3d914cd06ee16e81ba84b70cbc1938331186a0a34141805b04b6099c13289ae84cf099c14d88f909b2280214dc3d911ee399c14d426789ea26fa12dc28f04b6224a131cc35051e0a0c02d827504c626bc1408893140211b413386af12110a0648f8ac914d6233c16e83a3157d099e26c88f884c7098c1928329059e06ee11781ba84c70b1402d8235186a0a0c19c868f04c609961ec89ac84c70f6450289bf15b223da12dc3d9112108762c0812c83870f3c29a41bf90a2174c2d7419f833e339a0ddcdb91741067e41a8754816706fc0dd8af303862d4202dc63505720b9c0f082a71b7608d4378805b051a05dc0978151013238c4062809508ba355c382828104ca099c13180b31102087402b8bda80b70ae402d82e902d63aec66a8d01012a02a202dc28305ce0ae40f08dbb18ca091471886330c3238cc11a805b04ea2ee44ca817311ee07840cf80df135a281417185e504b21b8c3708c230eaa096c0ad419f913e1cb4466405b85720b9c0f08e3118ca36ec319805b05de05ac5dc899480b70a0c02d40b383c208740428dbb08b2008c059865709662ff40fe405b85ce0ae40f08c65048a38c430c812f1c6608d4231828d0132024427d83a90026067c35881e100b602cc65681ff07b2247a358c3cf1569067e13a86b1085a3a7c38b8c5d0dbe24dc0cf89248d6309d40f0805b085a3a7c38b8c5d0dbe02cc358819f19591ac623686af0dad13ee17382b903c236ec718863318ca2ee4048899502e604bc04c823508c60a341d4801309f502ce0f086b1043a15f405944fb83c21b7402dc05b09f6088c1d780b28dbb0784358821d016615f41884667879e24620cfc0e10bca067a12dc71f0cdd067e12d819f0ccd1b5e1ec8920837706fc0dd81b915fd1b4e23686af80c21aba31ac12f0c691abe21680df0d5e34a2367c42d01be3b8469446a983562062351c5c303a918d6315896a8bfb06cc62389a08ac723ac47483bb11f9002e009800a8a6b0f6448b451f9412311c4d74517929a0d9c4b044bb85ce12ea08ac03d15220452099c2f30265140e2f58d0289eb0f644e044bb8572390a23dc3dd08f50f0625d83cd078112ee45f83c3117512ae31286831ae6197436b860e894f0f3c52c41c7838e17f2251c2d9104d0e462678390871f1afc1c74475801231aa1bec62706f9111e004881c8837140c37744178d2a201a053c0a70e511056183878c880b106c20a410f886a043a201cd690c2502a6058813d0151079e31a81e687a70f3c55943c18772) (ReplayFast.packedGroup 6 0xedc24285ed05120d7422186131942253c04e83b7000e04bc04582c30f6e12b426b8cb4811301240b4808911b5046e17c81ab19690226003842708d2126c38c870b0b860fb4065809f009209740768d9f0512110c08d894f000e04bc04582c30c560224743409f800e011c4a8895f04ba0124213846909361c5c3328497013e028416d8bf11b3e05645be8561013a177c1db894f0512110c41883f305f2184c35285090b56106a050c04902d2236a04fc95f009205a42e188db000e109c234849b0e321c2c1f4861b18721904266833f07da00ac02389510e2e0b6c5f881590a9a2df428c809f0142048c2f185e10f4e1c4212ec04902d21994003842708d2145c46d404990da01240b7c007008e25444a6815b884e11a424d87210e021c6c35a871718ba1b7c16c85e5008a19b2058c92304fa001c3178abf00c20c844b18105059e037469b80b1078a259a092c0070d6e045e1e289728207248c31781070641012602486b7022e255a024c007008e125c0bc404787ca0c3c2bb804912a6011c2f682830e82033e00383d912b9011e4a68007084e11a41b388db019e040c4af8781008d040e067816f02061c5c62e894d0bca0aec6a18561024a266c43b8565097221f2092c94d0206033c174871b0d6a0aec0038e69157e248a081cbbd000d033e0678007129a040c4bb854711be045c1d68972822f0f140034103929a215c00340cf87b2001a032c92300f20194582404987aa001e4ad8b8b12b6001c543886c800f256c0248bf50c36001c06780cd12b9001e4ad80cd12ba0f1c4ab8103000e01244ad8bf504622a24092811707ae25ba08bc231000e037c02482db12b6045c0ad809d07662ea42b08421154a212c44d4117800e012416d895b17ea186c5f586c10dee1d64190866b04fa15844918d1b0842212a081c0070092256c5fa82db0c36040c08b812587a2255208bcbdd1a7202742b08ae51db1040e1e38956819b11e4696400792b62f34066800711b621b44ad847917ae2fd431c86a712b62fd4024861b142a2574067c9991299001e066895b16e60dd45fa80490c3611e4004848f000e054422f812910ba10ec2548a93121e2372003c0cd12b62dcc1ba8bf50092186c004848f000e217421d84a915a22a4c46e8d350bda1d2a003c95b16e60dd40038009152621b2066ca8712b501264b0895b131a21b4024895112b603340b68a1917ea033c46d8c53129d033e13a82790f521eb44cb894c819b11e41604049986a256a023c485022d001630d842907b609e42d6848b020631f4276804909de03340678125000a011a123c2b30ced090e172828303ce08e46b48d9c846b11b415987d8808b10b467180e104f216d412e8ce70642041415a86cb008908963098deb124506762cf819c8387035c5df419f833e2e8c2c78ba4833f16642c98ba6833b165c2ce8bb682ef091c0ce41158bd613c202dc1150d320b1c02d8235066a0bcc4178983186a05dc2eb81c30f8a1dfc3f087f10fba02640cf83168387016c08a8699058e08d419a824302ee260c1798c350bae099c2ea85cf090a070c112828b0c060a042a788168517016c08a8699044a30d45af8281813204620bbc17702e630d408a84850d320b1c02d8235066a0bcc12189830c1e196c32e82b70a9e156414586110502177c3bf87f10eca38ec3e6428b887e0462140ccd90c1e184413185df0fde1d8c3e48e3b0ef5099e3f787df0fb61f24481877a84c7117422b84f319d9070e6768d9082ef0454163805b067904663b48262822b016c08c8115058a05dc3494119822a0464162805b05da20a208cc11505de046447b81150132046417781c284c71d7455083cb155906fe23f809502863b0208cc05b058a045408c82ed105202645518a008337025473e4119822a0b1402d819b023206fc131826705da20a4140846b1b3e270a140c3d91561099e08a82c500b61eec3494263822a17b4162805b05ca1fb40e041bf83360ae4505411983360454162805b037e098c04c82671b3e0464457426788d6067c42288c084c704542f682c500b60b9411a85950ede07020dfc19b022a0b140df82c500b60464468421d8bc6098c6a1419b822a0ae423682c500b60c3c17686931052043410e8d9f09ea016c162811505da20a411a86930bda04bc0f084631c6211640e08dbb08ba12cc007834317fa0f840fe819b181a097e1ea87d2843b016c162811505720bb441482bc8383298c609824b012a0244731411982e61a4a08acc35053604544d88115135a0454162805b08da04640e0842d195a1a844148243059e2df42ef8c63043a0f54480421d9b3e0f5450741c188da0b1402d83d9135e1a8434d824302e621846cf88988233045415c89b2822b0454501829b022a046447b82350c360b1450682e703c2304c122825e8233045415c8a04822b0a6c08c811511f5046608a82b90232070414d842d08da158a0e0c115058a016c0e0869b02e605ac42f41c1853604540ddc3d911f106de10e8c5482330b1402d8119085a06dc0dd8c2f105106ee0db85e5023204541628a35059e06ec0b58099038506de08a82b9058a016c11a8a2f11f9046608a82c500b608d451781c102e6217a08ac119022a0ae40ff8a0a8233045415c811903fe13644e2411984861a840ff82bc822b045417182b905b9045617182b9058a))))) (q (q (q (ReplayFast.packedGroup 6 0xe6015803912a200fc07d808900321a3c19b4089805600e44a8803f08fe09042fa82f10d1e10d414181d9049a01dc08a8a630afe162201cc01112c2253c01c802b01f6022404f80b10e421c044528102816300ac003842d177a3a7c1ec83cf12b2257c1e286250162239c4c78989025211ea058c6c30eea15b2052c6250d063022044c02b000e10b407d80df0e3a29bc61b810312be2fac38b82870111027e09e82a90eed02265de8715095500e601c82d3129d00e601c88db007e001c015842d019e1b0c4af8e9f05661c843808089013e0c8a044c38f0c5d00e6015801112f2237c0448039013f09d413e8da10611022600889790c5e08c41c78976807300ac008897900721c8438083230c121a9a01cc7b10f5e00444bc8007085a2ef474f83d912b21a1c4af402b805625444a680890072027c16b82d111bd027e015803f129a022401c8951000e027c46f87750eee24e44af84850a7a0f64473409f84f20384003842d07461c7408280bb064100e601f85e9007e18c40978301055a001c24b802b01f602240bc8951129a09e4070842d1a8e3604107820303b6334c4af8e9f0c0e1c6c35a88c9020a032c02f8151090600e405981d31245022601f808914be25340708007085a00ac4a8827912be3a7c38d86b5020a017c3908701011200fc18582950bd215bc45a8421013e29dc058409f98de001a044c03f005625444a68d21000e257c49c894e8093062c0c487af0c620aba015c02b009200fc04487a911b61eb417b8cb0811300fc015804901f6236c0948c9502c203bc440402b80222584015894d013e256401580070112253a04fc007177a1c5c5f58d63002225e4003824d022d012601580070022366c024896d078a09344b3408989b2257c2eb8d988093001c3dd838d000e0f3c003801112e21ed44c587b309b20f644af8573131100fe00889608057369c008c011009202240158959000e029401f82a5108a0a0c4af87610ebe11b404f8d9f0ace21c40978dc10576036404980f7023500fe0528011007e00ac4ac866510da25344568810814b012400381ff01be10b40088089005625644a682a50506257c2368e9f1b3e1c6c4a786b51b8232e406582391b2e0402008c04900562564003895107260b6c05280d503fe336c20e87570cd219ac3d487ad129a177c2b08103050e041c2e185d90e2a17444af854d188a048415886a705f2079c08d81a3196a35a4008410792a20294024800707260b6c06a810303fe25346078c6e81ab254443680a580920224015895908fe001c69980d70fee170c4af854d188a048443d408b87260b6c18e4089807e236c044895f007e00ac4ac8665000e125c3fb8179054a3b94408894c8113001c332863908da186c6cf808912a205cc04585c3021a027c2168d290a2e075438c894f056230e41aa882d0c81027e00383cf10e9022e015895908fe10d464681450272032c709834302ee02244a88173000e11b46cf866510da253c3d4842d0d9e145c03083f30486248a044c0070c7200fc0158959092e0c3c0bc8d330b863114353808b0f71012646d803f809200fc09484950056256423f808910da10dc69980d70386154c32882cc811300fc17f8d0b10d900fe01f8049805625643d4804782d604a445c813d08c900fe023802b12b200fc4af894f0bae3754094849508fe0f746c487b70c561a541d2403f92a2001c21681290c72186c01f85c303aa1a9c3d487ad0056256400383d9078a0f3c4ae895706b6255201fc02b12b210d44a8812908fe384c6468343007e034c02480f5024a313c17d81451d7635ea024c007085a3a7c38b8c5d032e2532023c951000e10b407d802b12b2199424b82950c460b5421a804712be1a9c2368b7d03aa077c2ef85c304ea041c1128610808f00ac4ac862312a204a40038dd507ea0d0c01f80d30f52128c3cf894c80570124044802b189e027c0238951000e109c234849b0e2e317405287610ebe21bc0cb81e912bd029602480890056313c0b7409f852200ae01588da8113022401588db000e109c234849b0e2e317467381290092353c4a64089800e00ac024804712a2237c094808910e2056c6a78962811300ac14888de8057001c2348d9f129e001c2138469008e254424d87190e162fc4024802b0c36188430f895f1a26032c12483eb0b860cfc2688c9f0d2a1e9c2e4895d03e61cea015c007084e11a41b3894d0056011c4a882db000e109c234849b0e2e317433485e10bc6177c0ac809d0e3230e45f885610726367c02487ab0112027c15882c318d20c7c4af82290b8e191c39182f91cf62d64491826f01da041a04fc007084e11a4023895109361c5c62e82db0056170c04487a90cd2177c0978bf10ac2056404e83b70726012404f832105f202940ed81e7031e02845e281071245029609783b712a20be456781e715aa2d3c0508923020e06f4076844318522f1406a80d1170a10940d58a43023a0dca050c3f31c7a100a04fc04712a2012411482f903b502260238951000e0e4c16d8289050e040a015c04712a20b6c003842708d2126c38b8c5d0cd217842f1881b02461c6461c870b02b22fc402483ed07d2032c0158d1312be19043d38519099a0cfc052870d0e66163c2b54049808e2544003842708d2126c38b804904ba027c04480a117e2367c0ac8561013a) (q (ReplayFast.packedGroup 6 0x1d6c16784c1031206140bd84b50316001c0fe80990a661f5400f87c910422d4c3f5855b0c32065c23887530eb230e438086410b862de40ba816d028610043b1877b07ee00143ed401f801200e423c82570b4e007c14a830d02da0a445f68880804300e43ef87ef0f9e00240ed8dbf02da2b643bd4017801e1f9400b8a01004223e40b68065006e04cc01fc00f004223e43f280171402019401b816d007e034c0548a8b00930244003403f807e224c4fd842913a2003c01088f90fca005c50080651156032c01f88931966016c4d787090ea900fe010829111f10086044802113a2005c50080c100c6003c187804b0cca281c30d803f059e005c5008049000e05d444981530fca270418682b318a617b4513817104ea0914499819b15a5018e0258a070c3600fc00b8a01009205d444982f9135e10f405c84ec8097005c34b8a00807f00fc024c0171a32280201fc017140211e4004848f02ea224c0248a0905b6027c503800700962704097803f15ce2eb40508bb50c7a2ecc031809908622d24736887f13f5018e449804b13820b6c00b8a010e0627740318be5165226bc03c8d35009a212a050c03f0092282416d80070286005c50084790132025438189e9002e28044ee8d1d1ce62ec41a589fa807f027c0248017140205d44498a09140e012c4e0803f0c0217e400380091826091405089af04f21cb2050c00f0381012e30d82db0566289c56c8c5302e209144d78275184e24ca01fc00f002e280424e809f0092282416d8a07000e186c0ba889300121f9c3f1812f009608ac01f8933086227ec00289af0bda0a1c0e0404b801e012c00b8a0100121f94190843d04ea09f44d789330bda0fcc28686130a0e170201fc00f002e280400487e5045607840f389331aae17b401f409f802e280434b8088811b15540034089802e21045004049801e005c50080090fca199402485e7088e30ac67d870709c5012600b8a0102ea224c5038049135e09e404486b9138101260248a07011a02244e0408d801e012c00b8a010fca0acc3248275050e22f418c40898c6238c4003404b802e2804025802113a20224504808d02da23e4024c2d300910236025802113a2022450482cf002e0e5c5004089802e280416c82db135e32cc47c404b802e2804025806511f21bdc5f5808911263b6405189f3013a37b44e0808d14121cdc2c381ec811b005c500804b0dee2fac03288f90112224c76c80a313e602747758561173e0ecc2f84089802e280403288f908ea26340978a0903662702032c479001205b464b404b802e28040c980171402012c543889280b7005c500830b05fe32cc504811f1381012e00780171402032c37d86b50dee31745f587e500b609d413c89af0876012c47c80df1bda33cc76c89c108961fec5048eeb0cd215841fd8101013a005c5008063014627745ec89f28097005c50084790095016e06586fb0d6a03fc00b8a0100c6277402d89c100ca286450440659382005c500808911f2285403240898df61ad437b8c5d17d633cc45b8cde80cb199437b8c5d002e28044d7851f1ad623e45088a0680b7005c500843908f21bdc5f58c7f11f2012e0b684a0809300ac4e04021861e00e44e84017879e00644f44011857e001a007c0110fc203340074011801e1c9412f400f80221d94008813d0042005c0248479009600e43e887e90092003c0038343027a3a2423c843b001212441a384bf09860f7c1a284b3046214044098d2b094216a410a820b013206fc0a18a530ab618dc0fe8c131dd2016c5888b0d161e2bbc58983d70c7a0d3a02dc06307a2207a025c5e905821a34648816d01d203e2007c43b0022003c00b807300ea145413640498fd20f643f0403980b6001a015ce33000d007616580068023004400cc099000d004600c8011102500660078021098e02a45304011827a161c2b0801d001e026c02d83431b9e2a1c3f087dd0fa21fc45f8877e800f0044003802b003225843d487ad0522236c01c894d1446254402482c30fee253c1df8958809300ac00c801112c21ea43d68a23000e02241664019813e00ac008896110da006418782cd19a6012413c830712990066003802b10da10b400889610bd2027c4a787ad0f520ac44a882c90d1e012c4af8019039e170c046828303920bc4307806506760714407408d80560b244af894f00222584003894d09b2236c64a82f702c6031c046404b80560b244af80071d3e1c5c5f582b10bd21a3c02585c3039e07543d787b108961864421867b133a258c1678d0d11bd012e34785e9092610d41ee802b0d561834327832d06560a340e381b080931a0c242802b0562001c24986250bd2334c6b982cf18d225641ee85d707ea375421a8077190203640a0860d0ca60e7c6af850f1b0500fe14380a0805700ac01f829110d900fe015886d11b6012401c803f0096253c04fc007007e02262f483c50e6e255a025c007052a02244ac847f014a34cc4af86a70b8611b4025408985a6001c4c2894c809300fc4a8868f009205cc1478802809300ac4364039807e0e84067402b8022258401c82eb007200ac17e8873049604bc5e780fb000e125c0bc80491102120c0444049807200ac07d8007092e04bc14a8049179e05e422082fd0c6217d4249847f0cf2054409b8e6f0d7e1cdc2a04089800e255435f83cd12b9) (ReplayFast.packedGroup 6 0xac42da812903ee27ac4d383f503f705146a741f7812e00140fb814501a602a6054815e83ef0fd460881f587aa277a023c005008e07d403d89d483eb001402381f513a605360a683f483eb00140238291110e10b4158861b1d3e1c5c0ea8c5d03ea268c6738011136907d62e181f388fe04a46a78145086a3232077c0a700fb004403e80ef03e60bbc4ea83a1002907ce077807d00722754185807d052207bc4da82b119a6274c0e785c3028e0a445dd8411193a07b600b83cd02cf00644e440ef80fa03bc4de89cd05920bbc4bf8167135503be03e81ed01de0bbc35b81f1878a272a0f6c46900fa059c0f4c0391369059e14881ef077503be01c89a280fb0a440f782b1061e03bc0b381ed0b6a26844d5862305aa11a45de817114420f6438b89250452007401f8c5d037601f45ef85610a6607a20f6c16701de07b40f889b300f632b20f8c2b104f231a416889c500f600520f6c16701de26ac4de89ff127234844fe416781de0a444418885111e11a418781ef07b20eec01f807b112d03be0f685ed01ea0a440f78129000a0ac40f8888f08d22ef43d283050e42219c0b387010456288419183d505aa09d4444889704e610fc3048219112a03bc30e81f283e30a440f681ef025207c40fa822b0d6e1e941e2892e83eb11a407a82b114422b7c16782d504fa059c1ea80f50bda09d4139800505621e9410c89371256352c304843f01de18640cf81f38d461d420f8c6b7078a27ba0f7c427085a223a0f6c6b7104506ee15888950b6a26c20cfc93504fa2252053c03911da00440dd88fd1c4e029c00488f7003a23ec0cf82b108860a2461887fd07b2170c115803f0ea2144446941bb8072067c0dd83a1007d06ee00483d911ed029e00488f7033e029c47e83a1037507ae00c88f0814f002447b8015001223dc42f842d003a23ec01c88ed0562004447581cf17be18742c585750e3230e438b8c5d033e17b4236877d0ef2389c41981df146a19ac2e282750bc614640538801079223ba0cfc8e9001223dc158803911da007400888fb11d611b449c885f033e23c40f588fd03da1c643908c390e02363c2e1800911ee24e442f84430bd20d4c13a86110d1600520f6c00911ee07b447a8ea707aa23ba0f6c009177a23da0f5c00911ee11b4158819718861d5c2e18c831a662ef447a419f80120f3c47b419d833a067a091c1230f3507a628885b083cf002452d89ce83cb110c03b87511ac102ae0a380aa82df1a5c39c400782de001a0f1cc13000d056e0ad800683c3154400341db894a001a0ecc50b000d04d609a800683a7216400341338266001a0e8c851000d043608680068393292c00340e981d2001a063c0c7000d071e4718006838b116400341c18a86001a0dfc1fb000d06f60f88006836f07d400341b183de001a04ac095000d06be0f580068357078c003419b8a7e001a0cac237000d064e0ca800682c3152c003411588fe0c1c21a8dfb17e6139408a85d102c1063e748800682f7048c3094177890a19820bac14f1ce105ce2158888801f003c0db416f801e066a0b5c00f04c5058e0078e4c82c3003c354415b801e10320a0c00f06dd04f600785f28273003c5464137801e2a2a09ac00f0a8904ce00781e4825b003c4054125801e105a091c00f194d047e007879e823b003c202411b801e35ea08bc00f026904560078414821b003c62d4107801e2052082c00f133d040e0078a9881ff003c33f40f9801e1cd207bc00f0a5503be00786d881d3003c40b40d5801e3a82067c00f0a79031e0078e748183003c45540bb801e38e205cc00f01ed02ce0078cb08163003c67640a5801e3102050c00f0e4d027e007812c8137003c1c54099801e2f8a048c00f0991008e00780228113078400340778886184a03ac4351bfe3b041bd879a80b7018c02d83bd078a2ab2031c3c707a20f64553405b957a0f3c554404b801e37542eb8435000a108c07a8cd9018e01dc306829306fa141c2408d48803f153c0034005800a001c04c83cf0fa900561ec8016800b1f7c002800d8d1a2102002c0390f9e00143ef800d0fde00543bd80090452033400f835d0ec634ac3f582470f920be46df401f8f8200543bd8229007200fc5e8876318421fac0cb87590e021f04670879d003708cc003401584520a443b18cb30f8210f430d8a110fd500363f7818903161f7c00482cf054e00e4006880905be0b843fa8cb30f0d00360c4818b00120b3c15382db05b20b543c28cb30fe500163ef8015007206240c2800908f200840068d19028605d40b6801b000a1f3a00dc4c5096a17743008738800b09d401c817b07ee1d6c3f787eb0ef61f6c3b18c530f9236fc17c87c1052606bc002400d801a050c61f400d987e01940048189031604ec4108697030a06240048021001a006c4c080390312062c3f787cf0ef61f2401f8a310462086a00ac01f0fbe012c00a8187031611e402d84a1081e1f0202dc03902ea05b43b1877b0f821f3c3f58a6318a60be43e440158fbe061400f8039001a061c0c580150f821f3c23c840f094205d43b1827d0f3a155c0e8851500e9012e3ef801f001a006c0c3818b0f82103c025809b0d2e2f52025c1870316103c23b81850312002400680150d8a1a5c2f6835d0e06185403a81f6804307f4003401f80421f7c004803908f2095c2d387cf0fde))) (q (ReplayFast.packedGroup 6 0x5a005c47f086a02845f9400980120054005827500fa007444884430072011c47b804b135a0394027803f1aea28140088a0c80fb002400a8039139e011c00588f7009626b442480e50a22005c027c0110012005401c89cf0462011c47b82b1143e26fa025c01500120074055889080170054004804711ee00e44e782b1002226fc169812700161cfc4d6400b802a002402388f7002226fc0938039139e0b4c00e8891056203b42f68289009e005c0258a051c3627c42c383071d52002c340404b802a002400889bf008e23dc01c89cf0562012a027c015001200444df801d1122011c47b8039139e0ac441d8a0500970b4c651401d8012005401c80fb003a079c4e7804711ee0ac4008804a803b17b400a8009008e23dc01c89cf0562013c1148011137e31fc60e82d3024e1aec360827504fa1ba461c875912620074501861d053a09140d18c2704e2103c1838a050cd6158403e80170d4a09ec321407d8012005401c89cf003a280c2f685110c26170c74781e113cd013e00a8009008e23dc01c89cf056219dc00889be809730744df4047801200540238a9f00960f1c00b404b80f600540048039139e0a4402789ad03ce281416c8011137e188c025404f802a002401c89cf052222443d2893100c208ac13e8047013a0ac419180bd0df9011e00a80090072273c1488891008e079c13e88ca808f005400480471a0e26b2023c009002a00e44e78011137e0b4400e8a030c3a012c03d8046809700540048039139e0ac46248a04808f051c0028047012e024c09b40478012005401c89cf1056057c07a89ad05620a4416780170462079c18c86f718ba011c4df86f91872279c1cd801d1405011e00480150072273c16183031406065c50240158022012c02780150072011c03e89cd009627540a68de713a501f6234804b0072011c4ea80151b3e013a023c0390096011c34581ec808f051c01c804b008e0d040f84047808e005c01c804b13a600640df8b931391011e002857b01ee06540df85ae802b005402580a7008e03ba027c1e90097007402780d900fa00444e1846d045202cc02580a70206270c00282b1074215ec34589a101ee16bc072853302c203cc366407d809e007403e8011138501f6027804b014e0ac403e87170aea2ef40088885138a26f471f8c4480fb01f4225804b014e0ac4045842d03aa11b4059841d0e9a191c06f871d063a09f42ba871b0b8621e42248c5d009e036424380110f8e1f2c4e289a1124e172c1ff821d181e171428c859101c5022e03e844b18ba11b400e804f01b202cc02580a7061e002415880110f8e1f2c44289c50886022c62283ab07fe17f469182750b86191c28c88310ea2178c2f085910d4a143c071c801079226da03ec46d009e02cc02580a71bc60fe2027c0b30096029c1588127009e11b45378de300fa038c44b89ff03ba34ca071c04b014e013c0598a6f0c3a08d4236812701b20ac407182570742005c1168c8704fe1b9c37a86e50a420a7a071c2b10096029c187804f00fa02cc537861d08da049c0028107111e1e5421a80e2820f013c02580a7046a09d406c8005020603e62bd8106809f007402580a7000a0ac407c8a0b0116367c56c81b3144e09d44bf8dc3093226c43598245012e17b4027889501be05540fa404f81da3a9c14287d7009e09c207cc04b014e049c06c80b3003a0ac407c89b101ca21e460f889504ee24d412a81038462005a07cc04b014e049c06c80b3003a0ac418383a1002e08b449a81a30f060a1c1358895048a107466d86eb05390366059801d0096029c00282b101b2049c2c68677143e0c7c150883f112a03743878a0b136225fc06b811481e709d433840d9803a03644e180b30096029c158831f0726282c2f48737078a27d206cc0b30096029c158846d0ffa0aac18f8a210df21bfc387842b1872320c225864501b2170c442889703de22242ed8c8b0bd21cdc1e040c98192008a071c6bb17d61ba461c8c87053a363c01f82450b8603e206cc04b014e3a7c1fe8bbd08da02cc158858d063e055c37c844b187219142e18d33002226f2059c04b014e0b4c00e82b100221e3c18a89c30742005c0598289050e221406c89268167012c0538011062a1e3c16780b30b0e157c31683a1002e007416989c30bda0ac473281a3124e002c44280d98aea319c660400b8c5a11742f684430f1203b45248bcb1cee33f40058d6c8167012c008878f014e0c541d0801705a60f0c4dd40a9803226e203ec61d024e0b4c2368427177a0efc5ef81cf0e2e2fac37386f5186e0a7414f808301c616dc3318ada8097054c077804b000a0c2c0a380b28097054c077829100fa225c008888505aa11fc025846d02520c3c00282b103be1ff461883ab04ea08a42e18edd0a6607cc4418ce304ee10ac2ce8867111200fc1ab8c0d0a2a04742d8407d886a012c2ba8719187201f41f28011056216d460b85c303e61f0c3df8833134101f6025842d002204a415889c5039e24e42e189b303f62fca025c153009601f4505404b8522012c44a815300fb0534077404b82a603bc00882b1009611ac03e82910152270c0dd81df0f4a067a054c00507ea051406980d9015101f614880f5003a06ea025c2b10b6a00441488129092a0c3c002807d08fe07dc07a80f30376269c0818097072a012c326876683ef) (q (ReplayFast.packedGroup 6 0x5320a8cd7f029901ee024807a829b006407789d6828f09f40308096808b0254022414596d6075c59f40c9813e032204cc12f0131013e01c82928013002402740d5801203520a0c0091d7102ae00480aa80f7002403d413d80123442042c009010904ce00481e2825b0024305412780122152092c00919d5047e0048af8823b0024220408b8012022a04cc0090131045e0048660822b002432d402180120082083c00916c1040e00482ae8203002458b40ff84fa09dc44e40fb872214ea052c0a51c5903e62cb80e281ef167c07140f5801205da019c1cd0065028620c84f9014103ce0038c7081df0f4407140ed94ea213c19040e98ba22e32071c00f002d0376130817e81b316c40ce801681ab06140c4802081a30344002804481a7058c1b88022819f00240a8404f809e05446c9809e819b058c1cc40b38c9618da055c52d0a460082051c3e314a501565fd82b480970f7400c8d64808b0124011401d80b62e7c08c400f8072003c0b3800f003a0f3c34f89ce803b003c00e89cf0f4211e44e487030796271a00ec00f03e2003c1ea83cf138e326c4e44015879e2722007c01d008a003c0f583cf0029003e007801500aa012a007c00f0bda005400283c5014627d424880ab079e0f545de89eb13be03544fe40ab8146003c38b81b302b20ffc4e1809d0ac20762051c01508da367c16d83c5001e028c1e783d5015602743a1801903b215f44f140a3802a11b46cf800f0e2e05641ff809d0ac207644dd8019151e22a2022c00f0d6e005402283cf013700644f14045878a0052007c015019e006402a8015003a003c4bf809b03de028c0228a0a8147007400a800f12fe015404d81ef09361c6c35a871718ba065c4ff889701c627b413c80e10a9210fc67f893700be028a04dc055002a003c148809b13fe27b447e831b084e0b5c072871d080224dc15186588137005400e80e901d9003e00e801500aa003c06c80cd01a6032c5c68c110b86026c0598a0b112a270c31184a28167370c05988971d1a2212059c42d127201144e2409b803a005402a800f01b2033406980cb092e11fc18780090f7a0f740598005025e05440bc84950092041411f809b03a5034e00a805501a6282c44a84a3085a2324222897481a7005406983cf0032222a069c42d030215d2066c055002a007400780d9019a032c06940cd802a304406640d3803a26c400a800f110615d438d86b50f860f943df8055136620cc4d0842d086a03643de80d301ba04044c8805f124a144c07740dd800a037408b8bc6801f003c00c8e1e81db0f3c1ea801913ad003e059801500aa007400480051d4e003c076831b01d203be1e289a881db143c21a849106d230f40fc8109024503a600a825b05b200540cb87590e020f141e7840113c60a8c49640b3802a015400e80b308fe0d5c2ec8d3301b307d407180d907aa2692071c3d513c1036616c85e519c628d40b940b3802a015400e80b30856109c0f789d913fe26ac4fe82910c3623d41e284ed1c9627ba059c01d002a02cc067c019019b0f3c4d340b3802a25fc02a80450095028e28983bd13ed012e1e7801913d9011624d87210e021c6c35a871718ba1b7c0228367032e0a4447d40458bca0b64671866d008a225200ec005001202ca00ac0cd009623dc02a8a05001200140598a030c3600544d684ed013a028c00c89f113ce2a3c1e589da802b005428880cd000a00240598a03032a012c02a830f050e1e8c6ce80cf003a08f4607894702f226fc1b18ea513f20acc42a40cf802a14440ca82871b3a001406c897d019d036614385ed0b7a001c56940cf802a14440ca82871b3a064c00281b50b61013e02480ba802b01540668a05000a00240598a03032a012c47b82db061e24c41158a89137e022402789ad05f2063c0e28b6315ba18cc0bc8443026603b400a81d0809f0b6c62386f70801012e0668055140a0024002804f0096280c059c4850d2a007c32d865f0baa173c314812d01d1012e498822b05222244004861b087a26b405989bf05aa012a059c305025200140f1824b012a047a027c0cd0522224402a8a05001200143d289ad14b603842f282d9009e280c30d819709521d5415986e1137e096417f824503c5013e34a801f009e196a03dc08f1b5e008202ac0550012001403d80cf019a280a03dc05500f6033405985111262212413e883b112102ce03d8275019a1a2c2f480551bb20e8452d407b8742015403d8291131a23dc4d686b919ee26fa03dc6390d160154187800500f615ec6168c3301ee114c31680b30f4210ec34885311aea0a4c11d85af08e6137a059c89111ee314c4df405580f6001467480b301b20e841e28cf70f1e01544dd8a6f046a223413a80f881b333a4059868b19d20014004857b186633dc1d080f708a618b44758a4f11d22e0449c885f01f2095407f811111a6139c41240cf890a033a059c0b313ea0156002897b08c21a2c2bc844f075e093c02a40b3877227ac2bd80050d1603dc0ed40ab9d3e31441fe8d2e814f2a0c190409781be0b6c1908cc30dee1bec2258c5d0d6a2a743344093800a05ea045c039038d00fe0c3803e810b11fc0e1407d831616f40484077812a056a02ac1410279013e11d812480970acc0b8404797062d0c1f38b88807f021402a8022803b17b403b401582c21a14086401187a2) (ReplayFast.packedGroup 6 0x82458c40c3835e02da05fc207163102de58580bf016e03e459040c1963a2c6c1bb8152817f2c2c07b8b1c817317fc59240b7961602dc00b859d163e25f458380b9073a0e9c11783d702fa2c6a05ccb0b016e005c2ce8b1f09ae2c946eb865501722c2c060897d017d03065858b2302022c1c26980c109ae16840d88017045e08c41eb83d102fa063458d86390146375a060cb0b017f2c7c2ce80b7002d02e60e585a5002e0f4459181b7163e040431e8b07040603ec58440b78b462c9205ac1830312010a015c02b00f102ce04480788163084c010408d81d60232033c067011a359a055c027009d02a604c80118032003c00b8011014b0f644f340a3874e008204cc47903061282049c13300f10236073804480ff1db40c48b4500e60ec422d874480f303bc054403d980237f401e8dc480df0064532406d81da0c841fd874e80d708ac0a3406983120ed2012c0250312013a032c27901c201841158a748087013c711804280b706241d840578b7602ca028c37506bd013e1c4814c809b0e0c0a64043870a053201fc359029900de1a8814c806b0de40a6403380de0532018c505029900be219814c805b0db40a6402786d60532012c43f0299008e28a814c803f35246004009801200d4100806901a2002401a8201090a007c088810b000a01b200fc009090a00d41008069000a027c067810900ee374400f80231cc21edc0f240238fee002200fc0090fee1dc2004c01f006a009439e84e506be0dec1bf80091ba2121407a802301b6030c0188c71004e050c250402781ea18943db802702f217b40718103130e2e1c2cc8b84804f0014071801b0042067410980c08047007c01a80250e7a139407a845d0f6e1214092835f06f60dfc2588141000a033c024802700d6008c34b8179026204e42f68250804f007c01a80250e7a139407a846106be0dec0a08b450762003c34b805a804b175c1fa847d003e045c31484570092001405d804d00a2009403c83f10245009600f8049000a02ec08a806b0d2a05bc08c401f956e0dec01a808d18e61dc46e885d7004a001401380c7003e00dc30b80490171009e2198c8d000a007c04681c1009e01ac01b819502450096046843303820092004cdd109d235945fc84330012070401980258bae024a004cd650bae002200ec495091e05e2004cbf9006a13a46398d650096061408b8e4108ae02c40a185eb086606143a28008802b269c41e8172802706ac26080ab002600bc01085251a2a01141f18527096e12f40868135005a123c570801c8027130425b84bd004204d408681c1095e005409f814f004a009c1f18013092a2ff2013c027098212dc25e8021026a0254024810d0a4e02ac04c40278042149c29280150286123c543811d02e9009600a8143016d0056012802102920052012c0950042009c01285250a4e02ac021807f091e019452983e3007e015a03fc4c1096e12f40108135021a02ac00e80210a4e1494021813b012a012426084b7097a04d408681c1015612bc03f816900260266069805a8027004c1f18ddf09222ff203fc13b030205e424a81050146046a021c0950092130425b84bd004204d408685270156033c095812901a6016c04a8027004a02ac03f803f807e010c10f407f804e009405580578446010e0068102805f00bc68a809e804f009c0108015096e130425e8027095e02640128bb90391009e00c8021097a130425b810d004e00de247849100b5009e25b84c10042149c29284af013200941298a52804b006405584c10092025400380270442088c0d481a304d2011404f80770192029401240278982008404a85250a4e02ac0138d1508162b8404f8a53002a1b6a013c0370042070426085250a4e02ac013804300260f8c52984950922377a021c13b0292102404a8045019a015c5f4805b1c4a123c4724027806e008404a84c10a4a149c0558d51004e0114066805717d2016c21c8192804f004c1f1812b1bbe1244013403783360082016ca53004f0054233402580e6001402480370046031405f80bb004a066426e803d180204b40138043016a2cdc5968b31166a2ce428e82990059010e57a811f15fe2c0c580851d005b166c06e402795ee2cbc5b28b6916ae04f45b5833f004e18f402186ec804b02fc0108365005a2bdc5978b5d16ae04f45a5802500fd00b609380b515fa2bd408f8af3005a1354603412795d62cac0dc80e30462049a03fc07f0341065e1e883c7128906560618044832734245f68e8480db033c2c0806d013d062e3008b8c83130da40a641838872053206ec4cb0c7a1cbc29b40398072037207ec03901f9060601c8a6c82f300e40bc417f807229fa0bdc039127905de01c8a7882e700e44e441718072242a0b3c0391435059601c8a7a82c700e454041618072272a0afc0391509056e01c88b282b300e449f4157807224320aac0391439051601c8a7c824f00e44944107807222c2081c0390619011e23f8008802b00e4241848508fe11e422a8453036e053c0d8836501c6003c72c84df020e049c0c186a5028a005408182310072273c4e489b507722ef44e5871702ca3a6c5f5848d11d9005601c8479001e12140c186a50906011c00a89ce808f0c4c023830700560942093c47f090611e44fc83cf13c9041e01c80e3020e049c11889cc82a70e1c0a6407180e2)))) (q (q (ReplayFast.packedGroup 5 0x21944638c47113900d600c8a2912262f44555403182ae05640bb815b02be055401b82650852058a017c017078e05841e383d1005e00640cb402f805e006445d402f80c209f419086f717d631fc006891b0c4601b200fc1af001100760048205001e005c1eb8069002e0f1c1e8809a8027050c2184009808a002410f801303620362009c01f002601c40048797003225a402080310106012a004c04500e2007c0098009092a0c2c17f8049003a0f74042847f003200ec020802f006a28fc110813700d204140d88059010e03640b5852e806b057405680348013002400ec0710076006439e400980e2007c009847f003a00640208dd1001200bc06c800f0f2500d60028046803b11fc1ee804500e2007c0098019008200bc0418ab9003a02a409d805501b203540108035011a019c10883b500ba023c03b86750071015623f800507ea019c3c9810f10a5007600c80710082020c55c83dd003e004c0548179003a1ce402b80210caa015202bc0190112084403480870ce6015a02cc1430276007455c85bb14810116038803b0102011400f8013041a028c010800900ab003c2ad4045803e00ec040820d00aa01c40518a65005e004c03d804901062ae402284f7015501161ee81870122011403e85b90352022c02c4045830e02ec02281ad01e209a4064407b842e007c01d8071041a028c532806900aa0f740c380130346069c0d2809100920d3404f80bb00f62ae42dd807d0116119a040c07100820204041c1430151020603880190e7a007c0c380130102069c025408180e20104054801900e21cf41ee8041005e061c00f8013009613fc27e84f70156036456b81b11bc2044a038c4e109b60362037c2090161019e04687d680ab0d94010404b81d20242020c03b00dd007e00780038006005c00c80288007007c00b84e9008200645328d65069a000c025848f037a25f4017818501b2346424f81430276390429486010142048c5ce800707a2005200fc0410032007a014c3d10149000e27480411802061400c8d6514ca035c03880668003003c00b80c7163e00042c78b20800302dc06280c7163e000459181010c7a02dc101820b16122bb414b80550b99000600080c3161100060638b1f0a3a033458384cf0172000436886d517de1ab40148af107de0e7429c8599164a17fc58e40018006031c58f80010d8e17340404001818e2c7c0668b07099e00a40c88af100021cc414a896481032bb408080b701020a5c05f40818de6031c58f8101016e08a45658acd12ca020404182b50c7618fc05e844c800703345838101162a0a6400140b981720302066c1bd016d031e0db80b6818b) (q (ReplayFast.packedGroup 4 0x10a013c0e300320f444454015803217b414380270ea1003e01a816d001e0052013c3ef0062001c03a401581c600641e888f0801f038c00c83d100d624b4071801904620f5c0c183c707a2008c00780150bda0a1c30983ef005a00ba00ac01917a2269a007c00501c60f5c011818304622a1c01a848f078e0f4404a813b002a009c25b80370032038c1eb804d0e7a002c00740158032008c0c18a87006e013402784e500be025c13a8751002900de00c802d8312278a013c019012a00dc21084130312009c0168077010e16fc048403780320134027873d00be048c04b8007002900466958010806b038c00c83d907ae0f4404c89e680630064344400184fa0184000402f83060132001c58b0005007e2c5855c803b063c03c40178b16160a009c12f00f1003e00c8009802200ec0048a6500a213940098bec801300442478009001e081c01d801b0306005c23c8a870a36127c5a2801d009e010c1ee8ddf0bf6014a00ec02d1bbd005e004800f03120ebc008818308a2128424f80af0076006c5438073009e02d400881430bfe10c2007c01d001e005c1eb83d1078e0f640348019154d007600e8009001e005c00d822907ae0f441e38069150e007c11382cf083e00bc03c830105f200c401a88d710d6252c5e88924806b03fc19086f7006a) (ReplayFast.packedGroup 3 0xf440008177031200440a2803502da05c40bf84790306123c0028023004a01340198003002a059c3cc8ad9013a006c059805b002e0082000c0e30032004423c83d703062a1c01a816d091e00141e383d10462003c4618aab156a24640c4824701be004c0008023004a013402f8033002a28b413c82d714ea029c21480cb001227942c2800a8003038c00c8a8707a2003c461803502da2464118847907ae060c24f8011156a091c1e38aab091e00144a4827d00c2007451682d700ca029c21480cb13ca062c5c68df1007e00042fc807e803b038c1eb8189030617b4079801c801f2a1c0078026800f0254003807f17b6))) (q (ReplayFast.packedGroup 2 0x607180190052038c00c8035002200141eb83c707a2123c23c816d150e060c000810702ee05fc0b88003001217b4071801907ae06240c18a87091e001a004c01901c60f440bd8145078e05dc1eb816701fa09943cc8c7d15b21cb4214809d024209144f28069012600f400f806e8007006407183d7078e) (q (ReplayFast.packedGroup 1 0x2454072806300020d0455785ef005500160718019000200d4002800d00010016031814b02f1000e000800d0002006407183d700c6161c74d846102a1) (ReplayFast.packedGroup 0 0x38c00c83d107b2001454381650462000c515803502d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20321 : (runProg 6 (evenMask 217) (s20321,get4 s20321 0) p20321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h78 h87 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1176 87),(R (R Z5643 u26 26) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2218 43),(R u124 Z3091 124)⟩,⟨⟨(R u1 Z211 1),(R Z4965 u22 22),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1445,Z5768,Z1445,Z1445⟩,(R u109 Z2363 109),Z3263⟩,⟨⟨(R Z587 u16 16),Z5249,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1613 87),(R Z6775 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2626,Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5477 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R (R Z7369 u16 16) u64 64),Z1879,Z1879⟩,(R u87 Z2829 87),Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1197 87),Z5668,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u107 Z2239 107),(R u45 Z3119 45)⟩,⟨⟨(R u8 Z305 8),Z5000,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1494,Z5807,Z1494,Z1494⟩,(R Z2483 u104 104),(R u124 Z3308 124)⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z6845,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2700 49),Z3764⟩,⟨⟨(R Z959 u23 23),(R (R Z5587 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u70 Z1976 70),(R Z7666 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2867,Z4292⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,Z5710,Z1245,Z1245⟩,(R u107 Z2277 107),(R Z3179 u64 64)⟩,⟨⟨(R u1 Z414 1),Z5034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1554,Z5849,Z1554,Z1554⟩,(R u113 Z2517 113),Z3467⟩,⟨⟨(R u78 Z703 78),Z5380,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7179 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2768,Z3861⟩,⟨⟨Z1007,(R (R Z5604 u26 26) u90 90),Z1007,Z1007⟩,(R u40 (R u8 Z2056 8) 40),Z2942,(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4925,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1387,Z5737,Z1387,Z1387⟩,(R u109 Z2325 109),Z3209⟩,⟨⟨(R u43 Z522 43),(R Z5213 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,Z6536,Z1588,Z1588⟩,(R u113 Z2554 113),Z3575⟩,⟨⟨Z773,(R (R (R Z5442 u22 22) u26 26) u90 90),Z773,Z773⟩,⟨Z1780,(R Z7334 u16 16),Z1780,Z1780⟩,Z2787,(R Z4064 u22 22)⟩,⟨⟨(R u87 Z1070 87),(R (R Z5624 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u43 Z3011 43),(R (R Z4452 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1183 87),(R (R Z5649 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2226 107),(R u124 Z3097 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4982 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u124 Z1449 124),Z5778,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 (R u43 Z2393 43) 45),Z3294⟩,⟨⟨Z596,Z5264,Z596,Z596⟩,⟨Z1617,Z6808,Z1617,Z1617⟩,(R u124 Z2665 124),Z3670⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5484 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1888 u104 104),(R Z7375 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2834,Z4220⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,Z5680,Z1201,Z1201⟩,(R u43 Z2246 43),(R u109 Z3139 109)⟩,⟨⟨(R u87 Z340 87),Z5005,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1514,Z5819,Z1514,Z1514⟩,(R u49 Z2499 49),Z3324⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5342 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1658,(R Z6862 u64 64),Z1658,Z1658⟩,(R u113 Z2718 113),Z3774⟩,⟨⟨(R u87 Z979 87),(R (R Z5591 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u70 Z1989 70),Z7759,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2879,(R (R (R Z4318 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1279 u26 26),Z5718,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 Z2308 45),(R Z3184 u64 64)⟩,⟨⟨Z455,Z5046,Z455,Z455⟩,⟨(R u78 Z1561 78),Z5864,(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2521 113),Z3496⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5396,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1731,(R Z7271 u64 64),Z1731,Z1731⟩,Z2772,Z3874⟩,⟨⟨Z1027,(R (R Z5609 u26 26) u90 90),Z1027,Z1027⟩,(R u40 Z2060 40),(R (R Z2968 u26 26) u60 60),(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,Z4942,Z176,Z176⟩,⟨Z1397,Z5746,Z1397,Z1397⟩,(R u45 Z2330 45),(R Z3234 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5235 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,(R Z6628 u64 64),Z1601,Z1601⟩,(R u113 Z2558 113),Z3591⟩,⟨⟨(R u78 Z804 78),(R Z5448 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1815 107),(R Z7339 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2804,Z4104⟩,⟨⟨Z1093,(R (R Z5628 u26 26) u90 90),Z1093,Z1093⟩,Z2176,(R u124 (R u107 Z3031 107) 124),(R (R Z4456 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4548,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1188 87),Z5657,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2230 107),(R u124 Z3101 124)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4986 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u124 Z1459 124),Z5791,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 (R u107 Z2419 107) 109),Z3298⟩,⟨⟨Z608,Z5276,Z608,Z608⟩,⟨Z1626,Z6825,Z1626,Z1626⟩,(R u124 Z2672 124),Z3735⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5492 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1913,(R (R Z7391 u16 16) u64 64),Z1913,Z1913⟩,Z2844,Z4234⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4624,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),Z5689,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2269 107),(R u109 Z3147 109)⟩,⟨⟨(R u87 Z346 87),Z5013,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1519,Z5833,Z1519,Z1519⟩,(R u113 Z2508 113),Z3395⟩,⟨⟨(R u109 Z657 109),(R (R Z5347 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1670,(R Z7057 u16 16),Z1670,Z1670⟩,(R u113 Z2726 113),Z3817⟩,⟨⟨Z990,(R (R Z5596 u26 26) u90 90),Z990,Z990⟩,⟨(R Z2044 u104 104),(R Z7802 u64 64),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2889 u104 104),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1302 u90 90),Z5723,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2315 109),Z3191⟩,⟨⟨(R u78 Z486 78),Z5056,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1573,(R Z6258 u16 16),Z1573,Z1573⟩,(R u49 Z2530 49),Z3521⟩,⟨⟨(R u78 Z720 78),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1768,(R Z7302 u16 16),Z1768,Z1768⟩,Z2776,Z3881⟩,⟨⟨Z1037,(R (R Z5613 u26 26) u90 90),Z1037,Z1037⟩,(R u40 (R u8 Z2065 8) 40),(R u124 Z2975 124),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,(R Z4955 u22 22),Z187,Z187⟩,⟨Z1410,Z5755,Z1410,Z1410⟩,(R u45 Z2337 45),Z3238⟩,⟨⟨(R u107 Z554 107),(R (R Z5239 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,Z6754,Z1605,Z1605⟩,(R u113 Z2602 113),Z3601⟩,⟨⟨Z810,(R Z5456 u22 22),Z810,Z810⟩,⟨(R u107 Z1828 107),(R Z7353 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2817 87),Z4120⟩,⟨⟨(R u70 Z1133 70),(R (R Z5633 u26 26) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2202,(R u107 Z3041 107),(R (R Z4468 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4568,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1193 87),Z5663,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2235 107),Z3105⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4991,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1471,Z5800,Z1471,Z1471⟩,(R u40 Z2446 40),(R u124 Z3303 124)⟩,⟨⟨Z614,Z5291,Z614,Z614⟩,⟨(R Z1646 u16 16),Z6840,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2682 49),Z3759⟩,⟨⟨(R Z931 u90 90),(R Z5498 u22 22),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1931 109),(R Z7577 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u40 Z2852 40),Z4248⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4646,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1232 87),Z5700,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2273 107),Z3158⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z5028,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1547,Z5841,Z1547,Z1547⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨(R u78 Z698 78),Z5352,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1675,(R Z7066 u16 16),Z1675,Z1675⟩,(R Z2757 u22 22),Z3830⟩,⟨⟨Z1001,(R (R Z5600 u26 26) u90 90),Z1001,Z1001⟩,(R u40 Z2051 40),(R u113 Z2921 113),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4720,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,Z5730,Z1383,Z1383⟩,(R u109 Z2321 109),Z3205⟩,⟨⟨(R u78 Z503 78),Z5202,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,Z6456,Z1579,Z1579⟩,(R u113 Z2550 113),Z3557⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5437 u22 22) u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R Z7324 u16 16),Z1772,Z1772⟩,Z2780,Z3886⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5619 u26 26) u90 90),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u40 (R u8 Z2069 8) 40),(R u124 Z2986 124),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4960 u22 22),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1419,Z5761,Z1419,Z1419⟩,(R u109 (R u78 Z2359 78) 109),Z3258⟩,⟨⟨Z559,(R (R Z5243 u26 26) u90 90),Z559,Z559⟩,⟨(R u87 Z1609 87),(R Z6768 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2613 113),Z3615⟩,⟨⟨(R Z828 u72 72),(R Z5463 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1866,(R Z7362 u16 16),Z1866,Z1866⟩,Z2821,(R (R Z4201 u26 26) u90 90)⟩,⟨⟨(R u70 Z1140 70),(R (R Z5638 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u43 Z2210 43),(R u124 Z3079 124),Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1178 87),(R (R Z5645 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2221 43),(R u124 Z3092 124)⟩,⟨⟨(R u1 Z213 1),(R (R Z4979 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u124 Z1446 124),Z5770,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 (R u78 Z2364 78) 109),(R u124 Z3291 124)⟩,⟨⟨(R Z588 u16 16),Z5258,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1614,(R Z6777 u16 16),Z1614,Z1614⟩,(R u124 Z2659 124),Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5479 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1884 u104 104),(R Z7370 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u87 Z2831 87),Z4208⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4598,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1198 87),Z5670,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2240 107),(R u45 Z3121 45)⟩,⟨⟨(R u8 Z309 8),Z5002,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1497,Z5812,Z1497,Z1497⟩,Z2484,(R u124 Z3309 124)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5314 u22 22) u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6846,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2708 113),Z3765⟩,⟨⟨(R u87 Z967 87),(R (R Z5588 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u70 Z1979 70),Z7678,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2871,Z4308⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1253 u72 72),Z5711,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u124 (R u107 Z2278 107) 124),(R Z3180 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5035,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u78 Z1555 78),Z5852,(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u113 Z2518 113),Z3488⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5381,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7180 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2769,Z3866⟩,⟨⟨Z1008,(R (R Z5606 u26 26) u90 90),Z1008,Z1008⟩,(R u40 Z2057 40),Z2946,(R (R Z4423 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4927,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,(R u109 Z2326 109),Z3210⟩,⟨⟨(R u43 Z525 43),(R Z5215 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,Z6540,Z1591,Z1591⟩,(R u113 Z2555 113),Z3578⟩,⟨⟨Z774,(R Z5443 u22 22),Z774,Z774⟩,⟨Z1781,(R Z7335 u16 16),Z1781,Z1781⟩,Z2792,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u87 Z1072 87),(R (R Z5625 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3016 43),(R (R Z4453 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1184 87),(R (R Z5652 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2227 107),(R u124 Z3098 124)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4983 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1456,Z5785,Z1456,Z1456⟩,(R u45 (R u43 Z2394 43) 45),(R u124 Z3295 124)⟩,⟨⟨Z599,Z5269,Z599,Z599⟩,⟨(R u87 Z1618 87),Z6819,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u124 Z2668 124),Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5487 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1889 u104 104),(R (R Z7376 u16 16) u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2840,Z4222⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),Z5682,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u43 Z2247 43),(R u109 Z3141 109)⟩,⟨⟨(R u87 Z342 87),Z5006,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1515,Z5822,Z1515,Z1515⟩,(R u49 Z2505 49),Z3325⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5343 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1662,(R Z7053 u16 16),Z1662,Z1662⟩,(R u113 Z2719 113),Z3810⟩,⟨⟨(R u87 Z980 87),(R (R Z5592 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1990 u104 104),Z7769,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2884,(R (R (R Z4319 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,Z5719,Z1292,Z1292⟩,(R u45 Z2311 45),Z3185⟩,⟨⟨Z459,Z5047,Z459,Z459⟩,⟨(R u78 Z1565 78),Z5989,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u49 Z2527 49),Z3500⟩,⟨⟨(R u78 Z713 78),Z5402,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1742,(R Z7295 u16 16),Z1742,Z1742⟩,Z2773,Z3875⟩,⟨⟨Z1028,(R (R Z5610 u26 26) u90 90),Z1028,Z1028⟩,(R u40 (R u8 Z2062 8) 40),(R (R Z2970 u26 26) u60 60),(R (R Z4427 u26 26) u90 90)⟩⟩,⟨⟨⟨Z177,Z4945,Z177,Z177⟩,⟨Z1407,Z5748,Z1407,Z1407⟩,(R u45 Z2331 45),(R Z3235 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5236 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1602,(R Z6732 u16 16),Z1602,Z1602⟩,(R u49 Z2587 49),Z3595⟩,⟨⟨(R u78 Z806 78),(R Z5450 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1818 107),(R Z7341 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2810 u23 23),Z4106⟩,⟨⟨(R u70 Z1124 70),(R (R Z5630 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2177,(R u124 (R u107 Z3033 107) 124),(R (R Z4462 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4552,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1189 87),Z5658,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2232 107),(R u124 Z3102 124)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4987 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1460 u90 90),Z5792,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u109 (R u107 Z2420 107) 109),Z3299⟩,⟨⟨Z609,Z5285,Z609,Z609⟩,⟨Z1627,Z6827,Z1627,Z1627⟩,Z2673,Z3738⟩,⟨⟨Z921,(R Z5494 u22 22),Z921,Z921⟩,⟨(R u109 Z1918 109),(R (R Z7394 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u40 Z2846 40),Z4236⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1228 87),Z5691,(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u107 Z2270 107),(R u109 Z3150 109)⟩,⟨⟨(R Z348 u72 72),Z5014,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1523,Z5834,Z1523,Z1523⟩,(R u113 Z2509 113),Z3432⟩,⟨⟨(R u109 Z659 109),(R (R Z5348 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1672,(R Z7059 u16 16),Z1672,Z1672⟩,Z2734,Z3820⟩,⟨⟨Z995,(R (R Z5597 u26 26) u90 90),Z995,Z995⟩,⟨(R Z2046 u104 104),(R Z7814 u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2891 u104 104),(R Z4338 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4704,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1304 u90 90),Z5724,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u109 Z2316 109),Z3193⟩,⟨⟨(R u78 Z492 78),(R (R Z5195 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,(R Z6260 u16 16),Z1575,Z1575⟩,(R u49 Z2531 49),Z3522⟩,⟨⟨Z724,(R (R (R Z5434 u22 22) u26 26) u90 90),Z724,Z724⟩,⟨Z1769,(R (R Z7306 u16 16) u64 64),Z1769,Z1769⟩,Z2777,Z3882⟩,⟨⟨Z1038,(R (R Z5615 u26 26) u90 90),Z1038,Z1038⟩,(R u40 Z2066 40),Z2978,(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4957 u22 22),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1411,Z5757,Z1411,Z1411⟩,(R u109 Z2356 109),Z3241⟩,⟨⟨(R u107 Z556 107),(R (R Z5240 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R Z6764 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2603 113),Z3602⟩,⟨⟨(R u78 Z815 78),(R Z5457 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1833,(R Z7354 u16 16),Z1833,Z1833⟩,Z2818,Z4192⟩,⟨⟨(R u70 Z1135 70),(R (R Z5634 u26 26) u90 90),(R u70 Z1135 70),(R u70 Z1135 70)⟩,Z2203,(R u107 Z3042 107),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1194 87),Z5664,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2236 107),(R u45 Z3108 45)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4993,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1477,Z5801,Z1477,Z1477⟩,(R (R Z2458 u16 16) u64 64),Z3304⟩,⟨⟨Z615,Z5297,Z615,Z615⟩,⟨(R Z1647 u64 64),Z6841,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2687 49),Z3760⟩,⟨⟨(R Z933 u90 90),(R Z5499 u22 22),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1939,(R Z7642 u64 64),Z1939,Z1939⟩,Z2853,Z4252⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4648,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1234 87),Z5701,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u124 (R u107 Z2274 107) 124),Z3167⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5029,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u78 Z1548 78),Z5842,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2514 113),Z3462⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5363,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1676,(R Z7144 u64 64),Z1676,Z1676⟩,(R Z2759 u22 22),Z3842⟩,⟨⟨Z1002,(R (R Z5601 u26 26) u90 90),Z1002,Z1002⟩,(R u40 Z2052 40),(R u113 Z2924 113),(R Z4354 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,(R u109 Z2322 109),Z3206⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5209 u22 22) u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1582,Z6460,Z1582,Z1582⟩,(R u113 Z2551 113),Z3559⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5438 u22 22) u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R (R Z7331 u16 16) u64 64),Z1774,Z1774⟩,Z2781,(R (R Z3923 u26 26) u90 90)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R Z5620 u26 26) u90 90),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u45 (R u43 Z2103 43) 45),Z2989,(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4961 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1421,Z5763,Z1421,Z1421⟩,(R u109 Z2360 109),Z3260⟩,⟨⟨Z565,(R (R Z5245 u26 26) u90 90),Z565,Z565⟩,⟨Z1610,(R Z6770 u16 16),Z1610,Z1610⟩,(R u113 Z2614 113),Z3616⟩,⟨⟨Z830,(R Z5473 u22 22),Z830,Z830⟩,⟨Z1867,(R Z7363 u16 16),Z1867,Z1867⟩,(R u87 Z2822 87),(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u70 Z1141 70),(R (R Z5639 u26 26) u90 90),(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R u43 Z2213 43),(R u124 Z3083 124),Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4508,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1180 87),(R (R Z5646 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u43 Z2224 43),(R u124 Z3093 124)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4980 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1447,Z5773,Z1447,Z1447⟩,(R u109 (R u78 Z2365 78) 109),Z3292⟩,⟨⟨(R Z590 u16 16),Z5260,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u124 Z2662 124),Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5480 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1885 u104 104),(R Z7372 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u87 Z2832 87),Z4210⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4600,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1199 87),Z5671,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u107 Z2241 107),(R u109 Z3134 109)⟩,⟨⟨Z315,Z5003,Z315,Z315⟩,⟨Z1503,Z5816,Z1503,Z1503⟩,(R u49 Z2491 49),Z3314⟩,⟨⟨(R u45 Z633 45),(R (R Z5340 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1656,(R Z6847 u64 64),Z1656,Z1656⟩,(R u113 Z2712 113),Z3767⟩,⟨⟨(R u87 Z968 87),(R (R Z5589 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1986,Z7679,Z1986,Z1986⟩,Z2873,Z4312⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5713,Z1254,Z1254⟩,(R u45 Z2300 45),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5038,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1559 78),Z5859,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2519 113),Z3491⟩,⟨⟨(R u78 Z709 78),Z5390,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7184 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2770,Z3868⟩,⟨⟨Z1022,(R (R Z5607 u26 26) u90 90),Z1022,Z1022⟩,(R u40 (R u8 Z2058 8) 40),Z2952,(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4930,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1389,Z5742,Z1389,Z1389⟩,(R u109 Z2327 109),Z3211⟩,⟨⟨(R u43 Z531 43),(R Z5217 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1599,Z6572,Z1599,Z1599⟩,(R u113 Z2556 113),Z3581⟩,⟨⟨Z775,(R Z5445 u22 22),Z775,Z775⟩,⟨Z1782,(R Z7336 u16 16),Z1782,Z1782⟩,Z2795,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z5626 u26 26) u90 90),Z1077,Z1077⟩,Z2155,(R u43 Z3018 43),(R (R Z4454 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4538,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1185 87),Z5653,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2228 107),(R u124 Z3099 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z4984 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u124 Z1457 124),Z5788,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 (R u43 Z2395 43) 45),(R u124 Z3296 124)⟩,⟨⟨Z602,Z5270,Z602,Z602⟩,⟨Z1621,Z6820,Z1621,Z1621⟩,(R u124 Z2669 124),Z3719⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5488 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1890,(R (R Z7382 u16 16) u64 64),Z1890,Z1890⟩,Z2841,Z4224⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,Z5686,Z1219,Z1219⟩,(R u43 Z2249 43),(R u109 Z3143 109)⟩,⟨⟨(R u87 Z343 87),Z5008,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1516,Z5828,Z1516,Z1516⟩,(R u113 Z2506 113),Z3328⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5344 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1663,(R Z7055 u16 16),Z1663,Z1663⟩,(R u113 Z2720 113),Z3813⟩,⟨⟨Z986,(R (R Z5593 u26 26) u90 90),Z986,Z986⟩,⟨Z1996,(R Z7775 u64 64),Z1996,Z1996⟩,(R Z2887 u104 104),(R (R (R Z4320 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1293,Z5720,Z1293,Z1293⟩,(R u45 Z2312 45),Z3188⟩,⟨⟨Z463,Z5050,Z463,Z463⟩,⟨(R Z1567 u90 90),Z5991,(R Z1567 u90 90),(R Z1567 u90 90)⟩,(R u49 Z2528 49),Z3505⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R Z5431 u22 22) u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1754,(R Z7297 u16 16),Z1754,Z1754⟩,Z2774,Z3878⟩,⟨⟨Z1029,(R (R Z5611 u26 26) u90 90),Z1029,Z1029⟩,(R u40 Z2063 40),(R (R Z2972 u26 26) u60 60),(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4953 u22 22) u26 26) u90 90),Z182,Z182⟩,⟨Z1408,Z5749,Z1408,Z1408⟩,(R u45 Z2332 45),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z5237 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1603 87),Z6738,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2588 49),Z3598⟩,⟨⟨(R u78 Z807 78),(R Z5453 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1819 107),(R (R Z7342 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2815,Z4108⟩,⟨⟨(R u70 Z1127 70),(R (R Z5631 u26 26) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2178,(R u124 (R u107 Z3035 107) 124),(R (R Z4464 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1190 87),Z5659,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2233 107),(R u124 Z3103 124)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4989 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1466,Z5796,Z1466,Z1466⟩,(R u109 (R u107 Z2421 107) 109),(R u124 Z3301 124)⟩,⟨⟨Z612,Z5287,Z612,Z612⟩,⟨Z1630,Z6829,Z1630,Z1630⟩,(R u124 Z2674 124),Z3756⟩,⟨⟨Z922,(R Z5495 u22 22),Z922,Z922⟩,⟨(R u109 Z1925 109),(R (R Z7397 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2847,Z4240⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4636,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1229 87),Z5694,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u124 (R u107 Z2271 107) 124),(R u109 Z3151 109)⟩,⟨⟨(R u8 Z359 8),Z5023,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5837,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u113 Z2510 113),Z3434⟩,⟨⟨(R u109 Z660 109),(R (R Z5350 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1673,(R Z7063 u16 16),Z1673,Z1673⟩,Z2748,Z3823⟩,⟨⟨Z996,(R (R Z5598 u26 26) u90 90),Z996,Z996⟩,⟨(R Z2047 u104 104),(R Z7817 u64 64),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R Z2892 u104 104),(R Z4340 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1305 u90 90),Z5727,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2317 109),Z3195⟩,⟨⟨(R u78 Z496 78),Z5198,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1576,(R Z6262 u16 16),Z1576,Z1576⟩,(R u49 Z2532 49),Z3525⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5435 u22 22) u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R (R Z7319 u16 16) u64 64),Z1770,Z1770⟩,Z2778,Z3883⟩,⟨⟨Z1040,(R (R Z5616 u26 26) u90 90),Z1040,Z1040⟩,(R u40 (R u8 Z2067 8) 40),(R u124 Z2983 124),(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4958 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,(R u109 Z2357 109),Z3250⟩,⟨⟨(R u107 Z557 107),(R (R Z5241 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),(R Z6766 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2604 113),Z3613⟩,⟨⟨(R u78 Z816 78),(R Z5458 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1837,(R Z7357 u16 16),Z1837,Z1837⟩,Z2819,(R Z4194 u22 22)⟩,⟨⟨(R u70 Z1137 70),(R (R Z5636 u26 26) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2204,(R u107 Z3044 107),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4588,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1195 87),Z5665,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2237 107),(R u45 Z3115 45)⟩,⟨⟨Z300,Z4995,Z300,Z300⟩,⟨Z1489,Z5803,Z1489,Z1489⟩,Z2480,Z3305⟩,⟨⟨Z616,Z5305,Z616,Z616⟩,⟨(R (R Z1648 u16 16) u64 64),Z6843,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2688 49),Z3762⟩,⟨⟨(R Z934 u90 90),(R Z5504 u22 22),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1943,Z7647,Z1943,Z1943⟩,(R u40 Z2856 40),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1236 87),Z5707,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2275 107),Z3176⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z5031,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1549,Z5843,Z1549,Z1549⟩,(R u113 Z2515 113),Z3463⟩,⟨⟨(R u78 Z700 78),Z5374,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1677,(R Z7151 u64 64),Z1677,Z1677⟩,Z2762,Z3847⟩,⟨⟨Z1004,(R (R Z5602 u26 26) u90 90),Z1004,Z1004⟩,(R u40 (R u8 Z2053 8) 40),(R u113 Z2928 113),(R Z4356 u22 22)⟩⟩,⟨⟨⟨Z139,(R Z4922 u22 22),Z139,Z139⟩,⟨Z1385,Z5733,Z1385,Z1385⟩,(R u109 Z2323 109),Z3207⟩,⟨⟨Z512,(R Z5210 u22 22),Z512,Z512⟩,⟨Z1584,Z6462,Z1584,Z1584⟩,(R u113 Z2552 113),Z3561⟩,⟨⟨Z758,(R (R (R Z5439 u22 22) u26 26) u90 90),Z758,Z758⟩,⟨Z1775,(R Z7332 u16 16),Z1775,Z1775⟩,Z2783,Z4056⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5621 u26 26) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2997 u90 90),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4962 u22 22),Z194,Z194⟩,⟨Z1430,Z5766,Z1430,Z1430⟩,(R u109 Z2361 109),Z3261⟩,⟨⟨Z579,(R (R Z5246 u26 26) u90 90),Z579,Z579⟩,⟨Z1611,(R Z6772 u16 16),Z1611,Z1611⟩,(R u113 Z2616 113),Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5474 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R Z7367 u16 16),Z1873,Z1873⟩,(R u87 Z2823 87),(R (R Z4203 u26 26) u90 90)⟩,⟨⟨Z1143,(R (R Z5641 u26 26) u90 90),Z1143,Z1143⟩,(R u43 Z2214 43),(R u124 Z3087 124),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1182 87),(R (R Z5648 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u43 Z2225 43),(R u124 Z3096 124)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4981 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u124 Z1448 124),Z5777,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 (R u43 Z2383 43) 45),Z3293⟩,⟨⟨(R Z591 u16 16),Z5263,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1616 87),Z6783,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u124 Z2663 124),Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5481 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1886 u104 104),(R Z7373 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u87 Z2833 87),Z4214⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1200 87),Z5676,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2243 43),(R u109 Z3137 109)⟩,⟨⟨Z318,Z5004,Z318,Z318⟩,⟨Z1513,Z5818,Z1513,Z1513⟩,(R u49 Z2492 49),Z3317⟩,⟨⟨(R u45 Z634 45),(R (R Z5341 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1657,(R Z6855 u64 64),Z1657,Z1657⟩,(R u113 Z2713 113),Z3773⟩,⟨⟨(R u87 Z969 87),(R (R Z5590 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u70 Z1988 70),Z7682,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2877,(R (R (R Z4317 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4676,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1278 u26 26),Z5716,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u45 Z2301 45),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z446 65),Z5041,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1560,Z5862,Z1560,Z1560⟩,(R u113 Z2520 113),Z3493⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5393,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7187 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2771,Z3873⟩,⟨⟨Z1024,(R (R Z5608 u26 26) u90 90),Z1024,Z1024⟩,(R u40 (R u8 Z2059 8) 40),Z2963,(R (R Z4425 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R (R Z4939 u26 26) u90 90),Z175,Z175⟩,⟨Z1390,Z5745,Z1390,Z1390⟩,(R u109 Z2328 109),(R Z3232 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z5218 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1600 87),(R Z6626 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2557 113),Z3589⟩,⟨⟨Z776,(R Z5447 u22 22),Z776,Z776⟩,⟨Z1784,(R Z7338 u16 16),Z1784,Z1784⟩,Z2801,Z4092⟩,⟨⟨(R u87 Z1083 87),(R (R Z5627 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2175,(R u124 (R u107 Z3028 107) 124),(R (R Z4455 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1187 87),Z5654,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2229 107),(R u124 Z3100 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4985 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1458 124),Z5789,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 (R u107 Z2409 107) 109),(R u124 Z3297 124)⟩,⟨⟨Z603,Z5273,Z603,Z603⟩,⟨Z1625,Z6822,Z1625,Z1625⟩,(R u124 Z2671 124),Z3733⟩,⟨⟨(R Z906 u22 22),(R Z5490 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1892 45),(R Z7388 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u40 Z2843 40),Z4232⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1220 8),Z5687,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u43 Z2251 43),(R u109 Z3145 109)⟩,⟨⟨(R u87 Z345 87),Z5010,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1517,Z5830,Z1517,Z1517⟩,(R u113 Z2507 113),Z3339⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5345 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1668,(R Z7056 u16 16),Z1668,Z1668⟩,(R u113 Z2725 113),Z3814⟩,⟨⟨Z989,(R (R Z5594 u26 26) u90 90),Z989,Z989⟩,⟨(R Z2043 u104 104),(R Z7790 u64 64),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2888,(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1301 u90 90),Z5721,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2314 109),Z3189⟩,⟨⟨Z474,Z5052,Z474,Z474⟩,⟨Z1572,(R Z6256 u16 16),Z1572,Z1572⟩,(R u49 Z2529 49),Z3517⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5432 u22 22) u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1755,(R Z7299 u16 16),Z1755,Z1755⟩,Z2775,Z3880⟩,⟨⟨Z1036,(R (R Z5612 u26 26) u90 90),Z1036,Z1036⟩,(R u40 (R u8 Z2064 8) 40),(R u124 Z2973 124),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨Z183,(R Z4954 u22 22),Z183,Z183⟩,⟨Z1409,Z5754,Z1409,Z1409⟩,(R u45 Z2335 45),Z3237⟩,⟨⟨(R u107 Z551 107),(R (R Z5238 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z6752,Z1604,Z1604⟩,(R u49 Z2591 49),Z3599⟩,⟨⟨Z809,(R Z5455 u22 22),Z809,Z809⟩,⟨(R u107 Z1827 107),(R (R Z7352 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2816,Z4116⟩,⟨⟨(R u70 Z1131 70),(R (R Z5632 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2201,(R u107 Z3037 107),(R (R Z4466 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1191 87),Z5661,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2234 107),(R u124 Z3104 124)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4990 u26 26) u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1468,Z5798,Z1468,Z1468⟩,Z2435,(R u124 Z3302 124)⟩,⟨⟨Z613,Z5288,Z613,Z613⟩,⟨Z1636,Z6839,Z1636,Z1636⟩,Z2677,Z3758⟩,⟨⟨(R Z930 u90 90),(R Z5497 u22 22),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1930 109),(R Z7460 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u40 Z2850 40),Z4246⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4644,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1231 87),Z5696,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2272 107),Z3153⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5027,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5839,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2511 113),Z3439⟩,⟨⟨(R u109 Z664 109),(R (R Z5351 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1674,(R Z7064 u16 16),Z1674,Z1674⟩,(R Z2756 u22 22),Z3825⟩,⟨⟨Z1000,(R (R Z5599 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2048,Z7843,Z2048,Z2048⟩,(R u49 Z2902 49),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,(R u109 Z2320 109),Z3204⟩,⟨⟨(R u78 Z498 78),Z5201,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,(R Z6264 u16 16),Z1578,Z1578⟩,(R u113 Z2549 113),Z3553⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5436 u22 22) u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,(R Z7320 u16 16),Z1771,Z1771⟩,Z2779,Z3885⟩,⟨⟨Z1042,(R (R Z5617 u26 26) u90 90),Z1042,Z1042⟩,(R u40 (R u8 Z2068 8) 40),(R u124 Z2984 124),(R (R Z4442 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4959 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1418,Z5760,Z1418,Z1418⟩,(R u109 Z2358 109),Z3255⟩,⟨⟨(R u107 Z558 107),(R (R Z5242 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,(R Z6767 u16 16),Z1608,Z1608⟩,(R u113 Z2605 113),Z3614⟩,⟨⟨(R u78 Z819 78),(R Z5460 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u40 Z1849 40),(R Z7358 u16 16),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u87 Z2820 87),(R Z4196 u22 22)⟩,⟨⟨(R u70 Z1138 70),(R (R Z5637 u26 26) u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2206,(R u107 Z3045 107),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4592,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1196 87),Z5666,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u107 Z2238 107),(R u45 Z3117 45)⟩,⟨⟨(R u8 Z302 8),Z4997,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1490,Z5805,Z1490,Z1490⟩,(R Z2482 u104 104),(R u124 Z3307 124)⟩,⟨⟨Z617,Z5308,Z617,Z617⟩,⟨(R (R Z1649 u16 16) u64 64),Z6844,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2694 49),Z3763⟩,⟨⟨Z936,(R Z5505 u22 22),Z936,Z936⟩,⟨Z1975,Z7648,Z1975,Z1975⟩,(R u40 Z2859 40),Z4284⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,Z5708,Z1242,Z1242⟩,(R u124 (R u107 Z2276 107) 124),Z3178⟩,⟨⟨Z406,Z5032,Z406,Z406⟩,⟨(R u78 Z1553 78),Z5848,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2516 113),Z3465⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5375,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7176 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2764,Z3854⟩,⟨⟨Z1005,(R (R Z5603 u26 26) u90 90),Z1005,Z1005⟩,(R u40 Z2054 40),(R u113 Z2937 113),(R (R Z4421 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4924 u26 26) u90 90),Z141,Z141⟩,⟨Z1386,Z5734,Z1386,Z1386⟩,(R u109 Z2324 109),Z3208⟩,⟨⟨(R u43 Z519 43),(R Z5211 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1585,Z6464,Z1585,Z1585⟩,(R u113 Z2553 113),Z3572⟩,⟨⟨Z772,(R (R (R Z5441 u22 22) u26 26) u90 90),Z772,Z772⟩,⟨Z1779,(R Z7333 u16 16),Z1779,Z1779⟩,Z2785,(R Z4062 u22 22)⟩,⟨⟨(R Z1068 u23 23),(R (R Z5623 u26 26) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u109 (R u107 Z2139 107) 109),Z2999,(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4964 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5767,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u109 (R u78 Z2362 78) 109),Z3262⟩,⟨⟨(R Z586 u16 16),Z5248,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1612 87),(R Z6774 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2617 113),Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5475 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1878,(R Z7368 u16 16),Z1878,Z1878⟩,(R u87 Z2828 87),(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u87 Z1175 87),(R (R Z5642 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2217 43),(R u124 Z3089 124),Z4496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20321 ok20321)
