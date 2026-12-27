import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 8264961083723387158552) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309487) (lf 113261912113206) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441489) (lf 8707655914397899292686) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259987013) (lf 9371954907919625748556) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004648) (lf 8781415881189735350308) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944616) (lf 11274715176) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858300559) (lf 1004417077253636134) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 9445669805729839185958) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552427150) (lf 1117005965339246659) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1531963) (lf 8265006131814288850990) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 8781289765007005958152) (lf 2023635) (lf 2023635)) (node (lf 140754267570412) (lf 1044932977064640562) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 105563317338136) (lf 15637749897) (lf 15637749897)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 6272631656766815633428) (lf 1925351) (lf 1925351))) (node (node (lf 1400971) (lf 3359063) (lf 1400971) (lf 1400971)) (node (lf 61026049777679) (lf 7527091324072197799966) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 9372063005305799114848) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129196200) (lf 8560090981101837107236) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 117108257235077) (lf 900803493189935128) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322962) (lf 9371873823335123632168) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53331750412361) (lf 950357389721616432) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147507) (lf 936842186350624810) (lf 8121147507) (lf 8121147507))) (node (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 855786745484361882) (lf 837769590141796404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901705) (lf 747672308961034248) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953151) (lf 1044939574134423612) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1351813) (lf 3162419) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 9150539907251877609496) (lf 129205167055019) (lf 129205167055019)) (node (lf 581699) (lf 123157785346106) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 8781415872393642328084) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301854223) (lf 3195235) (lf 5301854223) (lf 5301854223)) (node (lf 105015105904783) (lf 7822284265248361283614) (lf 105015105904783) (lf 105015105904783)) (node (lf 7181279307) (lf 950356287928270862) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 8560172045895129923620) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 7379535393577343860780) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329734856) (lf 1153037514895786032) (lf 123159329734856) (lf 123159329734856)) (node (lf 13872528070710259515496) (lf 8781713122063677227050) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1368103) (lf 9371702677753190219800) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 1116998268757737524) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 7674647250169005228040) (lf 761883) (lf 761883)) (node (lf 1729453183464112192) (lf 1071984262045827132) (lf 1729453183464112192) (lf 1729453183464112192)))) (node (node (node (lf 10134610055) (lf 3195197) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 6420241643651337650206) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 139650862661696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 1071938082557100052) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842271574514024582) (lf 3211631) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 9371900839435329765406) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980293) (lf 122606552842276) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485263) (lf 7674638259462424887334) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1532059) (lf 139651063988276) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 140751649374268) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 1098975073886765104) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981531652230) (lf 95667712540696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638307647519) (lf 17046683700) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749)) (lf 3293443)))) (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 7084387477402337886232) (lf 11342766217) (lf 11342766217)) (node (lf 140200551866543) (lf 9371900852629469298742) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589668560) (lf 882783596854083598) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261111941) (lf 3457353) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060967) (lf 819741997224329246) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 123159127523406) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 792723698397610020) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 63225878454323) (lf 8264961092519480180776) (lf 63225878454323) (lf 63225878454323)) (node (lf 113813078204559) (lf 116009885728810) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 7231916403891613597738) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6509813785) (lf 1117015865977405536) (lf 6509813785) (lf 6509813785)) (node (lf 34638576115755) (lf 109962840309806) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 6125057697579801018376) (lf 1826967) (lf 1826967)) (node (lf 17181868268) (lf 1153019369732145202) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 873778601320824964) (lf 3457321) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 32438613270539) (lf 8265042148516679974936) (lf 32438613270539) (lf 32438613270539)) (node (lf 4362592305) (lf 9371846811632964010042) (lf 4362592305) (lf 4362592305)) (node (lf 1925315) (lf 7010501419716539875348) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3490135) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 9150404802561591132190) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 855774093315112996) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 10201096216) (lf 2080579607) (lf 2080579607)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 950367285326413872) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 1098971775351881770) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 9150296712871999160344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126002723126591642) (lf 1116992771199516724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 765686707470549000) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388927) (lf 936856480001851452) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578930204810) (lf 9371954879332323426328) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9002803822876323872788) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 9371810767442782191646) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772278987) (lf 950373880114577422) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 9445669804630327558180) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573011789929414664) (lf 13087637548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 8265042159511796252716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990867) (lf 1099000916571226162) (lf 1990867) (lf 1990867)) (node (lf 13872528070710125199448) (lf 801737494722134064) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 88859811084653856798556166) (lf 6862963498122637312024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 1008918473160097844) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007643) (lf 936823494652952584) (lf 1007643) (lf 1007643)) (node (lf 141304358969537) (lf 1099008059235991612) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3211583) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 7084324430306089467934) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302198343) (lf 8265096218100487585864) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 6494001601647080685604) (lf 16577798375) (lf 16577798375))) (node (node (lf 401423) (lf 3482023) (lf 401423) (lf 401423)) (node (lf 3288703017) (lf 136350046027806) (lf 3288703017) (lf 3288703017)) (node (lf 15906513101) (lf 1044957720103157796) (lf 15906513101) (lf 15906513101)) (node (lf 131407143362735) (lf 7010564480006927826982) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 12282306713) (lf 837765192095268910) (lf 12282306713) (lf 12282306713)) (node (lf 729159) (lf 1004417079266902084) (lf 729159) (lf 729159)) (node (lf 2056435) (lf 7674728336952530599984) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241189) (lf 864774695634239512) (lf 57727112241189) (lf 57727112241189)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 778319) (lf 666610814203101198) (lf 778319) (lf 778319)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 8264979098121896673304) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833759) (lf 136351656640566) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 1071934784022216718) (lf 942181) (lf 942181))) (node (node (lf 900812293645844612) (lf 3457357) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770743847) (lf 918821190502875166) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135164195684672269221896) (lf 123159530176596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 8560081973902582349860) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 92487031319405306755432466) (lf 105564391079976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 950373881993625642) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 9002803834970951778346) (lf 16712114419) (lf 16712114419))) (node (node (lf 532505) (lf 17047249022) (lf 532505) (lf 532505)) (node (lf 94905178124558541550665754) (lf 8265096203806836424750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 738665109706276872) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186634747998) (lf 7674728338052042227762) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8265060162915189489688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657575997) (lf 9371864826031473524794) (lf 8657575997) (lf 8657575997)) (node (lf 7315726437) (lf 9445471637450629873684) (lf 7315726437) (lf 7315726437))) (node (node (lf 1679499) (lf 3490139) (lf 1679499) (lf 1679499)) (node (lf 97318524477583) (lf 7527109338470707314718) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 122604673794056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1062939679261163556) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 107212987334686) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299813) (lf 9371729710346070769708) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085573325) (lf 1044951123838697520) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 7674728333653995716650) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044026257412) (lf 6862945483724127797272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 1008908577555300404) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950553) (lf 8781415865796572561416) (lf 16711950553) (lf 16711950553)) (node (lf 9445881518900173848766) (lf 1098986069003108412) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 756691602306826270) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 7674647256766074994708) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651750) (lf 8265060166213724373022) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 950356288330924052) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 9003074047650059616292) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877013) (lf 107214866432052) (lf 14563877013) (lf 14563877013)) (node (lf 16577388723) (lf 112161729380396) (lf 16577388723) (lf 16577388723)) (node (lf 102762974726248130400632900) (lf 122609505796156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283625) (lf 9002812845468741419056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 96218610196615) (lf 7600833261072361553944) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823350956079) (lf 13825065012) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 1098953083654209544) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 1153055653616320572) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4899020805) (lf 3375425) (lf 4899020805) (lf 4899020805)) (node (lf 11879686309) (lf 7822194193255813709854) (lf 11879686309) (lf 11879686309)) (node (lf 13893181639) (lf 136352864600136) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 6494019616045590200356) (lf 16040911047) (lf 16040911047))) (node (node (lf 663561) (lf 3252619) (lf 663561) (lf 663561)) (node (lf 97318524526761) (lf 783718697629237288) (lf 97318524526761) (lf 97318524526761)) (node (lf 61028331806735) (lf 1153037514090479652) (lf 61028331806735) (lf 61028331806735)) (node (lf 1076488969238724782) (lf 882796790993616934) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 16711688361) (lf 7084369475098456277038) (lf 16711688361) (lf 16711688361)) (node (lf 974871) (lf 1153037517043269712) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 8707800048277673082928) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786647049) (lf 1008889885857579032) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405471) (lf 8265006136212335362102) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827023) (lf 7010501416418004992014) (lf 1827023) (lf 1827023)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548574) (lf 7527136375461634375738) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892581) (lf 7674728318260832927758) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 61027123585067) (lf 1116979577059967006) (lf 61027123585067) (lf 61027123585067)) (node (lf 110514274869385) (lf 139652204838996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 801730897652367396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108257235091) (lf 878288798956634136) (lf 117108257235091) (lf 117108257235091)) (node (lf 102266796662930) (lf 9371846801737359360040) (lf 102266796662930) (lf 102266796662930)) (node (lf 1712209) (lf 1071972721200316458) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 9002812842170206535722) (lf 16712114389) (lf 16712114389))) (node (node (lf 1297089473536049176) (lf 6715326495137909162008) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 105015911211163) (lf 9371954891426951331886) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 8560027915313891016712) (lf 8120901717) (lf 8120901717)) (node (lf 115457101795695841518534718) (lf 9003083062545895768114) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 113259898847256) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197744817) (lf 8265096210403906191418) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 6494019607249497178132) (lf 7852630117) (lf 7852630117))) (node (node (lf 112161729888388) (lf 3440993) (lf 112161729888388) (lf 112161729888388)) (node (lf 131403519221903) (lf 9150422816960100646942) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 1062965519663857672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 7674701308757696561188) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 1144008871808237612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322191048) (lf 1071972721602969648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 8781587021274110623786) (lf 16577781943) (lf 16577781943))) (node (node (lf 125355869667493) (lf 7822176175558769311768) (lf 125355869667493) (lf 125355869667493)) (node (lf 1423172670715281452) (lf 918839882200645684) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711884953) (lf 7674638242969750470664) (lf 16711884953) (lf 16711884953)) (node (lf 70927023808577) (lf 1071971067906097212) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 7822176178857304195102) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 882786895388966932) (lf 1892455) (lf 1892455))) (node (node (lf 927828394254614662) (lf 3244397) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8781505959233624260750) (lf 9150512888952648220702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285802504260) (lf 950356289404665892) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1957999) (lf 6494019617145101828134) (lf 1957999) (lf 1957999))) (node (node (lf 3959676955) (lf 116561319460916) (lf 3959676955) (lf 3959676955)) (node (lf 12282290327) (lf 8265096202707324796972) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771141) (lf 129757338239036) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114393) (lf 936845484885508144) (lf 16712114393) (lf 16712114393))) (node (node (lf 819750800968704134) (lf 9150359763266782461976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216705591) (lf 15033172020) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 9002866866674037407752) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 9445777908613570691140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899282953) (lf 3178821) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280693907620) (lf 783713200071098398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893165191) (lf 8265096220299510841420) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 7231889378995314442276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 864788446912544936) (lf 95668786282536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100949364644900102929465358) (lf 1004399485067329574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 1071947978161750054) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014031999119) (lf 1008918479804039244) (lf 105014031999119) (lf 105014031999119)) (node (lf 136352328237224) (lf 8264979110216524578862) (lf 136352328237224) (lf 136352328237224)) (node (lf 1777863) (lf 639585917903945736) (lf 1777863) (lf 1777863)) (node (lf 17249034485) (lf 9445795912016963928112) (lf 17249034485) (lf 17249034485))) (node (node (lf 10920940892388331913224) (lf 7084369463003828371480) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 140200686117047) (lf 8265060179407863906358) (lf 140200686117047) (lf 140200686117047)) (node (lf 8657838173) (lf 6494019603950962294798) (lf 8657838173) (lf 8657838173)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 100065759117336) (lf 11879653543) (lf 11879653543)) (node (lf 105015911309471) (lf 8265096208204882935862) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 8781442890692871716878) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261111943) (lf 3162439) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 9002776810074652622884) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1116985074618105896) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 950356289807319082) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 6567833617236861780010) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638710399027) (lf 105564793733166) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 666607515668217864) (lf 1728663) (lf 1728663)) (node (lf 17181917428) (lf 1062947375842558002) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 9150449835259330035736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356260913) (lf 7822320309438543102010) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 6493992585651732906004) (lf 1990887) (lf 1990887))) (node (node (lf 1663115) (lf 3408215) (lf 1663115) (lf 1663115)) (node (lf 61027123585039) (lf 7822239229252087496734) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455598217) (lf 139654620758136) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020815994978472) (lf 8781451909986754379812) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14295408773) (lf 900803493190197272) (lf 14295408773) (lf 14295408773)) (node (lf 33538661834789) (lf 116559507521576) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 116010288382000) (lf 5436465225) (lf 5436465225)) (node (lf 8523817079) (lf 1044928579018129450) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 1126004372998078634) (lf 900819985864507444) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 7674593206973476683784) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887615) (lf 1062953972912341052) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1613957) (lf 3195187) (lf 1613957) (lf 1613957)) (node (lf 837765199746654346) (lf 9371900836136794882072) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1614019) (lf 9150593969139103825978) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 6567833605142233874452) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 131404458746027) (lf 8265006123018195828766) (lf 131404458746027) (lf 131404458746027)) (node (lf 5167996939) (lf 1004399483456716814) (lf 5167996939) (lf 5167996939)) (node (lf 1639370194860933196) (lf 8560226089090658467876) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 102266124582956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696403) (lf 1153044111965552688) (lf 696403) (lf 696403)) (node (lf 13872528070710259515480) (lf 9003074050948594499626) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 30239724216359) (lf 6420241640352802766872) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 918844280247222324) (lf 35738356244527) (lf 35738356244527)) (node (lf 778315) (lf 9002812823478508863496) (lf 778315) (lf 778315)) (node (lf 17249067257) (lf 1099005860212703292) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057410602) (lf 774706000816341022) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8412634141899923931268) (lf 112163608428616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1098959680723976212) (lf 7986798631) (lf 7986798631))) (node (node (lf 122889) (lf 3244399) (lf 122889) (lf 122889)) (node (lf 3288719401) (lf 123155906297886) (lf 3288719401) (lf 3288719401)) (node (lf 15906480331) (lf 1004407181514620964) (lf 15906480331) (lf 15906480331)) (node (lf 140203773485231) (lf 8560081975002093977638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671579283) (lf 1008913531129298998) (lf 10671579283) (lf 10671579283)) (node (lf 12953510057) (lf 136350985551916) (lf 12953510057) (lf 12953510057)) (node (lf 1098997070630109332) (lf 140746079068220) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833459) (lf 1153018270220517424) (lf 8523833459) (lf 8523833459))) (node (node (lf 1384489) (lf 9150368770466037219352) (lf 1384489) (lf 1384489)) (node (lf 69823216672815) (lf 1144050653250650164) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 8781587002582412951560) (lf 6510321741) (lf 6510321741)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 7379535382582227583000) (lf 15637749927) (lf 15637749927)) (node (lf 140200551866527) (lf 123157516910646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564909264) (lf 936826793187835918) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261243017) (lf 3375437) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994319) (lf 837756396002246686) (lf 34637904994319) (lf 34637904994319)) (node (lf 57730333745221) (lf 136353267253326) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 7010555471708161441828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 92484965266054652776169490) (lf 7379535391378320605224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717199) (lf 122606955495466) (lf 131405532717199) (lf 131405532717199)) (node (lf 64328208916533) (lf 7674638261661448142890) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 532511) (lf 1144037463741677664) (lf 532511) (lf 532511)) (node (lf 32439015923739) (lf 112161863598126) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023623) (lf 6272631650169745866760) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 7674701316454277955634) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (node (lf 70922862583857) (lf 8265060181606887161914) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990851) (lf 7674584206371291693076) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3539287) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 9371765731446508404766) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013001) (lf 950356287525617672) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 882795691481989156) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 13087473688) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412517) (lf 139649252048936) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 1004410480854859824) (lf 6510223437) (lf 6510223437)) (node (lf 16712130803) (lf 1153014971685634090) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274414894044227608610) (lf 9371657641756916432920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9224227823600260169882) (lf 1144014369366392884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885013) (lf 7010528434717234380808) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099734106334) (lf 1044942872669356092) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 136349643374616) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 46734412161093) (lf 9372062984415078187066) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 801722101559345172) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 7527172388865490616350) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893197963) (lf 1004417075643023374) (lf 13893197963) (lf 13893197963)) (node (lf 1639370194458083372) (lf 8707908128071660404772) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10268893333) (lf 107214061076526) (lf 10268893333) (lf 10268893333)) (node (lf 12819292339) (lf 109962706092076) (lf 12819292339) (lf 12819292339)) (node (lf 1728659) (lf 1153037515030003762) (lf 1728659) (lf 1728659)) (node (lf 16712130805) (lf 7231925414389403238448) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811120682653817520134) (lf 7084324427007554584600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 13690830900) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 1044909887320457224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358772929) (lf 1153051255569743932) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7305658333200028598407) (lf 3244351) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 7379472335485979164702) (lf 11611234469) (lf 11611234469)) (node (lf 6912811079) (lf 116561655005256) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 747687702123823140) (lf 15638257863) (lf 15638257863))) (node (node (lf 663567) (lf 3228021) (lf 663567) (lf 663567)) (node (lf 4362477613) (lf 139648580960286) (lf 4362477613) (lf 4362477613)) (node (lf 15906480325) (lf 1062965521542905892) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 7674647266661679644710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 16711606441) (lf 954858784151732270) (lf 16711606441) (lf 16711606441)) (node (lf 974937) (lf 1099000917779185732) (lf 974937) (lf 974937)) (node (lf 2056427) (lf 8560172052492199690288) (lf 2056427) (lf 2056427))) (node (node (lf 26940786663433) (lf 900803493190074392) (lf 26940786663433) (lf 26940786663433)) (node (lf 96114251527134608856891438) (lf 102266795671606) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1040479) (lf 6272631653468280750094) (lf 1040479) (lf 1040479)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 102264782405656) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551768223) (lf 139650191573046) (lf 140200551768223) (lf 140200551768223)) (node (lf 876647) (lf 1152999578522845198) (lf 876647) (lf 876647))) (node (node (lf 7379454317793297612932) (lf 3359055) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 954849988058710046) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485877768) (lf 9150593983432754987092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 8707655926492527198244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102816619585683) (lf 8265042157312772997160) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 1004417077522071594) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641320661) (lf 9445525692740786323498) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 794649) (lf 6198817661073102192664) (lf 794649) (lf 794649)) (node (lf 94905178124558541550600218) (lf 116559910174766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 7010501413119470108680) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 9002893911361545863218) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 112160387203096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 11806492703664705601584) (lf 7822347331036307374138) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852597349) (lf 6494001592850987663380) (lf 7852597349) (lf 7852597349))) (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (node (lf 131403519221927) (lf 7822257243650597011486) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 950373879711924232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1071946878650122276) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893319) (lf 878304192522305566) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299797) (lf 837764092583641132) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573321) (lf 1044957720908464176) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 9002893906963499352106) (lf 17114783987) (lf 17114783987))) (node (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977645) (lf 12482723892) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272217) (lf 6567833598545164107784) (lf 15101272217) (lf 15101272217)) (node (lf 9408965512754617893054) (lf 1153029265336860732) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 7084306415907579953182) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697607) (lf 3342697) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 112160789856286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 801722103908155412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 9445795905419894161444) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877001) (lf 107215269134388) (lf 14563877001) (lf 14563877001)) (node (lf 12819292327) (lf 9150503889449974857772) (lf 12819292327) (lf 12819292327)) (node (lf 102762089264516544363790356) (lf 127557509644348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249018101) (lf 9445534703238575964208) (lf 17249018101) (lf 17249018101))) (node (node (lf 127005338443943) (lf 7822194189957278826520) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956063) (lf 1008922871206674484) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1152996279987961864) (lf 1728715) (lf 1728715)) (node (lf 141303956119745) (lf 7674728344649111994430) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577765) (lf 94568603549726) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 6567806592340562624548) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219401) (lf 3375481) (lf 5436219401) (lf 5436219401)) (node (lf 106114751783085) (lf 7084333443002902364200) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 1153044111160246308) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696787118) (lf 936839987327369254) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 4228112399) (lf 1116999922857476160) (lf 4228112399) (lf 4228112399)) (node (lf 16711688345) (lf 100067235512366) (lf 16711688345) (lf 16711688345)) (node (lf 103367511432038938879508502) (lf 1153044114113036368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 9445669811227397324848) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128485) (lf 10200973336) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117051) (lf 105565330604086) (lf 140200686117051) (lf 140200686117051)) (node (lf 2089183) (lf 7674584203072756809742) (lf 2089183) (lf 2089183)) (lf 3457297)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 11879653513) (lf 7527136356769936703512) (lf 11879653513) (lf 11879653513)) (node (lf 9371810785588751483038) (lf 7822284280641524072506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925349) (lf 8560226076996030562318) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 6863008537417445982238) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 9372062998708729348180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 7010564478907416199204) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14295408787) (lf 878294296514854936) (lf 14295408787) (lf 14295408787)) (node (lf 133053390700723) (lf 8265060171711282511912) (lf 133053390700723) (lf 133053390700723)) (node (lf 44535523156041) (lf 1098994318964588586) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205973) (lf 9445534699940041080874) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 303139) (lf 6862900447727854010392) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 136351119769646) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 8707601867903835865096) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985975) (lf 9445831941913494585394) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 9150512885654113337368) (lf 102815948431499) (lf 102815948431499)) (node (lf 17248559281) (lf 116560715481146) (lf 17248559281) (lf 17248559281)) (node (lf 7315693637) (lf 6567806583544469602324) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 105015105904807) (lf 9371783745845017919518) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 950349690858405902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707718976887310499876) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 7379517379178834346028) (lf 1499191) (lf 1499191)) (node (lf 114912791199944) (lf 1071979318672736304) (lf 114912791199944) (lf 114912791199944)) (node (lf 9372063017957968363702) (lf 9445669807928862441514) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026915284316102788) (lf 8264898033328603856920) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1423171021246464044) (lf 954868679756480564) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 778333) (lf 8560081958509419560968) (lf 778333) (lf 778333)) (node (lf 70927023611969) (lf 1098992666072973372) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 8264898036627138740254) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 936830091722719252) (lf 7449944167) (lf 7449944167))) (node (node (lf 927837190347636870) (lf 3309933) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1450033) (lf 8265096195010743402526) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1004399484933111844) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 765703200144965670) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 123158389325876) (lf 1302683) (lf 1302683)) (node (lf 16577388711) (lf 116559775957036) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771093) (lf 130856044576828) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249018089) (lf 1044931877553012784) (lf 17249018089) (lf 17249018089))) (node (node (lf 1035927981531660455) (lf 9371720692151699734552) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 34638576082975) (lf 1117015860944044084) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 7674728314962298044424) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 8707908152260916215888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 116561923440716) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 7674611236765148987428) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409704) (lf 837761893560385576) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644900102929432590) (lf 116009617293350) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 1098969576328626214) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 136352328237208) (lf 102266258800686) (lf 136352328237208) (lf 136352328237208)) (node (lf 2023641) (lf 7010402333927667777544) (lf 2023641) (lf 2023641)) (node (lf 17249034477) (lf 855781789896507442) (lf 17249034477) (lf 17249034477))) (node (node (lf 97318121824421) (lf 7379517368183718068248) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691307167) (lf 112162400469046) (lf 106115691307167) (lf 106115691307167)) (node (lf 8657838169) (lf 765690006005432334) (lf 8657838169) (lf 8657838169)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 9150404799263056248856) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866551) (lf 116560447045686) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958062288) (lf 7010564466812788293646) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 92919001325701) (lf 3375433) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637904994343) (lf 9150368773764572102686) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259986953) (lf 139651667968076) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 9445498667844487168036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 32439284441139) (lf 1144006672784982056) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 1004399485335765034) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 792726996932493354) (lf 2007157) (lf 2007157))) (node (node (lf 253977) (lf 14228676692) (lf 253977) (lf 253977)) (node (lf 34638710399019) (lf 9150449847353957941294) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 7010429355525432049672) (lf 1827015) (lf 1827015)) (node (lf 17181917420) (lf 1071954575231516722) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371810764144247308312) (lf 1400875) (lf 1400875)) (node (lf 4362592317) (lf 109963645616186) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 6567779561946705330196) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 8264961087021922041886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906181) (lf 950349690455752712) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 9002812838871671652388) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 1008913529116033048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661834773) (lf 123156577386536) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223439) (lf 122607358148656) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 1062942977796046890) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1126004372998078618) (lf 1008906378532012084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 8560036922513145774088) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 1071961172301299772) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064430763) (lf 123155503644696) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1630403) (lf 9371954898024021098554) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 792714902304587796) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 3309923) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214411) (lf 116008006680590) (lf 13893214411) (lf 13893214411)) (node (lf 1639370194860933164) (lf 8707800041680603316260) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 8265006130714777223212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 122607492366386) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466164312) (lf 9445795908718429044778) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88858040197222780681601030) (lf 774702702281457688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 13422362676) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 855758700152324104) (lf 680011) (lf 680011)) (node (lf 17249067233) (lf 1153049056546455612) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 6715389548831227346974) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 9371864833728054919240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1153002877057728532) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288457225) (lf 3285391) (lf 3288457225) (lf 3288457225)) (node (lf 4362477615) (lf 9150593953745941037086) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 950373881590972452) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452495) (lf 9002803832771928522790) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579275) (lf 13087719478) (lf 10671579275) (lf 10671579275)) (node (lf 12953510041) (lf 139649520484396) (lf 12953510041) (lf 12953510041)) (node (lf 1098995421161226388) (lf 140752454680636) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833403) (lf 7674701315354766327856) (lf 8523833403) (lf 8523833403))) (node (node (lf 26940786663461) (lf 819738698689445912) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 7084387493895012302902) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 9002947931467330224136) (lf 6241820749) (lf 6241820749)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 7527109335172172431384) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015642808479) (lf 9150593966940080570422) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 1044913185855340558) (lf 843877) (lf 843877))) (node (node (lf 756688309476966532) (lf 3391821) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61027123601455) (lf 864777994169122846) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259970569) (lf 139651802185806) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 7231916400593078714404) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319406406334308386) (lf 8264979106917989695528) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 950363986388828202) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316468) (lf 8560081977201117233194) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 794655) (lf 16643981379) (lf 794655) (lf 794655)) (node (lf 94902964506261946789871642) (lf 9150503890549486485550) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 6493992579054663139336) (lf 1630359) (lf 1630359)) (node (lf 70927023726655) (lf 9002866889763781591090) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9150485864056349065240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362575921) (lf 112162668904506) (lf 4362575921) (lf 4362575921)) (node (lf 1089999768121016514) (lf 8781388850795878055956) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221931) (lf 7084387480700872769566) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 1004399483054063624) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 936838887815741476) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412501) (lf 8264925065921484406828) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 950373882396278832) (lf 6510223433) (lf 6510223433)) (node (lf 17114800375) (lf 8560145027595900534826) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 756688303771942936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026805) (lf 864793387331960884) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368537) (lf 7674611221371986198536) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 1062957271447273532) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 7010564470111323176980) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198697611) (lf 3228009) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 109961766567966) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634004080183119200394) (lf 1071979316391034894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 9445777891021384646692) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268893321) (lf 878307492130979886) (lf 10268893321) (lf 10268893321)) (node (lf 12282388647) (lf 9150485875051465343020) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 122608297689148) (lf 1744981) (lf 1744981)) (node (lf 17249018103) (lf 7674647272159237783600) (lf 17249018103) (lf 17249018103))) (node (node (lf 88859811120685952352403462) (lf 7379472332187444281368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956087) (lf 1144026463994478644) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 1062924286098374664) (lf 1827019) (lf 1827019)) (node (lf 17249018081) (lf 1099009158747635772) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528711) (lf 123158724870216) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 7674593222366639472676) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219407) (lf 3277173) (lf 5436219407) (lf 5436219407)) (node (lf 4362477609) (lf 9372062969021915398174) (lf 4362477609) (lf 4362477609)) (node (lf 1062963875027697860) (lf 1062972118612672548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144045712696983758) (lf 9002812839971183280166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269909) (lf 918841539252813888) (lf 1269909) (lf 1269909)) (node (lf 16711606425) (lf 11677368366) (lf 16711606425) (lf 16711606425)) (node (lf 974919) (lf 1071979320820219984) (lf 974919) (lf 974919)) (node (lf 2056379) (lf 8707746005082144538672) (lf 2056379) (lf 2056379))) (node (node (lf 57727649128487) (lf 918817891967991832) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 9150422830154240180278) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 6493992582353198022670) (lf 778271) (lf 778271)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 11342749833) (lf 9150422813661565763608) (lf 11342749833) (lf 11342749833)) (node (lf 7084410014100092207262) (lf 9372062982216054931510) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 942187) (lf 7674701296663068655630) (lf 942187) (lf 942187))) (node (node (lf 900812294652502150) (lf 3457359) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049810471) (lf 1008893184392462366) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485861384) (lf 9371954912317672259668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 9002803831672416895012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981059645284720644) (lf 3211649) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 133603213631667) (lf 109962437656616) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 1044951123436044330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 801734196187250730) (lf 16443662549) (lf 16443662549))) (node (node (lf 6510092313) (lf 6346391613663047041048) (lf 6510092313) (lf 6510092313)) (node (lf 94905178124557991190806554) (lf 123156980039726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 7231862342004387381256) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711704186097745982) (lf 8781587025672157134898) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 9150503878454858579992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12953575601) (lf 113262180548666) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 6567788569145960087572) (lf 7047258181) (lf 7047258181))) (node (node (lf 1679493) (lf 3375457) (lf 1679493) (lf 1679493)) (node (lf 105015240155279) (lf 8264979101420431556638) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 1004417075240370184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1098968476816998436) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282175639) (lf 878307491057238046) (lf 12282175639) (lf 12282175639)) (node (lf 64324987297813) (lf 900814488306352172) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1062965522348212272) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 8560226092389193351210) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905424130181) (lf 7379454317788934766616) (lf 125905424130181) (lf 125905424130181)) (node (lf 11658630518499585720364) (lf 1116994970222805044) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16711885001) (lf 792708305234821128) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 1044949469739221052) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 33538124898341) (lf 7379454321087469649950) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 9445534687845413175316) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3178861) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 9150503881753393463326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 950352990869733412) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906480301) (lf 9003083054849314373668) (lf 15906480301) (lf 15906480301))) (node (node (lf 972861642219094152) (lf 109964249595956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292311) (lf 113261241024556) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632852) (lf 127558314950716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238745) (lf 855780690384879664) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875364007) (lf 8264916047727113371672) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 14227767348) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403)) (node (lf 1157564758855778496) (lf 8707800059272789360708) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2751668233) (lf 3522881) (lf 2751668233) (lf 2751668233)) (node (lf 15906250925) (lf 9150359766565317345310) (lf 15906250925) (lf 15906250925)) (node (lf 13490512007) (lf 9372062992111659581512) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 765702100633337892) (lf 16577781927) (lf 16577781927))) (node (node (lf 663601) (lf 3408249) (lf 663601) (lf 663601)) (node (lf 106114751783081) (lf 7379481348182792060968) (lf 106114751783081) (lf 106114751783081)) (node (lf 100949364644900102929465414) (lf 950352991003951142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712428351662) (lf 1044926379994873894) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711491737) (lf 9150404811357684154414) (lf 16711491737) (lf 16711491737)) (node (lf 1777875) (lf 1099008066416705644) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8707908134668730171440) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112224777) (lf 1116976278525083672) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372719) (lf 9371810780636921724982) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826975) (lf 8707601871202370748430) (lf 1826975) (lf 1826975)) (lf 3391763)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 7822284261949826400280) (lf 15637815465) (lf 15637815465)) (node (lf 9371810785588483047582) (lf 8265006138411358617658) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 8707800029585975410702) (lf 1990885) (lf 1990885))) (node (node (lf 1171595) (lf 3473749) (lf 1171595) (lf 1171595)) (node (lf 34637770711055) (lf 7084369466302363254814) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 136354475212896) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 7231925407792333471780) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876933) (lf 783709901133471768) (lf 10268876933) (lf 10268876933)) (node (lf 133053122240658) (lf 112161460944936) (lf 133053122240658) (lf 133053122240658)) (node (lf 53331750412365) (lf 1153037514493132842) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547861) (lf 855777391849996330) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 139649654702126) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 9002749773083725561864) (lf 8120967257) (lf 8120967257)) (node (lf 141304358985967) (lf 882809985133166652) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 8265096191712208519192) (lf 129205167038635) (lf 129205167038635)) (node (lf 140750441922736) (lf 9150539925943575281722) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 765693304540315668) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080497671) (lf 3514795) (lf 2080497671) (lf 2080497671)) (node (lf 96218744414351) (lf 7379562407478526738462) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1004393985898496014) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9002866882067200196644) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 100067101294636) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159329751244) (lf 1098994319367241776) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 8707908131370195288106) (lf 2039929) (lf 2039929))) (node (node (lf 125355601207428) (lf 92369177608216) (lf 125355601207428) (lf 125355601207428)) (node (lf 1423172670715232300) (lf 1008911876090232884) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 761931) (lf 8707655911099364409352) (lf 761931) (lf 761931)) (node (lf 70926620958785) (lf 1153035862406725692) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 92369580261406) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 9371954901322555981888) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1044916484390223892) (lf 7047274567) (lf 7047274567))) (node (node (lf 927837191354310794) (lf 3342701) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 35737416622125) (lf 116558836432926) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432139) (lf 1004400584444756004) (lf 14027432139) (lf 14027432139)) (node (lf 13503584176538450182190) (lf 6567833615037838524454) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1269907) (lf 1597492) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 134155384815676) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712016089) (lf 1062946276330930224) (lf 16712016089) (lf 16712016089))) (node (node (lf 1035923583082487942) (lf 6862972505321892069400) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 69823216705583) (lf 1144037459110920244) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 8560172030501967134728) (lf 2056347) (lf 2056347)) (lf 3227907))) (node (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 6862972508620426952734) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486430125394151096454) (lf 123158993305676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 8560054952304818077732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 864783491727261736) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858300615) (lf 122606687060006) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 1153012772662378534) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459926) (lf 13826023502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 136351657033880) (lf 9150422825756193669166) (lf 136351657033880) (lf 136351657033880)) (node (lf 1777815) (lf 7231763262812585050120) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 882803388063383602) (lf 16846332141) (lf 16846332141))) (node (node (lf 11342766245) (lf 7527091320773662916632) (lf 11342766245) (lf 11342766245)) (node (lf 140200686117039) (lf 9150503894947532996662) (lf 140200686117039) (lf 140200686117039)) (node (lf 8657838161) (lf 8707628892800135020558) (lf 8657838161) (lf 8657838161)) (lf 3408153))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 548869) (lf 548869)) (node (lf 128104984289447) (lf 9371765728147973521432) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911243935) (lf 9150539923744552026166) (lf 105015911243935) (lf 105015911243935)) (node (lf 140752589668568) (lf 855761998687207438) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110511187370117) (lf 3408201) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189316623) (lf 9371729702649489375262) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 116562057658446) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 6567833613938326896676) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225610018867) (lf 7600878305864728363048) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405532717255) (lf 950357389318963242) (lf 131405532717255) (lf 131405532717255)) (node (lf 64329148440629) (lf 7010555475006696325162) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 4362330137) (lf 15033983072) (lf 4362330137) (lf 4362330137)) (node (lf 33539064487979) (lf 9371810776238875213870) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 7674512142180183867400) (lf 2023647) (lf 2023647)) (node (lf 16779215084) (lf 1098976173398392882) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 7527172385566955733016) (lf 32438747504683) (lf 32438747504683)) (node (lf 70922862583869) (lf 9150485882748046737466) (lf 70922862583869) (lf 70922862583869)) (node (lf 1990891) (lf 738671706776043540) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 1004392885984198664) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 9445534696641506197540) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 10200834072) (lf 1237015) (lf 1237015)) (node (lf 64325524299827) (lf 9150593959243499175976) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395977) (lf 1004407182319927344) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896951) (lf 1071950177185005610) (lf 7986896951) (lf 7986896951))) (node (node (lf 55528894308389) (lf 86871619387416) (lf 55528894308389) (lf 55528894308389)) (node (lf 1126004372998013082) (lf 12214255668) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 6494019600652427411464) (lf 15101272277) (lf 15101272277)) (node (lf 140204578824383) (lf 1153025966801928252) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 9150593950447406153752) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8707655917696434176020) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3342691) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 9150449838557864919070) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1004407180038225934) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 9002947946860493013028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1677893641) (lf 900827139401121836) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503578646) (lf 105564659515436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 950373882530496562) (lf 1728707) (lf 1728707)) (node (lf 13872528070710259417176) (lf 9445831937515448074282) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 88859811120685952419553314) (lf 6715389545532692463640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956091) (lf 1144024264971190324) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 882780298319200264) (lf 1007691) (lf 1007691)) (node (lf 17249067201) (lf 1071986461069115452) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208417415) (lf 3162431) (lf 11208417415) (lf 11208417415)) (node (lf 11879686315) (lf 6862963501421172195358) (lf 11879686315) (lf 11879686315)) (node (lf 8412670172895966150788) (lf 113263120072776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 6272640672762163413028) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435940873) (lf 3342703) (lf 5435940873) (lf 5435940873)) (node (lf 35737416605737) (lf 9371954882630858309662) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432133) (lf 1004417077119418404) (lf 14027432133) (lf 14027432133)) (node (lf 140203773452463) (lf 801731997163995174) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12550660251) (lf 878307492936286266) (lf 12550660251) (lf 12550660251)) (node (lf 16711688375) (lf 9372062976718496792620) (lf 16711688375) (lf 16711688375)) (node (lf 778329) (lf 1071979319612260414) (lf 778329) (lf 778329)) (node (lf 2089211) (lf 8707718983484380266544) (lf 2089211) (lf 2089211))) (node (node (lf 22542605918217) (lf 837753097467363352) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216607263) (lf 7822257256844736544822) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 9445669789237164769288) (lf 794719) (lf 794719)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3178789) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 7822257240352062128152) (lf 11879653541) (lf 11879653541)) (node (lf 140200551833775) (lf 9371954895824997842998) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 1062927584633257998) (lf 876645) (lf 876645))) (node (node (lf 900803497552822404) (lf 3440973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 900806791724957726) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 9372062995410194464846) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 7674638258362913259556) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801122309) (lf 3473791) (lf 46732801122309) (lf 46732801122309)) (node (lf 92487031301390908245950482) (lf 7379562412976084877352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 950367284923760682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724904574675183108148) (lf 8707655929791062081578) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6510092319) (lf 16644595832) (lf 6510092319) (lf 6510092319)) (node (lf 94905178124558541550665770) (lf 113261375242286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 6567779555349635563528) (lf 2023575) (lf 2023575)) (node (lf 69826975227967) (lf 9445588747533616136242) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 9371846792941266337816) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 70922862567473) (lf 9150503897146556252218) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069))) (node (node (lf 1417355) (lf 3473755) (lf 1417355) (lf 1417355)) (node (lf 105015240155303) (lf 7379535385880762466334) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906121) (lf 116007604027400) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1044925280483246116) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 878294296917508126) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 95669054717996) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858317001) (lf 1004417077924724784) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 8707718980185845383210) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 6715371531134182948888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026797) (lf 954865381221548084) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 8707628889501600137224) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099197104318) (lf 1071964470836232252) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 9372062965723380514840) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412128261) (lf 8265060184905422045248) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 7231925398996240449556) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3260777) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 9150485867354883948574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 950352989795991572) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 8781713118765142343716) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268876937) (lf 13087653934) (lf 10268876937) (lf 10268876937)) (node (lf 12282388631) (lf 9371846803936382615596) (lf 12282388631) (lf 12282388631)) (node (lf 64327135043605) (lf 116012436029500) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130793) (lf 8781451916583824146480) (lf 16712130793) (lf 16712130793))) (node (node (lf 100617059377319) (lf 7527046284777389129752) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356146207) (lf 954876376337989684) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 1071931485487333384) (lf 2056415) (lf 2056415)) (node (lf 17249018049) (lf 1153052355081388092) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4899020807) (lf 3350935) (lf 4899020807) (lf 4899020807)) (node (lf 15906218155) (lf 7600833264370896437278) (lf 15906218155) (lf 15906218155)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 8560036937906308562980) (lf 16577847527) (lf 16577847527))) (node (node (lf 401417) (lf 3309941) (lf 401417) (lf 401417)) (node (lf 11215908654132681343016) (lf 94569274638376) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695823) (lf 1099000915631702052) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983726) (lf 855775192826740774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261716) (lf 1008913531800387648) (lf 1261716) (lf 1261716)) (node (lf 12953395353) (lf 6863008546213539004462) (lf 12953395353) (lf 12953395353)) (node (lf 581655) (lf 1099000918584492112) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8560226095687728234544) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241161) (lf 954846689523826712) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405487) (lf 9371783759039157452854) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843423) (lf 738668408241160206) (lf 1843423) (lf 1843423)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 9371783742546483036184) (lf 15637749925) (lf 15637749925)) (node (lf 9371810785588751548590) (lf 7379562422871689527354) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 106994141370981130044981282) (lf 8781505941087655018510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294652502148) (lf 3375445) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637770743823) (lf 10603626526) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147973) (lf 136353669906516) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 9445525689442251440164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268876947) (lf 3244417) (lf 10268876947) (lf 10268876947)) (node (lf 133603213598867) (lf 9150485872852442087464) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 1062965521945559082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 7674647268860702900266) (lf 16712114405) (lf 16712114405))) (node (node (lf 794689) (lf 711652307498156056) (lf 794689) (lf 794689)) (node (lf 105015911276715) (lf 9150593962542034059310) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 7674584199774221926408) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 9002947954557074407474) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 8265069170114444247064) (lf 102816082665643) (lf 102816082665643)) (node (lf 17248559295) (lf 9150512904345811009594) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 747678906030800916) (lf 7047258149) (lf 7047258149))) (node (node (lf 1679533) (lf 3408225) (lf 1679533) (lf 1679533)) (node (lf 131404458762415) (lf 102265185058846) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 1044957718224109576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1153011673150750756) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950764785684) (lf 11543150636) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1008921229322191048) (lf 1062972119417978928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783927) (lf 8707800044979138199594) (lf 17114783927) (lf 17114783927))) (node (node (lf 94569275629700) (lf 7527028270378879615000) (lf 94569275629700) (lf 94569275629700)) (node (lf 11658630518499585720364) (lf 900825483422728244) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 14564270233) (lf 7231916385199915925512) (lf 14564270233) (lf 14564270233)) (node (lf 70927023808609) (lf 1062963868517138492) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 7600815249972386922526) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 855765297222090772) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3195245) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 113260301500446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285802504266) (lf 1004396186398179364) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1067481769849749676) (lf 9445831934216913190948) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 112163272884276) (lf 1269787) (lf 1269787)) (node (lf 16577454263) (lf 9150512896649229615148) (lf 16577454263) (lf 16577454263)) (node (lf 102762974708232082422267924) (lf 129756532932668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114409) (lf 882802288551755824) (lf 16712114409) (lf 16712114409))) (node (node (lf 127005338427527) (lf 94568200896536) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148511) (lf 1117009263874179124) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 8781505937789120135176) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 9445669822222513602628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899151881) (lf 3547567) (lf 4899151881) (lf 4899151881)) (node (lf 15906218149) (lf 9371720695450234617886) (lf 15906218149) (lf 15906218149)) (node (lf 15503843527) (lf 113263388508236) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 7010528450110397169700) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023082331226120) (lf 3424633) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 106114751766697) (lf 8264925063722461151272) (lf 106114751766697) (lf 106114751766697)) (node (lf 100948774286038799349235726) (lf 950356289538883622) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 1062940778772791334) (lf 1990771) (lf 1990771))) (node (node (lf 105014032031887) (lf 13423370312) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565331456152) (lf 7084387489496965791790) (lf 105565331456152) (lf 105565331456152)) (node (lf 1827033) (lf 6272532570977943535624) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 9003074054247129382960) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128457) (lf 6863008534118911098904) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 747675607495917582) (lf 1843297) (lf 1843297)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 8265006119719660945432) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371806279240076607646) (lf 105565599039546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876163) (lf 9445669792535699652622) (lf 1876163) (lf 1876163))) (node (node (lf 1269899) (lf 3539285) (lf 1269899) (lf 1269899)) (node (lf 61027123585063) (lf 7379517371482252951582) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 7674647265562168016932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295441557) (lf 878307490654584856) (lf 14295441557) (lf 14295441557)) (node (lf 133053390676114) (lf 113260972589096) (lf 133053390676114) (lf 133053390676114)) (node (lf 5436465229) (lf 1153044111562899498) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004498644) (lf 882798990016872490) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 352291) (lf 7379409281792660979736) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 9372062977818008420398) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921)) (node (lf 141304358953199) (lf 936853181466918972) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1220741) (lf 3326257) (lf 1220741) (lf 1220741)) (node (lf 102816082649227) (lf 116558433779736) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 9371900854828492554298) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707628896098669903892) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 3162467) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971431) (lf 7527136360068471586846) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 950352989393338382) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7674728330355460833316) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159239) (lf 1116999920575774750) (lf 12282159239) (lf 12282159239)) (node (lf 30239992635415) (lf 9371765739143089799212) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329751240) (lf 1099000916437008432) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926621122665) (lf 9445777894319919530026) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 125355869642884) (lf 9150341748868272947224) (lf 125355869642884) (lf 125355869642884)) (node (lf 1564735) (lf 12885426228) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 801715504489578504) (lf 1007709) (lf 1007709)) (node (lf 1729453183866961984) (lf 1062977062656868412) (lf 1729453183866961984) (lf 1729453183866961984)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 9371702681051725103134) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 136352327729216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1062930883168141332) (lf 7047274535) (lf 7047274535))) (node (node (lf 927837191354310790) (lf 3162479) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719405) (lf 9150539910550412492830) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 116009483075620) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503516619794991923246) (lf 792724797909237798) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 136352529055796) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109380) (lf 140746078969916) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 1071953475719888944) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1035927981128999046) (lf 8264925054926368129048) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823216705567) (lf 16643981364) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126021966727823514) (lf 8560226073697495678984) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637904994347) (lf 7084333437505344225310) (lf 34637904994347) (lf 34637904994347)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 8707628904894762926116) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961000) (lf 1008898681950601256) (lf 105564995961000) (lf 105564995961000)) (node (lf 131405666967755) (lf 1004407181648838694) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 8560226090190170095654) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459918) (lf 1117005965339246627) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 136352328122520) (lf 9371783754641110941742) (lf 136352328122520) (lf 136352328122520)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 17248985325) (lf 936846584397135922) (lf 17248985325) (lf 17248985325))) (node (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117023) (lf 9371864823832450269238) (lf 140200686117023) (lf 140200686117023)) (node (lf 106390194929471084095537232) (lf 792711603769704462) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p37004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42568548dc1049a42546e450a9a11e09ac0068dad214f0e1c6e446cb8d961f963f288dca12b423c00683ad03c60e048328db9214e04046c383331bca1bf40fe82170636368c6ef833b06964252853d08f001a0eb40f1838120ca36e418c833b03fa085c1a58da31bbe42566ea865f050a42ac17750939202206a847c19d1b4607f40cf8dad04ff09ac842400d801a09fc31cc24d210909fe00690651b7218e432881b9037a09b400c80451b9236b46c38333064a37946e086fd063a09fc84a908e8c730034183800d0fb63794842826b1b5a378431c90650c3a372419383331b82361c7fe8fdf11aa09fc3ec882b211d4246024865703791f6e32a8307808206f2006d0ad04d600320d9c81b0fb22354362400da15a429410b8ddf03fa368c32f90a7036637040f18dad2122423c183882d0fb620740e4800d2126378431890a8a127429c8568dad211e20ac3ec81b31b8242948328db91b920c9c8498de4a15b01040d98dc1037e19546f283271b9142ae41e81c70fbf1f7c40f50a9a1421aa441986170fca231a852c24d20ca36e402081bf0ca242946f050a7a0ca429c0fe903aa14f09ec8328db903fa368c14482871bc635fc35d80a7214709ac123480d91ca203284fc045205319540df41b5888a0194286867108f906ce8328db9036a361c022810103663f8c0df861d0ca23f7c6f0909f214a428c13d827f048e40a40538dd5051635fa852c25f1b91428e0f182ef10761f6c43083b91b914286354822ea13f06d46c38045036606fc30e8fdf20ca36e46e48423069637520d9c1e320ca36e412681b31b5a07f481d908f10561f6441c8dc9085a0bba84ec6b121371acc2ef508f849a423a13fcdad1b7240ec13f835d1ba942466d6824d03c6419484841b3836a361c080826d0366419c18f894d8e021e1a0d9c26d1b9206cc1268101008a078c8328db9072e0e7c11b823b047a3754211894d0c5600a402581fd042e368c6ef82850cbe072484bc2ef2117206c4808838929b41946dc8dc91baa108c3c3894d1ba9416e22385de929b3f7c080804520ca36e46598cb503fa0d8c1a7835106d2368c09282850ab625342c8862d08f600a20dac1b51b5a09ac828d05b20f906d68328db9212e06d41298de1008241c20dad08b0676425c112906503fa40ec83e861d036a414418e84cf004602e284cc6550dfa06fc00c831ca12f0894832824d03fa085c81d8ddf04ee37843548631045e20ac3ec88d51ff9425641587d92127217c3bf83b9085e379a845c22503c64194845824d212307f410b8da32076377c32f81c7103a1f6c416908f845e423635482771bc1422e11281e320ca36e40fe82171b4640ec6ef865f038e20743ed882d008206fc3288de10d52094c117506584e24192844c81d120620b2843c1fb210d41ae0fd82a7211206ec30c861b20d5422600a801703ba1884123508784e2421602081b6a10703ec1855055852241546d6508182c20e9282ac27b053e0a7482a507f8caa41f602081bea0f7084c83a50798886012432b8462a0ef1e8c3ea501d8d6a09223fcc04920391f8e3f187f8a0eb192c0dc5073920220aa838c651037d41be40e8903108541b63e78788a0d7077400e8246a0d323c443e50678dfa0c7a832c041041e06da831c0490cae06ea1ccc3990bbd418646c905f91e2204a82ec6bf015a092282dc6551bca0ccc6e4505982020c7a82bc7df1186185a82acd7f1bc6029c829c6bb048d414631786511bc21aa4117904f8d8e4136415890111a9412e18c831b003218740df50498b4e1812402c19f00a20a4c0e440df9212201206ec0dd003a037a823c6fd0e3d41161a5837aa087365c6e4832f1b0d375e6eb8c630a3e319a820c15d02c20c7a6ebc5290a4631da6d8c331066a360a6d5c04f0cbe07226c0c0ad0bbd35ee357844709c618b437284cc9aef029c35a824a911322246bb8d81052e36c26bbc2a3053235da444cdab1af60a6c6eb47e991ee23e443946a38d462b323f3c8fb11fa1f9c3f488891002124c2b78148a07f23ec81ec8e9111140ee6d18db904fa36b2351ca5d0cfa2ba2350c6a30c321a8281cc2e513c140de16f8b46a06b17bc2a285a70b2140ce0f681e51b3140c62f78531098a1442817c15b02f540262f89008a05b129424b8590a0570e5c1908627049540a61cb831f0c4e0912813c6bd048d409680c86ec8eeb1ddc3ba862ca0473fdc0c1902182ca00a225dc65f039512d625d85790969407e221855d0ca6119a80ec657037d406e3d087d4a0331ae435b85dea02f05740af8028a02b22dc344c90511311a1e344860d0d0d404e25f84d4a023132c28b47a58be616443d285dea01f17c423884c50a5e1442806c76d201708dc1d3500988e21452803c4710bde14cc28850058ee61eba301c5ef0a6a180a801c76d0f0d400626284ec8deb1aec12546f38dea18843794fff8486091c1d1c1610d7a1afc2ef43a1874617741d04ffd8d521b127fdc65b1ff31aac36f4ff7826e058c0c14ff5859607827f9c6470d313fc636686d10c593fbe36786d30c593fb60b3817c9fd70c141a34fe9825604340a44c5b811612da563c5a50e8516ee2dd819703162b922ddcac7031a316a2b3c5430ace16ec2aa4fe782b605f27f2c09f0146177a7f1c61b008a06fa7f0c19f05320e141174fdf82020c727eec19b0359) (ReplayFast.packedGroup 6 0x3e6dc86a5069a003c1c08a7904f642e46d68af121ea3fd46e450f5801a365c31186730cda378c6ef863721e92bc61c0806315e235fa85ccdb90d4a003c53c827b220d29e61c0834d001a365c53c90b903b2078410586731bbe378c31b90f51b5a0e5c6e48dd504b60a3488250f5801a365c0cd824f05061aac117882f11e2204c0d680311fbe361a85cc34d2077007c18e4a7987020d3465a862303c2019c0318d7f15e236b41cb839d211a37540c1828b02e629e2578c00d1b2e066c140824f013608b441788f1102643fa007c6a5069a003c578862321ea0782578c34d0635040e310862703c2007c190400f8d4a0d3408190f5001d040e352834d0c460c6a007cdb90d4a0d3481d800d1b2e066c65a81df0416377c31b91091b5a093c18d83190dee1bf40828103020237946c38031066a06a440788111202240c41588bf1076003c6f182c9059637540c18d7f01362bc417783c507822a22007c6ab0cb6003a7fac00d1b2e093c1a690f9101e240441590b9013635fc7fa82c71bc637547f0c6ab1fc144266dc86a5069a40ec883c00d1b2e0aec6ea8dc904b6441687c84232207204484782eea17300346cb825b033608c457886ab070a42e46f1503b84f640ec87dc01d004607843118320a07709ec81d81e1003e018c1908d7f0c4e0a0487d503b84f61884339824b1bc60a0c6d646a59b72368c352827b050e40ec14482851afe378c6ea80a722031aec1cb824a8d4b36e43528901101e43fe6e490f9801a365c0cd825b10ce379437e90f91bc218f40d581ad208600ac01a8fdf0202376c329855d024a0db438f50f98dfa43cc0068d97033632cc65a864d217e06a40d690430c8618dc7ef8ddb1bbe0d4422180470aba40b423250bf8c9a00346cb802b006a00c46ed8d870886157485f48678336190419881aa8d4b368c6dc88670d4943de6f08de3216b1a9c362486790ce20ac40d800d1b2e066c19d90f70696071432c86130cc2375400480511bc635fc85a82311b5a1aec16280a704960e046e4842307d61e2c37750b5801a43f46cb46a59b4636e40068d970d4a0c6418e86fd1bca43f40068d970c820e040cd90b51b5a0e5c6ea8dc908460cc487481aaa16b20ac40d822f045a184c00481c88d4b20ac6dc800d1b2e066c0118019004e03e408281011b0e00c435290f90636187431386f70e021bf46f28641066a06bc409881511e2239446c87f711da43fc0068d97066a19048808de1216a1b22880c00d1b2e0cd40188cb3196a044c2a6854f1bb6137c23350ff801a365c126824f049236b287cc00d1b2e43e487ec25b1b9143e61c0800d1b2e361c018819b045e36b41cb8dd51b92410c21190e903511a960068d970202361c018882b1036368c6dc819b0c1e184c0e381c9001201446bf86a507022bc46d683971baa3724821825b084606bc874c813076b23c443183b495e3066c127822c8d4b183c352800d1b2e04046c38031020604140118db9033632d418d861d0c461bfc37e8de5066a06bc40988f110c643a41118af115f643e46d686ab1bc60b346ea83d702fa294287dc24b1b5943a60068d97066a1a946598cb521d2092c6d686ab1bc61bc428685910eba1a6481685a91bb6153c5b550e9801a365c018819b0c1e06bc40988f110c61a9487c8dad0d56093c6f1822d059a43a46ea50f9858209246ea824d1b92108c1de50f7801a365c0cd833b069a368c0f281c6a1eb007c18c50f3869e040c18e50f18c920de41bf834f06a20544877d02d0b2219ac34f50ed8b521642875c6470d39439603481dea14b011c80f508d801a365c6e4904306460cc46e08de5069a41b637e8fde801b41b40fe800ca0fb1bf418d48cd813a035a007c231001e185a0b5c8f1119905a60b5816900511f6633980631fe900368328db91b9210b483681e3214a00346d68da320ca40ec10b8ddf0cbe41f487387d91072439283ec00d1b5a1aa46f0865120fa00348468daca1d30e146e450e7833e206c41581c9001208c2872c2ef1b71438e19d831ca1c320bc3ef8804a1bf1db41d450dd8d56378a86dc6270ddd1f5e3eb8012a1b30a3417750d78c9641f2006d0a5001a09ac59b50d58dfa3792851c6bb014e0b1485150d391e2218a868c0450caa09ac0df50cf82f2035a866c19d04f6071c0e4833d00a237541608d7ea1971af42ef50c991e22362863c24d20f943160748d7ea18715342a78ddb2183110c85fc4eb08cd42f621f863f0a9e115226fc4df0bbd41b6020906c9007240442047eb8fd6200a477c70f02261f8c47750b58e1e133c85a50bb8c9606f2836d091037a192c3288ddf096a41b285cc2c91ba941b63ed800d178a2c0433e8bdf20da372400690651b7210b45df50b78ca206f285ac54d0a9e119c6ed50b38886119a858c6670d3542be47288eca1571b14177908f11ad425603181dca11f240c41d5051814e1bd2184c65503710036184908f001a09fc6d68dc9070e42ac6e04309a12a41fc6f2830920a23702184c2171bbe18cc0fe8da30cbe42540f1908f001a41941848305065a361c02281bf0ca2195c6f08ddb087e42bc6d6903b0d52071c30b881d12062302857cfe3211e00341c090ad81420922828d095211e00341c090511b0e011408081bf0c3a0c7a855c381070a37541a5831b06321bf40808de50666361a854c10120cd)) (q (ReplayFast.packedGroup 6 0x270c53081890c122cb2476c233069a368c1a58dd520aa119c65a802b069e003c0018fed0876379c1a8839f0f5a272c0b98d7f0556137c59886bb11d9272e5308a77055a23b63c68de289bf029c88d4467801e000c21d8dc9005600346cb8cb3196a093413082551bc236b435a839d073e43bc36b83bb8c9a1e0a001cdc904660d346d1834b1baa00ac18a8351069e0cec007800d1b2e066c6598cb50006361c821803111da36b41ce839f08ce0eec126826120aa378405090ef0d6a091c15682ab1bc635fc33086d700a219140e68ddf103607a4480880f035d0eee00690431b920e041dd84de88cf00346cb8cb3196a190431b846689bf00346cb8d870062410c0cd8cb3196a137a476c00d1b2e361c01890431b92066c6598cb504aa430c480880f09bf06c4884864108cf377c2338de48007003c4e5827513963724015800d1b2e32cc65a8b451bb6137c6d68255196a32cc007802b13962d146ed84df1b5a08cc1a68da30696375482a8dc906760e040068d970336430c480880f0006443c88486411bbe379410e90f0800700346cb819b000608b441684eb120621a447644df8c9e0e741cf86b509be1b5a887cdc9001a365c0cd8cb3196a06c40d691090662078c6ef8de521e31d5c8784b4593963724119834d1b460d2c6ea802b062a0cec0068d97033611243218035221e36b412a8b45101e2404861c81b1056430a5a2cdc9001a365c0cd81b1035a442419881e31bbe37943ab864516893f860068d9704aa066c7f0822d1bc6026c15c8d7ea21f272c0158cb3196a0e741cf90ef007e43524e5c9cb1bc1442e30981cc968b1c7c34d86a10ab619ac25949cb846600ac1a5834f001e37244e5826714d305843b683a6939700346cb82611baa32d47f6842514d206140c689cb168a054430250d5814202e2476c03f017202746bf842511d705cc1f444678c8e119a119c00d1b2e44546f0823310c709846e44233801a365c88791211bca190401583810336372486a910b222a3784007886304ce36b4354910f224237946e490d5001a365c320802b0702066c00180310466361c417882b1fbe23c448086f7102623ac42f81ab0e1a0edc0f1873d08420de2431d115221e44840068d9710c600c46c3894d1fbd218e887886321aa3722431c00d1b2e443c8908de50c8200ac1c0819b0362204c478886311da36b41cb8dc91baa10941db48ed901e240441591151bc200346cb802b0702003c0cd90a104f623b46ea843505f9447e839880ea22b00ac88f81612229448637e831c91db0a5c14888ed1afe018c6d1511fa21e4476380831ca22b32cc65a90ef222921fe459887ea2370aac1235115801e09d488a50d5801a365c19890d506394466849880ea22f187431386d6a21300346cb86370336442288accb3196a177c0b786b31fbe187436b510b877606c2884c1b1035a423457850ef89c6177a1ddc81311e2218c1dd4af183d2368a476c27b0522368c10181d88deb080c0ef4467843a1d5c877402ba212003c0068d97005610846e486f51bbe0874233834f06a20d9c5788de5066223b2578c6fd20ce410488648ed801a365c0cd8cb3196a19041de886311e2204c0d880350d4240b46ed4467801a365c18d83190dee1bf407c8105020237946c390430c8200c423388ee8deb003c015843b1bce442400686f506360c6437e81011bca361c821873f15e11bd60068d970c6e003c0158dc9086a3754884819b06760d346d1865f03d223b44078901103620ac37a81cb218601446d680a71afd23b60068d97033606ac47681ac8deb00346cb819b103620ac0e390c304f60a7c6d686f51bc500ae884800d1b2e066c885833b06960d346ea8da3005623b488a8ddf0c6e197c0f481ad101e240440d81cb038e014413d8291053e35fc6d690511bc544568858351069e003c6598cb5043a44546f286fd20ce1d5c323810121df1c7c1bf85ad21de158288ac02b001a365c1988dc891db00346cb80311b0e04048338dc906623792015d10b069a368c1a58dd506a20d3c19d9109001e00346cb819b196632d4887831f20ce187431587011bca190447681b1035600ac01a803103d2376c6c38ddf205a05b4231911389c2177a476c627001a365c0cd880f1202206c4768ddf0cbe07a425d81c700a209ec1488d7f1b5a29e6053824a91db205447288ed001a365c32086f70c46187410e8a78a2231e3436e510f820a4436080816ea2174424007800d1b2e066c18d83190c3a18ac37e801901f204046f28d870c8200c419a81b11022205448188e511961fdc08981110a9a153c0a18ddb06f60ddc232873d03c60874101847f1bbe368c32f8684a213003c0068d97220a36b4883c2551b9144166e4800d1b2e09846f080a10d6a42e287fc0510399430e1488385045e08b430980090399119e0118cb3196a430c2338daca187099c85c905d2195119e2a78ddb001a365c0cd8641006206c440988f111b2119c3278ffd1bc1119e2a78ddb0a9a009c00c800d1b2e190423390c3099e378487cc6a90d9143d621a82b505fd42e613382489feb11d40144af18dee00346cb819b0c8200c40d8881511ca23b43864a798d361cf438646a5887e153c229400f9b7200346cb800f03ca368c0f1834d03e6377c33681df00ce01a400f8cb3196a0c7430e86ff0b221d741be85b70d3d) (q (ReplayFast.packedGroup 6 0x714005830a8623191434d400583620014188455d8c1a183c36e44bb8c8e1a6a186c6450dad069e0078dd50006218c6e04011902623c446c86c4800f003c6ea827b000637040068d970336001c6f2832b0c821be40088381071236b415582a7055a35fc6d18de300a20cf433081cd103620744808903101e210c1878005220a06c2008c0031b82001c6f286f9001a365c320832b04f6066c6598cb5034e36b42ae8da305660ac425d8de31afe026c11a882f11e2204c42288c3061a0c4419d8005002206c430b82570cb2196c6f086f51bbe2cb403480670e9e1d742c8455d834e36b40018dc1000e379437c800d1b2e0cac0078dd504f6066c19e830d108e239441088310aba35fc15c8de30d561984434455d813601448858234834f000c6e080071bca1be40068d970656003c6ea827b03360aac15382ad1afe368c6f1833d00a21984186906f0399001e0068d970aba001c31786430c7a376c6f081a704d21ad427586d6834f1574003800f1baa09ec0018dc1001a365c6d68389105a35fc1588da30c220cf441788f1034d18460078dd5000637041c4827b10d5069e308860d0336207c42281c7034e0c32416c00f105a00346cb855d000e18dc6ef863d1bc202ec16c8757165920b62ae80070c1a003c6ea827b000637040068d9703360ab415982b91b5a368c6bf8389067a014404d81cd211208d22aec00f1baa09ec0018dc1001a365c0cd86130976368c19e855d1bc60ab415c8dad1afe0e2402881cd103a240c416886b9fc237222aec0031b82003c6ea886304f600346cb819b0976368c30980031b82003c6ea833d0d5636b41558d7f00a2073440e89031086185488a830c89770a9c15990dd1b59001e0078dd500063704003865909760cf46d182b30406378c32d855d1bbd12ee32c800f1baa09ec0018dc1001a365c0cd886b1bc60ab415982b91b5a368c6bf83890cbe014404d8ddf046a191c41788f1103e07140f184ba90d71964330865b1b46377c103855d8c8e12ee3ab869a800f003c6ea827b000637040068d97033621ac6f0855d1bc6001c463886f104a20cc25d8dad05560a9c6bf8da300a20cf40e6455d801e375413d80031b8200346cb819b055a0acc15c8dad1b4635fc25d833d00a220bc3ef81cc800f21ac6f0800f1baa09ec0018dc1001a365c0038903102220b442184bb1b5a1574431c3831b9115760068d9710c6000c6e0800f1baa0a9c6d1833d001a365c88a819b061600140d844bb83360e2412b90a0800f003c6ea827b11c2001c8888de6800f20740038ddf0ea2191c4358de1001e375413d80031b8200346cb819b043a1a6c3368da3067a073400080511afe0aac6d6825711ba3722003c00d1b2e066c3a98dc90976001c01a80310c2e376c6c386f70ca6157438f44bb801e37540018dc1001a365c0cd832311ba09546d682ab054e35fc6d18051067a07a425d9119035d21ae85f800f1baa09ec0018dc1001a365c0cd8dc907060c8c46e82551b5a0aac1538d7f1b46014419e81cd1036207c48088f1101e21ac12681af11d6078c18048dd800637040068d970646003c6ea838304f6066c0d8880f1202206c415822f20aa36b46d182ab067a43fc6bf4869839a002411a400f801a365c0078dad220e21a2007c00f001a365c15482bb1b7207946d14869801e00346cb819b10d223c441790d31b7207946d182c9058e272a434c00f03c609ec0018dc1001a365c0cd8813103e230c43488dd055e0ad415b8da31afe378c0f480510d5619846ef81cd086a0cec846901f1bc942360cd832b0df2447c0d8501f8eae0de246ec869108a204c007800d1b2e066c6dc81e51b460b241638de31afe270c419886f11ba43dc0018dc1001a365c0cd908d1bca0cac37c81b1000a407a846c00d1b2e066c85f908d036121a6422800f000637040068d97033618440d388691b0e03ec80fd0a7062121a60068d970c82379431e8de10c86376c02384eb203d003e0018dc1001a365c0cd800f1b460abc15d82c9058e36e46d68de31afe093c4e1882f11e2204c88d400f9b9243346d680031b8200346cb832304aa43346d6800d1b2e06a4434880f1afe2404166800f1bc5447e0038616a19b000c6e0800d1b2e0aa41618db91bc61984866881b1202203c87e80031b8200346cb911b835244561918dc8a21f1ad4050826f0491423e8478810a21319cc37750f18156177a873c6b50489434e15b90dd001a365c0cd827b056a08c404d8d7ea187028412348eb884223aa82ac27b054e3f846d65043a1a6204a5a2c5b50b2106a60d48dc896631aec1224b2d8c8a19b4103869a94c30284121400f8d56003a4e5cde31afe270e355829b013608c2476c2b10cda081c84a41a9801a365c0cd81a890d30144149819b10d2072430686130356447c01548698336206c40e89011206203c41681ab0c1e00aa0d4c1ab10ce06a431e8de5217e3782432c0d700c21642233c8e510c90fae08083188467199c377402b81360a4c118400f852a19848734003801e000c1f5846704660d2c01584211b920d346d1833b070221a41338dac90d337540068d970336430c480885f07710fae2338cb504660d2c015834f001e000c7f6843b1bce0d942108dc9069a368c6ea833b070241544768dad13863f84416890310d20fa41f581730f1a35fc15c8de29387) (ReplayFast.packedGroup 6 0x1142229c43f08a5115621f84548aaf150c2ab41ab833606aa0d8c19b036113de2f484f68aab150c2aa45518a8615422ffc5e70bfd1e4e2f5879282eb17b40ba47958bd61e523c8c5eb0f211e662f5879889f717a427d44f58bd213d227cc5e909f106be0cd81ae909721dc42548a7917a229a3fac8bd0fe9004e47880129153240c454487b920621ea430c90310c1204648188109167240c46b489191d222423f9c8e90fe520a64748828910723e4441482791f2209a458c8f911ed229648288a481fb241407e488d920a2232424c9051091215e484885690df21bc47348af90de234a440c86f11011fbe45987ee90db239443647f791ca1fda30bc9010c2d11be480846e8faf24043eb48ad9202237a30bc8bf0c2d22ae46286169153230430b45cb915e172a453c8b10b95229645685ca8ae7229c2b948a3915615ca441c8a50ae51fd645485728fbb228c2b9446f910611ba07ec7f501f9004e3ee8012a30b197c0e5c19d0395460e1cb82450c4e090c8c0c023063d43ce37e90f29bcf16a46f3517f82b645f6098817c8f2f17ac3cb4ac78e4a2b1a421c5f31085206e2a2881aa1fb17cc87e51058bde441285ec0332179270e0cf89c2a05f17d481751438caa411a802c5f3200940462f8901088bf110c22f446588861192381c5490e05041e2a581068c1317bc30446058bde18122b2c5450ac915862a28560899b111c266446188861182231c44308c514462f885108c1717bc305447d888a11f2289c5f10a25143e2f8850e8a2b17c428a45178be2145a3d9c5f30f651eae2f987aa8f5f17cc3d74d97801a365a0c0c5f5030105ee2fa817a82fb17d40be47ad8be61eb23d8c5f30f6143262d790c8a27b100c89e51398ece450a1fcc3f92271414e3999052a0d7099483546038b5e180a7fbc5f51fed45ee0148899025e0552303c5ef0b5e181a8bcc7b521b945de0ad813d081a060e2fa81829fcf17d47f3517588e616428b9c01f024905fe2fa817ea2e3448c3a1516b8be645aa8b7c037011945b6311869aa2d704f42088fe6a28b151438e914490871cd442151698be211c42c85167893e16428b2c54f1a7943262f7916490fb432443e485f88d2404c248885f1119459629a8604a2c714c427647e98fd210ca415c82b086545863b587690c59457e2ee8786a2bb18b4420915b8e561d7a8acc74711e6241e48485eb120e1e4a8abc7650bd60f643948792a2931c943a343b58bea10441da45538a86154a2afc5f52291116e2af8de708b61b5a8aac5ef0c0d454e15b82f8a2a31abc88d514f8cfa2d2a2b1c5ab0ac51f8600988b30fc10ede2f983b6a29b16340aa514b8bde45262d986069127242444945638a8a158a6f3c5451bcd204e2a28812a28f19f42d0807908d2148c249514588b6157a8a1c5f30f861cb43d645638e32158a8a0c2e1165d3fb62fa8fec906f23a441b513fa26a1d0a89ec5f5027a059c0c1513b898a177a89cc737196b17cc3e38cb4908b17d442243b7880a0eda89bc50501b944d634488f4a2671c243a1513182b20d1c1c8884f10b3241442c512f8a86112c2a8512d806e02e2426c909109944ae2258f7ca25317d409885b31fce10dc30351278dc6446a892c09d0051448e4e588f2a23f11a4450c909114215ca88dc7330e6a18b288ac64d0dad21d643b8874a217243c44ac8e91129441e3928feaa20b1f4430350ff8bea102c7f650fd8f8a181a18ac775062932ce0ad8cb2918715242ef431588020e941d38315118543de336869ca1d3032401450e58ed21e0a86ec5ef0b62181a869c5f507e23fb2866c5dd0f0543161988ea6a17f0d1c428c8f910a11ffe47c87fea14f1cbc395862ca11b1db43c1482b9056241a844c5f307fe1eb42ee817ca0df17cc1ff8fe6a0ab1dc43b7862ca0a715243b78702a0930a6c7af501f8be61dcc20587b29fc315142b14de788ae157a6f2c5450abd22ee45e88ba9bc71abc18648318be620c26edc13b012f11d42c84095812a005404b4dd58cce3706322869c9b471b8c373862c9b0f01dc2484cb58ece1eb2659c5f507ee04f40be485590ee21523e9c5ef0b621f4a596c6b5048d272e484890691d717ac39483cd0f2523863a9843c91bb047c0b748c78bd61ca41f2879291870904316489b87aa3e3a44cc11d022e00a2443c5ef106121ae23884b890d30c1419b47d38fa6181a24ac49510c7226442fc905110d211e47c889a908b100c09e8fec8ffb226448287fc8f931dcc39685f30f920fcc3d648318b6220c2421c6670f55210638887170c59202e45e880a90631f34303482d917622f447e482b921221c240fc5ef209106b601a81ac903716a42b0481388ae1582400c0a1057e414a3f6c81b12021fb2307c6770cea16421dbc773076b1cdc3d6430b8c661cfc34041a9a2421bf4013862c834f19dc872400f8c4e041418f40078c42001602e81dc800700346cb80071b7243f40038db90616204c0078dd51b92108c0d48da3034e09ec0018dc1001a365c0cd83b5000a0edc42f8901105608bc40040058336183c30a8004876b001c6dc830b001e37546e48423034e0ed442248138616003c6ea80071b72372421181a721d120066d682bd2189184645e88008617000c6e0800d222a365a0d4c0071b7200346cb81e5000637040078dd5067a069c13d819b0352203c480881b1082)))) (q (q (ReplayFast.packedGroup 6 0x189c37d8c3d186227d40c98bda986330c48e0cbd90f6e2f82618c3ff180f2ebc54a818513e12ebe54b818913e52b462a584370f0a057493990ef00461e0c326871f0c4e177c26686fb187a1c141df8c0715a22ed45d791c118612b463c2927321de177c3c1864d0e3e1bec382926507fe1eac28385910b2635745498ad117a52a4e93f872524f627be4f78189152549fe4f2818915114996939841f02f614242c8859324ca49fc9418bd6a4cb2f4c5e48bdb24964992603c54b0f0a057493990ef0046301c26952738bea17cc20f4c078f0a30f43c18705077e177c266927307fe05ec28485910b264a046038c9d250717842aa8689116e17fc0c9852b14694a0693c927f832649f6926874311e6272c93d8a4322ae27fa93dc5e123b149e6925874311e621344e5927723b216fc2f28793190149de51e8c0324eb04ac88352738bbe1e0c382841f0f56141c2c885931aba49c4568926d947a061456d4ad1a4e60614568926d154949ce500926d146149c60c9926f831a269a936c72524c930f62f786090bbe43bc2668c238a0213fc81787ab083d134e3c286c102ba152c6118c3d142a166c0c98c430bde441430485df21de16bc28c84bd185e309c2f284d298471e0c3828785077e47046188be7141e169456388fd0c22475c61181931871308e88285af00ee308a8e0c78502ba152c01187230e4a27dc5f785f307fe1eac2ef90ef153613340c484ff0c122fa2618c59902ba152c8ec87430b7e17942f088f313961e4c6188c45185617cc8774c3182ba152c01185ef0c12177c87784cd238230c2931c36f02c200fc09280230202498c21b83ef1a8949ae4fa8185153149a62cc92678e1249962f291d8a4c70dbc01f812502020584930c76d0749497e2f287090e4a476292ec44b0aa5496e0c48a42a4b306149265257830a27fa8b8d1710f2549564ff81891545494e3918725181149460c48aaaa49f20b42ff524d8e461c94503524b8e461c946074d5d9aba26a40c68a469abb064c0c28ae48dff1bfc7ef4d49874a409c1d04d458eda3512116c09b050208b26a2c3a924921e12677ccdd1aba33841958d4499bb33bc6a4833119b933be193832319dd49261378b2ca48f0c8c7cd524587de402a56fc18515bd490e0be8137248300fc092523f90aa244a91ec3d9220d48ee2ee816e980f30f46038a40a17f455c39483d9217d301e6038c9b2473455c1ec812b060a1ca485fd0bf121948de160827893ab05844ea445d88ba048c40d52358fca1b1a483c907116948ce00b808ea46319143c4522f8d2e1502916c76507ba1e4a915c84d0ff548a602e916ea44f0c7401180190171489690d87c70ece1e1432685f302c20fcc8028cb50d5e160482d911aa44712043a252218af2143a90fc58f0305487634786950c59454690d87670f8e1e143268cb522a21eba90dc7c70ece1e0a90cc64d0e3d2d66357862c93ab1dcc1d249d385661bc22cfc9d513a6167c5ac49d58b3616544ea52178362485644088188dc31b94370862ca427193c23152118e4a1d12907c165019605ea906c03723a1466e060919aa4171544904d19709b1481e441890ca40b194c22f52038ee61eca900c58b097147fe238850ea3fb15ec2c78154a3f7010c23051f9808647de3298464921311a448451918bc21654293844b232147d60c191f38192033c01451498cfa45228f8d01702dd47be3e1876723db1cb43d546938d2618b28f5c705211947a632b90b2a3cf04c4817517b826645ea8f2c4710a79478e37386e31081478635786d6a3bf162c28b51dd8bb21e1a8edc059016a023a24ac44b0bca12542a951d9a27e15528ebc12b0291475602184628e031c047ef51afa35e243a8e9c0d1205d474604e80b8a39f16bc30251cd807a023a8e5c73708221eca8e4c1610eda46fa8e3c059011d471620591c38ee61eb28cac1610ee646528e0c4ff0f55025e0308096a37f1e143c185df0c9a1acc36b51bd889219ec25b51bb8b8e1e428dcc23f074d46de7f280b88ae715cc81e8492a36b169c30551b38d4e18c434186c7236322cc46551af912a13e28d6c8c722462b1a8d5c167030546a601c808ea34f1fac48951a5806e02e400e808ea3471b6c3cb450ba032142c26651a188e214428cfc7670fa946768b08782a33711a427b413f8b8e13da09cc13f0271466688584f489a7112c2a984d3232f224444e50158bc21c2480a51958f5613fc2ef519389f6442c3ca51918aa61a2445b85fe914f1d9445388fca31f04dc014518d8afa40ba8c5c65308c5462689a8550a30f131428751418c6e3f72888c16102dd40562ff90150aa9428609b8106a1071d9c3d748ab8fc222aa81bc7650f25376e3e28ddaa0671cdc3d650238f8a0eda7f4c64908c5376e39b8dab8ece1eb26bdc7670f55242625f84f4920b011c23149038d2e12d2480c039007a158247cc13f11ef017c2c848f18c9a193c3af858b096104e609c802888b7151422d48e9814635ea3f3c5a30fcd239e2fa902291cb196c88848df8b363fa2173c2e7228106b632181ac91af17d46ed48d38c6242d2015c19d005523160f5903291830b9481b48bf8342420a45ec1ef1b5521de0cf90a0838b06740e2430f83420c3a0e4c19d039107360ce81cc838f06740e34231833e08c2116c19f045908be0cf822e846b067c11a4451887e) (ReplayFast.packedGroup 6 0x49407f854b0be206641fd827b086a10dc1b1926307d604241b881e308ce145c25e85d9098a1e0c3c287050d82443c32682d30e3e070437d85910b261f045ea870f17951f060ae85f10a9610dc8df824d0f0a1b043c187050a3210d41df84210f822634549870f15bf2b7c5204a93946a27be0c28ad4931b1b044c68c7b13de0c1461649ef8e4a0d14427884d10921a2447983390aae48440cd80350c8606b440b881110fe20ec228848d05de36ca4c6c5190e1e245e51f88cf830a2b723e0c51917f63014387c5e509ae465c2aa44fd877e1f0427e8aa9030a281227ec70f09fa20362df91d88f83495c551470f8e46496455544fd8e86476447985e513961e4c5ff44678a320dbc01f812502ba152c01385f103320fec1fe827b086a10dc1df836324c60fac084837103c615e423b847109fa45542ef87610ed2458431781ab0446070415d84670efa13a47f7864f0e1e1f04615870d18151f0693f8bd88e1f1c3c5ec822b13de16543e087290e4a2f8a3e0c5e1120e2f1c8c88bcc8e1f30ac386870f16ba3104648830507621c247c3470f9886324c5af8c6f18fe0c141d8912a8e1b17e4525818915d117ee5768189149d17e63db8a4d03122baa233c435086e0efc210878904f21c141de84670bf61674940870d202a1edc62485f916c91c362ce870d0f6e3262386c7250e8623cc42689cb068a1e4c60445fb8bf618565548189140917ee13c85fb188e17e618283b10bf117ee53a818913b117e674c8f151e923e147c1824f0d5642aa233cc0b16ba31041d883051d323d2412e8f82877b2f64115830f0b3a2a4a187c9f503122a62115d1c117bd06ae323923083431edc93d4199807e10d421b836f06c6498c1f5810906e210840f18125003e008c01380f902ba03fc2fc85d90ed21dac3b3824b083e05c40bd85fb0efa2b445c686190cb2036c2778bf90f8206645d990c1034206ac115830f1cea39c41de88cf03c603bc6c58221011e39f423f873f0d0d0ef623383bd05be2db2187c63f03c600d40d78815215e0c3c78a8f050df203bc3868da90e7e0884791430f9862093412d80b91e0613a437c860923821c32115ce791e3e3c24320825b186106ae0f1822b0c2a19041878f7d1eae1be412781ab102a42bc38680ef0e7e371c1108faa8c2b3aac1c38e9c845718fc1158387061e3a1c5ec8b6d0c120a0c2828ea2861f0954618422b8c7e19641878f491d121be401a822b035d0c3e32c830f033e2f645b6860905061414759419f833e093c0d6430f89de203c456822b0c2a1be407a8f7f0a0a3e1414186de8457203c31f843f033e185c1158b6c834313bc32c81e3122e068418783871ec23ad47d8824f035a203c45680f5131a166e1418ff8861f3ca47888e831e66096c3218c30833310d421b836f084206647a38fd11d423e6a0ccc1e3187a1be47398d631abe3d8c7958eb7049e19040d5880f102a200c40690af061e0664387870d0e4a04ac077859b0292374c3fd8209011e228477e847f0882015c2374e739ce63a14750c387176539ce3208c3118f3095412d8f12987b3d4c7c48f1b1d4e09443208c318356410c1de47c18f8230ae6158c31218a3e22618c32706563ada615ced7248e3f423e0c7c1122e30ac7b083231d2930ae61583231e5203d44c6828316f60c145b94c2b9d6a3a0c1c38c4116f6182414185051da926367dd85051f99245e7a88f1901ea03bc7cb8dc30a0a08240478f991dda14cc14a8b948f83196448b832706623a1c73987c10e7e3a8411080ef1b1d1f060cf8c970e161f0248bc65918563d2474c8f150336190461887c18f82311c64b898d1736245c383822b20ad30c639f8f81044203bc6df4c2b86563a246158709180a0c1461d4c2b81ea03bc7568d91011e14cc64e4c0998120c1461f4bf986de0d8c2fc87670ec204245fc8c2318561edc0c98a4c98570efc61581930b3a290c926870924f530ae2ce87230f26243445887430e12064c51f4c23832627ca5fcc36f06e22fe25fec729120d2fe60c98a4a920f241c2ff4b8d8c5a3fc45c645fb8f1217ec38f86190caa191c32980db03c2088c276852f23b52e3636980b895a3194493245fb8f121c7c32a8279017117e61b7812502ba03fc2a58023003e0d8c9319273086a10dc1f5810906e21e0c3c287050d821934887871f0c46189c37d81e1187a177c87784bd099a308c5688c3117f230ac2fe85fb0bf231e42aa889d1122135c6178bfd171a0c1478b8f4d04fa3baa63cc193148130ae5238c0d192631fc2cd85e50aaa227444f88910fd6135c07888de97f30dbc092815d086e1e143c1864d24ca0d8c1b8810924c6008c2a580ff15a230c493990ef0e3e189c2ef84cd097a1bec61e801f0c4607843608705086a0efc941928718f230ac5188bf90b3204ac8838853109a184447988df242201b433d8222940328040c28aa4a5132ad40c28a10a50f49cc2ef87830e0a4a1c20f817b0a1216442c98c91148a31046058c9f0bca15540958897109a48f2943c3ff250b29140c28ae2a50710d41b783630b3a1edc2fe85f925062fec26b888f108e155492a83ff18114a0e9418555113a227c34488910fd623d426b92110cf6088c03688df14654a0e63d84d7111e22c43ff92110cf6088c03691d7147d4a065018189154d499613b81be98631e143c1864d0e3e)) (q (ReplayFast.packedGroup 6 0x310c65083050e1a42fa1cac36f01fa10f43e387b524c604241b88363033211b424284830e162f643848b91192a0f548ab923f0fb906661b1926302120dbc2ce8baf114621541ca927d24a21674391818903310e565f78723072921562ce872524f6215440648a38b3a1c24929880d10aa27fc0cc485590aa30c45074855a2ae0f644868c3f10a2268c096923c901b496c5704483821212142418c950e122f72241c70b021211b49258c090eca120c48689111162214440587470cf60f643ee8a9517a604b40ac806d069205d40e080bb059e088c050826b1fc609223eec70924ed1c2e601870917491216236924b18121d0c47989cb090a1d942414485981e2f7461183d715cd120e3c9915707be0662236d24b18122fa45088c3917622ad46228709101a46b2235c59d1811119e2a18483112e227c34488a10fd623d40a484850e890ef66228189157506665448aa515460664555439597422fa45f38bef03331c240d04129808e42ca07ec19907f60ff41df836f06c6498c084837108ce0ef488285930b5e04a4039c07318221ca46514073919e3044386807315da2f8c6258c9b191e31d42f683050a861f72039cc71192e2f7c2a185eb10aa2b6461b898112fe05641828765068e213c4298851178e216407e861110161fd4486870b0e0e0e548eb817508d611b43cc86ab013601cc45548558bd611a44518855068e0c1462348cf948227d45278a05142a28ec51685430bd61c3418287dd88d21f741a34129948604a43fdca3f140629342a18a2b0bd627cc50989a7147204b423491070fbb215445141298252233a2b3c79722461d1a094c109148604a409587dd15aa159c3848be08acf04ac5e38be1220e3122241c5430ace155c24181490ff61fac45088ff2445120e241848d15212f1e2a1884f10a61a2430885670aae052424187f495ab2f1c6148709220e213c424868910d22ffc5a780b718c91f7608485eb0256150c5c687dd11e62134450846917a2441c61a47dd8bd604ac2a187dd17a230d438491070e8a213c42986890fea12042ab47dd8fba1d143848ad4971b061456647dd8bd6150c23487dd1146220c34487eb121a052424685570aa61cfc2df87928253150c60985eb174e2fdc5538c010e1211a409487dd11461fd434487eb11fa155c0a4848d0e892a4645088f30e89290e39284fd8e46304a1dec46703320fec1fe8437077e0dbc931810906e20d8c27e83bd185a2a445c68a4324a927fe0c489fe94872e342fc8c3d187e290c4d19157025a24344289106987f04ac0c4910715c221444869156987b2e3461f8c3d141d2e362ce8709171930f62fc859d187a24343c987610f0606243828b8d156530f62ce88b10e861c24618c189156530b630a8c4709e71c3418285fb0e521d9427983468e1b04b409589a889e72144486870d0f250ef664e8109077a1c142798c0b18461d9462044f39812492c6058c230bd632445228ae3188232242a1812b02b2441c429885110161fd4486817509e61e62611cc0915ce3254622812d220e213c424868910d22ffc5b080b718f930262cc85a514792ffe2f28554877b0fac084803f0a0e2ffc1de4bf98cd619a42c844fd97b20dbc6114467833210dc1b78371007e049400f850708ce2fe427e87830ec20d8c1b7810924c60efc1fd837107d610dc1fe83bd181201b46118bd397b62a545ee8bd3174a27c48e0924b025a16643c991a702913026615870d17ff3574384926c877b0ef43e08c2a951f2a3c2884bf9a20a16bc0474bcd8bc21552434c3b110d12e362fc927a95231c9494044fd88ce0dbc01f8125003e0664047847109fa1314807852f151f0b3428744fd86de00fc092801f08ce023c07f854b06e2066421b850708e2008c05c84fd0c9a1c7c37d91690b5e0fec4c6d271250913f621a84370f0a09e491b85d90586145a233c37106de10dc01f812502ba141c07f854b0be206641fd83fd086a0d8c0848467058e088c33d81ab131a1e0c3c285df0e3e43bc28085090df6182427e8590931b0dbc21b8371007e049428384350332119c1638223035619ec16082cd01fe152c01380230be20fec13d836324c60fac084842103c617643b4876b22c21c7c90e84770cd21e24232850f0b2213a428c8593017209344c68ad493db2a440c289ec93d727ac0c28a8e95ab2a5c549c18513e526365498adf15aa263450a4ad5931a281451a8a2d060a112c24a80ef1e9526360c28ad5131a2b3a549cb8d15261c2448b4b8d98763094616898d14252a4e48b8a93060a3d4478c8ea51f26440c0cf4a9397f62fdc501898d80ee1252283cad10f0a1e243b484d38caa1c7a233c36f007e04940cc83fb07fa10d421b836324c604241b884670c12141c11182c90a2614542ec84c50992162c3c18705077a35743e084d3131a16742cc926c931b10dc3c18705077e49c493c47c18e1a4a12283c43508ce0dbc21b8609007e04940ae854b004e17c40cc83fb07fa0d8c931810906e219ec10581ab0f821e0c3c285df0e3e443c87790c10c460b4c34c8507096613f62c98d5d086e1e0c38284fd086e1e0c3829271181649b490885e5226a155227ecc7d0bf213f4392927b18f51f062ec91610dd2144a233c36f007e04940ae854b004e17c40cc8435086e119c37484ff0592177c11181ab22c1119e28c836f007e) (q (ReplayFast.packedGroup 6 0x11a425f91990f3125fe8b08784923b44846a249179b4e051c71c4701874e1c041d048ab8cba1914111480d890a06040bf813b20411fd688d87b08faf3f9c242815b0afa04ec0bf8561013a010c014465d80822b422fdc09d01b5155e82a846b8f5a449c3d744418d0602f6457881880a70dbc02980bd13e50ef63b28906817b014c05e838583262f621a4d23b0f050ce62ec84ec83430fc40b383a480e715f42c684b680a7014c0c9833880a70ce42ab83850e120dbc05e846b00e60d8c45580530f6a1f1c5098441077a281c3fd83df1331014e45580530672155c1c2870906de02f4235807306e20d8c1ca87fb087a0bd423780df08820ef42fd8a0681bf06344cd4053915610d421b83bf0672155c1c2870906de02f4235807306c60684029924d077a11bc3a1844111e6285c06f884d13961e5c3c986d90b921d843fd8785083e266c887812d02ea0d2405d81c105a511be3db8a4c88834934384874311e621344e5844d22ae1fec4d543bda49a281c4fb87b70eca45c2029c36300e602f419c838506de11ac2ab81a107fe0ff4029810f831a2662063c6270e3d014e2f08709134e014c2aa8897109a113450940c587623e22029c1e3142604b4085810f0e4a178438485430bce1134467884f10a6213434487f511e615442208053242218d4240865d0d06232423780c7018a24743eb41a1877e06240d083ff03122a9c38485e1021a155444b884d0256441c55b41a18e1204340d085e10aaa225c426880d0256441c3fd83bc901b1fec55541a18e4606822abc36f017a0e1419c807306c6155c235880d07fe06340c989a2901b245c3fd880c922f494c3db843722221fec0b785dd0f061c143a1925511e6245c42689a3089a283a2abc385067201cc1b8836f06c644443fd855724aa20343db89171346283c491c12d0ded245e3db818902562acc37bd157247e48f22abc7c70729141e0208506890b058c09b817c870b0dc41b780730ff602f46ae4339817a01cc1b8836f06721fec6ae433980e61fec05e833906de49b219cc07322221c2448b810d12460d8c05e836f08d625fc039816f0bba057418c83850f0a443c500810d060a0ce471d43858f6a1f1c24243398e4a0434384812b060a334c2338e4b03c60e1488386f7109e214c4268e4310921a2430888f306722ffc2ab91d7242218dc016819f13034854228497f86de02f4944492380e61fea490c1632141245e1b780bd1489233e1eb812d089a0564429880b02e922ae039911090d304dc869484b8daa1e123eec5050a791f2e25f84f88e1f17643d7470d8276463a37bc20f086a38a472b8615864639322e1c7cb22aa15ec2be90888ae70ffc3d644d98bd2447a260c5e908d215ca227c0d502fd02f6039836f0ff61f744678599017a113c3e8816f0c12181c2ee85190f0a1e0c36087050e1627aa227c7fb0fa205bc30485dd0f0a13a44f640bd86c60dbc1b880730e1a1f7446785c30e4a1fec3848305017a0434095844f0b3244443e8816f0c12181c2ee815d0f0a0c642748cd308ce0614565444f8e1a0dbc1b880730fba233c05e812b021a170c38485990e4a1fec2f28bff23b2225c44f87b5109a212c8aa9107247a21a42bd83bf07ae32d421e82f714ed02f62e187fb017911360968614817b1c242cc85430e4a1f440b786090c0e055c2ee85190f0a1e0c360864d09d21c7c37b870f133e24844918a270bda04b41eb85e5220e213c429884d111a1a2440587f511e6136426b8bff02ea4844227844d0982130c08580bd0cba22aa387c6090a321c242cc870b1465170e2cc87fb22221f440b786090c0e177428c87850f061b042748705122e170c505870b1419170e2cc8725021a04ac0c28aaf1562119c2e1870e922f2a2c0c289e691ff057426685de919f01cc3fd8add06de228e0c28a3e8fbb01cc3fd837106de1f7456f48898fa218223eec37106de0d8c039870d0fba1fec93547dd8ff61f7242ac15d02dd1f7688887d1220a05bc30486070b2617740ae85190f0a1e0c18c86c10c9a13a4382845f0fba28b43858a348fbb043442a8c2f0fba309a42ac10d060a393c4f7844b030a2b3a386c36306e21c341b78a0500e61fec0c28aa88e1b0d8c03987fb0e1a30123fdc15b02dd1c361b783630e1a2a240c289e48e1b1c242cc807306de0d8c3e8816f0c12181c2ee85190f0a1b04274870d021a061454f8aa10fbb1794225920917fd1c364fd89fd0e171794225920a8c2b0f5c883430f849e097412d8f248333095412b8f5c81fb00548b9407386de0d8c931837101fa0c3c0cc87d1220a10f41ca85790b2616bc17b821b05ea00fc03945fb8bf60f9c1ee8a9a8bf729ec1ef8b6e89e717e41ec83e514f901ce23682430c120c3c0848125003e035c05c903109d21e2438284f300e617ec5f68c1507ba2dd22fdc5f916fa0f5c54245f987c20f541f18aba89e71bcc52185f90bf61c2c2798a830c2a269a385c6f316e6280c30ac077111117ee5f58ab7122e17b4096846713ba0f843fd45f9959a2fdc61284f387ae06143fd448396da2ecc1138b36861f056c921419986de0dc418780fd08760e546ae92850bf20662236c017004604921cad21b0ece32d43c286fb24310c3e07e836f24c60dc41b1843d0f6a1f1c1ca846d061e18542418a1503122ae2241c5fb07b213ca236cbdb181a) (ReplayFast.packedGroup 6 0xf041e38aaaa433062c0cb89a4942f0c1450b50158b3a405224ac597092923c632288f09b130f346c44b7187ce2dc2908c13702f530262bc8c088333093c0cc44f38f1613ca8d3c7b9234d463e2f9918e9f2717847c9520b840a48a2904c66706210d7e033835e95971aec5654a3b807628ea0d6c19b0359476e09890d2a37f169c2b051ad8b6644128a2c5a92289469e3b283c713d71c8c3c945158a2a144c23c89eaa1db1514876513fa27e15428ccc5df0a1702a428550b982ce17d485c519782ce05ea8c7c547088a16e43968590a2e71edc4c851718c4a187c34d51638b5637928a8c443088e458a8a7c5a71bc944d62f890c0a2571c8c1de4b7596ea1f4489251278dde145a5bacb7522964492771c21103752dd6893801b0c56009c30f8b75142a1c7c092834896eb2dd40c289249cdf17743c24da58ab61642441c443088e151c4418de4949f178448348c5949e3b8c4628e6f03e23692893c887224b06344c3511f9aea10f2874cc0304f143163b68784a0af1cdc82b50c1888e151c85fc16121731db42ef4be78b5a2f9a857c7670be642ae22385472143056c2ef4ee3949e36ec74881e71dc5415e09a8590a08705b42ef5037874a40866ba83a89ff305042c84f9b87de10f271ace431c4a079471a4f99814242e27cbc4cb0a213e4e2ca85fe871f1c64846438d871e17241c646938d1a1a4a78cc6670d6e18b2685c5b321f930a605386bb1851341623284ec99af341478c8d0b04b6335a78cc2511e3134166928cdb04aa34126bac0a124920fbc8874cb7996e349269bc015003a02e2676cd7519da096c1308d3699db336c12f8cec9a87010c32790c09a4f33cc6b2825b1a85338e6718d4d04b6349a796cf2d19cd3e166738f839a2609546a84d1f9a3e09546b24f678182297a7a9c19313553d2e0c989a695c317c42f78ae09e8f2e745ca87b717352e165c08b870f6e2e1279fc0a1249122f60ce88bc9e6707440354ea180ba02322c4c5890aee0552653cca71d413cb6697825b1aa13c6e124862900513c661278ce09aeb3564692825d19c135ae31786430c8218f46b58d750086430278bc35308393c1e1a98eed8cda076a775c03b03753a0e1068e8299d3188436b4cb7996207c46704ca7994e32dc0f88ce8994f07cc6534ed7859e19cc3764ed580ba3b3633981de9d4712b4048410f821e2802750ccdb195a07d46994e9d8cda077a745c05d00b20b4a55ecac108962af2669ccd315912f961ef8be49d0719b402e81de9cf31aa41184ca783ee329a739c67303b5322e3db8c8a9c9f018c0ec4e4d87ce308271dcb95031a2a0a6b3c6a70d8d2dc61e983e516e134ee2788ffa99fb338469281e519f9333602e81d8998f19b40ee4cb5a23231d2145c28b196a0a346634cb5996a349a145cccd1ace0a2c69d4a9b87a60f341e38a9a9b3f08dc1d44d8987ca0f6455640e1857a038267fc04f18c9334e1eb8c20998f09ec151829f1986038467c4cb584f60a3c1448cc701c233fa64dc67303b9325e02781ca992b13a43ee4c938be217d404e8c36991f1aac1184c7f8cb61a0a63ac05105423192637c6670be217cc35786ec98cb19840e44c4b813a0362621c525163d30fe0e48c3d8d0630e64578824986f016406c49bb8ae2296c0c989928ae306340c289ba868b19cc84a40e18be217d4053806301c10d0e1a285710685024e2da85b9012530c60168fdc985f01a40318510985b1ad413484de98530b14123460d8c1a184c36347958db61e521afc58f0f561eb433982c906be0782613cc2718c6148463b4c278a3a149c6334c238a82143a60ac5ab0e323792606c4a70c9200f42324c098b1a127c0aa470b8b2e1c2a2b4c6450c9a1d7a27ac90f1222225445d84f50ad217fa601c0a104952fb601e8649094e118a4f6c72313d90e563e38767072a1e12565c2ad048d0e568a886290c3e1f1c565843d0dae0bdc65a91510f8e0fe42bd844322720e541be8be7823e15825f1c64f0ca61e22527ca4f03e607b40fb8d88949f293c0fa81e91b3d293e5278d8c97bb2f747918eaf049e3d6a5eecbdd04a2096c73e4bdd9d2209547864bd38d76430a5e3c6d10f092ec6577914f16c52ebe0a3807c974b3cfc12a8ecc972307a40f68e8896fb1d9c3c24b75831224aa570c4e90a792b7e010911a95b33c1c74582551ea92b5656a8ad91d76097c7544ad984b609747d14ad59d163d9c1308f5495a32b441c483831e452b467d083871e592b3e298860a81bf4a240c980de95971f1c3b3878522720e5465a85810af617cc27590ef154705b42b04aa183561a6a545ca8b031a2ec254fc05306f92a461c2837c95130ab45984a85a49e1d1a527c1ef1cd128ee10881b6942f056422683d7142d28d632881b8944f006c88d4a17909e21641c64a158b4e4552508c6690e75283e2958a32941b12c411084b2870b0dbc1c289f293ff41bc2be8de4870b27fc1c24a078e4640da502c5e30bfd220e3bc85de901303440658028900f202444a88070bda030423488830b8a13da4ffc05313fb169c88249fb890a3f9c0ad8123027644940bf49f79fde1e124fac4850fae3f9c0ad817f024604ec87449ef83a619e24f6c74322461e42473cff713da060c47385db08f214424f6c58d027614444f5c4cb0051204e2d4881293cf16a425c49e5807e010c2b049dd8db6))))) (q (q (q (ReplayFast.packedGroup 6 0x303a16ecb9505ba2d723f0c7e110454c1638e86d30f0d4c0e3c287830e2a3fba2e5c8950b9530769818c1d07a63112981c3c507be31727eccfd9235a4b3a980c60f03bd4bfe312862b0e764a4297ec4470996226297dcbf90d31449e31284450c52111c89341298c3204a297ccbe70b5a047c46e9251088611749299016a3b316648ec52f7802a02e297ac09d23d14bce2e384d4a5e304bc01452e784e228ea8f4c05901ad3f669738fd9259d012602491e89fb3133c39e8185220a1f442d7805308be28fc51589bd0d423f6222fcbe308bd4bbe4218aa0a59b1db40b083ed259a402a976c4ad0d414bae05f89dea5d31dac12452e793fa4b3a972c1d903b6019c30752e39f923ddc12d8ed0a5c3128c4808462a5bf42343c3843704de0e9a96ec76d07520e946ba84370f094b6e056824aa5b311d487652d784b63b4a96ac5a91bc94b4e96983df07ae303a969cc4507ca2fa2968c7c716f94b3e21081229fd3448c4f544a189423fa2966c10107494b2e0b08773074d4b2628085dea567177c80c92b289ef030427b52c380b2023295dc65504e206e2957c653008642ca956c18513794aae39b87b0a55315dc2ef52a58c9a193c2b24c698b321684634423b84760e9a936c6550379497e92f83df07ce2de292fcc4507b62e62789cf2b1e26096c742518988f2145a895ca3b1d6d40162f8847121d92ffe33e85e508964622563c6c10e152816069802887e70fcc80249ff844e3c4a45cc5db02dd21a609c91688e8704343848bfe89fb11cc33c4123a54a048c3a18c5909fa042408f8bbf2576315a27ec59d0bc645fc09884cf0e7a14ac2ff88b9116213f45f98725177e497492c926d18ad13f620184fc8e8704c465991db20de1d0c39287fb0212047c43492ab17b121a608f81090e4a45fc1df85e30b3a497c295859d0bfe241c45b87650d124aa23a1c13120de476c659917f077e302c5f58c130bc6167439192c889fb13f460f4123a54a048c62c81931441147628e8c5289fb16741df841122563182091ccb3258613f44c38a45181604ac39287fb17b2491c6488123158d13f63a18705255e13f42fa8869140a110c495895d218225ac4ff812b0dee2642502d2af09fa1fec3a1870510d2048c392859d0bc64b141df83ff07e2064c5268a2b255a284a434d21b10d11d0e27e87250b3a281227ec7fb255e16742f18cb312ca30145fb81230a4e17fc45c88b125961c14962874307fe13f2957ccb30a9a1fec0849191255e2fda961ccb32586261c5228c0b02564b34648845d0ff62f64563cac70e0a486c64f92c50dee0fc46204ac797b232cc605812b130e2b1c479884d258a0efc1f8910718814b366598c0b0e4a491c5ec52c3a5861c1496787fb25a21674966486982b628fc5ea900b193204ac43486f718754b362f1852b0bfe22d44e58193125628fc90d845d259a0fc496252d18e0a32cc602845d25954b3e961870519661c245d387fb243600fc2ce85e30a5617fc45a89cb03264b341f8892b25894b36509915714994b2e2ce85e31966259490d8c130e464b141df83f117d64b263b292c78a56241a962c15b258a3f9a961c59d25861c94502c74311fa22ec50252c582fe027491152c39966064c50152c192ca00a2952d2a518b24afe0c68ac4a3cb12dc8f284b4a57b3134392913f177d4aee2959014a55f1c942ce92af24ce31aa95cc7250e854ade02e8090a56b144c28b84710a814ace37584cca56301dc58a52a5931a0d9495252af97aa46445e252ad8eca149c48352a5a55a2b8c553859d0e4a2a5c9578ab7254a28162958a04a54b1c9445a88b9139622c48ab92a50e854abe0b0911111ba04249348adca55b06346058bd90e4a04b49568c410dee233c64f839507fa02fc5ca525f9826326492f8be0a5532ecc9548c3aa5430284950524f8b5a493a956c1612222237408492aba4d23242954c7090aa94a9e1fe8394a54b1c1490d8aea88b716a422d52a3934e064c57152a184ce02e294fc11f23162fbe480815495570f2c1e28bee95372a6c5558abaa53b005400b80d6a5370bb41758aee9b3f05843b68d9ea533046c0918028a52f0584200900ca52b103c6ed52418f8a36aa805d24102dd3c3e74981991e1d37f6204877302c2402a6face0f1bea09546fe52938492186c0df5291888a151c2c848ff8046152c47f528f94424a360c28ac4a51717cc2a287671fc946262cc9188a5130c443228ce8a50f0acc15787b2a3172f9c2d6918b249d45ee2be917aa507186c310869e820f04bc083527f826601aa799c4751e6549f651a81b90caa1e027ecc44b0cfa3f6293ccf571ec2153c722514d8af2453293bc47500d52aae1e28aaaa4e712e42598649216549b62d69250a4cb0164931c037012149762db815501160de292dc18b032e2b6a92cc599226522960c5819715291d262db8be7023e128c0aa4391921621641c847418a861794452456b8e8215ac3a452578f2e442c3e55189a3121d2292ac0cd2021494e099808102a908fe11f8237017149465f3924f0e3a475289fc5a10bca112c384913ea49f047c7f0524b880e3fb2063c61b018d490e888803f248549262d785330c09491e2d2810d24cd490e3b6900d074e08fc05c523d8af2181291dc13d081a3f9a91bc18b132948c617583af086548a62f2925ca44704ec07f80289557) (ReplayFast.packedGroup 6 0x4fce12383ef04914fc615c87dd0a0a18042fd86f30a761e7c04b50e1a1c200aa9f7c72d0f613f8695285651fc213ac2d491d4a7db0af43369094a7d713442448450a7d309d42759288a7cf093436b4e998afa0d6474c53d398a632243dd8c8ca76b188434e53b3a7664ed2752c4af22cd3a660d381df00ce1642729d0610361392e25393d2996b32d40d74e2f886a0bfa542c7bd150938967128f871c960cc41918e529c4b38947178eb5065a3a62717c32506663a92712ce251c4e0c9c7174e4b9f0e392c1958e629f0f0cd419783291f0d4f9600e801701194f8e1ad8e82a7c34b0c02c917f01b14f7e0a7816ea7bb054c2578094a7b71d7425486a0a7b3190419a8031035d4f5e31b81aea7ab209441980098392002411853d38c921a7a9e8c5af0c154f3e2db8ff500520204259444f87f6113a9e6c5af22094f2e06593c991321fea9e3c0590bf54f1606a9176a1f3095c87c53c38ece46643d55237832248da90cc0fb022122964528a8d031a2ef24f4c9f1032e27a2753d3b91cab47942a04a1fa43226740c68a1e9c634f0c72a8e31064a3a9a72ac32f064639529e1ceb71cca0ca47c453c19ba612347d953bf804a006c05c53bd8d621e0a9ddc65323a94ee62da85b10a811326264851685db0bb45c153b7803e008c06d53b598be32743dd8ca2a7674ecc63087b718b14ece3dc87bd193d2c9e52d8b2716122bfc9d8c8cf16192a162ce8a84a75f42440de864b096d2eae391872517554eb6098906ea6674ccc0de53ab807642ea5f7c0a704852dae580867d1789293e5b58b690eca293a090c5ad02422fba9d4c159025a0f5c0ba49fba2fe056c3fd848513f52f0e295852d17854e9e318865f091e1a0a9d2c635117a4e8e22893a190f620729c6c643102221ec9c681aea73f466490f4163813a023401491e902c6041a633c52518cd40860b09020a73b063449e50ab8bea42aa78ac95d044e0ec41828f14a73706345755399831a2ada9cbc18d14e5352e9bd8d4a89f3224c4e584f8a72b056c8e8817aa72716c430553918a1e144c23c80d6a71f014414381c882ff056c0bf51bb8ece1f143c14ee58d7a0912548ca9106f527ee4fd900a89f313ec27c856d237538ce1978331064638cc772906d1db94e1e1a99386a71b0434229538b891a11429c4c26d20e14e1e16381fd03b14e1603080650b22054407e85ab06f54b6e9b68c58a4a71afc1234f3387fe0e526a4c161016202dc6a44a9f953e0dea555c0831e652a6e5558a9a8a17176c28548f18b6a23c25e6c595179915462ca855098d3167463452298b2e48a2908c5b724a543ee0b1921086bb1afc96d410386ba0aec1cb90fb0206092a233c5a308cd46562f89194900f148c40349dd8a36277293dc59924f5217e28d885e98cf14b463351dfa3be1ec29c1c09500054e06345875e961701d4585537f82c21db42c085870e5e1cac2ef90c11fe2131c9bf4d45a6f635129bfc8410f0d2e1e08f856296e3081c17f43e196e22fd41f08b86a4071024901537d804e006c0924b1780ee2c5a9bdc54b0a920c729bcd00f0572230a8c4c4c523114dbe2ca936ea6ef34a42ef535b8042009422280d70a210c56200935b06294dd60209324a6e715f41b0505b8a8e416a9b8c47722c14dbe3828bcca6db14b4626536b9a9e095468853699f923ca41298f60a6cf187c315871ea6cb152438f5363898a144a9b0c4b909ce12da9afc7092571316e2db8c5a8aa317842a8527f83a249fa89dc5f12275281627484e30a1d03360668a04a6bb162c035535b83aa0b5a9acc87b1195230e262852f23fd1dd6316877511854d5e11382a4905b1c247c9882d0ad5377e6ef8ec303ce3bfa1c9c39312154d5623b8590a37305a48dc8028872721641c953539b0202ac1235351805a18f40d74fe98b7e3fa492c534f90de20928acc72322b14d3602281b6a6973fc43c3534985724c4a555c3d31555490687e857b24814d1e0f58cfea68b011493653438e2a4cb29a0c06303bd4cfe327864d1bc90f6e1ed8b86a67b30942908c34a677016401451498b42452299cc29b04694cde23c9030a66b139c8fd53338c3e00a2998cfe509994cbe03180d69213146c484532d9b464c4a995c16111b915ae33e856aa653115c5f3531f81fa46a2970d14b06f54af6631867d163948f6298923d230d4a3e2988604a4cf16cc302525190de20627ecc21d0d412ffe51585231471229e267928f263e16cc30288a717ce047c7f084430ca64b840aa816f24a2057c22e917a914f3f640c588a718ad2f961f28be4914f062c7ec8bff114e4af2921c16124852ffe947818b263e16cc3028fd9099e229c29d84ef06d22efc3848bfe914f3f6498f818b2652492493387230bca150c2f68bbf18a6307c92c84bf02b2229a933cfd903164ca43918599222204249338bbea6534ca47ec818b18c14af695e8bf2a6534c7c685928e97ff2c446298bff0a66313298fc18b263d4bce44b889d139622449798792a64f0bb4592532584d64352991c24d236d4c8639b840524054c7e7ec8c58a51f3f640c5928ea63b073c111531b8b5e14cc3055319874e4c5e35f84cc9feb11147fa531582124442981d16126054a3e0b8928ea6271cdc20787b2a62302bc09c530f8e6e1eaa986c24f1d6d36066c08ffea617191434c5309897e1d02983c3d30796)) (q (ReplayFast.packedGroup 6 0x2f0c05b918712c22cd2501c7490f961e2c098902f019604cc2fa92ff27911f2e3e58553032e2f624b0c6d926ad1f2e422917f07ee1d242a983bf177a2eb43b2836d17821edc4f5891111761f2c2d685b717762edc2968f928f971d248bf83f70aa62ef4098902f019604cc4a9889906da2f043db859d108a2eb43b283bf02b605541b4834b22b22bf4083867d0052021c5db47498e92154c8bf896112b60ffc0cb89528e9304c45b9902e8e8f04c481785b902aa0dd493245538aa6342c5f04553a4ce154c3a3874912aa14c43e58bce92ab056c46e47498e8e154c2d98131253e25645d347478aa6499c098874917a9154e4aa90c91796221c4aa924917be452c3da917f0aa62ecc5e84553826240bc2d9914b0f6a221c5ef872312aa17942a98d0b2492255c8d68a030bf5154e48688b112161a242cc921100b201940848553237a1d1a501c131205e48ec06480cf113249724abd02f0bea008401292ff2476036a4aac88717be499c5f58531154e242c3448ba712ae280c4aa4beb97a21f2e8bf914b0f6a221c5ef8bb3121e22549338519026240bc05d815b12ba2f1423484fb0db61f2c5b64bb38e460efc4f587970eca1b6c5d9840716d92e9e9338131205e14ec5b9c1332795058e02c803702c52a9e098902f019604cc68585f5235a1fec08e8117005243044b08953234e2542501c15b245204240b749dd87960f5e1eb8c1e8fe743fc205877327851c3e38791de8faf478c8f745e782c2426c862438b8bce302c1c5819717e5179e1c58bf30bce2e9a35cc38b17e6179e2f381911405179e1c589652296342c44387b5182630442f38aa702b645fc098902f0d72105c3e5c0cf019222640b746b9a2fe0efc098902f02b60e2c5f9924b222223745b98109023a045c04e8c052582506ca1a813311e616fc60089cb0f29179e1c5818b17e5172e35c84cc871703dc553838b030a280a25fd4090fad03de1c58a0301ee064c60544918b6a45a207bc15b0716280c4b287d30b8630446098a43092a2fac3b2849117f602dc8648b3d17ee1feca0580b501620efc1fd922300ee2dcc81782df044e02ec07b890f288e12fc3cc40f7a1922fdc3f9883701ee0a9429184bf8db248f4600449192ca056ca0585c31826259424a8beb0eca1f4c6088a4307f62dcc248860724921ed460084bf0a3e1e4224ac15b07e2502a248c7fb17ee12442be9104892304241c58a0300ee14a42e18c130bd61f4c60885a514862594869902f1fce2fac1df83fb0eca2dcc4ee8c010196034494c8c05089648a424a8897113a272c81e89eb09221cfc2b784668717513c5fd838b181651348948aa68717514c602944f17f60e2c5fb818d154e04c483787fb18260424a2891908717514ca27818d154e476c098906f22fe0fec3fd8b7317d6304c3b28131205e02ec5fd852b0bee179c60285e50a8625941f594550196029c600853d0de612fc36d8f390f963e541c585caa8ab045c08e85b711323fd409980810a7a49caa29d44f17f6047c3fd8aa7031a5132a27d44f154e46b40c68c0aa89f04c483791291826302ca2794518f6e0dcc608544f816e2cf48ed8beb174e0ec48bf83fb16e6089c16f8131205e2fbc78284391e555136605914b0fa61ed44538c10a8971ed48a554498b1612caa23c3dd0db61d943cc54458b6a12e2a21c5050de551063db8b24a71718d49c5543f82ce1dcc20583a6801319843558295001150f68499073100a184c0154f318b0a15e42c6857f17f2087c24f869c9c37386c73681ef1bbd386e0d181f51bbd38660e48c390d0135fe70d8d7f091a38626d6cf31091a36b2a1dc48d1d7d159e1e886db0f721c8c2b354399f9e3cac14a8efca86f104c06a87b30bb2177428b858d030550d639187b92865474e03182bd03b104ce09991d2a8671c248ec5431a0ba1ad48788248a85f086c0aa542d8a920c7a81fc935114e25b22e2d03f228d13de2f48725025a4ae447988931142171427b542b900e05d2a14ca97156e0c145535427914e317aa12d29b168e0ba45885423882645faa0ec4dd0ece177a054c0a901b51e762f9879d1fca50742ef50578be6415aa10c15b126a405a95ec13311ed320e95e8c82a6634cc42ef40a5814a056c06c4b6f83be0534307433d87120a4419e8b6ea83f04d40988414a56717cc3ce92b2a83b406427f84cca8371c8c92c52c98db62d52816c177259136060b0839b1b0111963348bf9205a11942d586a0968b1a7434d873116890666a0d830f03323c12a0dce891d62094c73a5037a06e4442a0cc149282f04243fd416582ca05ea977c76725dd50560808fdf07da0c7a11dc02902d208eaa09c20b1d3950460a79410992f00b464b91191fb9504601c821b2585503ea078ec50c763afaa07c6430c7a3f52a06c2890dbd46be09891968f231b6c06191af0f21502e0b79409807e4b12966d2cd222140de0b087cf0eda431484687111fbe40daa03d3f3075150162bd915487230c141c89156a807242c486891310b2214443a838d068609f421953c38b1e05fc8cc87b2a1fb056c2f790fd0f8a15d42bd857d278640ba27cc4f911695006201917ea7ff04f47f353f98eda05849fc53fd880e0e929fdc15b21dd4fe687790c4a7ef3f2c75b93f584ae3caa50bc3b1142d42863b385f31af61ebc2c087372142105290fd21f0f65) (q (ReplayFast.packedGroup 6 0x342c2a94d21910e2d8a2a9cb471696432444f8d210bee05245a88b4316b62d9445391a714e62434458941b0aa534865a590c9113e17dc0a48b51114e25545394b5f8262492a5a7c2b9056e05fa5a0d1191861227e44f8b3b968e252e0c889d6913f4f3444f49478bee05244e787d3114e276244fc9cd0fa62d344a38149030a29ac2e18cb3092a2d3c59d8b4102561bdc59a485f830a29ca3e5c0c10f95201e40393a890930aac5f74843895a150219bc849066d1f9e83081ac8f0300bc9c541418042009c0a092908dc748dc5a3459f9dbe37fc1498f048907112c42f435583863ba2184ced91dbe0e1c76e42e78a9615142eb900a82931f9c8c58b5f15de1ed489c876723de05241b9836d24fa0c241aa82f9168e0b9c59b8b2f167a070c7348e331dbd0d563f381490f6a462c2dc836d23de1d9c89c872d0be6102437386e306aa1d7c3c0864523c225246d1854920a60c640ae90ee86ab25244204309859239ca0a4cb5f23161d9c3f391ef0f6a05243ab913924362d1c421908d0b3e227c1bb894b06960d543c08b5f15de0b9c3f387570eba462c39686450d5e1a7451a86f122d234f466c8d211a060cac241414996be462c3f3913923de167c3f587b50292227c5778309012a231244fd1ef227210d48a9414996be1f9c8c591ef2272167c3f58149086a0be23f5c3531ce5167e20783fd06ed05265af8aef0fce462c39687b50b6a1d7c38b81b9118a01b44eb87e70e322d6c3f387b523162cdc44387190b3e1c145ae810d0e5a06245e6889f0fd6237c0a48195024e2d1c844836714c946f601c8124a3171ed48c590dd0fcd462e8c58b4716ba1eec5b2519388e644448c8c14f214a12da8c5cb5d0fce0dcc0c989d696c34df43fd49f587f627d23f3c7e716ba1f9c8c9818d16c23ccc539441fa2221fec20f517982a2052c2c8513183b639cc39a8d7a9dd30f547745129938e04b44ca51138c461a7a3f3c7b50fce2d7c8a5837ca143056c9ca8ddb807e05ba53bc44b1bb91f9e5b0836513ae2cdc3da8b6107f21f9c084816f0bba1e143c191930c9a2854304871f09d2445a3f3cb6107f21f9c8c94309946a0c243c447e796c616946ed8b6119660fe45af8aef0f6a182428c90a10e12061453b8a6b0e4619f403d87458fce1d12850c7b5142a2d6a6edcb6107f21ed4303919296c32d7c1bf8b63168e1ef43da914b16b91ff63fe814896bf44a45af8b6106c60dac5a390a11bb6444c3dc93ff14ed444e9ff8a74a14344a45af8b6106c60da41b58b472142376c0c389daa1432d1c3dc90a096c32d84a258b5e96c32d848bc8b5e87971ca409683cb075a1d94182913096c32d7c3da8a15153d2d7e5ae8b5f22521ed43b387ad0e6e44e48c58b470f7a0dec8bf8b6096bf462c5a38b5f06ea444c4eb518ba2520dc41ca9192a2531ed4894918b06de426c8c8919396c62d743db8b64a323275c7998b5d031229ca8c5d18b22521ed49708b4722520da45b187b913ae2d1c0c38b65082229ca8c5d129168e2d743de8b62a2530dd489489d6a2b33f7c888512986e2221c5a39113832a2d723f0c7e118c92d860c78a7496bf2d7c5b387bd16c12d7e3dc87bb16bd42860c389d8a13728540294f95a722037279ccb83172a1ef43dd8b9b23de2e72250c4e709413b8e32491d48d0f22bc3434c9b8566326a61ec59106b64c02600c65f1801304e32d86831823232484982951179301632f81ef18031a0c61c880497fb010c88991b697f722b436f4bf78b5a37925f0c1ef17c12fae01b809d24ca0ae45ea88c301712f8632f848d0c7630f445e467f91a219fa352c0330d492f5e02d814d01192f5615a93e097a3086c01b805d241605340a99301069a0d6c083929100512f3e0f4865f00a230fa5e1c4a308c2023a5ddc20721ed2ede10e875706fd2ed62f785f30fa92ece15b8d7a975b452c2a04bab919623449c687ef00f92ea632f8e18974700ec7714b31807a484a477c58b0ebd1be636b876b1fc90cb62a7803301f61be419688ee88c3462c2304aa785624cba527c64308a6280e90a81ac92c31c64805495f806e023a4acd2990ac5254e0c8813313e12546386859092970d7459890a08f9704b439483e5285513ee234852309f51d2636d9192826704cc27ac7cb09ea04c48378be089eb065c27a8bbe89f313e47c944f589ea1edc1b98bde89eb45fc1fd91db1966252c29287fb023e0efc27a837317ae2ed45d485950bc21d945fe44f58a4a1e2c2ce8bab0e92293c29286db0f221e5c2df84f49297032c5e847cb832e2efa3a4c59d0e46171c2de89068267154c5ec40cb8aa604c4817813301961d244ad93c88e931d24098902f019604cc3e587bb0f6e1fec4a5837312a622624a5c95f11311f2e3e587490f1604c481780d522fe252c4ac837312a125660998131205e032c4ae8898929725540cb894a92a3444420b494b8f961d243c58131205e032c09980d522fe252c20b8953113244424a5c131205e032c099894b12be4f224a5c94b0e9245fc1df895113d6244445d8131205e032c0998f9312b24f224a8d1db0e9204c481780cb02661d944a8494b826240bc065813301aa03d44b0894b279125862968aa70f9625845d185b714052a9e8ed8131205e032c099895192a24f224b0c52d0a321d24098902f017645fc1df9157121e20dc50185790b6e) (ReplayFast.packedGroup 6 0x18ec9f550f98c7a43e222ac64308a939e61298e78a3c710dc84d47eb85921faa8efc22127b91a9631f86a49e0f082c783510185864402892c4472249449e89385208a17174c28544c1807613028e2c27120f546be13b8a34815b02b498b5173815a494a8a8d1510a4145b62cc935ea24b4d6c2904be587a62f9222ac03508a943660c68193152e04cc4f950c1885643624c0c643130206b264dc05d1935279e0218d4309d6279c909434585960d12828c63d1fb939e6140809b1cf1407e3d194429cdb39b480f8e8f03da3b0a80fc1e903ca3dba736ceff1dc207cc736417d8bea177c2c1817c941f283c5224f0b8c7a30c25d3c9571651021e2db808702a92e4e16290509107056c02284850bea05f48be857d024a220c9624b518c3a45b259ec6eb286d1e6e20986eb01aa1c3ca1b879b243d27660c6896e8a432764892852093b32cf44ec493d8af635ea290c52112d62d4449e47978db60f443cb49ed93da407a59dd1c513db163c87f49e3832224aa4ecc52112d525f62da84b68a432464290898e920f0f64483492d92ee19f44a245218a422dd449649638c56187c38f921a92873c84785825b1cf524b62908021125a24f4882857d167524b649e8943215e14846598919125a0df24abd441165524b62908b6113b2255c48c90ab088637943b087790e0a32cc2fa92ff024e25f41c289630b3a278c21e80cb125a1b6c4f649e3804a008417a843501b605fa4b1d0c112c527668b98986925b064c49649578a420094010857d205e27647f3494393c6148648c89710a42255c0c58191128624ec4928b930b6e46ba4abc52112e224648ef89570b6e46bc5d351df92e22e4c5d351af804a00842fa813122fe40bc97f841301b5462e8aa877921551486290844317ce25c44a1915392ae261a45ac98f0f7a261a290c98512ee250c4b8912918d225f48a987bd0bc214842ff88b51396469c8c590af1321462e4b88ba722a7250c4c351299232263a4abc1951255250e4b88957225224640c8892b0b66250a894c971031624f24abc971215e342c49581871279250e09889569237250c48d51239e563d8c1298fcaa1831bdc4c55089a37e427c8a75061832625ba774c13d0301250e03b807512853b7616580da81ef32cc07b4bb1996648e44b14919804e221c76e801b12322e3c2a68125110e2ec44b787fb16ea24ea48ccedd0886006c0138c15024a064c0c687fb1231278e09889e29dbb0dcc76e49e3804a00844f14edd976225c2690c443182a24e25d8c197110e261a5d3c18f12792e4e09e8025004248ec06d902e971f110c60a898296db104489c4b658886111c2764b518eda2d425aac161083115862d6856096a317d40b3905a967b17bc8604b3b9fce40bc1fd85fa94e308649d549e3a2fe40bc4ecc3fb01b527262ea85cf0b21271e353863d0d8a418461841cf85fa073c180499595d60304646494b97320f0c6224947878a3122487c2b12129217e3238b448c6718cc24686a48acf09945d144c1842a49b2232c4e708c10fde36c92b4819713041f883f707f60ffc1df80cb08ca2e541c58b7b173a217c2b34465819613041fd8465172e064c48744658a8a17d43e785ab0e32158c60a8443008e1e0c5f1878922c21cbc1b8875f08ca1a2c38680b12425032e26083f107ee0fec1ff83bf172a0e2c5bd8b9301962e6c0c9837313c1032e2f08595173a1d94394885f22ae241c0c9890d0a4a27844588b8f26be032a484c27320f51ffe084936e89834f34260456792aa159c4f044c189820fec5c444c187f60ffc5ce89470b2e150c1fb83fb0bd61ffc3da838b0e521f4c5cd91ad13c2182409580770a3224245c58531171e130439f941708cd242603b94170ff91ffe1fb838b128e165c48483fb22ae24343ff91ad13c204ac03b9418928f27f41fd8b92921f25544f1490987e20fec5bd47fd8b2e1ff491449019b6a23ae0748d78912b027497b85fa8acf159c5b6485f8f6e2e72371cd9103d639aa2b3c7291dba455a27ac4f51389154e4878895121104fe2b386e310be240444387c50bde251c2d9813125fe2d945b187d1168e04cc098902f017625542d986050a32154c23f814916b62e9ca0d853111e62d5444989cb08d204fc47549478fa22cea480c6e312022d1c882857d2142182429891050afa28542af87fb205e3f9c1fd80fd0bf524062af894a90bf159c59e48078e321e0a371ca710ace48dc5a387d122aa164c2ba8609110e154c2f7885f13b226544e391290e4a251c29893f913a2272406088068acf159c5b28d0b0f8a1d9c1da83f90dc5116625c84b508b23fd22b3cb510acd23e647c890101192d465a889d7030a2ec2241c5e509052ec691d8a7296a348ec538ca73235a062c5a345a18bbe13748db456794e234842b38b47235a275a2b3c9d70e462cbc0a485b3026a499c2a9847f0b422cdc2b3853116a24a7c89f8b5a8acf1cf45aa856706d22ec2538c1911dd22cbc5a387d10286221c50a92cd16c628540c287230292298c5388a672836448c9164ee983223ba27f5c5db09d93ba66598b469dbb48fc6c3c12b1fd52d2e384872524f5227e2258d868d730ae417e45539696227c2a990c9235a2d1c0c5924924ce1464685814914e62d945a88b3716aa45fca0091af16be1ae41df80bb165e1ca496492568aa7227c8d6889f1a42)))) (q (q (ReplayFast.packedGroup 6 0xb045f741c78512071a401cb0716420f9452b47e399be07cc6a947a383da1f8a216c353058e393a0e3c661038d108e1418c8e875721fc46d88d10c1a1a0a089d3590d05002e2eb85d50a92152c00583a707520d2c18e400b8a92152c18f8d071a12002c66a85450082108c19283270226333c1d58d1a8847108c654800b19aa0104216878f842e42ea216cd15085a2f142a2857f0aea12dc25c84e70091108e0058cd50cba002c66a85d509821e1a1d5c12506ea134a089c00b19aa0c941938ccf268a346a005c5450a961e3c0058b33199d002e0898cbf001603a4681400b8bae160c089817b197e002c68d878f084617542a58581107633d454282af05e64a1c68681730f4644841d58a9b15891e8e68680310f46345431b8423049a0cec1a68d07065206c44078803117e0e0c6844a8580ba086c2a4854503ba333417f861906ce1c7a41dc78f0436044c65f80310f4634540f4865f00a22d644079093107607223f1c65f271d044e99d878e8017108c12680310f46345431b833503622064457880f21261e3c0058d0f022633d4542821b0fc52a163d18d150cbe07a43c7880f2126340c9c793aa8fc71e8c68a865f03d21f8c65f8051271e0724681883b84f60a747178d0c8fc71e3c01e87a31a2a0164048847f01f5044e2a3854b0f1e00f402e8029015e108a07dc63703d24f72005c423049a00c43d18d150c6e0cd40d8881710fe20543fb880f21261e3c2a4854b0a9e1a9423f883b03c6082467a8113001603ec8c290e31a0d1e8e3c78423049a15141108c0d1a1e00d432187a3199e194c68d854f066a06c440b887f0fc61a9423f883b812a050c08a47a38f1e15145a4478f8f1e34440788ca88f1f1e3c65f80e319511e3e41d878f1a060874654802d0bae17542e988ed21ea33d468681e716b2203c84987a315f20a7c0be91371a3120ee6548d15085a3454654802d03ea2d6440c88af0c6e20ec6888a85272920ee654802d03ea2d6440c88af0c6e1e3c681842301ce32fc13a8d17274e20ea542cca9203e345465481f5237a4f2c3ee483b99ea080c48786590d051e3e654933519521e3c0728cbe8f1f20ec3c7847f237a141429f478f995220ec21680e50f1e32fa41dcca903e2039465f91bd27d64f2c3ee878f9a2a1464654802d03e22d64408883b101e424c8de8423049a17542a28d19268e3c1c67a8d1d041619b4031941303ba1d6c591835304f64c4c5928b2b1652178468682ef0f1e2a129e5c423049a4f2a9f5c1f1005a2d640728cbf103222bc31b8c7f1a323b7467a93dd8cbe1a0a9cacc7f1a3146f68de939519514f2e26784e71302343a9cac0ef1a053c1e01681f116b2204441d880f2126108c1269347218233d468682c71e0d4d1e1449346a66b03cc68851bd99524cd48de81e3043a080c68a8cf50cbe00b45ac8819115e18dc2168682a66b15d421d9154a37b32a417f91bd03ea079c68a8cf511da407a8dec02d16b2203c84987a3203f038c65f4b59884609347ee86410c6e346c3298d148f4709ec15c82b11a3233fc67a46878cce2d62216c5452669108e211901f040633d410e8d150f4632a42168641005a46f49ca81af101e424c45e827b0d0e0bf29cac3311a111e8e34387a3084546f60f1901f8d0e0c042114b498a962cce0a791bc90cf123480f4687885a1c1421185d508761e0a216c42d1a36151432685490e3e175c2a5868706e6402a343c423085a4f2c68d86530a8a19342a4871f0e7a1d4c68e81491a861a1c3d1c21b06011a1e6878d150c6e15fc2ba8ca9096e07d424687a3035e1a1c40c47a39a12175c2ea83b307621e8c1d38c16885b4e5421646538a92151432387570e3d10b668d84230292347421d87531a2e18f42a485450e3e191c329813f1a2a10b468780351a2a108c0a48d1d08762d1c2bf857515de3f7410d8203102e32a425b8cf50fde12340278b49032a01f2216c5d703c607d41bf93df1951108e68184231a2a07cc684825b0a8a2bbc029842d168d1e8e2a583230662341c68d834b2241108e684825b029234742a485450eb62ccc67a81e515de08840298ca9168e00b42118d0d0f4634641449347103a20447ee88670c5e1c7c68d47a38f4604fc3ea4b339a12096c2eb85d504162bbc0f88ca91d060d4c1a68d0d074e341c191838316652d662a485470c8a2d629e6c03700ba083475153cb8a8a00d46a18d0e8c27184c36253c384ea0bf299ac47f091a123c68793351a2113d60ca818f09ea298a9d5d33b197d4e569ca8d08a67700dc2a3854b013a4cea9d2d39519d6096466a539584c2095468b52a98aea4aa29c6c1e72717198463a934fa69e1b7a220c65b005a07d424784411fb94dbe03080d6a6bf186430d86eea6b714b463153578a8a177a98bc021004a035a897c597225d14262f8857f0a12177a97fc01f0046035a97bc6470e3d325e3308c96a5c31aac14a822ea59301f429692c58a5231f2960c7310e5a10721ccc39b0731326e1028c9aa53f1f543a88786a4ff0b945ca527d890e260293dc36b0635494e3e286089bc312346f0523f819645fa91ec97105ca253a229c48d08a548de5ec81a516493b7604e850500c63b728d8c6310cb6234c8d886829d33163c74c501f805e4e924c0c035130118fe166901e865b18fc19643f187e210f2911c07f24fd293e01a8a4ea43f) (q (ReplayFast.packedGroup 6 0x4a12878d23917b10d7635a835d21e2092a4efc1850386277a60ed14b1839003e00785de983b463ca43948b15c630747d3836d0831463e6859487291a16e48f791390e5a1d9c6b08d650f0a1e0c2b4871123c2368ca0f918f0b2219c47f7548da90e522e57185bb189f229c6275487a90e0dcc8d68c7d2913229c64e5487a35a2b8a627c18b189d52162a08fbca90326844d1844b133d51fe6eb853b1f79251ea40947f128e3182a41c6a31f8952065628aeb078e2adaa3fc3d307be307aa3ec27921d2432e1ae90ca957f384c3ee8fce957b2af455f53f5849a43147e5939f27e951ee12690030f0e4ba40cc547989d239baa3bcc4d08963142a3ac779229d51ce1718b24a8e30a447824b0f80ee01d4587546f98a61b6c5c1525787ba0f8c5f445c58b8a15aa061c6db0a3e030c92b53438e3a4d0a808c6d920210d0e1a188f2a8db0f441e38a7ca8d70b9457c4ac78e0a2b1a3f4c7e9257151a63e28aea959f169c221852122a237943bf8ace938301dc03c89c0a8c701dc03c89b088cb010c232540d8cc250321c8c765072114561878514a74f18c46b35181873e4602229c63508a53a662c18e989a2b07bc9d3493d8f8a24f2395c02d1a291c0e3958702a43f00bc90f538780c64e1a250c0430941142e2e6850aa26f0ae489b51938b6e464a37cc0af0df1500e1ea9402a323148480b4bab80622eaa609c1ef182540b60a89190a04317c4816439187b20e4270dc76d2041252ea31894a979f18dc5e74d3b853634ea3bbc06d1c35179e3bb85e6a8670434a1951b38cb646caa05c4f105424e2a9aac7f92111295e3868a568fe7059c3f95321876e4acc99044fb8db613ea39cc5f10e724d523b8c445088e502a235c77108d5126624c809091f3151447c4a5782ce295a3cad0531b45154e36d85530f29300e6018cbe974314442904b6997422da40e18afaa8cf3ed475681e91de551962be858f0ebd518e1e883c716f1380e36d8e02a04b19c48124aaf955e112c5584e178de6037436d8e16a30f14c48c3533781a64cdaa30c0d526c5215e324869c8687213442b8342a8bf193c25a545d9fee0c72a2dc413167a1214290880c967b104c59e80d50b1e0602a2cc7670f65515e6bd86cf223541266ff90491e09515626e85dea8a74f2c13c47db8fb609e26d1c6eb0a42368aa28c18d152d0d0e1a1827d0719513e2eb817aa67b4cf4620544d88962b32a25c6eb2405483e90780d10051511e2ba913a89f7030c27d5441a12622f2a1bc1e51d590fde05d83f6a85b00dc25b542ba56a14f2a0cc5d90bb60e92a09c5d90f054a0e9418248a817145c29049b784ea0bea4dac9b71369425616390948a1302b41cc40a980ca15fc2ef85090151280e5018454a7d70c7471253dd807642da9e5c0412175416e6e98eb703ea3f125cfc8410f112e5e5cb87bd0f762e7a5cbcb990f722e5a385c5210be2416a293c5270e153a4e7898f61049e3ca273fc1a51cce2e440f68b039c460ccc74a4a7b95fe2c0c3db8b049287250c53d82551cfd29ee7498eac89e72a1c2798a7aa227187488953b1808241c48148788a75736d412a8da6a61b39141278e3c9e27095412d832f1c713c3e793828f1bf53a4e4a182511d1d39fe790824f1eb131e67898c79261a3d8a63ccc7904a23a5a187c445088e143c290419983320c3c749825104be39fa749ce9304b239c2187c199061e0984787539f81424c2688792e90f0923be2bc88eea56302849f9512f8bca44ba92fc7690e2a1e0a733ce671cd209447354ed99db23b6c1278ede9db3096c12a8ed895034ac492f8a8107ba2b9a2f4c5e926114e561438edaa66b00ec83852b1a4be2ad2406d1f3101902ae1218bef015605ea910c03b03fe06da119c6af046546063b4918125d11a7e5fc869ea3eb080483a51bd807606da8c2c9b915dd44d63738735240524f649e9154a23b01dc52a476f8ede1bec3d950f58c1e0012871c6070a75436e592818d14b9433e5288185031a26b48a58afea03f28548a581249e0f188c86d4e53874244741d34b1b8a562c724dcc2f7087610d458d8365137138be95889bc963710ec58d8435090a38bc17b837d02b6402c38c82750f1138be21a917f16370bdc58d8a5c92af255c5944b1b886a10ec17b8e2f06e62ca458d914b12af0e544ab4b1b85ee38bc1b98b290876452c0c688a7016e2c6a717c37d0fa626ea4dcc9bd030a064c52e8b2522aa15f47f349b7936e112c4dc47a78bb21e9c28b474981861d22584caff16124ec452d4e19819645f26a9c5310c111b2643e86c895872f1457f4a1f943e354c0c981851585354e0c88a1e848b4a9c91282449a3b16049cf4d1b858a01642828d19814e036a68bc5050a75345631b81f51fb934463558295046133a630c8ce89a1f31b42258c909a1b063c5664d098be617c437947038e221c0a5cdcb9b1729341e2d585909a071644030c061219d33d6420878297372e0c3de8b9a99ab16d425945578a421bc42ab86ec999f48843024cbf84f206640a447f5860a0e2a3b8c76f0ee2368c3fa43899f4e3e241c48f2a96472c8c6d0489b860a226a654c3c11f4d323e028865f050e38625e2cb09060a2c32591cb231de92b465688f8096b30a4c14d8ef8969336d40f78f5a964707d47354b078a9650b2542d1350a41295e20391f4917f18f472986c69077) (ReplayFast.packedGroup 6 0x4e3477e464984ae3cac12685190c92039c70946bf9dfa0a9c7ff464981422b2c26f82ab0d7e47fc44a44a58bee52142528fb300864a82252c79b1f96134463140699d6e18f46e985f700d23ef43878f0b094a206425088af1f8a217c23f864890bf3ef43f9c5f70a811c3e75b8dd31ac235940f1905b03ce3bf429e854111da19b49ed8e9908e216443a7835b16a24b9450882b3055e1c3a252cfb31f7a18f46e985f7035a2064457854108fe12940598aef043a3f14324cc7f1f9e1f7432444a59f663ef42fb8dd30a8211fc29e8471094a12dc2db80e31c2602740cb8193017226e451044a5835a205c3f7802d094a3bf4476864981c6384a252c04f092f064c03e40699d6e374c6b2851900d23ecc02187f303c6416c0f38ee30c92129424b8efd24e619b474c90ed0e9e1a6a3f9c0430c7a374c78588190fca14ac95087f30d8d01a675b863d1ba600b46b08d650912134490f898110fe078c82d81e711b6205c77e8d67036219b47e78e9905663bb40ee834d00d2217c6154bf1849a1fe25d1c65104e62e8a5ddc24d14752dc63ee8c9b1c263bf455ec1e9151350f440781ac94f309a48e48a8921ce495480e491b849a41c243bc48708a11fce3548f2a8f5f193c8ea479b891e12247e28ee31f65199636b86b518f10f866e98eb720b6079c3228bbb1df908b6332879b07c208b22cdcd611aca16c4891422d9ac235948e487af0fe6181c8628f63229602546e9822d03e207ac0fb8eb71dfa3f1432890f6845b452c04a8dd328fe43147b182371e5609340b0838112361db48468d9f0dfa46bc7f7859b0cb208b440747f38f5e08dc13d838105e609d4795824d22963f2c43b882f20be181c12680951ba609c475b863d1e1600b482d81e703621a8477e875706ee0d3461547af9ac235948e4914b02c20e046b08d65049a1ebc7b187f31e56431484e8607012a51fc6e9876d150a423436990df0dfa18b432c822d101e46bc75b81f10b373adc0d693bb1f6508b66b08d6509de41cc456822d1c2646642cd8fce8fe709bc86247afa2960bfc3e9860713720254350827120b516c60508ffe87c319943cd83e10b620bd47cd45b194f21fcc30385b087c3199484d86650c0e1e6c33283e114f21fcc1b58abc87c351fc3cd86650fe605846b08d6517e20f843b985df0f5e2dc455eca23158916c68a58a1522aa47ec2d88abd1f652fc63cd8a790cc90f8620e8fa707c22a7453f83e315911ebe3b987af238613fc2bd860a94f31fcc53c4b71a7264b048ca4a798c0e30723f9c1e3229605846b08d6522aa18243f9857d0b4e16bc422816f23f6434c7f691972496027401f91c7017209346e98fb3070235846b2853b288603442808fcf07323cac0778f6304e23adc32181ad101e206483988af25c23bf45b881e11f8a19649e086828ccb2fc43cd88450f362fc43328a79049a303c64b8c4f18ba320c93f873d1ec6078c10d820f043a080c6e98eb71f8a3bf439586370cbe2064457868508fe123ca424c9782c2101c06a82371fee394a641c66514f209346278c5d24fe3d8c1bd814303c6086c107821d0406374c75b8fc51dfa013c016872b102e1fbc03e92c908fe521262ec66518b1313e17f8ca11ec5199653c8cb307e20bdc8ed903706f9015e332805703912fc63cd8a79189e37f462e8f631906287c6508ae3192e3e9c1b48bf0992f3d8c65081e30f3629e411b8f2b04f6303c277824d192e384c16682c71f9e3bf4355866127aa21bca064c979ec6328407680e5192d32869938c58990731747cd8c4e98bb29e4627816105e6287c641900c97e34c1c62e83e517e1320e6078161056a0adc70992b5181e23740b780e3023a4bf46e980811941313e6418c4f1ec649fc62c4ca188c23ecc6878c7c989f320c50f82ff15c6313c1ba85ba992f3ef46e9808b0a81320e9428ae318fa0dcca444a799ac235948e44a41849a02e24d9c03725851e9e3d387aa92970934180479b948235840ad879b22aa18248a5857d0b4e16bc0b78fe702f600fc04e91c728fe345c05c8dd301aa40847e7824d21fa1af44a58417067603bc7b182ff04e209d40f18eb71f9618f464b83531df9252e65980cb00a6393ca1c46bd8d7a29e23cdcc0f148226cc3cd8c5918fa310464f83c71f4e252c206927f1ec60bfc17e824d19423ef42948c82994326cc62c8c410f36327c1e38fa71296103493f8f6305fa093417f854108fe320a4a5cc59129603548f38b99832229125c0d3b922d1252e20b8fa712962e6492b8b808f3726cc0ad879b18b231f493f8f6305fe0bf41268c8308fe14a4a424c8383c6087410d820f04063f146e98eb71dfa18dc61880bd01f531163b39020981f14f47de8c7d0a3e32224d9cf33136603dc6208c9f21e229125cccc45181e0f545cc49b386e626ca50cc123193926ce63e92cf1939267e50c80791365264e641899f00f2264a641c0752239320664088a719412af6a138abc983b28548fd8fb32296062c0c89480945301e45144a41983a29046418887183a2904641941f0316509e0c28a1aa83f2854303845f1f66463e569944d15b92abe5578ab29447509c6284a1b9436229c5114c8395c629140c38c589483463c443918f183a507c0c2860722aa169c8fd8fb300a61a847e28c83114e29042258a2ca83f22248aa860721364f6ca41518f983a))) (q (ReplayFast.packedGroup 6 0x126c7e78bd3100209ec77e886721ae3f1224dcfb30c76374c03484cf21ae3f140fb83aba7821e04118d35918fd035e6e98f63094a3f2c10c8dd31ec601a426784e71f6618ec06b90d71f8a07dc9e083ab0f0108be354863b045b48d440c42199ba601a410c8f6309d2129210ccf631ba6129403484cf1ec63f2c75b863d04ba374c01681f120a220643f28d671f9e205c43f84e71f6611542a680d709363adc7b1825d1ba607c4577802d20a2203c839909318523b747958efd0d52013c13e8053045e2cbc0e28b47059a32a206bc0b700d308b403480d7046208645d18eb6843308c413a80d7006e02e404e82191f7a03ac70944d78c8a1be210cc23104ea035c01b80b9013a384c05192a11e5617dc6b08d6510862dc410c85410a7a3f14317847f256a326c6008efc8463197406b82311f7a3d8c01b84d70172027463144d781ae08c47de8eb71ec600dc126826f015e3cac26b8fc503e61b2c23f86491f66110c6a1870f0d923bf2387c1f304fa1ab2364c05d202e4a640b746ad8c6e197c07d88c91196424c40881c90ccb00047ee44d784de3cac12680371ac235945f68fb309ae3f3c365849f095e1ab40f192090e9e1992356c6cb08fe2fb43248fb289af00dc6b08d6509ae11fc24f84af0c92078c0f28efd27c619965eb85908c9314ac4c044d7806e067c0f181e50122017477e419f833e203c84990730012270c77e8e13041a4992118ceb71ec600dc36085f70a32210c7e281f309ae435405c8f2b18f2026404e86491c263f3c14091e10a822f8c23f823089af17dc4218fc503e61464360824d04de3cac3248fcf0fba1504709847f09460a0404d82319f66067c5278981101e17847c99073116e08c444686ad09ad19264218fc50c6e07cc324847f094631fc7d988cb1022067a324c28310863f140f98539166213bc7d98ffb24a2067a06bc65d01ad130e278938a843309d437c80b881af130c06b8fbd043209d46b08d65277e1b2c25a80430c9e279c8db847322c1130e06b8fbd1ba6086413a8d611aca191418686f9213a05b473281470bee1b2c05c8a0f008616dc60484b281af374c75b802d043209d42fb8d611aca1c3c2a0853d19d211fc2388a791e56130c7e2863701ae1f7435791e11c2619343c187670dde0acc6028efc81af374c016847f08e235946b08a7909863f1413a80d70c9a2f8c7e887831f66176495a809d017200fc7328633a7b2485431940d788e209d46b08d650df21b5c05c909d0992005401f804302b6035c039808713760bd450f44c384ea35846b2864523c20c347e7909d099205b44768e651dfa50e40a3804f19fe1fb403e42198cba374c3248dd31ec63adc0f885f704323f142a0847f09861cac1268c7921aa1ad401f8e6527b244547e844c38c6e07c440c88af01ca31fc55f42199d6e3d8c3228219049a199210cc4a11f66190c2fb854108fe14640f886c11862293c4c0880f0bc23e4c8499073116e03944468e1309ae1f742618fcf08464d1c7958efd057a3cfa034c22d00d20864973803725423cac7e585f71ac2359475b82571596078c5b886c91f8a07a477e8bd71936482c02e830f029e054c80b930117a20d340578e31166d1b262fb8eb716e23ef401b92a11e56095c31e86a917da3ecc01a84d10d9611fc364845096e3078c01b8d611aca210c7e281e91dfa2f5c905805d02a60244980849d06b70d6c2c84acb9f9617dc5658fbd04362c6a565c03725423cac12b863d10863f142a0847f09463ecc5b881ad1f9e184e40c88af18fd0866034822d0bee3d8c30982191596313a019c45100663992565c1e3006e35846b288431f8a07b477e805d0f372f5c048849d095630f210ccfcb1ec617dc3cd8fbd006e4c9479591230d522b2c23f82191f8a18c435f8b1b03fe3bf210ccfbd04322c6a565c5f715961e6e7b18037264a448c2a0847f095a1e6c0748e128c273d8c0348d611aca3adc30981e303e607947e28efd00ba3a0c9f183591d4a498a3f9c0371d45184e7e58f631d6e01a411687f30c263172631c0ed1c2531767b18c4f81ea3ef260ec4d11301184e23f825d0c7a128c2568fb31f8a06b440c87e5115e184c34147f38fe62b2e7de86cb8a564d6a24bc6cb103101a60348acb092d303e0f181b69597374c7e591c51f8a09c402092a101723cac04e8e13210e3bf41498be114231fe47d9449780d201046e9822d1ec6125c0f181f721763f1224bc49711b7093442f9122912b093486b485fa18a4e7a24bcf631ba617dc24b84a51ec6374c2a0847f09361e6e7e58fc50c623d8c020809d017209ac79586a90d7e3bf476e8fcf18fe196c141853d119213bc5fd46bf84fa197c34188af27a9125e24b8fbd042e2c6a24bcf631ba6125c24dc0e51c25125e2fb8dd30a8212a424d847f09423ecc01780410fba3f3c24b8efd04024eba24bc04f268e208c3f7849680d3374c7e5822d1d6e01a47b184a504ba07c40728e130bee1f744e38fce8c933d8c252c0f31f7901a675b8dd31f9635846b28069049a095c79580a1094a079c35f44a59f963adc03482571e5602841268acb1f9e18f46e985f7094a11fc3248fbd254200fc0218e651f661e6c7e2807318fe232c5d58811009a013c9a88e131dfa38c455382ab23063f9a3cdc0a115963f3c29e84ef0f36087417d479b8d4e09ec15582a71c26) (q (ReplayFast.packedGroup 6 0x9963228d611aca23b4103866d1c2613a47de80e71ba63cc4741920b026a2d12121c033054e3cfa0d8c2fb06022fac21a82d882d7015c085c0691ac235940b54013a0d2417c0cd843f0c86115400981b10a9a03e40858b331cc905ae9fc910e8133015c13a803280af00cc7e58057049a026406b8f2b04ae44aa06bc24d10bd026602b824d1f9e3f2c0198069099e374c0b580d71e5601048e28fc50c62090c6078098848747147e2906309ce07ec7de8efd0393123c60940d79ba63f2c353803300d2133c8358efd03923f1431881ef013235846b280d6839341ec019416b82d63ada06bc4e701ae3ef4a058e1282d74fd402b40d7855616c204ccdd307563eca02bcfcf1f961a9c0198069099e015c7e2865b274e235446c9073115a41a40e480d71ba6084401d816b1dfa090c79594391386344436f8e13013213bc02c8bd50bf5090e108856704ca195432b8fd11f6642f49a68e6482d700ec1088d611aca41ac02e8f2b1386384c48782b12586024466681350b6e183a06bc1c91f9e01a426793a711b241a40b588d5212600cc6b08d650f023ecc1218efd03de345445e8c751f7a09eca1c829f1c26136c13280d71f4d090e01981fb04e2418a0e4cfcf00d2133c9d388d920be2354839909300663adc3958dd303923cac4e18e13045e3bf40f48008845f0ac410280590bf6230c93241c980d2133c9d388d920be3adc3958dd302d6235484981c91dfa07a407d905118ea06b423f80311c263ecc0508e6500b2110c44c91cc83933adc3958dd3006608141538007038b099c861405780ae471401940579f963f3c019806900ae374c10f8eb70c7a133c0e28f2b045e0722118c4ad0fe64bb404a874f257908be31e926508fe129c7d98d67006a21f422841c99c26270c8268d66838b3adc31e86a7099e35846b2826701423ffc13d82ab054e384c77e8661038a3ef46b384f117f623520e2c21f095a4bb4180819f86e6025202bceb70c7a3f3c019806900ae3cac0cf8efd2872013c0f38661168207220cfc4cf11da384c4e188330fca43e202bc03304ce015c77e81e7043a2bba06bc39917dd015e050803304ce01a410382a704863bb41a9834d1a9100ce02b803301ae08548d7419d9192232c849887b039200042284057833a015c7de803300d23adc0cf8fc5038a093463c8801185213ac79f8efd1c263ecc13d8487179d071675b8f63033e3f140f980571f7a00cc03484cf0389067e75b8033033a1abc02b80691ac235943228667033e093463c8c2909c6443c1cc876d0aae1e0c80785111fe61114420419f80d2035c019819d1ec608bc77e81e5099e13ac7d9898108fe067a117c6670c8a1abc1068dd5000a0d1480784a4833f08846ea419d80ae3ef401980d700d20c3c0ce824d266a3f3c7b184cf1ac2359475b8c7909d63ecc01a864302d23f140f98487046211420b4c4e3221e0e6479f8037033e0b5c02c81690eda43ba0cfc6451e7e01747418055033d067602b8fbd1ec63f3c01980d700d206742498fc5045e3cac35584eb235e3ecc0f181ff090e18d435f8efc845f067401980d700764e220cec0571f7a00cc7b18069099e3adc0ce8fc503e60716275927d1f65067675b80571f7a3d8c0ce8c62833f00dc8878169062906767b18fcf0066035c03484cf033a3bf40f284eb038a3ecc795898108fe067a0e2c26f04422bba0cec057061e00cc06b8d611aca0834741866d0c8a00dc04e92650272127c5a24057893600ca02ac20d27d900ce02a8fbd1f96125c7e286311ec6015c06b8069099e00cc0ce8efd03da197c0e2824d224630a470987a3104a22bc34184871f66085483141c581da0cfc70990a31e5506767e58f6303fe0d143398e13000a0afc7959123045d00ce24b80551f7a3d8c7e58fc500ae035c7e786a70066093489192211dfa07b414484c31c26166c1608215087a5092019cfcb1f9e1a9c02a84971f7a3d8c7e280d700ae01a426781c5274e235445680331dfa07b4a068523236500ce02c8fcf0076133c0ff8091258611fc01990911f65015624b805701ae01a47e58fc51ec6133c2738fb300aa06741269123100230a477e8e130f46207443d84c1042a4d347e890bd1cc906763188f63099e067477e81ed0cbe0cfc795826b042a2bba0cec03b1ac2359402e81ff1d9a02440468135093a12ac1ad40559f663f2c7e28f631abe358c7e786631dfa236c14481ed033a196c353843f0c6246cc9d3848b0902235446c87e5212622b430b816b107e071c0e486dd0e4e1d8c34082ef079a015490389ea8cc700ec7e5805d03fe0244046847f0066192612681b6806718c49d388d920d2053c019449780ae124e53880d686830164048433f8d5209f491a93d480af3d8c02b8c4e845f1aa48278e788433230c9f041c598c63ef202bcfcb1ec63adc12e863d01ae01a426784e71f6600d402b8fc503e6125c82840579d6e00d47e58f6304ba18f433d93cd1dfa079482889811406203c40c859721261f946b38fcf00ae08bc79540578a3201b46af8d630142346c709828700a24e3c02b81c50cc6124c44288a106820cfc7d391011f11035e06b865d043112961648556893713a403440d79f9608646e98f6301ae093489184a51f7a126c5e9880104f63bf486b8fc5117a30e468a449b9f9e1fe424d44a59ba601a426784e71f66) (ReplayFast.packedGroup 6 0x15e75680571cd6159c330849f0205015e0708eac8023004c05e812900ae00447dc80ed1c21004600980bd0252015c06d865701ea18f41478ef31c16014400881ad20a23ea40188bed0519036e02b8cbf01b6195e7db80ed1c1d09963f288d281b70284187803701ea18f402e801120a200c41048e5b1132023202bc037197e028402c80571f8e3ee41328ef907e23ebc5f68fc108c211fc356827b01b647fc2cdc5d90f09118601b846087e3134460e847f0a5a471c8a58c7c84cb3ee4070c2bd0c12099202bc037197e0c3c070805717da159c1f88fbf1dee1ab423f84608acf0a2424dc0f51de50fc631e86a717da166c02c80a1002241440008031051a040c16083f101b213bc36f88e3115a1f7c41c8c6521823bba1f8c0d52812375c71b8e5d08fe1ab2081c10317150a367da8ef31cb62ea4852873f1f75015e02b81b381ea3eda02bc3f103663bc47d4828900ae0b04081c6090cad03861878cbf00aa1824070828d0206126c32181ad036620647db8fbf115e121c63f4103997e02842408609057a00dc02c80290412040c2b38f9e81c30af4070449b857a3ea4132c2090acd06ce31e86a7093504a605e80991b9204a40768d788253026400980bd1b9237346e781b31b4205241878cbf04ca372c24e8dc70142120403180b300521214081c2bd00c6040c1a9892103c24a6409446578a562e522b3cb1b28e62be224ec487183906ce31e86a7051206ca05ec013092602f2245c643006a11449ac80fa817b004c24b80bc87e3122c46a88d92126417c0d690511de20004116c28918c902f61f880bd01d23842070c20915f102f6009809907e2373c65f8037045a05246ad8eb301c23be42b3847f095a128c7e08faf017a03ea1f8c013013232fc1f8814921aa00dc6c8825d1b990fc624e83f101d237ba1f8c49d1d621a9c04c8d9119be33841268013197e0384735866105120fc424fc2c11d521e3486086dd10de20fa24ec24d013212742ae863d0022127a147c289051e37da24fc1ad11d6127c25191fb142a15022cdc65b0cc23bd22aec0e91c1d12ae63a91190359127e0748e08893b09340098099197e12ac24e8d591b9a127c77b828907e20b047d1878d218220f441c905f0fbe22b4632855d0cc90fc602c80a107e247a224fc0591ab232fc05082bd07e2120224ec013197e026425580b3049a1a9c31e80e1093a09ec16080570892166c0d9c01120a200040d98c6480af18f402b40bd817a06b224eccbf0956038405980a1093e12742cd828915f2088c8f48c9300b20fc22cdcef11b42128c230c461238d127e31e86a701660934250849b093d159e02c84db975a023a070c0a101c20af4240806307e3036c28083f089871eac33a81e087e3056ca3e816f07e20e6491e940889574cec657405780ae00440d690511f3a0004860908b18c90046353801080af3bc402b8eee893f371c77891e9095a016414491c7129e4f2224ec63d0d4e093424dc0110359125e05b8148892709340fd448b8c7a359a1f0c65b18fe0c2c23f848d07c23d82240c2bd265d0f869dd8f56875703946f7433f81e603947054265861e090e3368068845b3f1c12e8eb28133004c65f809910bd081e330934f19fd026612680ef013107ee42f8cbe81333a247ae89c71ebd01a60d5897e80af06b484790c080671d5c3c4402b9eba42d47af40138066004c015820f235d00ae02b8033002601a46b08d651d6e00ac0f180991ba6326c77e81e91f8a19147988dd5241212bc3a78591021700dc5eb40999d6e1abc03681e720b60f8477e866711da403c4e9402b8026015c01980690216374c01580991e56326c77e8eb709c609d40fd8e13040e3f1432f824327422012103c6af0c8a199c10f83011e620bec95385110dd907ee13a82b904360bea085c02b01e23ef204cc10b002500ae24d801380ae00cc0348fcb00263f140158eb704e2026451d8dd2813300ac75b8271099e026477e820703f63ef2103c16b1e56133c2738fb310ce0a4c09d8e1283f73454465887b0f02284209dc2b90a0a44dca2182fd0bf604ec8374099856607ec17d402b82d63cac35484cf04ae00ac6e98c9b1dfa07a464d8efd0cbe05ac79582570d5218c48708e130d8e236482f905100625044732402b8c62133c116872a8027015c019806901323bf43338fcb099e471475b816b1e561aa412b820703c6079c6e9833f1c26014404d802b105e004c1328fb2802700d40094231a3be08c219fc2b900b249943f985fb094e4002103d1c51d6e05ac79582570cce081c709943d101e3c2c0d68dd31f66087c132c4a710ad081e15c821d230a0bfa0b5c2ad0d76071204cc057006601a41598207016e0bea02bc03300d23f3c02b80991746374c0b58fc504ca3bf40f7865b1ba6133c2758fb3278218d4089c1130f0109960198057013207ec8d7416b8066015c484809980ae01a475b80991f8a05ac77e84e909d6090c7de8fb310fe121c46880fa848718dc26784e909d63ef47d9803510ed05ae7e780991f8a196c75b863700ae00cc03484cf02d63cac27484eb1f7a3ecc01a848708a221e443f88ad11a234ec3418e13045e416a0b5c24300ad026675b809900ae3f3c0198069099e099477e816b287213a42758fbd1f660c546e9821f03610c56321803503ce013c24493a318c90bbe3b6816121dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83444381fb0f12083408183e10e3219543c286b70baa2df4862823912fe429c33886e90472010483f80b7015e4abc29e836b0eb228341c5849f1bae14e420c8f9e87c307ec3c4820d02061e1435b85d90b9e17545be86ef0c4a199c33786710de61c64443823f808241fc05b80af255e08543ac8ea7093e16449b78510841b07ec08181fb07c2083422a8b7d0f0a07ec106909b1e8e1adc3778673047e0a04a21821509dd08fe8628460841b07ec3c48b7d0f0a1da410641fb8f0a1adc8628cbf18060b0c21e878903f61c5c8628cbf273e02cc3c286b718060afc16180a1172639bc11f87570d5a2514588897f030610ac3748a5d1c0e030458f423f83f61cf48628cbf273e02cc05b87850d6e300c16180a117262df43c48e6f0eae08fc4438239030507ee3c286b7218a300c65f82bf05862df43c481fb087a4ecc36386ad16222ca43dc8b2a83f7431465f939f016609343c286b718060afc16180a117262df43c48e6f03c607ec30f81ab17c61c740c18053128e3aa47778fa11f46381c7ce80350d9107ee8628cbf0f0a1adc60182c30ed22df43c4843d03f51b2631e8fdd22321e8a363c6670dda4c6c7f946ad8d5a07940f68eae8d5b39ac0f98ef48ccb022c50f4663972e2e12176c66305c60bb2331d46b1621134677984d11de1195e14087dd0c2f3c8413e8ef28c270dd450f45678dd6438c30445398856277456244ef81de03d400644939efe3ab41948e5a847f078c65f82bf05860b141118037047e251c24944db9f6a3bcc7d48635175112ae94d88c105d22bca24fc5f512a11276386902e893709ac5e941838e1a060a249cea91c0e3e847d18eef0c7a323a240d0690d490a061408dfb04fa37da22ac2cd08790a06140939487c30854083433f858610f2070c33f01c1001e22a8006847325c44c887bb130d004601d8ea0800f004400980070472040c7ad8f5d1ebe078c31890c508c23c1410a81fd1b6a3b7c60883e088c309ac9cf42398472001a22ac455000d0046003801108ab02dc9d844518b0217543d543f196fa4eca1d5c2eb12e10c2e20792aa85774bbc9d940118022001c10a8102851f452c3038094841b19540fdc20d0e3d077604880950b724af2008c1dd000e00440fd82651b9607b46d0426583ee07ac77a41fb800e07740fd801180824c9414782d301b62be40209325051e036c169821700221e243c2907f0bb20934132833f01ca50ac7088e0f229646c403b89e0851f0104992809d0172093411c80ef04cb36a46e68dcf1b96368414a86a90cb609949ea428d891a46c211cc0410f1d08663468697173e15041874009a0e60022106ca15276507ee02081e32175077600381fd0205041e07788ea82070104936878881b73c3c14182811c2100466e580e51c19001e0098cbf0022078c003820d020e036c76f8b911eb6040c7ac8d231a4a078c05080b71ffe07740758dfe83bb00dc050926505820862081cd231a4a02dc08140db841a041c009801103c6036c65f4107800e07747ac8013041a07ec12680371eba3d7c3538e890c7a066c6918d250022078c0838edf172219847ad8bed23be2f5c7ab8bf9087e00d426888bf0d8e235446c861720d21154228870708fe43ac7b041078026083401b8cbf0142077418780071a46349400881e300ba02340488029202e16dc44c8107025e0d3498041dd841a001c00881e304723b7c5c88f5b0fe601640ee4239800e08346918d250022078c09e420d800e36d40098007197e3a2400881e71dbe07d47ad81e327da04a60718dfe8207028401b8fff17ae477c26e87f3095a017c02c859105ae1d3c1cc928281b7017401b80a1011a02444618521013322648f8405784ba3efa003c0570026052405b8013029200440f180990206001c7358b911d5e036c6f781dd01da3ab206dc0590fe603d475640078026052404c810319be338400881e3197e04f475680db00ba00dc05082bd23a6023424080072802092a081c0130022078c65f81f303ca040c0948df71dea07740768ef283bb1fcc256805f012a452c0a785391172145a094c013197e004408181f303c604a470687e31aaa04f40768fb4827b017401b879a82530174009801103c632fc9e68e830cda0c3c002823905764aac01b808d22960d945cf93b2820707940f9803703c6028402c9265011a040c77a84ad0935040e8e9848106a645fa070cd7901da372205ec0bd1b2207dc75740bd83e607c46e54099813202f41d58d90817b026400881f111d50266008802b0026078c65f80a1057a12048e9806303ba04f4310824b08063fb2015c6e303e207946d040118026124c0088013013236d40a480bd1eb202dc7ae8f5f0d4e3a240708dff28163b7c0158f5b17da08347ab84d1163900ae7ae8f5f0c7a196c24e8f570056232c1858c7f1ec211fc9dd402b9eba18f4459802a81c300dc1f88f5717da11847ad847f236102f604c80111b6a00dc7ae8f5f0d4e3a2407080bd1bfe040c7ad812900ba3b7c150938b0d5a13bc23f853a825318f45e184db1eae11fc30981ac820712849e68f5709563b7a070c63d099e139c36387e71ead02f604c80111b6a016401b8f5d1d1218f45e18f57035a20643f2802a8023004402bc493002500460098497002632fc06b80bd0026026465f80111d62364475986a71d5a015c06dc0ed1bdd) (ReplayFast.packedGroup 6 0x14f42a0847100260bec43280af016612a40d584bb22e242c4334829d28551b1e29e854108e2176400982f305ea34dc36384c128560adc4ab8727006e0234816816e8d8f0bcc9df853d0a8211c411f92550f45086600390c50f0a1dac7cc85d91cde2df4034801304323d1c363886505ee21f443b86f30dde19c4288486585f602bc059843512ae0a5c3938059011a45fc8f446c783561b1c17b93bf047e21da363d0b10d2310d414c4219800e43143c2876b1f3201a400982f302924efc69b833f04321fc4260c2f505e62fac15a872712ad086686287850ed63e6400982f302920cfc17a85d9047e1a848ff87f1013a0ad44fd80d880d3001c03482ff04320bf4059854100260fc434b80070f121c6438b90b304363a9a149c293067d0a367798f21052a3ee210cc00700d20bf413380b3015e004c10c83f105fe2df43c487850ed61c6411c85d50b9e1764957828d0de61bbc23b866f0a221d6414ec49f10c90a3600382fd049a086c146421991b6001c03482ff0d1a2df43c2876b0dde0862034c013000e09ec46580690a8214f423f84c103c60bc40a48307053a1a4430686810cbe30fa348c2f1277e11c434786970d2a4ecc23586eb20aa0ad492a87ab0992289c05c44c1800e01a42a0853d0d22236c9dc83010166004c5be87890f0a1c6438b85d50bb24abc75386c7098250aa363d2c3029a1d2c8b446918a82236c34586910d8e004a46dc3f10025201677c8eb303ce373a034c0070026232c13d806903c60bc49df8149060e0a7446d860d07e21a0440248db80262df43c2876b0ed21a4c9d9429d809e0144459920d0f3501a6003801311960a7403488d996fa1e2473793b30b6a1c6495784b5096200dc02f93df011901a600388cb053a004c0038b7d0f0a1dac9d985d90d1601a415c91a10dd901a60098b7d27661a2c18780689197099c42f429d91b2232c059824d002643145be87890f0a1dac9d993bb0baa173c38b88db053a1c9c04a809102a61d2c95e429d80264ecc39e827b053a130637484c0853b1bb46eb86591de63edca078fb51e420a7435493d491b70a3404a926506da234e8f388d291b300cc35048d388320b62465c301000d22fe0318d18911b19bc4e4805b25e20232440c4c5185d1b0e7588e750d521b0a1f0c3e111191fc6075879a8e7f36a439f8dce8d4f17d450f41138c1a0c1c45f86810cbe1234089404d907a1e6c30688bf116600bc026848d0f0221e444088ad0fe201f40fa8eb31d621a9c47248a1a8b6287a42bc0130292217c3c492bb114222fa40dcead03ce3bca400ceb304ae3c9a151c81b1f8238341518fa08fcb1d8c42b87e51f8e3efc7588f251c1e12340fa829b15e91f9631d86c48ec7235446c907320be1d8c3f28e751e4607d40d647e58fca1cac75989c31bdd1f967e089c31c191d8e3b18dce851b1c9c14687e51f5a3ebc4e38dc68fcb1c9c0d6864310321f9442b86c51f7e123440046c58d8a3ff479348a18c1a0c1c4508801091a3732450cbe11142364245fc6c91f5922e61f08fab111b123c6e34297852e22321f0c4870912372a149c3070c1a1a043cd829307c122de70681e91bdd201639e8ba88d0318c431b8eb08c1b20147df4293860e1e6c14980e71b5113467da8ead03ea372214ec7e5115e1a0432f84d10c190a5e14b8df7052237ea14bc29d052e3b6a459cd911b9a228612b8da8911b381c77782931e3921f669b809d119a02e401f87fa867f0cfc7db4877854202743d148579b9a373c4698dca851b3ac47598eaf1b220a34755483f81c603ac001483d9e3a3aa412b8fa2907315eca24481b903607d46e78d790546371240dceb31bde0a8c75447278e4e2c8a183c3071ded201675782571e451c9e39381e903de3642400cfc71f7e3ac47928dcd1dee18dc60947ed86e626ea3f3c5db0f47376c05c479b9c1e1e3e6f782571bf51d8e6d489c31af1025e04b85fa8e7f0a546d047279d5e372c0f38ef48e1f151468342998e1e0a6477c82911e4d1c3e78e8fa5052a3bba37cc5b7143d0a6614f82991db51b1635386c511a618f475746e39de636840738df685430a8477c8edb053637da150c2a116b20a5470842a19e4e0a846fd46c99d56095c78f433f9e42095c75643079cd6095c76d423f8ed206ac78c420da13e05ba0fdc2c308d5001e19f823f0026001c0fd820d0f121c5c38c8053060d08fe11f8013000e07ec19f86c91eb62df47ae863104f6083439e82390f121c5c4bf81030ce6078c76f8ba9009e08546da46c98026001c0fd833f041a199c32586c796fa130611c897e847f004c00381fb067e08346918d2516fa1bcc73787890e321e1480c81030bb21bbc31286670cde19c411f449b9bfe3b7c2cf83e180a22ea2106c73d1eba32fc744863d041a09ec15f82c51dbe37fc02883e100663d6a1f0cb9117510cfe0fd8013000e0cfc081833f09361e2413d8f5d042e07f47ad8edf0c6213046da907f117a093440e88b307c1126e19f83f11a463494737878916fa406437786730cde19c47a3849b1e0a167c020809d24da348c69286c700c2164402983630ab6107a363cf55052207f476f433f87e232fc19f820c8a73079c6da44ef90363fcc2b2446181e236d2106d0c5041910ae0738dfe87c343147ae8ffd08c23c12106ccbf0d76300a0fdc007002607ec106810306e2)) (q (ReplayFast.packedGroup 6 0x14f45c08540916f2e9c1ff9317119a03740328a050ec634da144ccfb0512356a43bccdf1a46093c005485f86e64b0a1fac805095e06c416882d3017609ec06583fd07ea0fbc3f68b29161206343db8a5e8363217c0038275036108fe4dc823f05f5217e2578805000e09d417d823f10ee10d416c809d10be13a469b93bf1d4e25646a1488d89d23a9a43bc4af100a001c13a82fb047e191442f84e90dae1ac4334485f895e001c13a82fb100a08fc187843506e60b644dd809d090a035406780a512b2402a3d1cb251636310c2969379162912be42f802b006e083467e800717ae12bc3d1823519f6079466f44af841a00ac67e92ed095e1ab499d8cc501da348a257c3110d4212bc5fc4869930e27ec94248658a4a322c646446f88de292a363c8690d8d217e003827510ca201442f81b1000e191413a81490eae21a436384e9277a1b5a434c5fd246e03c46c8486583621c9a42fc27525121a8418893e909d211cc0d88856813302c404c48578d8e12cc21a857d0b6e17f47f39284900b201434091ef0d2120162cf802b0fce083400382bb23de1f923f8c28105a63ce23f3c0591d160a0479c47e5841a00ac01b87f30d5a1e8c65094250a561b5403447a3841a00ac67e8d2304691e6e76f8f05052a3d7a356cf59286e3bca106c6ad1dbe2e447ad402b841a00ac76f47638da6515a361d3b300d214a4636868b0d6f21048ce46a9916e37da348cb11164a1ef4594468196222c943dd8b2a8cd31d5c3c1459f800e166e13a8300829b01740a6836502a64c022acc66d1541036e06d90488253017442b916e817b02f47448db503ea3d6a070c0e1025236d2100c201095a00ec95b45398e6e44c228bc5fd09a113062c7935c8953383c1298dfa88574fcc21e4107820e2402094c42b1eb1041e083812887e31d9c42542a381e23eda14bc05b11ed0a4e8ef8bd717f10a06140859e84872c4411fcba707fa255a11ac74f0eba2f5c8b381dc845f2d240f681eb1b95083601585391d1101a66428c510f7631f2028c29715f101368f782b7227100ce29f91890a81001e03480b7000e1e24737820c800f01a405b885f000e00cc02682b3052501360198069016202d4003804d241608bc02e8771013101360198069000e08d40268013016e052445980b1016a1e142ec876b047e39bc5be801305ea0abc158883d0f361dc40c18243173e183433b851700a226540fa878d1d65013603480b70066001c026823f84060bea026c01300d22df405b8149116608d401984cf000e09ec17a82af05622e9c3cd877100ea03ac121804d09ce134211ac03300d202dc003817384060c02089c6fd208205ba028cb1f01822972019c069016e001c01982fb02260dc403480b710be004c0a4800700660bec3c285d90b9e17543c48b7d022602c405a8f470d221adc312866f0ce2014409d829d09da15640294051843619a2019c01300d202dc0a4885f0f0a1e2408980b1016a001c13d82f500a21cf41b9871702e608fc11a803300a108fe5f5916f012a0b64010805f0b6a22348b042358c1a1a0418387271166013c5d44173822610d400340518226001c17a827b002601a405b814910be0c1c5be84cf174e08fc30684c10e4e1a0432f81e90f3610d40d886c31d6239d40288b4f107a2354354809b02e6424c839823515d60f640e6423f80262df40348113000e0bd45d380b710be05240d59171216208fc5f582b5100a20f43c689fb2736327a11fc2f50f361fc43d192ed067d044e034800700260fc405b88cb0546139c3c2876b0ed22df40a4830103c6133c11c8693022608fa151c7850bb21e2438c8013016e052418382fd04f60c040f1873d09da47e434b860d0d022ea4027823f843622ca034c00700d209c402093bf1a6e405c106878880d3166c03482930b36001c254823f05460bdc3c2887d0bb250aa151c59b000e12a429e85f10a8208fc03482fb015e02cc3b1942b0ee2174c15193b925ca1cc4434459b800e12a429e854108e208fc03482f305660ac4a1592550fcd12a6003801300d208fc2cd8293000e01a410184a9000e004c034823f0b360bec05780b304ce1d8c3f2837324151f9600382fb049a0c3c3c487850e321c5c12185d92166144c25a8dd70fca3ea2254c30f000e004c034823f0b360a8c17b82050026052442f84a88547001c17d80af0ec60a8c905885786ca33323b1ce4f19662a9a151c013000e2df47a38243174e10d4151459b85e60a9c15881490fe20cfa11fc069000e08fc36282b30562166ca15423f80d208fc00386c584060bfa149c6730d6d08fe00983f100d2001c15982a705620c3c3c487850e321c5c2ec92af12fe144c33681d311b2375c7db833f281e3ea43628763043300dc95b4069852601a4003823f05ee08643c48e6f06e61c640b7881b81fa45ba19ecda91b42371419e8dbe8d6f2df43c286b70ddd0a4e0348007047e08644dc80330e4d08fe003823f05f608641b88068847f001c03482f31a6e4efc17a82190f121e143b583730e322104957916f047e15043458ea6847f1e1442f8013029209ec39e881b047e0ae4393829290371e243ab88568f47038c45946c790363722334c8b301c61e6a254c33f01e222ca10cc007218a1e143b58f990bb2173c2ea8e6f0f122df4034801304321b1c7a384a905ee21f421a82968953) (q (ReplayFast.packedGroup 6 0x1a4083810b000e067c137828115f20144003810b085601a41348107033e09bc16783fb0fd9067e0cf88f123c213ac1fa43f389d23a9c32791e084d3001c08586af0856014433386ed1baa403c0838645108605a435b406980a2001c340847d000e46bc003810b0d5e199c3768dd5201e191434080510056210c0b480690d59014608580070d5e014415c86ef0de611dca21849708560bfc17d83fd06e609a439389b884d3025496185b5007a12c2028c0070856125c2cf83fd07e613f4134843505e6014227ec0070856125c2cf810b07fa0fcc17d8373169e26ea277c4cf09d613a47d48dc9116e1b8a1f9c72706e64f9413a8037017213ac27483f2892f001c08586af0c8a08cc3338dd50dda4de413a91e08857001c0859209174e10ac23ed1af041910ae5d3920904ea0bec15c91af0e4e00dc35480eb28ce13a405c93bf1a6e405c9ef93e4837b00ec0de43f586e60fce04a916f0b6a017c25842db82f6287a136c15b16a905e61278f1e82d311142238ba08217001c0bc810b04da0fcc0b492a71aed09b6085800702f2420c0b480a705822cb46bb877323da0a820b4c10b000e05e43b88d7b0ec61ccc39a8ff1045d042e003817904de05a4085800702f21ad41368f3f1aea0b5a136c0a7085508be88782258d6a0fd20b4c00702f21ad40b4810b04724ecc1178375044a09b416d826f000d0b6e0538007165a0b6c80e426d82f2001c79f93b302f205a40858007045e0dd416b910f080e287a117c0070d020834117826d237908962c78224821706c4003817908fa042c17a86b50389042e003817904d20bec23e8c2d0ee205a435a910f07ea1b442749363211a042c24b90a7108213f40cf410b85521084121872728ce042c43291ab2222053c942447d800e05e41348301276605a41ba82fd055230b43b886b5221e0fd436890a7044a46ac50f43f58dae193484642dba496287a131c01d246508962be858d07ea1d7a056c501015905a6003865d000e05e4112911f02d108960b4847d000e05e46168771000e09a435a8645029230b410f82db044a1b0488780a11aea00dc131876d211a20d40b0882703060e9437e862d09de1a2c0cf44ef843e0b6c036867b174e07e488881a5029e47049354169800e05a4137817880d301a429586c282d34ecc23e80070c8a05e427786250d1a1a043638cfd0c8a1ad436b94251a4605a2363d3b3000e05e432284ef0d1a0c02281c0a1225911f623e800702f2443c3b6866889df1ad436b88d904723fc224bcc2d26c609a40a482fb0d8e0aa43d18d4f1f72382c7cf878d221e138c59090b91ecd11f69d9849708fa001a24bc00702f209a435a830d2766443c79f84e909d6423417a84bb0d422e9c335885688fb447c0bc4265928a429a117c22f04ca3b7a1fec27314690a863b18299916a25c2132c22f04c90a368d7800684cb09946d041b18cba001a0bcc0070cba05e48f781790362001c274830f1af61b34368911a83630a840bc8299051a001c79981b1013a4a7498b8763017106c60bc8d7b0e6a1ccc15082990362001c3b8805325163fbc23e429982f211442f982a1000e1fc404e90830ece35ec2c582990d9a1b448778a0515be05dc06c429982f235ec2c58767261e420c15087f1013a06c414c82230fce125c06c83fd0bb6199461143fd87fa088a24bc17707fb05bc0a7837a853306c4110800702f235ec2c5858f0af6420c15087f108a20a6429e8501188a1e940b691fd143d0a666bd873526161ccc2c5857b061e12cc7f784ae851b0ff4168428981ea11820bcc1b102f20dc42778179054206c40038f4705021e6c029836305be125c7a38289053203d4077841f051a1cfc0b68ae10a8214f428084a30bbe1df496a44ef82f206c41b8817905420b441fd81b106de1f0223ec0b91a6e4efc6749299008600dc277822282f30a840d880070fe24ecc04e847d081a05e436786d31e720a643cd8061051248f485380f5119511f69d982a10fe206c400384e90d9a1b4446c830f214e18b43498679044611cc032837512bd05e615082d10fe202749d981b1000e103436786d306ea05e411087e7006e324c04782e70b6a287c9d9800701aa05dc29084cd0bbe1df4853875e82f30dd4111875d0d2e1a343a78541143e17d406a80cf02f2375c23e8d4f0b21103605c93bf11b200dc1118757277a1a4a150c40d000e09d417e82a1086a420a150c1b1081a140c00382a106e20bdc46984e910f9234e7a3809d05ee0c3c14680f10e7e00dc9e392f500b202e446187fb1132257a150c1b1081a140c15083711e8d140e9e18006881b103415a908303620bd49d9840d05e2001c04e88d309d214f42a093b90172140c34b80432859234e20681b105ea0ad446986132765234e18789fa916f219c7da43bba8560eec46a440d916e013420643bb8bb20eea206c1b1116e0bd430981b1116e0bd410e82d9080e1034469902f02b615f42c7813712c21d7a46cc71121c922de16c81b105ea4ecc20988b691ab1b5c359942a916f0bd49d980071af6163c2bd876708a217cc17a88d521de05b445b48d585e20bd48db803f116f50bc50f4805843e12cc98544af9a8613ac021928b01710fd633c8840836306c42578805000e0fd457c828105321e6c04e8061116e0a2416f94730292251436a86cf0da62c6c85388cb851a) (ReplayFast.packedGroup 6 0x43bc11782230512056c97a422f81b201442f98767000e1b540a4810b0d5e050432e808b1e7e21dc7f290ef051a1bc43c182890a1a08bc9858b9b11823b7c78282911eaa1ea403081770df245a2117c5f30e5a44e43aa8d028117001c06c86d502921b4408580510ece19742f986eb03f621dc877808b044608bc02c80a4845f001c085814100a219740458223006e036436881fb06b9022e06c800700a217cc3b386d50292042c357865d0da207ec43b90ef0dd6022c16687ad15be0292045c0d900a2001c36a810b0d5e050436881fb0dd614841678413143e1adc985808b04c907ee375852103f50366003810b00a21d9c32e828d0be6036479f822f04460a2497a815b26764662144c0510ece0504003810b0d5e05a4140833c845f001c08580d91e7e05040288767051a17cc1fe83ff173608bc97a815b233233ec691827d001508be0038f3f051208ba1ffc0510ece19a21fec0070c8a036479f810b0d5e0504146816905021adc5cd40d9800e042c02887670cba17cc37580d904460ff4166809d00b21eb461b80a51a390ff6003822307e600dc0a0805102160d761ae82ce87e709bc281435d84461bac2098a1f00fe053c8c8816e81b3042c02886eb000e1abc0a087670cba0a343228de3049a09bc1ae82cd013a1eb42c78adf1fce03621aec1e3059e104c1ae866501c10d767718dd71de63ea47568e0b15123c8219eccf517350a360288007021613a414686e50a790a3600384e90282014408586af0a7a1f742a086eb1e7e0a045cd894f0e5a4ee434b856922b90a1e6138c6d18fa146c644422f8c2e3d620d8c15d0bbd05060a08051033f10d41ca41418362067c0a08051000e042c35787671e661b541fe81490f0608bc4a185fd050e48241068b24850f1d5c1b9820d137508be36a8a348363067c0a08051000e042c3578f330daa0ff40a481b112860dbc2fe9284833f001c117810b033e48240288f33050e083486d4287800e46bc0cfc19f00a217cc00387671e6648940d882870446014c2a2835d25ea0a0471d428780a2042c0a0819f1e66449411780070d5e199c985805324be4872117c141033e014408580070e5a1f241b891af045e083457c8b25163606347ac8ef314ba195c142828707fe15cc35e8e14845f1d5c90d4141800e13a41f980070216067c0a0822f0fba0cf414683f3800e13a41f943fd8daa09121f9c007021601440cf8141045e14f42a084ff00a616a432e8223094617cc3b38aa326ad0cf61068233867a2be2117c6af0cce4c2c37884ad0a0a041a0a0c051000e042c11784e906e61cb42f980070d5e14f49dc86e51e660fe43af8141108108be0cf800702161abc33386f10a0a0dc46e084ad020d067e953805080d306544f040518216001c357822f0dde19bc338862504663424034819f00a23cfc1f98281013a19741ba822300b200dc99d808f0b6a0a721f9c37104d32e745ca87bb170508be0cf805106e208bc0cf8051000e042c357809d04d21b4c36a87dd07fa016401b837504720fcc04789590ce216d48598a0c87fb042c117800704d209dc034819f00a21abc111866706ea1bb406a8a1e84d308bc04e810b058a01a40cf8051000e1abc0a483750cba103436884eb09d2250c14480370442471c2da84b10ce210aa117c069033e0144003810b0d5e197411786d30daa09a411083fd277214f4374842b847245721fec051033e01a4003865d045e1b54134803704421b4c1ba81e302161abc0b490a707fa16d43af8719108242cc33884b087fb00dc13d873d0d5e023c35b87af00961ba46eb84da84d3088c91780e0845f001c0cf80510cba0dac1ba80690e7a078c085814911b20994110803707fa13a413491e1045e02e4317864d17ba489c2368e2509360bac5df43fd800e042c028806904ca00dc110819f11b20dd413d873d03c605a41fe84eb1fe219c437493d3085616d4506442b811e012c26d8c670a4631b21fed1e111e24692132c8ab01c213a48f04069833e01441b8810b00d2001c13a86b880d301441fe80070216099435786ef05ee33a4379867100d10ff6003826527850fce11c86b684cb014417a819f05e2042c15b827b000e099410d837507e610ac27584e309de240c22a85110b1a0ff222ad2db03222ffa215c6af23c233a432686ed282623bc28843fd8302287a132c0070d5e199c6f186ed09c613a4288858d0302184a0cfc051000e042c35793b3033e0ff41328d0904661bcc377850d0c4a19bc04e836f00a619742a2822300b200dc04785a905390ff60cf800704ca3d1c19ecf3f050109a68f091450a8109969d98051033e0dbc9d9843d07f61f020dac65d0445067e028821b021601449d982f5000e0bdc3798f470d5e1bbc3388ce900d2510c61686251a1210d41b180530a8a0e2c4fd93f925fe0c642fc833d01e23e7a034c4c509d21442028c007235e099403480510856042c0038269041a067c01b885e833f001c64a8007164a067c0da8b1513ce14b41facfb51b9212347d4419f8d5e16d447894450ce2067a134c4550465099603480510856001c32e8681005601643f24069800e46bc034419f84ca1d7c4a2884080d309a4028820d033e001c085842b00d2041c1fa86d50a7a1b4c357826f05022be4374837322de008435b43f5806e13a469b83730119067e215805104d2)))) (q (q (ReplayFast.packedGroup 6 0xd7e76c8e6686bb035429091f286b731243db8c46800b00147b143598f6a00121a2c3d907be2a92119c3c704650cf62d5875e861710448bf4301a27a517217cc59709050b2e9158d8683bf2a6c0ef42c980be40c202dc05b011d0aee01a8cb485430ad417e4291817246dc04e8583205d0a3676b82d485031ba44f7426587a651b202dc05b00be40d211fc23f0042257a11fc95f04c6005402c849c84731c347f3423387be0f7453f422f8eca0e4a10cca0907b227e20efc1df19a62fd20efcbe503bd0836242880c83bf362454e41a9832227ca0d3c18b0322265a0bec18b0322269a0b9c5e5286905362d287428283056c3b9840b13da05f4285817e825321d491840e1821250d206cc5bd0f21024e50d899c81174634302405180ea01e4516404d962e26fa009c9c11631001e0098005800a001c028804d056226dc0288203009901460268051000a0d14045820d01b2024c07093b281170364026800500a20d141638093011603864d9836d13664cec64981a881b30134028800501c2018c66380d9068a001c10691af017a1a02070c04d000a01441a282c701b2022c0708731009a001402883450616075400391af01b21a0405e8cb70c8a1a742da83590eae4a448ce40e1800e01448d7804d000a0b1c06c806326823a7430c8625017a11ac34040d9809a00140288093885a10f2030c019007e4faa028c0d900a201340028063119a01849d98767076a0382030c04d00a2001403188cd06c6078433a86770c4a014c2a285f50bf602740038f330126281409485410a1e504c21e80610c1e156c3fd4129a00a16a44f2870c81c31f6426140db91720fd206cc04d00a20014031836b03c2189400380d913f6233206cc37106d61f648f7806303c2188c78b841702ee3cfc8ac90de81271abc8844051809a0824002804d05960b1c028808b000a013415e81fd013a0b2c10582c727de01440e98063000e08e44ac8d43111a12d4049814911b2250c0a08ff10d9631b2049c6d3045d014602680510009022e84193b280a30b1c21e4005809a01440028205011626dc0034005809a0144045800701b2024c0028673041a04a40a6866281b30134028805d0116024c1648ccc8127013410480518116001c06c89b7000e022c02880d9009a156404982651ce62e9c1fc86908127022c0038f3f00a21dc406d82bb1e8d0146045804d000e024c06c82ff01c2449c1348051029b3cfc06d40e1a2721fac10640d9809a080c08340938116001c1b889b7020d022e003809304ea022c0b9804c8117024c04582f305ea03840268219241616dc00380d909d613a4258857f0b0a053206cc36501b1038604982f50116001c8d780e1047e069c27584e9096a0a020d3c0930116001c17a91af01c208fc179804d055e0acc1dd80d90a2e0d9443440e1800e024c17a91af05e60134157808b01c20dcc1b380d909d2145c43440e181260bd4179804d0116001c3d180e109d613a425a8dc906e638ba070c00706ce03666748d3703bd024e045800701c246bc04981a70d2202f40268007276608cc3288eeb0d9e0364150424386b20d6a0d3c42101c2024c045804d000e090c132805d235e45bc0d3814d0fc6348a0d3cd551a4a07cc6704093809a022c0708107051a0174003803722de4adc049836d034e077c33a875f0e32350c2588ae109d204f42e9942a851b01741648ecc82830a445ee848d028109968d780bc81c30134104810681170a340038645009a19b4188808b05661dc40708301045f1b3c35b40e1809a022c159866d051a001c1798771062223647f88d3706ce3a72045c007051a01343368311011608bc13280e100ba3a0c164c36d22dd09963b884e9077650ac3678264845f19b418886450d3a16d4357868718de036416485570472429c74c91688117001c146804d0cda0c44322869d06ce069c74e8e83004208bc66a9161011508be0268007051a19b418883671d3a0084274822f1a6d0aee070876309d20eea148c1791b690a36105804c851313a42a0428189a2145c45c8c6c84cb2104a0942338be60134953876706be08cc228830b23de35ec34882bb0af602f402e930084671d9c953804d000e1abc16480d922721eb40d586910e6e3b5405e422f8d9e1b4c33686b70ab1083629c8d7a835301742dc8b6e82f336a41278d9082833aac0bc8f56821736446c183291b7d00be017845281b319cc37584a480d351dc62b40518d5e19cc9af8f070c5901360348141000e46bc02682bb0d22166c106404d800e01a48d7814100a2042c02683ff041a03641198c9505da2c9476f8e891eb23d6c295852d09162c6c2758f5681b3001c028876702161abc37586e70a4233d2045c8071a85013613a804d05f101a60a0810b000e01a413a86b9000e042c028814100d2036413a87670be61abc045821f006e12bc17e82b70f5a15ec2c785810b1612c43c191b70c9a43bc56f816d285e023a045c007021601440a0806901b209d40b587670d5e12bc17e827b0dd61b9c02682b70f5a15ec2c58737100a12e43c1864d035247841d084ef267a022c56840d984ea13a429e86eb05f9022e25a83e1189a31c43de8c6c80d301440a080070216022c33386e50dce3cfc0348281278e06d2034cb9b17062e541ba806881170a3402887670be6001c32e80d90daa05240458f3f10ee) (q (ReplayFast.packedGroup 6 0x26c44da89ad135e0c147c842cb8b56305422183f684fb0dc41b9815b0ff617d4805937d103604dc8b088c50eba2fe20e1c0e90ff6042405980af02b63ccc05b8cb30bea012c0e18053070a0dbc17b89fd02360c64165843d077e0fec13e830f0d9e09dc1a28c9d05e630ac1ac85a51816310493a830510a618448eb80ef06ab3a1c1988f50861f046c05980af0f121e14852855b0ed643a410b821523ca1504187870d093a483c6eb800d148a01dc636427d809603a465980b70ff63ccc0e18053070a0dbc4fe83190596046c13e8193068b14341a2427d809603a405b87fb1e66070c029836f05ee27f4165843d01960fec057827d032611ba1a2c0b3015e056c2fa86cf04ee30ac179c77d21564d5c386849d241e133213ec7890f0a42942ad876b049643a410b81fd042a479436585411e763dcc13e8f00859703a405980af086e3f9c165877b21561c32165c7fb086e05fc1c9805302360bdc059804b13f60d7431490e8838703a4659837d059603a479987fb196617d4025917f12aa46b48f38131026605440a78319086e10d41fd85071c9e070c11e88c516490b2e0748cb306fa17dc074815b1e661fec05b8cb30bea012c8bf895523ce04c40998151029e0c6421b843507f6141c72781c3018e429411e90e923ca2314369877d0d9615045d3871f015235c437d859083871e0c61585d508aa2e9a087c5e30bc231ea074c0e90096070c179836706e21f4c3e780b7021e0b2c2a685ab0e3230542b1925f1a4210ac3c442cb86aa3d2c57389a514b62a9454a8adb068a01d439482cb11bd043e17980b70f9e1f4c1b381c301d2012c08785ab0e3230542b1925f0f12110c215cbe3008e0fde23183e98d9e3fbc8539380821f063406f83e9030a1d940ac92d30bda28c451e810f13e204b43948305068e213c42988510bd21d04405890d146e12f49d483f70f310fa60c28a4885e7070c074804b07d2014c1b18385016e27f4179842b15da2ae44d48ae51552125c91c442b81be2b8c24d8f530eca064c4d085e309850bce6ae818d18820e2c179855687d303a405b83e9085627f488288890fa216bc9ed828f08be1a8c4c9918f1bb910ae1f48ae3038602dc1f480e9093610846ae812315a50fa605b80e907d227f488288890fa216bc9ed828f255a117c2298185146628fc51580790cfa29da1f4c0e9038602dc0c684a505e7061428641c381d2070c3e982f325450d5627e899a85e7070c1fc80e90f8e4a9c1b8913100960c643e980af25a21b3c1258395086a037c179928114010bce0c689bb0a1e277c18441c3a54e012c1ca83f901d20df454891e301be49c41c58ae31aba233c0c292ea81d302bc0258365063246b41b98421038603a421a843b05e626e405b84ef07d210ac1c58a81060a3e3c5718f47017e0d545538e0488570e2c182818d0936226c2798f8e81d3070c05991ad06e6012c21080b701d20fa61f48a9517b62f248e088a687d310ac1f48123179503a61b9836f06ca46b427783190a7215640a78c9d07160c1457188cf01c603a46d94559871605bc25c926d193a0c142ac835915c6233c0748e87065e390a2accae30aaf248c640453986e60dbc1b291ad09de14e4084811f0716155c2ac8569831a126a2accb4b031a2b7229cc31902de12e4382838b0a72155e0c68ae88a7316740c6849b257223cc4e5915715d513be9cc8c408973457c85b8e24838702cc057804b235a0dcc3e392a724364b4427784b90386145ea288bd883874a9c1b7921b24da0e5421a83730f8e0d948988319235a38c41ac81c307160c1428b8a5b15ee02fc59345179c6a143c1978e8683870d940e1838a89731b3c36987670be605b408b8151023e052c385871f0c46152437d8763005212e42c841c386de486c9368395086a1f1c9538365226246b47188359031a297454182e3038513be8d6804b15164a9c02580b306de486c9368395086a1f1c1b29131235a4e645868be916f2143c00381c3838613ba27ec1931569130e2ce89ab13422664926852b120d12960c284fc87d7047c22e83ea88a7061452543eba422405a18cc3eb10aa0c620ecc1d91c9e019c0bd84530eb243321f4c18d15310a2e1938b68847b2d4497b404b8eda0584252851704760e9c133804a847748941f68437083e43140e6d06d1c35012e21e8a850eda145c0b083a513f643cc37e83a7047a129491284c30702093421087d1222202dc08093451fbe02cc19d8365259a0d441a6823b05ce1c742ad804b0c5a196439c847b01ba1bcc29e8591051614e40e6881d1042218443683b91a9a33f42b883e88a73340467c80ed1979145e0b0876d25bd143e1718b948a1b11bc522450b88e611dc29d44fd948e26944538a3089df38cc73441db83b60764311903a89b7048c58e44d19d520ca47bd44c382c21db41b1911125ba41b496f44b988f21bc2257d317224d12ae5b58bde894b1db4922449b95d6125e3db8ae88917034c245430f8c4a18a4377830e891711e491144838a4a314a106c3fb041911f632e810288ab23145fc83110d36186c87444538bea393ca2792e4885b1cbc8ba442b8bee08aa206d39f18f104f6104813c87ff00f45e143fd82d2239a0d8c54b03610fd612684aa87c318c463f43bb857a22fa008c1ff00210ed627587ae87431da43814393886e220a054c5850151) (ReplayFast.packedGroup 6 0x1edc2ce92b911e6272c8ab88f50d1211242a8802522221fec559402580421edc2ce92b911e6272c8ab911112aa2ada010c11f003616743db92b911ea1a240848bcd11e6272c8ab8725022e047456e849523ce48fc40483e3234630ca00dc01b273a05ca00dc1730376043c2218be70036064c48f401ba15e043c54281690a42006c3148027088a0094312861f0042012c0a4858d1e3606fc9df86ef140a066421d84c282e706ec087844317ce2a140b48173215e09144c5892512d2256c5d8896e82e706ec0b9893b16ea25ba0b9c1bb225205a40878acf02e640fa0ddc1910375091608784430b4e462c8a741bb821e110c5f3892a82d344a43da8169142a043a0b9c9fd021d05a648c86290c56009c14c8987009605243db8991254e48941fc8245129e25ac4b283211e29043e08781730bee05a42d489190a4206ec4b988a7030a25b448f853124cd06ee0c5810f82d22a1408785d30b52246400d8027004a008449f8935127224cc4a091a70b3224344588539085505ce0b4810f0ab205a44ec810f0ae505a600d861f009605a402981ba82d314842d485d3021e00840138a85004a006c0258f1b02e605a45b2852f0a3245440a489190332165c5ba893f127224ec4978937105a24c20b4c10f0ba605cc2578169021e16a40108027150a009400d804b0a4205242f884470c56151c1d5840d0ef61dfc2ef816d00a60c7c25c8b7508550eae02991ae82e7006c01285aa821f0eac05b83ab0096174c087897113c6012c542850f22fe0f7417f410f8756012c4b8810f02e6452c4f141738ba60eac0b9804b21562a1400d8629004e0094010877b21d22d848bf933307bb0da420b417382b6009c287900a821f0eac025810f0a1e113a087c3ab129e012c087815b02de04242e9891922a6065c09989891306262c0b98978821f42ac3b08a850ba616a448c897512e6259c4b7896d0e460f742ce810f258d113e8a985a48757006c01280b9215614841d591510a621dec30443ab930e174c2908021004e2a14012801b1e3604fc0ad85a9123218a422286250756113c3778a050a0e166c2f4c43722fd141e28384c28757174c0108027150a009400d8f1b0b5224643ea819712ce1694287813f0756253c2f1c2fd13fd174e3b385210be2151c22385df215e178c2e9801b004215cc4ec94208bc724649b391ba8ba724644b145a98f6a16a44bd8a85016e25ac09f85d306b20ec44ae45d39aa614822d5c04b017116a626785a90f6a14844c38985263625dc225861f0c4a246434c898f0f6a110c00d80212296023c49580771bba24b484d819112e116a63da89190c52187c2fb8299131e012c3db86d716fa26422d2d061123d167e1308e968b3724ac0c9898682d3148422284e9140a0ae40b4459785ea12ba2acc559126910be21783588ae7062c2acc1971275155e21883588a1f006c013835d23cd0f4e60d8c17089630621e7c3cf14fa2dfc1e98b76879f143c1e78e4c8a1f2aec1e88aac878b0f141e18a8689eb0d5c20b413f827e05242b94343860a0eb4384916d06861fa20a4c55909ea143c09f81491966165c59f819313b625545ad855716ce505c5a545979e66156227ac4f5168e143c59c813f031a064c53193ad138913d627a813e87531dcc0b085f313aa0ea42048d8089e74844279458f8ece1f0c403458d82b6113c29089f48a1f04fc0c989d70b1a2d1c2878b5b027e05244aa8365265606345328a6722ae243448888b11176163c536932906de29ac0a48aef22920dcc53a458f827e05242f1852b0bfe16745c38a748b1b065c09f450f827e143c2b9c197168d14e639191328a1f14e42878cb314e5143e09f81930a1e04fc0c68a7323b6275a287cb4307161ca409f85950bc205241ec83bd0a4a05248ab890d116204fc0c681930a1e29bc4e8813322da0dcc5ab450f827e17842ca872902920f641de852b032606348ab890d1162143c2b9858d201e25245398b7313ad16360a489cd166a45b41b98b4c8ae7052453689cf026645b41b98b528ae330ac3ff8e308ab34e5c09f450f8a1e2d8c2abc55706e6275a2abc193027d14e60c6813e8a1f04fc28787fb272d143e084813f02922cdc2969014827f04fc5ae450d8dd2461a27ec48506ba05fa279c0b5013108be1ef822f140d13be40f84e7237d130e9fb84c31da6096474244c384aa09847a244bd8a463132252c3a70696437a24dc7771bbe2bc46cb449787660ebc57d4463826a048222fc2591bd511565308198885b029c8b990270bbd10ae498802884e709cc08143f7a0fa439418d43eba1c622221d0c5d50b9e2fe48b04393a2c227da1bec50f16490d565428494868b0d9c81b42cb8d960b2a187c14303c601d49c142f382c20e9a165d2c518d909f6059931084970fac46e41c3a196092a074c5b50859012e0e1837101d232cc3e780af01660dcc17382f30f1209d421e83fb03b2032c02586d30f060c641d0847d0fa602dc1659473000a0bdc13e854d0b5630545c783f685ef2bfc5e2835485e70dcc0ad87fb0e321d643a5871720164df4106849d093e4edc9b880a88597070c02580e919660c641d087cf016602bc05b87890da61b3c13a82cb06e232cc3e7843d07f607643c1878908fa0c641b982e702b61fec805937d1a8609f409b8b1b214e458424e93b708ee27242da93b90326))) (q (ReplayFast.packedGroup 6 0x92e067858681c309140e28add01521e2c21080e1077e251c1e68161071605bc084836d02c21ed4574929724c2506c384813f060623d41d98336838b493c5f3811f049613bc9dd40e18f9a1ed4574941b11e6272c8d389eb156e16fc0709110815302a40e287cd05c3065c57141c58842071414c80a915060f443da8ae90e460b840b0911111ba042456e8fe928690b8654183d1156e0f74170836914b90716054878b0842107454187b5038a0a760b091110eda0e9c9308f3f20da400a0e2c38b08420a643948ab7285248b41d6940281531e2c21085f502b645fc8f3829d082e44443b6811d022e02a404e8029015a1f543a9874d20064e1479f937b21bd02b68f3811d013a045c01480630c524f1c4aa813102b617d493385b30f9a0de40e290bf0b22137405686ff21bd07169bd90df1e7e400c86880c70ca60714111429da80210843c591e722fe17d409985650ff6499c2d9811d022e0274a218629005201941b4835705fe0bb414e8d391a460eb45bd86db186915961b687d48a9b147c061856d0e9105960b2802889b728ac6268187159912fe00584bf04a2093c66f44bf9a46095466c4455a8f602840cc435f9dde37147ce8fa117c23e8a142c4b5233e168210bc20f042e08540fe824d06de014c1c283630ff2412c2a69355051a10dc1af8285097e0e2c18280de850b3d247bd8f7d1b7e3b9c7c0802f050a510443c435f86de014c1c2828d086e12fc1d8824d26aa037a146c24d276107663bf816d03b23f8402991af0517389412241d98096410488b90410f8e189c311816d02ba10ec21b80b509d2166c14584eb09d205b40ad815f0bb610ec02581490dfa1f1c3e787d10aca3c1c0299391235e2d444a18bdd03b20df41748c4283b31f440ad81610876012c0a481d906320d941a68e7f180d0a2e14586ed051a018c168428b91020a2a0ecc43b0fa20762145c0cd059d076602581490cca0a2c0ec835f0f8e1dec21b8b0503762b6452883df05e62bea1afc6650096052463c81a914f507660ec866506be11543bf911e88ab07640258455000a1e0c191833123023d4222ac1d900961dec22a832f0662392469f8d3d0ce511563e787b508423494691910f217e138c26d8b2886bf012c0a48cd706be10f43bf877b08aa348c7b08335065639147a4816d074e43bc88b905888ab09541988f1086bf012c0a48437000a0954789832306623c0c78886fd28290a2e0ec804b02921f3c0028255087a0d141b98d7506ce0fdc78183231586064c4d641d988aa19943e7837319b2336c744804b029226ec21e834519660fec06587fb1aea0fdc0ec86731ce23a1c1af877d044e0a2c74a44558cca336466d804b08aa1d9c33986651c463ccc90d87c707f23a240b7815d2242433c33ac3251d0d11563328ba71d2e1dfc3bd84550cca3a5466c8cdb009619cc71187fb1fc2350c746854f031a296222ac6651d2e1dec3bf866519b2336c025867308aa2bfa339c03f02da43bc8db4051936201e4505404d80a20132334c6730cd23dd2339c25104be3cf2338c76d0096501c930466984b23c32332c04b2109002684980088cc70d647e546599f6e3ab412e8f5889e71aec2a8401b803613ca25fc01b097d092e00d824a84fb006c13e43a180360e8232bc01b14ad18b600d93028727006c1c943e980360fa2066c01b019918ae00d934a8c53006c404420d8036083214ec01b0539026600d8098893f006c24f449d803612720c1c01b0305189600d93428c3f006c3b146178036483a308c01b214d11ae00d846a8c1f006c38645ff803646e20b1c01b02c517e600d93ce8bdb006c99645d380361dd22e1c01b281116ae00d917a8b53006c94c4139803604e22d2c01b0d25167600d87d68b37006c8f8459780361b822c6c01b22c1161e00d88988b03006c88d45738036405a2b8c01b1fe1156600d8fee8aa3006c3164029803600a22a3c7b5218a0d6e1ad8c408a7314e476582551e7914e613082591cf9015e29c8eaf00ae3d6a29cc53904b609847ba45399d96097c748452184a2362a287c04b2561141e12c8f0889733ad4768825f1d2911565818e8887b7012c22a8148846708cc1ed8ac8895f16042c390ee892b02c405a8238889f34a48b28cd08473006c11c400f960e003a224c0df0762301a223cce519ce177a222c4450a3e149463e4445991214ac63b44438e5a1cc420b442b816e04fa1eec7b9075a20ac8d34279a55218120ccc279033204fa1c4c35907110eae7628ec70efe3b220b9c71702e50c864fe8320848b43645ec82450fa20a621c8c0af027d0a6614c839113e5091614c89f3048a0e460c88bbe848b0a641228a9721b22f6450a8321803644142be88890096056c4fd902f20160fec8508531276d0a661228133152d0916122818b177d091654990d9235a2f620d4d0d917b206a454b8d0b152506a686c8bd90b862efc68581a8837f37f409f41bb803627ea0b9c77d21de1b5a0b4c76d1dc9055e854894d20b1043e5d28fc4804f0d647d34025a2ae242c42c83d9009605241d88305004a0e340ab82271c3100961d88390804300945f3802500421edc2ce92b911e6272c8ab88fd117623d4344833b009644443fd816f06322acc0af815d0aa23e4c1b78519004e02d42958ab0804f006c2ed8ab3036e12e49e78571155e1dfc27640258042) (q (ReplayFast.packedGroup 6 0x9405b91ad0fa602e422940cfa7f2472205cc0b7030a02dc0708129139644142c9857511121f448d685ef149a0374391889d207a224405c8a33021a4fe40ac8a128173222428c91050af215d43e891ad009617bc267844b07d6472406784d5142605bc2e383df007e1e6405c91d1202104a644988890a3246b42de85e5030a28cc298919b1471038605b888501c217042f28185021b02dc8828593111246b45268a330a6228e48a387cb137a0d8c1c540e1912e44142c988890fa246b40c280dd81ba1c143c490cd02de13a4084922914650376897855514660424a3c816e819f39bc56390cc816f222428c91050b261f4430389fd235a1f4c1228321134e2bac5748add159a17ac3918709021a01dc233812b07160d8c3518744804f0534431889e804b00940258149016e0d640138c4107620912013c0250096009c06e80cf0eda058484690df05e60fb48369110816f00940138c7d0842048c64e8345016e03760138c7d004a10843da87cf1431033e9cf8225218902de62080250157012c0a482450762001a013c245004a012c0a480ab18820ec41ac80b703760e545718c9f07be056401387cf193a08bc05f843b1ea902fe129824f1f46197475440b7804a09140258149015631041d88437000d02ae012876d016e02ac05f8439218a1e0c0e69110817f00941aa8ae301560fbc5ca80bf0096052416f80b7244a327c3b68161019e437c9bd913b19121bcc06e8e02819f0fbc3b6850f0c42189c11d862a815700949128c9f06aa2b8c05b838b07ca04b4394876d02c20e94179830326f644ec64480ab01820904067834707ca04b44298851101624340ba85c9087a1ed446340cf804a012c0a482f509be199491b8df0816f00941aa8365250902ae5718b95017e327c1f38e1719110096055813f016e0a745718025193e033c0a08c40819f033c62c83ad0489033e14e80ab027e0d640128c9f18b22b8c5cc815b0ece17cc07091e716fa212c6b091990c3d02be36983e8804b31645cc878b015604fc62c80cf02e2056c8bf813101c209140128359075a02bc62091110806492c84681171239033e14e8ae28193103c81940ab98b20a94064923b0155032614e8ae30bea0e2c055824d18b2091416e8c41060a0cdca11813122fe479c010812901920ad406793b30b0e0bac3a385b9010e05541ba81b7267648dc7438235063641f48ad43379732316216ec29d15c602ac62c840722fe2e6205dc3b3048902ae62c82a50176091442280aa8177091414e8ae318b22e5462083c3049a0b7405d80ab193a45ac1ee8c9e853b062c62c40ab8176327462c824d05ba2e541d9838b0e4a0f2414e8c41044e0c1450b838d15c6216c42891071b0e049c52280ab12aa324417e87091e0641f4788429d98b22e541c583c90176327412682dd07660d642198873116245b4648829d15c625541bd429d871631641d983590176327412682dd172a0f242198873116245b4648854510e221343928171025a0a741a38c9f06060ea205dcc59049a0ecc05d8337053a327c2f991390f8610542ab82e51ac24fe214ecae3071631643c5841d07960a7462040bb972a31641d38c9f07a20cdc05d43a7a2722db41df80ba854b062c57140bb98b2093416e8b9502e20ecc1c583a7148a03848bf91e70176114462084170886089c182838d10ba20dc15286d91af5114662c817101c217d43b690c522220d646b08672874f064462c433798b20db45cc42e5a11a431432691e108a24722012cae3004a056c62c80e105ca50045af908d22224314176d06d1e7e437a172c02523ce45fc64f82e505da105a172cc4122fe0efc62c923b24fe0f741b68c9c825331048bf91e718b2093441d8129071648ec5ca82dd0bc504a6620917f077e316464f80f7a2ae04a44894025993e03dc1728a4523b6009462042e581ee48e41aa8c4085c3177c84e84cc81b31f343e78021031a3162010c0ad0f9e00843fd80e101b2316401080ad23ce02ec3da811d022e047c1ae862918ae314c29287c318c251bc27c40d98f9a02b6010917f077e479c07087b50bd2317c4aa80ad0266315ca00923b22d616643848c1f17061f5463087650ff6499c3918a070212047408b8519121618a43448c5301b21552056c0e1004217a462f838b0e4a45fc1df87b512aa04cc62b92590e1223cc4e580ad1a161fec63081090f2616fc8ec40ad804204cc07085e918be0e2c392895518ae1ed492c88fd117604c462c8b4b1f26042492e936c8043038456280210fa22b8a04cc0b5013100860708ac50f8e1f3c5758ae906ca0e2c86c80210e0a1c2405640e18f6a02a468587c301c245fc098942321fe25541df841103520e2c0cb8c91172a32746208599068503860548d0b05c102b69278adc815302a4575842123ce1ed44aa813319321fec08e8117013a0d742c3806501c20b941d68c49108a02b40cb8c9e85cb1fec08b91e70262047430b8c8d016e321428f835d173a0b9404e858700c604248bf8421066e0bfc1ba8ca324d20da452143378de617d46918f5f1dbe3d6414a853d0a763c142d988d70a1213d2070c7fb023a479c08b835d173a0b94099917f084204fc15083b323ce04c42fa87fb1a46047408b809d0c2e0d742c38fff0de62e74031879a81530384054833705c1038605480e1066f479c176c7fb0192) (ReplayFast.packedGroup 6 0xd8627f85ca86a7191c34f42c992be0164164430986f20dec0a7822285db0f541f18c2083b70d340ed42d58bfa00920bdc17b05a90b861a98376858f1cdc1b042998be6116c37582e084530d7424e42278452089c96d42298a560092113c0250906230c62842178b02480a0e2c0250a3a31420d4d25b1582063462a4197804a064c023417b86a60b4a093c6bb029904360ca804681ef059c203926081a3085c02540cb8c221c3a056c6790aa101e65f884ec80df0d646b0404780de269c0238a4d0ece01e43e290fd0f0a02ae274860880f3011c526806f134e3ccc1268a2080e301c403789a7008e293479980bb144101c603789a7009628840238a4d032e10ac87e802480df011c52681a900de0e2c0c58a210096489495387c7142627841138a171496221c055406f808e29341fc818b1441011e0658a21008e062c4d34047819628840ad8047142602b401288450ff60e2c2e18729080e2784443876d14961ee403790c9145601c451c84fb22161e5a038d447251d01be0658a21008e284c0568025108a0e2c4438a4b0f721db43fd85c3080e27841e68729007e17d4519829101860e4451c849d2492034451582450b5244fc51f4047815a01bc51980cb14420e043c587fb0212170c0388417008e179403c8a4b286a091203cc887004901c601287fb007e04240378a330196288491d838b00f20e4424e835d023628fc12285e5286a01c203cc0250ff600fc03780cb14420f1c0ad84df02f615f48aa87b501ed01c64438a4a80df0e040658a211252249c05680250ff6432421585c3007e02c4515823f075e0bac24e83d105423c146da8229044e01bc03c807113c20d7416382cd01f2040418487e11ebd02b605680cb8f16012c05b85f7021a284c14c8a4b08de07141c5915707b2242c486885910a209141d886f7089a0c141c68127134e089c0658fe6838b32cc0e289a685331f3c055c0ab142504363c58355021a269a0e2c78b03162884086c18d016d01960328028808f1e2c0548a3f021a1e2c0548025016e011c5108a4b05320714422923b27fe284c81c83bf07b907163c580b7015205f4510410d8f1602a4937878b015232cc056c197144102a605480b7235a04fc056810d2656476c88890d9021207141b2838a838b06345748b4b15b9043605480b7021a063e0c68020821b02a41b280a9016e46b409f80ad07ee0e2c86c91ad00960dbc3328e310212047c00383b1188e2d2c61d40d98e3e152428f40ad86e602a6056813f0152043460f81610eda03643ea81230a4a35843c28d6521dd0366054810d183e02b406c82ec821b02b409f8025015231840c68ac50042056c8be91e712aa031429283bf18ae317c09185950bc21c8c21583bd054203d400240ad8152499c44380ad0bee452c3da8a230a6a31342d9928f18a611a462f81c518ae166428c82990e12171427b8b1106d20e2a054c10d0a8602a40c780248a87452c0038525818a04fc0128525032e048e628812318bd149686c842b07660ec42928c1e84970ecc1d88c1e818b0bb401290d9027e0db41c5824d183e0c1412583f701890bb6012908d218a0bb4126c197004904fe09f824d0aae3182126c7b5004a012c1b98359049a43641d8854706b6058484680c70c9a4f9c38f80b10dfa19c2126c04b265643641d8835a827f00943dd87b5027e0934292d08d218a0bb629292bf02c22d7c17687fa8a4b500495f424d804a04fc3dd8c1f27660d641b6824b07622efa125c391257e056c8be91e70ff6092c20b413f804a1edc1b9813f196615a209fc35906e6012c3da802521b20ec4623854702c24234888906d1c364982023c7cd008d02be057813e819f093406742e5849a0b92142c24d0509147e12686728a1309349844503849a42b227cc24d0b6105a61268168852309341484173849a05ca216c24d085913d6982813e84fb09f409f44e58c5a04fa139c273027d012e025813e89bf09348e8440d849a1032150c24d054113661268d3689ab0934281413b849a04ea1f8c3f1027d116e30f813e88a7514c09f44518fb604fa221c24d237910e6126939e88670934674441d849a422220ac24d20fd100e126935287d709348fa43e9849a48821f3c24d28610f961268a6087bf093442443d1849a20ea1e5c24d28490f0e126901c839f09340e743a9849a4d321d3c24d0b410c36126830c874b09348f04393849a2ff21a3c24d21410d1612686b8866f09349744321849a45ca181c24d20510bf612690e685f7093488b42f9849a4352178c24d25250b7e126907485bb093461442a5849a427a14ec24d244d09de12691a484eb093422d4271849a4172137c24d213109ae126902684cf156409f42498d9e04fa123c24d1fc508ee13b813e846f09ac09f422f84e204fa112c275027d0736137813e816702cc09f41b984ce04fa0dbc24d037105d612682fa82b3093417e414d849a09220a4c24d048d0516369813e828309347ff412d85e204fa094c237027d04360c580212295037636a813e815b02b456240af8ed21df40574047a36a169c2b18719182a497c06e87830f12011c3b584e524260fa422d40e1872604fa06ecbe30e3a453a056c0ad0abd02e628d844b0bca150c17c90131116223c26c8847028a48a205bc0250fa2181c8d680b70172061451540b9804a02dc4fe91ad1146))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca057c789015e1e0a065c7130e36032c23d8550847f180c2f787fb0c12455411f842b016213a42ba80cf0a121e2415285668b93172475e83271d35172619883231f190cae1958d911b3a0c9c6c7432b8656370c1988dbe86570c8c1958dd082af400c0ab45a1a632177a265cd0b01510bd654685a1177105fe09682f50bea2d3c0bf8291148216cc2ec85c882ff04b4058817f056a127217ac12d05ea287c08b84cb0132122c03f85670c5a14fc32cc0f1067d18b604c807f016216dc7fa821d26c1132e17a812d143e29042d984cb0b920adc37583690c5911be32c846f04be096c76244bd897a314a33dc7d50f0519de3e28b7c80f73ba450f4013802601ec03a8a2e819b033428a467388124b2a306c04109bd14e629c860d04b209847404401880229a2338d067069629a216cc34b069a0b6219bc76d066d159e459856704c209546d7407b802601ec0234427884e0d62316c5b903be058438042178482085a312c5c303bd183640085388bb74314284457988760562264c4c90c1213a45be453b9f7e219c7d644c98c12135c2ed84c90542181c8aa853b0af215ec3d345db89ae056437590e289af4b4421ec24f09d22222028c43d00a112967ab8db51eb6219c76f443da8c62c2a1cad16b143d0d6e02c80288693181450f4347870e0f4a188c5d50a92151432a871f0ea61e1213accf119e6177a127c275049e10ec32e804b068e0c442ba85d722aa15a40b78007001600fc12a84df194a038c65d4347809619742e785d10ad2176a188c24f00960c4401f80190876407c188804b0a3e1db43b4877d007e290426b816d213a093c21d8007086a0e54025865d27ce0d24327824f086a170c13a8347131a05448f2422b86b60ec4115434980960e141b8905907620d6c6154311809600641278435087619741ca911106920c4484d838506e2001c83383b106b638c2188c24f086a0e5405b824f08760d240258433062205bc26c8573008644443fd843c86231d5c188443d84ea0d1c8f285b713190d1e12782750876001c0258433221e136432e82cb05120d1c79d82551d910d1e21d8007086a0e54025834707622c0424d86f506ce08aa1a3c35b06e6037a13ac24f0096086c01b84d9094a15cc9ef424f8cba012c127816d068e053c306843d1aea335c25f909d27ce193426c91a9094a09d4029461f85aa250a30bc51f0eda1122306c24f02da18340254347849e05b402583470c1b15a42f4c65d03b10d1e2f48347070a093c0b6865d009610f40038d750a42335c25f909d08664f9c3228bdd160223140fb81f5212a038c6f645e98bd2093a1a3c24f068e17a63e8803f0096006480f4347849e00fc32e804b05f2076432e824f007e012c17c84bf1482335c7f280a318f2001c1d8834706e642fc3b3835a868f012c127803f05f2197425f8cd71482028c85f824f009600640b6900b0cba00fc17c8007097e335c84e8449068e15f499f93e68a43151c12d8520849f093c2f1d111221d0f96678825b1a81093e127865d0ff6012c25f8cd70efa4c8c021911107ca012c32681d9000e11241b9856105f61c7a127c65d03b20d220a3c24f0bd2178c0a385218a423632127c60d049e051c986424fa756093c6d4460d9c4e051c6c845e984b6095448b45e39c46094471045e18892001a2edc5f10ba217342f7844515c2354422382551a2501e648d80788b9742749f3850f8ef643ba0ecc43b0096172c66b84bf0096143c0ec816e8b9710ec0cc45c9813a02c495a45b38a7a16ca24ac4b3043e12c20bfc17f092a137a2e3c519088a402416545c58fa21f1c054898c81a711e406985108b833b0c1308fda8b7f2c4c0c68a548b7b0cdc2ef452b8b0615fc2a5852a80d715e42be806a8b7316a441e445f9bea1e3c130845e8b67111419fc33f0b6609641308e7a8b673cdc12a8ec48acf362c12c8d9a88bf117c6fa450f8ef6147a0bac7d1142a0f94025843500a602dc264856702e902de2fb80b6899350143d843e58fa245542bd8579087a1824303804b0bee14ec1f28199016e486c6bd864d07490f9602583e50a1e0b0c16084c88a733d047e382551d9d0f962b683e4804714e430640198046006452045b1a8e23d5205fc0bf04b639da2d4c5a904b2095475d45a99cee098479743db80960bf41ed416982d21e122d0c8a71781166606b804a884310844a988a48b2b01644af45938bee064c4f44543897e19742a1456d82c215a60b7803f05f115963e183f0894b13648b740b98b4602e205fc251017d0f263b684a480c3010403042ed87920bb21a8c3510dfd158e37e85508abf15cc2ef455983da1afa149c221052508d6110823489af02c426b45558ece18921b7c44b06dd151e9d58d8c8a87002c2a1825104b234d22a1cd2304a6355a189c31306f50fe61fc8db68a5701ac01445258a0609c430d8d048a3b2c3c4cf451b8a363364675825f19bd146e28d825b04c234d228dcd5704ba348a27dd3a50016355c12b8cde89ef4c741bd44f3a42a1a92237c46f1ee111a627984f708d2363227bc25d04be3642279cdbd1b36096c6e6446f84c23a3a234c2611b69113612d8ec087f3096c6ca43e384b63afa1eec6ab01364ce21eac09d00c600a21e8ccad1956177a1e6cd2b26ed0f1e6988d330bbd0ef62bd9372875f199c279438d842a110a1b7c51b1fad) (ReplayFast.packedGroup 6 0x37606e849286cb051c02343478d661ad4358844726d63e0c84e400b8cba002a143c2551d7e0d1c74f400b8d9a1ac4359861b04921ad414382cb076a189c00583591f7a3ea46a7877f213a410c7dd90411cb60cb47bf400b8d621acc30d86b504920a1c357862706f20d94005909d2086410406e824486cb093c31386b10d5e09243598379076a1b0412a844706ca056c0b68561237e287a1bcc2cb199e375a1b2c255088e3afc0b0816d208238ac74f8387065a0f4c21883aa850f17bc2f88537050e431c7c243638b0a06c47fa435b9d923ef412a8f3a86af12a46ff419d8cbe06743414349891e159a18ec03f14810c261b2831c81970dcc1ba894a811b15148fe914d0b1216b42d58590807300e40a78371012a023440d8bd70196379a16dc037013a0d6a0dec21503790b5e26e8360857f15ec90042a58b2610845de42979c8e39141308e2284d7139c02182f8848f38b472082551cc102de26b80b6834350ec6cb41498c3a188c34e40c99b0a364c19a8dd880b700dc02984d500b6166c0b787fb0bae17440b0910f0a06188431380c9143e432427785250c020a5c3d083570e9a1cea093c1912519032601b80a102de05842e885d70282166c0fe812680b7014c0fe805a811f09c42de405b806e02840b684d500a6016c0a480c9011e146c12081a105821374262849d08de287c0dbd0c901fb05f425e408f854a014c02d8149006e05b426a81b721920c2407e808e836f014c0db858326760b6a0dbc0a123ba06861cc85bc829305b426a84e309d2443c79f839707364ff40db405b806e028426a80530472052402d81a1011d05260508f3f0292091c120cced0a36050202dc0a1006e08e426a805b09d2138c0b680530ef606de954834880b709ac01b80a109aa08e402c812700ba0b5c0db80830482014c50f9337057e1bb430c86230cde1f3422a805b0e3d0afe26a8053014200dc11c8a1f00b2017416b81b701061e7c02d80fc84d700dc05084d50472014c50f830901f906de02980950343432450f415580fe0262029c43b0b8a014c0db8155014206841fd81ba8343012c1ed826b03410a66a0c8270836f0a6402583a900a60afc0db42998532012c068841520050d4e65c825f195d0d465f884b4859f097c12c8e38858f0b3c163405388760a640cc80410096014c0b080d10c91014e21d8299033210dc0b7804b02da0ea4029836301a2046c729425184a236ba1a7ce3f04a2391a184c81f09ce1072163d369058e3dda167d36904be09447a142c784b23c4214cc5e90bc6443c14c816d25b90afe30d91110a05018e03188cc853319740aa407580ea28a20aac1d90142055437e843b00961dfc676851b0532410415f8101215241b401f9415073e0d941a781410bfe168410b835108f2369215fc11302a90a6621d804b02aa07643bf851b19da044c05a804b0142050410686fd020242a4836816d282a00a41cf8365069e0d3447080fd28aa0d441b1855b103e4b6447c89bb06a623120aac1d90096055411182bf0532402c02581550446443215fc155049e012c2a281d904460afc6f28577058b443c1cf90ee857f13ac127429982aa0a643e8824f0876012c27584e917ee0afc6ba910f014245f41cf82c521de44ec2f98ce31e5a0d9404c816f016a014c00f8fdf029e17e43e79113194e16fc2918802858b0d949bd42bf849e0a6421d804b19ae12fc287429980960764111c5dd0ba2175c1ce83e6842f41040b781012015082610492e284170ccc19a8eb0841312e4130825d1ec1055621d8199014251ec02541358076246a056c57f0a9202b204bc5b50922025a090c4830049047e09a8545023e2f9c2d6905702420da40aa805f093107f610d894a83f715149b241d1843a252a0dfc795042d052e29f913b0a8104e634b87d4823b1d6c7ec4119832a009208bce5b1d5a124c19a90671f750196490818300ca127a06ec0dd1ca20cbc74f40dd864a0c8c71540d9858203642288375032d036620a8198819317bc353404d83f61eaa022c59d008a0dec94a8394808b0114026820f0b3a1d9c1b484cb023e047483680c700ae05fc15490811f31015e326877f08d616045d9404d808a16743b3837f06f2052c39b9313081e4a1c15682c7020219c2022c59d0ece17cc022934506fe0de40a7814b02a24a5406487370aaa4c4c207877f047a066408c82bf007e02848bb88c5058e14ac854839d0202415c0df93211fea015c23494550b7e123c23740458b3a1d9c2f980d90efe1f140268199054a195418881fd008a05b406e8fe508560a6409c85df018e2a7c95984cd022e1404066404d8b3a1d9c02681d105820b14989876f06f6047c38f84d30c8e0c220e8c59d009a1d9c2f981d10c8e194c110803f014204e41bd814b02a2161c93b92fa8273103c2f681390dfa0b1a0e8c59d009a07441bd8555081e11b41048223007e2ccc09c8101058d082620782a5228609f416341d1809a053c8688222809b082c104804d03a213dc050858685330b4c83b82ce82330b04162945881bb16742aa837b02321c7438a8da30a8a1f142f990d125160b44169802920364e1206cc59d0ece03241bd85f316fa047c326871f0a92036406e839102da0a6206cc64d01b1049e02c805d059e049c16b404d83fa4d12009c51d009a1ee40094173a18a058425f8cd70bce)) (q (ReplayFast.packedGroup 6 0x3f1c64d8dcd00123b741cb400980023f1c64d82a31b9900060008fb7002200240788dcc80233d740d980018002373401880ef1eb900060188f5d0aba1b640008011009600ec16d809d0c1a00f44618c37276e0fec11c403da4ca05548e34011800208540318ef700ba01640188f5d007a3c9414186ab000200ec00883410fe611fc2518fbf1f5a18d40ce8559099e1832031cd571ab204f202ec031007a3c94000803b1eba0044707809b00ba3bdc0ff92b7040211fc2518fbf1f5a18d463f88c920e60fa4211405d9c1e3d7479286ab0022000436c81c10cc20b4c870821507e900f60008237000208542218000806300c41078000801300041088008802300440f1803180c60002008c1e300023d740088dcd03ee0afc7df823708a500460008f5d0062383c0f1803d0022025477b81ed1f7e12b4076403d8002078c13f815303c600040208bd71eba00c436c8d571ab23c9401e8fbf03da3bdc02e90f502f64c0201ec14f1cbe054c0f1800100822f5c9368fc90062383c6ab8d590c960b7c14982351386392c34f882f1f5a11fc2404031800200c46e681e3007a3d74031c395045d00f60f181f727963efa018c00103c600247ae809d05b600f40188fbe807b078c01d92c3025e016404885b71aae35640f68ef7270e4c04242824308e230da018d3cb00010026147894b045d00067588205007a00040048dcd00b2078c6ab8d590fe63efc0f48386801307d40f881e7028500060048199007a08146ab8d5900fa00040538ef7006202cc1ea40318776140403180310909029e000807d040a04a46e680a725e904a60048f5d007a3ac49a391190359029e0048001040a3d740538fa3033200f46ab8d59278e140401840a7877e03bc6e682db090a4bd2000c07d001206647ae82051d6209ec15e82c102523bdc7d1842901de373416d8485212e3d7421480ef1b9a012c0e3822d00020f5c52982211f7e440c8a0407d840a00240cc8f5d007a01f416080a7023b03bc6e640a780b20b6c26a8037090a0264625852f238d01f60cc8d571ab213e2018c0a702ee0e640e1400980fa00c46e6803d1d62047402581ad0372203c79280090d8a3bda08ec26d02b101f6758827b0062373410282b11dee33fc40e8811007a0aac0d680f304da209443788af10461fbc79286ab0cc20ad47d1807d1f9623940e88fbe80fb3eb421f887b1022013c016819b0f6a10ec0e88fbf0c6e4f5c29d848d005e1794454807d0d0a1c84a1940f389ce015602184de806309b401e82051d62355c6ac9411043607f472f803105fe0ac41558ef71e4a0024118880f22823efa01ec2051d623edc0798dcd00b201540b1826d2822086c08e81fd1cbe3efc01886370cb6450440c88af0d0611fc2438091007a3eb20b1cfb701ea3d7202aceb102c63d740cc81f303ca3efc02a8ef682c7078c7589411023a3efc0f48ef70562393c1a68162823b3ac4a088e5f006209b40fe8d571ab204747d68643006e4994149823508fe12ec7e4820b242e1a920a1cf5d1f7e23b477b40f39d62059c0798fb71f7e18dc22040f382ce03cc7ae8fb7040a3ac44768ef7028606e4792414383ce012c01680090392203c0a18c310c822edc7e4416781e63d740b3821d0729072614a8cff10461fbc355804f00fa148c103416781e63d747588fb7040a1b647df863704da252c0b38f2503920b420b3cd571ab2029c15583df06423e540b3842c81e703cc7db41ad8e5606b47df84a11f590a6e911805a81db03b47db4205840a15747ae42059c1e3ac46ab8d59072e37341cd81b91e4a270c41787df05363edc102839f070f04f477b420583c608141c3439f9aae356463a839d83d208c47df429b872e37341cd8e0f09e206e479289c3106621bc14d86ab0db21b7c3308ef70856482c26585c687370e5c6e6826d03f90e5e0368e0f01c63732147c43b051e198a1cac94b04db10ec05b8662823b129c606811d04d90e1e63a8ef6868f061c62942f58c8e158a168c2031ded0afe0fb81f11f7e0b7c7584049a0f2012415f90ec84db46d43314187830e2b5a0d3c00b27cd051e66b84bf0a3d027e050809f19ae12fc87740bf817e2b62005c26d068e175c2e886b104921b349918043008200dc0b6815b0016093c35986af0d6a189c82081a7028e0b4417a83798996011a17ac041070d0b4626c824f110e50ac50f8ea7119a0dd41b68e9d05a1069e1a385d70ba21ac412486cd2646010c01b800b049e252c0d3888705121a5c75341a78c4e0d1c82085d70ba21ac412486cd2646010c020816d02b6002c12783870c4e41040ad85f7099646fc06390cd1c4a1ed40d382f484db0d1c2eb85d10d6209243669323008601040b6800b049e1acc3578627208209b4150942b110e46fc063828a84db0d1c366815b049e1abc1bc888723de287c1b6826c86f31ad41a385d70ba21ac412486cd264600dc020816d028e189c820815b0016093c3578379127a0e1e14488a508ba031c712437984da011c23184cb018e19ea1a3c16f007e1ac4359800b0d9a0924357801915c2137c9ab942b0996402a005c6b30d62002c13c865d068d09e60b68278868f0d1c00586af0d66333c36691cf1bad0d1e35886b3001617bc124834702c2003c06e824480171b3412786b304921abc313861b001647fc8638445068e056c0b69041114a) (q (ReplayFast.packedGroup 6 0x16046d584110fea012a048c03916fa1d9c3c1864d00a609242c08dab08b617cc0fd80910822056c1bd919923cd024601c92be80a700e42f982e50495012e0ad8b7d0ece1e0c326824908b617cc38885970a7a351c998403980a600e402590c501223cfa025c439009502463b690c5222242341aa83ef2102040437e843d0612263201cc0b7013e02dc00a90c502ea00e203dc61b2769015e048807b00ae3ada03dc07b25ad0246002807b1ef1019e6f982611c39015e12e80008073015c01c80a7221e02440534039809610ec146843b0096032496887890f0a39bc3b585030072130c033871906e6006480540c9849e443c01c40b780a60a3402540a78332027e00a824e812f025c0008e3d04a6391204dc09b04a236f204dc25904be369a04bc2cf069d0246029859880f7097c2cf405f85860bf202ece0104b237e202bc0d10cc900f67da8f3504aa3b0a00fc7fb09d2138c13c4015848a00e4215801f007a017c3c28159002a13a427180b1016a0d6c02e8609036200a406981210766001a00ac015003e017c21580390f0a0914055878306b24ecc02b824a80bf1db401e801f048a00e400a842b00be007c21584c3048a00e400a80a9008e092c1ac81910c06011c626818500ee08fc562405f8eda1df40ac81fd00be092c003405f8ed21db405480470c06221c1bd923b128e136c03b832b20b20d2c064403d803e10ac03d894318f2182416a401f802a02a4048842b048a00f43bf877b028e389466b84e3097e177c082809f003e250c01c8097006e0b6c014815b00be287c81881b6812f00f4215877b0122051c1b24091807a1dec3bf801f048a00e400a842b129605640fe81d109c613ac25a80910bde025c1b480b1016a09e40d8923b00523894069834b14d203f40468116812f221c933837a812301d44a587d501960dac048803f024a040467781b08123389488883188117132c06587d480eb30548a787d4807b00e42158199007a0744011403d8332007c01c80150856056401e8075098a0354a3084ed056e010c1fe4075815206ec0238199067e0a840458119024100f600a8075015200540cc842b007205649bc801f067e011c01e89470b720a8415b845f0a7213c41a3403d8eda05841799003007a437a03ac42b0072007c19f8015015206640fe834909b5007e01c8075003e132c023817d251902361d983b1024e282203ec5ef208651d4092401f885600e403d815900ea14c400f80b1016a08a203dc4e9033101d601c801508561f54274819902b2252c05a817f0ff6184a037c477050101663b690bf05e615fc547405782c2437c37e838f02e6252c1ba8216807302dc01c842b033210ec26180570eda00540338039085602dc0cc843b09860d643c480570bba1db438c83732016112421a84848073015c2ee87690eda1dac2e785d5016e0054215877d0ef61b4402c8007081a13a427580b500ce250c1b891630c220dcc0b7900b042e11242fe8367007243ec09b820d06fa148404b807505ed016602b85dd0eda1dec3be87690b9e175405b8015085610d40b781bb20b2016406f86170711016605b837300ce30ac122405780ae066421d878480af02dc00a842b09c6015c2fa85d103b21e0c02c805d06b2019c1b9844880bb174468f827480b30bcc86f83ef07da41b420f40578162138c02b843b00ba01641798161217e0fbc1f68d4480bb10d40dd405980ae10ec3c184e3036213ac27486d1002a10ac02c904305ce0dcc0fd4059a0ce10ec05a80b1005202dc02c80cb0bc1016621a843b016e016402e80671c62043c1c284aa80cf08ac1ac405d9026006c23a84b509622a7c90583bc80b3087411e88130d41015e27180b7002a10ac25f8147217e1fec0298c79000e04fc2244015885600543e384d725a2015c63c84e90c3d015e0cf8015885600540cc8767028e016402b84e9128613ac27184bf0be6027c05a90bf0362494c18c8a1f114a38942fc877f25b6155c206405980ae10ac00a819909d2250c27584e30be61d9c04f8147016a06c49298a1f114a0db408f85f90b7606a496d87090aae0ecc63c877f1d263ad202bc015033210ac25f85f30ece4fea00ac42b00de01ec0fe807d1296080c10e815900ce1d9c2f988a50ce6026418c8091002a1b3436880571c4a414c315879502a202b402c40158132122c00e80150ece1e1c0bf801b011a05bc29f805c8123026400a87330e6a47f42b8817e80fb056420984fd026206041a29459007e47f203dc06f0856056405a88a080df10ac3e284c880cf1d9c21581591296103c9a4929506d201ea031c06309a2395a031c0631c520c9474d4063865e185202ed1f71fd5016623d859100ce19e201ec753208900ee2c09458803f007c87d85fb21f60ad4242403184460b12008c3e500dd00262d88ede800300247ae855d002200247ae80011f8e141401887fb0b8603bc16693c71b9900c600880011f8e14140048f5d013a30dc08e401182c6002613680090022383c07181fd1b9900460048001068a3f1a004c0091dee00047e380111b9a00c47db80eb1c1e0ae410d82fe806308bc75880011f8e05ac7928d571ab200c4707821b007602542328fad073a2a2201dc4ad09463efc55e8fac8063016415c85050bf500460008fc71aae356407880e31f6e383c21587dd1a2e4fc430340098002) (ReplayFast.packedGroup 6 0x3c820afc3370f0d02ce17580db01de32bc65880b309d21374000846904a636a4091d0bf0142057c04740b3995e036c0d480b306b2048a0d4c00108d2094c9ba8da88167002c05993e7221e1944062414182820af408341239d4e048a0cfc4d909be132c01f80470ff601dc625931b00a1067613d8102831f10543c3418989d22b843bd932282e736d40b98f5a83073c8c2468f1e830303843b3878682ff15fc2a28d43096105ee0bd8e5c82cf37240758d7882b3007404e815881eb03d40b3417b9f56153c7e14179821e2634070815b283903a60bc80e90f9a065c0bcc4cb02ef063c01241759b96038c7064173891a3d5a0b3c4611eb103d607a80ef1b91057e0af804102c20bc20b2cdcf1f5e12347e041639eae141c7b640db896a036c028409f813e09120acd0fb02c9014e3e18052829b0f0c0a680c70f0d055620381ba82a7181c02841518b5e01420a7d3d100a1052620581ba8117008400340398072022a046c0390119051601c81fc80eb00e403a414380720a1a09cc039027104fe01c81d0827b00e415240138072004a022c039008904de01c84bc826700e4189413180720a12091c039024504be01c8226825b00e41e54129807208ca093c039079d048601c82a0823f00e40ef40938072024a08ec039128d046601c929e822f00e40e7410f80722ed2086c0390689041601c894a820700e40ac41018072314207fc03918a503f601c8a1c81db00e457e40e980720dfa070c0390fa9037e01c841a81bb00e45c140d980722b1206bc0390831034e01c8c5e81a300e462b40cb80723182064c039183d03162a3852102f101ee03d84b500a1029e01c85ba80a3032c05380c900a2309456680d318e203441c583c1018a011c68589552846155c6358c6917120d0c09940d380a2029c418824c81a3029c065916b1599032e0c58050814f029c63940c981962e341bc80cb01920142065c0a70376102c63940c99a1a0092053c051014e132c02380c58322014205bc4770a1902ce3b681610bde05bc01f9322815f1f141f8401f8cee1d9c00f90fc814f00943c580a90219025601c85830a3605641558aaa80f7250c5ee848f0a42036a038c503033101a606b819880cb056c0c1406391fe3fe202fc7c300c901361c880d501661272006c0390f6a003402f93b30ece0fc43c1804d082a0052026c0390f6a017c9d9800d0ece2f1c3c286cd0b02013479f405f801a10ac3da800d00c61d9c89c91ef16fa1e0c2ce805f02c20edc79f801504de437a02fc05f0cba0052031c0c9004a1ed41ac82450766236400690c50ae242349bf81610152011c038807b0eae018c0348f3e80f715fc2c280ce80e300e446c876d218a42340b0806303123cfc16e8ac505860c049fe4069807219e400689ef03aa075c04c837680c7005486f83c904dd014e1c790c50eda423438882670d16464c12481610be6019447f900a801b155c006404b82b605bc8cc803f09390036006802500960912006c0b7048a00e43da800d276616d4057806300a6287a031c15b02de00fc2fa85b5015e0e4438b87190e224abc307849d01c203a499d868b23c9014e01c87110e2e0384345847306ea0db48c9902d0832077c18d847d00c5003601c87b5001a2df43b387830e0a1b0401280530aae315c626852718a1014e00687670be60d643da8b7d0f061934122805309ca116c12486e500720e4497c84cd143e056c9ab4065a3de1d9c5be87830c9a1c442cb400d816e00343da90c502c2029c01c93b30f6a00348468711071e031410b400d807202dc9d987b5048a003403287890f0609240a287690b1a18442d28375067a0dac93d807100d2105c0e981b5037a4c7c712406980720914006806527661ed43c187690f1249ec1ac80690cba1722034c0392766003403287b50f061da405b8789049216941b5946506ea109c0ef805100d2060416585410b2a000c03b8219144901c601c8359041e04b420b85c9084e01a601c826905da2fca032c03900e2150416593b3001a02dc38b87b50e2203843978719048a0d643ac836b24f602cc1c8807b041e08ec0348e6f0622077c2e1806480f700e406e8625012901c601c93b30f6a003405b87170e2203841ba868d0e5e1884038836b082e01bc09685f50e3202cc1c8860f0ff6049447f902f0efa0362038c03906d61062034c03923f63d947e9842f00d1014601c8c4c801b15043da847d00721ed49d980b7048a1a0402882cb001a06ac0388905182a1d5c01c81490f6a4ecc12281ab00f6184434e866b00e241641ac8cdd0f0643342ea875d22f22fe407f900a80e306ac06e83f704fa1d5c3c1875d074100360068273093608943c487850e2e17542e7876b0c2202cc0ee400d80e239b408193dd001901c603881eb03ee3bfa038cf6f03de3b82028c0390f6a1a0412280b727660d64165854100a209cc17f82af00e245fc1b681df07ee02567c583231d71014601c87b52766031401c868106b2025403882e104d2076c1718f4d1eca36e41c1805080e30d641878070816f02dc064c2450072092c1ac40b780721ed49d9908d218a1c5c0d340a7839a437a04fc039049502460c88046809700e43c583590f6a1d9c5be87830c9a014c22d80910e7a1c443df8597122a071443083b9257e1d9c5be82490be61e0c326845b0e22165c47f838120ce)))) (q (q (ReplayFast.packedGroup 6 0x33e2bb85af0272033c21c40958aea15fc24a40098092146405f8015016a02c408284eb0012152c04a80288013012428c80bf002a040c15582a7016213ac2ed815f09c2115c19b810500121d4408790bf0299002628c80090ea6043a004c0b5016206c42af8083001102fe5f880be81af47141a84055a7ce0c34a2f40498206146402491cf0889012628c80df0a32035c024847101b6137c02a810d0242035401b883914d216e4a2c811c81bf0414044c4710032069c322864f096a022416d8f971481036e27d85f10a32144422f85d901ce4c8c01b856681af0aac1569008809311c42f88105017e084410980490afa21aa05fc1050422084c25a40bd8af214f415582ad256902ce2998050813b16448b49024810f035c08f80be800f001c06f80be809f0c74888404581c2015a016cdad04b200b201ac4b500a217040168261034100b66f08fd4805712d40288d7f091e121c6be4007800e04a40934023890e0142003c265078a049a002cf69091a3dba000c00520ca001401680010566040a000c001000a00b40b580070ace043402740078c8a0272000c005005a05ac01580db0276040c15b800109d210cc357809d14d2193401186ed09fe001c80384cb037601440238077023a3712003c0db000e3a9c07040238dd646ec29e4001805600140ce802d02d600042b38023060e2f84364402d800a00b402280350556040a022c005005a0a9c79f857902d100d6002802b0166036c016819d006a040c1548045221e13a49214045800a00ac06d81030552028404380bd066e0394a2c87870af613040228e55016a166a072c0e10ea61e1a05ec0050056036c08182a906be021c26581bb0c02011c03b80510a6a12dc2b4858b0bba05843d9811c810f001c265804700ee054a01acda11af236440158dc7006a190c6e780050166036c08281e3196a00b40438db10216044c6e84087996232bc05080e8805b001409f802b005a3ebc6e780bd010e036c7e0816509d207d402881a701f2193412380e51f9900b60028105040600b405e80050056021c01780db09d2069c3268dd1020a078c17d81031b8e00d43218da101ea35e465a832b05b20a7207ac019000a00ac6e3812109be29a401f8d83065a0c7c6df402f8c8a00540d3402d805600b405980da805b02f4043802b000a13a4081801b034e09ec326802d1f5600bc72c803f09be038c704402f9f6204140f193d9101e424c45e82031de100b60158087017a0014274801b020a078c0d3864d01ea1aac081827b05f60064016802f021203ec0728fc301fa4f5c4079093117a080c77d40fd9f0e0c7c200829c81f713a40d392a50c9a006c015847f00ee1234144817b09961fec07e818b134500be00d84e9005e01442468e5d007e137c0ba402f89d2069c326802b01f2398c002801b005603e472e865b087e13a40d3862f020a078c081827b005a066c0718de9056238dc45e881d102221ec45481af0e0e00ba07cc4e90032136400d803f0052137c051942b0b5e181c25b857f031103d678f81831e52039471e803f01c6137c6fd40e589e64f6205ec08700560014000856704ae3c7c05e8f2b0af2013c13d800105620c1c5f0813f004502f63da8359017a06ac0a740bd86b21ed405e80510a6a067c02740bd80ee0de2043ceb3010e02ce09f8004810f00ac7558087000218ec73a8d91000a008c246865b020a304c0f18e6b07c2232483988ad0d56040c08b827b05620abc1c586dd08be16e41ec83dc810f00ac7558d91000a02cc06d8eaf09d21234028807301c613646f7812109be00fc04381bb189614cc4c640b381e2006c756409d802a0e92015c005013a040c273802b0556059c07880e31c1500ae5f8809d09ce00ac32c8566813b2fc402184df05f200ac035c567009f038c22f4009805201ac22c4005800a0024015c4eb0c9e069a004c0f5000a002400d80b31eae001400d8f5b1d1236d405e84e900164f9c3268f610056290401f86331c8900ae04e8106803713a432281a680131974002c107009e006c004802b000a0fac072817300a23d5c0008f5b0c6236d402080f50c1a0f5476e84cf0a6a05747af8781000e04c432d887f0e7a19fa072c0f501e6041a027c01b001200ac00283eb01ea02cc07984e704d60d5c07281a88057348c07783528013006c692889517e202ca002c01b0002013c0d6810701de225476f8f050036183426780f501e605cc015805100120a5429a8f5f0c7e0012027c01b01ea4dd426e8122805702cc252401b88d203bc28d8ced0332006c0508140803703d40cc826b003601440b984691dbe00ac0508ced0a36013c074c03f02da0cdc1d3404f80a201dc74481990a3639140278329066a3d2410486fd01d241048df85db0ef2052a027ce45009e3a24016819900024d44407881521261fdc08a9219022249e47a480f90c8e1bf41d78f5f0cc233fc0e5827b053e0cec8158ad4803711a476f804f00560004744802d01ea06641358f57014211fc00d8a41007e11747228bab01f63d6c0bc86a5041203a49a888170fde2eba074c6471d120ca4074417980023a2431e802d10fe205c9ec81af04120ca432380e99e921d5c823401b81ea066413580a119da146c26784dd048214d413d8005066e129407490430d2e006c0bc41b38b9a01e20d6cdb504a636a20d5cf1f0912) (q (ReplayFast.packedGroup 6 0x4421c840d018a005426c8019034e132c322864d2376006c0438007263a221c303801280371fec8aa803f0afa05640144011801e1db43c1864d0156069a007c005001200340078c790872015c0088d270eda1e0c32682ef034d003e00280010012003c3b6801b0efe00ac01684cf002a1b4427484eb09c63cfc13d8003005e038401880331e5a31bc05d812e8067174c2e5866d0cce1a340968cd907a20f346968cf7062a34e2018c161001d00be2f99135037e088c2e9402d834e1914327802d1e7e000c29e8e551d4e15eca2580e0805b069c327864500f60a2472a8ea70b6e0384a1f898c8057186c36681a68037003c00280090a36066467683a3000a00240cc80a119da146c00790030eda0034201801b217e05841c9800309ba0b5c72a8ea70af6480c022401b99da146c0cc8403023244d420482f513a9003e0028009001e1dac3bd8070801f0014004800f221e00bc00d400f8002146c0cc8ced08d201c405082712086023c00780ef02b60a5c28b832f0ce9006e002800100121dfc8878cd7002a12fc99184d908660bec0d3804300f63a9c144853d1caa03842db898d02b62cf43ce91cb00c2078445588c5092e03b2002c0010012006c9ba860d0072026c07780048037006c267828d0002002432e90c7112a18e45f88415013618bc3348787067200ac29a8051091a03bc0b1402b8f0e1d9c2e78009058e078c000866922be026c2a181810e7a00ac04b815701de058c246878100a221fc03985b506ea23443a6809d027a1a14193865b1e9d00ae19982448037028419b865d031d005e3c287890ed61db420a8070800b038c02e4003896a01440008003002e00142448dbb04b63662002c44d1ed5000e25a80510002000c00d848f07c6001200dc3f90001000e243848d0005005e761825b1edd002e023817d030a0362004c00b01420cdc00b80b5020a002426e84e90bb615e415382ab005606c400d80290afe0a6c295402b84d617bc2f985850be2043c29f811918b6016c4be401b8016005c00480a109d2176c2bc82ab09ba0cdc15482a702be09ac08280b502d642fc2af90431f32186c313801b110e46fc38f401b8066020c93b84c100e61ecc08c4009802e002c05083370012006c2ed843902c218240068d711ae643ba00dc00b002e040c15582a9054e04140f180b501420cdc0b5800900361ad436884eb09c6443c3bf803b02c2420403a84af0cba111c0158031015a087c295402b9ade332c6a88d691a0235b46b583310575006e0058017016a02840af83030016040c15581050012006c10f802b0001006e00d800b002e028408182a9016a0aac0328337001200b44c6803509c209e48649111103e149201ac05b006a0002016c1030552132c0b581050206038415587b30b16488c04c401b801602843a9815e802f002c00b84d5000200249ba801b02060aac015c00301c6019a00dc00b0142290401f8043066e005c3c385db00363e6413880bd110e46fc063401b8ada002a00bc00b0142013c887400b80360024082802d002e132c2f78105003600ac005830d007200f401b8277148216bc0bf8fe50ef6182a01ec00b061a006c004803d00aa0ed201ec001007a12d40288dad04aa068201cc651034d00ae00d8009067e012402c821101ae014483c802a802f041400d8009002e00b600a8213042202fc028865d00b22fc4015c02d0001005e00b84d90082137c520857301460034082801b001201ac01c833f009201640d1821101ae365c83c80e3005501ae082835b1c3e068c10880e31b2d00e6005801b00121dec0d38651088e4dac99885f50be600e44c6404189b2006c0048041008600fc01b833f02de002c18680a5020600f441f802a802f0034082801b001217c403c801900d601f41ad833f00160bec18681a70ef6040c044803d0c9e014404880cd131a005c04292f9009e00046d6831f0a2e0ecc0a1409182b6376c148407d80320104306851480f3006c00a80b5098a01e2035c00d020a006c004806b041e0d6c08186eb007101ae4c68b4f0205006e082806b003613a400c81a700fa05b4326864f0122132c8a7900a812300fc32784e9051214f48a2847118b6049203ec06b09d2069c326864f0206006c0828fe100fa0a2429e847118b602c44c693c5153d01f627481a70c9a194417d84cb1fc2085c145406b80fa2fc403e84e709b20ffc079806a80fb02443da8095002a13ec00c84d9013e221c2658093019e117c0718567006e29042b980a300fa05ba067cc4b024206ea049c4cb0bee040c299805104ee00042b3807701c6117c09080d50b521094049409f812a00540488103020a150404f80e1027202c60a28ea6813f00542d98471020a2cf44c6821d18b502561078104811b023412240918f1202440068094812302442658bbb002a181c13b4095882a130a048c001218a027a02ccf351fb609647da4049a38a0cfa004c0490122040c2f780090a32132c04a84c5059200040588059013d02c615682ab0a25025600480510122132c02381030a4603fc04a82a90376061a04ac049020a083c00a409180120144296802480930024165800900a214a42658091020100260248519001202540a284b4812b041404a80b1017e005419b816b016a087c34a868f1072040c15487b3019e12cc1b18ff5098e09c414c83170aa1) (ReplayFast.packedGroup 5 0xc3fd803f000a00041c8849d0202132c02381bb048a003c064841306ba48ec02680cb02360e2c07f80d10e5248e405c87b502a5003e00188450716000c0078b3b019617ac3948011099645543fd90dd142a011c0a8810901a6034409591eb08cd004601281930152011a007c00302e200840238193004a06ec0aa81490ff60efc06e80cb007e1ca444380cb000605c401080470f6a034c000800b0856127408080c301fe18a408d8245248e0342004c5290011002e00083908013168c01340038006002c265818d00490016000842a800700440128003156e036412283ad032a022c023400380062ba40028244800700243b380011062000c3e1858f00be003456980530f062b7456b8051240a14dc1b74005800a0e2c0078add00220034012931516950046265800a801f0014004800102c21d9c2f9878b01b2151427a9357001e132ca3480af2482169c00391b509ca497c2f387a90b2e0d84285801d00c5003e3b385f302c24d5c00084f5004a0654023817716fa001c92f88e8800b002420283b720460012004c0a9008e064406c40078002116c5be400582ee4ffc4c640038aca000600280090006003c00080070ea61152007c003001200446764001801e02840008009000600dc003851b0482004c0ad808f0cae03dc5af81328027000c00780010142057c382800509aa1ed4036805b09960264053851700fe020486d805105d206942b5867d11f620a40fc40118006173c0c7400f800600240cc8007871a0002002c009002e000e000800900060fcc88784e909c6001400390bf267634b40758cc0800f13a46498d2f01d6330a002c001000a088409640058002000c050910f02c20fcc19b84af09c64aa427584e90da21ad479f803700120014175812d000e174c85f81b100de05fc99d8657026e03fc06c80c11991001e2c285f1036612c409b8f2c800b000400180a1221e05841f984e3066e4aa427584e900120f341e380050cba42fc2c28f2d0962008a002c17f000a0142001c001000604d400a40058bae17546948d2d090e0f1a001c001026a000401b84d90ae605bc5208009028e1dec63c800d0996181c1314001801e17bc00380110ef6000426580910015000600380110efe1dec00787cd0bde00140008009002a13a427584e31e7e443c001914f0026014498580b7217e09e400c81370a460bac2278c86803334b412d8ce48027004427491cf001d00460088007000a002422a877908d2146c00785ef0002132c078846f09ba515485f815b0119004600280090332028400384550ef2003c3e682f9008600fc8df804f0299001e002800900d2003c00280010012))) (q (ReplayFast.packedGroup 2 0x1408080030ff60424265804703760efc122801500ee00043da90dd142a034c06880090ade1ff2000c0050202000c0dd83bf0026037400a8529001e03243b287fb007e00041c8849d0212154c07f8629023603442f292290896221c979872301a5005600780c90eca05448aa86050f6a02cc2a680fe8027) (q (ReplayFast.packedGroup 1 0x4008400380020034122800f0192000c0b8800900420c2c1c583051a9617d43b38005000e002c0254009832e00060018001003e032a000c01301ba) (ReplayFast.packedGroup 0 0x1049a0de40c880018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37004 : (runProg 6 (evenMask 217) (s37004,get4 s37004 0) p37004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h72 h78 h81 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z4997,Z1019,Z1019⟩,⟨Z1609,(R (R Z5689 u56 56) u120 120),Z1609,Z1609⟩,⟨Z2478,Z7114,Z2478,Z2478⟩⟩,⟨⟨Z176,Z3641,Z176,Z176⟩,⟨Z1151,Z5230,Z1151,Z1151⟩,⟨Z1840,Z5831,Z1840,Z1840⟩,⟨(R Z2650 u56 56),Z7420,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z5348 u56 56) u90 90) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2026,Z6380,Z2026,Z2026⟩,⟨(R u113 Z2937 113),Z7556,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z775 u80 80),Z4663,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1466,Z5546,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6745,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7700 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1035 92),(R (R Z5017 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1625,Z5716,Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z7189,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3716,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,Z5250,Z1167,Z1167⟩,⟨Z1875,Z5867,Z1875,Z1875⟩,⟨(R Z2679 u120 120),Z7439,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,⟨(R Z1306 u81 81),Z5402,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2054,Z6450,Z2054,Z2054⟩,⟨(R u43 Z3002 43),(R Z7599 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4929,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u94 94),(R Z5587 u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2250 43),(R Z6797 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3244,(R Z7771 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3553,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1083,Z5044,Z1083,Z1083⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5743 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),Z7224,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3767,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1188,Z5271,Z1188,Z1188⟩,⟨(R u45 Z1898 45),Z6122,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2734,Z7469,Z2734,Z2734⟩⟩,⟨⟨Z559,Z4252,Z559,Z559⟩,⟨Z1377,Z5455,Z1377,Z1377⟩,⟨(R (R Z2101 u72 72) u120 120),Z6490,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z3074 u28 28),Z7627,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z936,Z4951,Z936,Z936⟩,⟨Z1573,(R Z5614 u90 90),Z1573,Z1573⟩,⟨(R u45 Z2301 45),Z6833,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3290 u56 56) u62 62),(R Z7788 u94 94),(R (R Z3290 u56 56) u62 62),(R (R Z3290 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z5208,Z1113,Z1113⟩,⟨Z1779,(R (R Z5785 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2588 49),(R Z7262 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z352,Z3820,Z352,Z352⟩,⟨Z1206,Z5302,Z1206,Z1206⟩,⟨(R u70 Z1976 70),(R Z6316 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2827,Z7506,Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4468 u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,Z5502,Z1412,Z1412⟩,⟨(R Z2203 u110 110),(R Z6598 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3105,(R Z7658 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4975 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1589,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1023 92),Z5002,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1613,Z5697,Z1613,Z1613⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7138 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z183,Z3656,Z183,Z183⟩,⟨Z1155,(R Z5235 u90 90),Z1155,Z1155⟩,⟨Z1850,(R (R Z5843 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2654 u56 56),(R Z7425 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1261,Z5358,Z1261,Z1261⟩,⟨Z2035,(R Z6414 u94 94),Z2035,Z2035⟩,⟨Z2962,Z7571,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z784 16),Z4700,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1477,(R (R Z5555 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6779,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7704 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3512,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1050,Z5024,Z1050,Z1050⟩,⟨(R u16 Z1633 16),Z5724,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2516 113),Z7194,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1176,Z5255,Z1176,Z1176⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z7453 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4107 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1315,(R (R Z5412 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u8 Z2062 8),Z6466,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u43 Z3018 43),(R Z7603 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z904,Z4934,Z904,Z904⟩,⟨(R Z1517 u94 94),(R Z5595 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6809 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3255,(R Z7776 u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u81 81),Z5050,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1731,(R (R Z5749 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z7236,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨Z1192,Z5276,Z1192,Z1192⟩,⟨(R u109 Z1930 109),Z6146,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u62 62),Z7478,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4356 u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1385 u28 28),Z5476,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6528,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3078 u28 28),(R Z7634 u94 94),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨Z959,Z4955,Z959,Z959⟩,⟨Z1577,(R Z5627 u90 90),Z1577,Z1577⟩,⟨(R u45 Z2311 45),(R Z6850 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3297,(R Z7792 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3608,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,Z5212,Z1125,Z1125⟩,⟨(R u43 Z1789 43),Z5802,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7399,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3830,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1213 8),(R (R Z5307 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u70 Z1985 70),Z6332,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2832,Z7514,Z2832,Z2832⟩⟩,⟨⟨(R u109 Z663 109),Z4536,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1447 92),(R Z5510 u90 90),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2212 43),Z6632,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7667,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z993,(R Z4981 u90 90),Z993,Z993⟩,⟨Z1593,Z5658,Z1593,Z1593⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7044 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5007,Z1027,Z1027⟩,⟨Z1617,(R (R Z5702 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2492 49),(R Z7142 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3675,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1159,(R Z5239 u90 90),Z1159,Z1159⟩,⟨Z1859,(R (R Z5853 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2668,Z7429,Z2668,Z2668⟩⟩,⟨⟨(R Z480 u14 14),Z3885,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1279,(R (R Z5378 u56 56) u120 120),Z1279,Z1279⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,⟨(R u126 Z2973 126),Z7576,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4720 u56 56) u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1489,Z5572,Z1489,Z1489⟩,⟨(R u107 Z2241 107),(R Z6784 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,Z7712,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z5031,Z1065,Z1065⟩,⟨(R u16 Z1641 16),Z5731,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2523 49),Z7201,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3739,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1180,Z5260,Z1180,Z1180⟩,⟨Z1884,(R Z5996 u94 94),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7457 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4204 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1325,Z5430,Z1325,Z1325⟩,⟨Z2077,Z6474,Z2077,Z2077⟩,⟨(R u107 Z3035 107),Z7612,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z908,Z4941,Z908,Z908⟩,⟨Z1524,(R Z5603 u90 90),Z1524,Z1524⟩,⟨(R u107 Z2274 107),Z6815,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3262,(R Z7780 u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,(R Z5195 u90 90),Z1097,Z1097⟩,⟨Z1754,(R (R Z5764 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z7242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨Z1196,Z5287,Z1196,Z1196⟩,⟨Z1955,Z6186,Z1955,Z1955⟩,⟨(R u126 Z2777 126),Z7484,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4428 u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1390 92),(R (R Z5484 u56 56) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2176,(R Z6580 u94 94),Z2176,Z2176⟩,⟨Z3089,Z7641,Z3089,Z3089⟩⟩,⟨⟨Z968,Z4959,Z968,Z968⟩,⟨Z1581,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z6854 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3306 126),(R Z7796 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3614,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u70 Z1133 70),Z5216,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u107 Z1815 107),(R (R Z5811 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z7411,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3854,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1228,(R Z5327 u90 90),Z1228,Z1228⟩,⟨Z2006,Z6346,Z2006,Z2006⟩,⟨(R Z2836 u120 120),(R Z7532 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z724,(R (R Z4576 u56 56) u120 120),Z724,Z724⟩,⟨(R u92 Z1457 92),Z5522,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2224 43),Z6670,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),Z7674,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1001,(R Z4986 u90 90),Z1001,Z1001⟩,⟨Z1601,Z5667,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7074,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5012,Z1031,Z1031⟩,⟨Z1621,Z5709,Z1621,Z1621⟩,⟨(R u113 Z2506 113),Z7152,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨Z1163,(R Z5244 u90 90),Z1163,Z1163⟩,⟨Z1867,(R (R Z5859 u56 56) u120 120),Z1867,Z1867⟩,⟨(R Z2675 u120 120),(R Z7435 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z489,Z4056,Z489,Z489⟩,⟨(R (R Z1301 u81 81) u90 90),Z5389,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2049,Z6438,Z2049,Z2049⟩,⟨(R u126 Z2984 126),Z7586,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4925,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1506,Z5580,Z1506,Z1506⟩,⟨(R u43 Z2245 43),Z6788,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3237,Z7730,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5038 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1660,Z5738,Z1660,Z1660⟩,⟨(R u49 Z2527 49),Z7215,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3760,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1184,Z5265,Z1184,Z1184⟩,⟨Z1888,Z6014,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7462,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1331 u28 28),(R Z5442 u90 90),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R Z2097 u72 72),Z6482,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u107 Z3045 107),Z7620,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4946,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5609 u90 90),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2278 107),Z6823,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3271,(R Z7784 u94 94),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,Z5202,Z1104,Z1104⟩,⟨Z1770,(R (R Z5779 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2575,(R Z7258 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z348 u72 72),Z3813,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1200,Z5295,Z1200,Z1200⟩,⟨(R Z1969 u6 6),Z6302,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2787,Z7489,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z634 45),(R Z4448 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1394 92),Z5494,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2195,(R Z6588 u94 94),Z2195,Z2195⟩,⟨(R u92 Z3094 92),(R Z7654 u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z983 u81 81),Z4963,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1585,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z6861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7826,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3632,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1143 u94 94),(R Z5222 u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1828 107),Z5823,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7416,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R Z1249 u120 120),(R (R Z5336 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2020,Z6356,Z2020,Z2020⟩,⟨(R u49 Z2902 49),(R Z7536 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z767,Z4632,Z767,Z767⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5537,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2228 107),(R Z6739 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3185 126),Z7684,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z1015 u28 28),Z4992,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1605,Z5682,Z1605,Z1605⟩,⟨(R u16 Z2451 16),Z7095,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1020 92),(R (R Z4998 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1610,Z5693,Z1610,Z1610⟩,⟨(R Z2482 u110 110),Z7115,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z177,Z3642,Z177,Z177⟩,⟨Z1152,(R (R Z5231 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1841,(R (R Z5832 u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2651 u56 56),Z7421,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,(R Z5349 u90 90),Z1254,Z1254⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨Z2942,Z7567,Z2942,Z2942⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨Z1467,(R (R Z5547 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R Z6755 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7701 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5018,Z1038,Z1038⟩,⟨Z1627,Z5719,Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7190,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3718,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1168,Z5252,Z1168,Z1168⟩,⟨Z1876,(R (R Z5870 u56 56) u120 120),Z1876,Z1876⟩,⟨(R Z2680 u120 120),Z7441,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4087,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1312,(R (R Z5404 u56 56) u120 120),Z1312,Z1312⟩,⟨(R u8 Z2056 8),(R Z6458 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u43 Z3005 43),(R Z7600 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨(R Z1514 u94 94),(R Z5589 u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),Z6800,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3246,(R Z7772 u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3555,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1089 u81 81),Z5046,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5744,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7227,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3769,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1189,Z5272,Z1189,Z1189⟩,⟨(R u45 Z1899 45),Z6124,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7474,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨(R Z1381 u28 28),(R (R Z5460 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6492,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3075 u28 28),Z7628,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z941,Z4952,Z941,Z941⟩,⟨Z1574,(R Z5617 u90 90),Z1574,Z1574⟩,⟨(R u45 Z2303 45),Z6837,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 Z3291 126),(R Z7789 u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u6 6),(R Z5209 u90 90),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1780,(R (R Z5792 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u49 Z2590 49),(R Z7263 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3821,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1207 8),(R (R Z5303 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u70 Z1979 70),Z6320,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2828,Z7507,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z657 109),Z4496,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1444 92),(R (R Z5503 u56 56) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2204 u110 110),(R Z6599 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u45 Z3117 45),(R Z7659 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z989,Z4976,Z989,Z989⟩,⟨Z1590,(R Z5651 u90 90),Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 Z1024 92),Z5003,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1614,(R (R Z5698 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2486 u80 80),(R Z7139 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z187,Z3671,Z187,Z187⟩,⟨Z1156,(R Z5236 u90 90),Z1156,Z1156⟩,⟨Z1851,(R (R Z5847 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2662,Z7426,Z2662,Z2662⟩⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,⟨Z1275,Z5364,Z1275,Z1275⟩,⟨Z2038,(R Z6416 u94 94),Z2038,Z2038⟩,⟨Z2966,Z7572,Z2966,Z2966⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4708,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1483,(R (R Z5562 u56 56) u120 120),Z1483,Z1483⟩,⟨(R u107 Z2238 107),Z6780,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,Z7706,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z1057,(R (R Z5025 u56 56) u120 120),Z1057,Z1057⟩,⟨Z1634,Z5727,Z1634,Z1634⟩,⟨(R u113 Z2518 113),Z7196,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1177,Z5257,Z1177,Z1177⟩,⟨Z1881,Z5982,Z1881,Z1881⟩,⟨(R u49 Z2694 49),(R Z7454 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4108 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1316,(R (R Z5414 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u8 Z2064 8),Z6468,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u107 Z3028 107),(R Z7604 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z905,Z4936,Z905,Z905⟩,⟨Z1518,(R Z5597 u90 90),Z1518,Z1518⟩,⟨(R u107 Z2271 107),Z6810,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3258,(R Z7777 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R Z1094 u81 81),(R (R Z5051 u56 56) u120 120),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1742,Z5751,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z7239 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1193,Z5277,Z1193,Z1193⟩,⟨(R u109 Z1931 109),Z6148,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7479,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4372 u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1387 92),(R (R Z5477 u56 56) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6530,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u92 Z3082 92),Z7636,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z960,Z4956,Z960,Z960⟩,⟨Z1578,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2312 45),(R Z6851 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3300,(R Z7793 u94 94),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z139,Z3609,Z139,Z139⟩,⟨(R u70 Z1127 70),Z5213,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u43 Z1792 43),(R (R Z5803 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R Z7402 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3845,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1215 8),(R (R Z5309 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1988 70),Z6334,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2833,Z7516,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4540 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1448 92),(R Z5515 u90 90),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2213 43),Z6648,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7668,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z995,(R Z4982 u90 90),Z995,Z995⟩,⟨Z1594,(R (R Z5659 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7069,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R (R Z5008 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1618,(R (R Z5704 u56 56) u120 120),Z1618,Z1618⟩,⟨(R u49 Z2495 49),(R Z7144 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z191,Z3680,Z191,Z191⟩,⟨Z1160,(R Z5241 u90 90),Z1160,Z1160⟩,⟨Z1862,Z5854,Z1862,Z1862⟩,⟨Z2669,Z7430,Z2669,Z2669⟩⟩,⟨⟨(R Z484 u14 14),Z3886,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1292,Z5385,Z1292,Z1292⟩,⟨Z2046,Z6428,Z2046,Z2046⟩,⟨Z2975,Z7577,Z2975,Z2975⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4921,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1490,(R (R Z5573 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,⟨Z3234,Z7716,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R (R Z5032 u56 56) u120 120),Z1067,Z1067⟩,⟨(R Z1647 u28 28),Z5732,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u49 Z2524 49),Z7203,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3756,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1181,Z5262,Z1181,Z1181⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7458 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4212,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1326,(R Z5432 u90 90),Z1326,Z1326⟩,⟨Z2080,Z6476,Z2080,Z2080⟩,⟨(R u107 Z3037 107),Z7616,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z922,Z4942,Z922,Z922⟩,⟨Z1530,(R (R (R Z5604 u56 56) u90 90) u120 120),Z1530,Z1530⟩,⟨(R u107 Z2275 107),Z6818,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3263,(R Z7781 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1099,Z5198,Z1099,Z1099⟩,⟨Z1755,(R (R Z5770 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z345,Z3800,Z345,Z345⟩,⟨Z1197,(R (R Z5288 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1964,Z6191,Z1964,Z1964⟩,⟨(R u126 Z2778 126),Z7485,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4432 u90 90),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1391 92),Z5485,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2177,(R Z6582 u94 94),Z2177,Z2177⟩,⟨(R u92 Z3091 92),Z7642,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z969,Z4960,Z969,Z969⟩,⟨Z1582,(R Z5638 u90 90),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z6855 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3309,Z7797,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z156,Z3616,Z156,Z156⟩,⟨Z1134,(R (R Z5218 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u107 Z1818 107),(R (R Z5813 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7412,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3858,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1229,Z5330,Z1229,Z1229⟩,⟨Z2015,Z6348,Z2015,Z2015⟩,⟨(R Z2837 u120 120),(R Z7533 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4580,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1458 92),(R (R Z5528 u56 56) u120 120),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u43 Z2225 43),Z6672,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),Z7677,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1002,(R (R (R Z4987 u56 56) u90 90) u120 120),Z1002,Z1002⟩,⟨Z1602,(R (R Z5668 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7076,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1032 92),Z5013,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1622,Z5711,Z1622,Z1622⟩,⟨(R u113 Z2507 113),Z7158,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨Z1869,Z5861,Z1869,Z1869⟩,⟨(R Z2676 u120 120),Z7436,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4060,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5392,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2050,Z6442,Z2050,Z2050⟩,⟨Z2986,Z7587,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R (R Z5581 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u43 Z2246 43),Z6789,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3238,Z7732,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5039,Z1076,Z1076⟩,⟨(R u92 Z1669 92),(R (R Z5739 u56 56) u120 120),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u49 Z2528 49),Z7216,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1185,Z5267,Z1185,Z1185⟩,⟨Z1889,Z6110,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7464,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨(R (R Z2098 u72 72) u120 120),Z6484,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z3047,Z7622,Z3047,Z3047⟩⟩,⟨⟨(R Z932 u81 81),Z4947,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5611 u90 90),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2297 45),Z6824,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3274,(R Z7785 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,Z5203,Z1106,Z1106⟩,⟨Z1771,Z5780,Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z7259 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3816,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨Z1970,Z6304,Z1970,Z1970⟩,⟨Z2807,(R Z7492 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4452 u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u92 Z1395 92),(R (R Z5495 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2197,(R Z6590 u94 94),Z2197,Z2197⟩,⟨(R u92 Z3096 92),(R Z7655 u94 94),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R Z984 u81 81),Z4965,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1586,(R Z5644 u90 90),Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z6863,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨(R u107 Z1830 107),(R (R Z5824 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7417,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5341 u90 90),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2021,(R Z6366 u94 94),Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R Z7537 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4636 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u92 (R Z1462 u90 90) 92),(R (R Z5538 u56 56) u120 120),(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨(R u107 Z2229 107),Z6740,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3186 126),(R Z7697 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1016,Z4993,Z1016,Z1016⟩,⟨Z1606,(R (R Z5683 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u16 Z2454 16),(R Z7098 u94 94),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,Z4999,Z1021,Z1021⟩,⟨Z1611,(R (R Z5694 u56 56) u120 120),Z1611,Z1611⟩,⟨(R (R Z2483 u80 80) u110 110),Z7120,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z181,Z3652,Z181,Z181⟩,⟨Z1153,Z5232,Z1153,Z1153⟩,⟨Z1847,(R (R Z5834 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2652,Z7422,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1255,(R Z5351 u90 90),Z1255,Z1255⟩,⟨Z2032,Z6404,Z2032,Z2032⟩,⟨Z2946,(R Z7569 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4680 u56 56) u120 120),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1468,Z5548,Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6756,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7702 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5020,Z1042,Z1042⟩,⟨(R u16 Z1628 16),(R (R Z5721 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2513 113),Z7191,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨Z1877,Z5970,Z1877,Z1877⟩,⟨Z2681,Z7442,Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),Z4104,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1313,(R (R Z5408 u56 56) u120 120),Z1313,Z1313⟩,⟨(R u8 Z2058 8),(R Z6460 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u43 Z3009 43),(R Z7601 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨(R Z1515 u94 94),(R Z5593 u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2252 43),Z6801,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3250,(R Z7773 u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u81 81),(R (R Z5047 u56 56) u120 120),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5746,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7229 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z3773,Z315,Z315⟩,⟨Z1190,(R (R Z5273 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 Z1918 109),(R Z6134 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7475,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z567,(R (R Z4300 u56 56) u120 120),Z567,Z567⟩,⟨(R Z1382 u28 28),Z5468,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6500 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3076 u28 28),Z7629,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z957,(R Z4953 u90 90),Z957,Z957⟩,⟨Z1575,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2306 45),(R Z6848 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3293 126),(R Z7790 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,Z5210,Z1122,Z1122⟩,⟨Z1781,Z5795,Z1781,Z1781⟩,⟨(R u49 Z2591 49),(R Z7264 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3823,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1209 8),Z5304,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1981,Z6326,Z1981,Z1981⟩,⟨Z2830,Z7510,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4500 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1445 92),(R (R Z5505 u56 56) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2206 u110 110),(R Z6600 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u45 Z3121 45),Z7661,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z990,(R Z4979 u90 90),Z990,Z990⟩,⟨Z1591,Z5653,Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6872,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,Z5004,Z1025,Z1025⟩,⟨Z1615,Z5699,Z1615,Z1615⟩,⟨(R u49 Z2490 49),(R Z7140 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3672,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1157,(R Z5237 u90 90),Z1157,Z1157⟩,⟨Z1853,(R (R Z5849 u56 56) u120 120),Z1853,Z1853⟩,⟨Z2663,Z7427,Z2663,Z2663⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1276,Z5368,Z1276,Z1276⟩,⟨Z2041,Z6418,Z2041,Z2041⟩,⟨(R Z2968 u62 62),Z7573,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4711 u56 56) u120 120),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1487,Z5563,Z1487,Z1487⟩,⟨(R u107 Z2239 107),Z6781,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3220,Z7710,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z5026,Z1063,Z1063⟩,⟨(R u16 Z1639 16),(R (R Z5728 u56 56) u120 120),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7199,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1178,Z5258,Z1178,Z1178⟩,⟨Z1882,Z5984,Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z7455 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4120,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1317,Z5426,Z1317,Z1317⟩,⟨(R u8 Z2067 8),Z6470,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u107 Z3031 107),Z7607,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z906,(R Z4939 u90 90),Z906,Z906⟩,⟨Z1520,(R Z5598 u90 90),Z1520,Z1520⟩,⟨(R u107 Z2272 107),Z6812,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3260,(R Z7778 u94 94),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5053 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1748,(R (R Z5757 u56 56) u120 120),Z1748,Z1748⟩,⟨(R u113 Z2553 113),Z7240,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z342,Z3795,Z342,Z342⟩,⟨Z1194,(R (R Z5281 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1939,Z6160,Z1939,Z1939⟩,⟨(R u126 Z2768 126),Z7482,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z599 92),Z4384,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1388 92),Z5478,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2155,(R Z6572 u94 94),Z2155,Z2155⟩,⟨(R u92 Z3085 92),Z7637,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z962,Z4957,Z962,Z962⟩,⟨Z1579,(R Z5631 u90 90),Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R Z6852 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3302 126),(R Z7794 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨(R u43 Z1793 43),(R (R Z5807 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),Z7405,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3847,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1218 8),Z5311,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1990 u110 110),Z6336,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2834 u120 120),Z7520,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4560,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u92 Z1449 92),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2222 43),Z6664,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7669,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z996,(R Z4983 u90 90),Z996,Z996⟩,⟨Z1599,Z5660,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7070,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1029 92),Z5009,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1619,Z5706,Z1619,Z1619⟩,⟨(R u49 Z2499 49),Z7146,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3684,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1161,(R Z5242 u90 90),Z1161,Z1161⟩,⟨Z1863,Z5856,Z1863,Z1863⟩,⟨Z2670,Z7432,Z2670,Z2670⟩⟩,⟨⟨(R Z485 u14 14),Z3888,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1293,(R (R Z5386 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2047,Z6430,Z2047,Z2047⟩,⟨(R u126 Z2978 126),(R Z7579 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z796 16),Z4922,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1492,(R (R Z5577 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u43 Z2243 43),Z6786,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3235,Z7720,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,Z5033,Z1068,Z1068⟩,⟨(R u92 Z1656 92),(R (R Z5734 u56 56) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2525 49),Z7204,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3758,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7459 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4216,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1327,(R Z5434 u90 90),Z1327,Z1327⟩,⟨Z2086,Z6478,Z2086,Z2086⟩,⟨(R u107 Z3042 107),Z7618,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z925,Z4943,Z925,Z925⟩,⟨(R Z1540 u14 14),(R Z5605 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 Z2276 107),(R Z6820 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3264,(R Z7782 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1100,Z5199,Z1100,Z1100⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7247,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3810,Z346,Z346⟩,⟨Z1198,Z5289,Z1198,Z1198⟩,⟨(R Z1965 u6 6),Z6298,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2780 126),Z7486,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4436 u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1392 92),(R (R Z5490 u56 56) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2178,(R Z6584 u94 94),Z2178,Z2178⟩,⟨Z3092,(R Z7652 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z980,Z4961,Z980,Z980⟩,⟨Z1583,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3315 u120 120),Z7819,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3619,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u70 Z1137 70),Z5219,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1819 107),Z5815,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7414 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3859,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1232,Z5331,Z1232,Z1232⟩,⟨Z2017,Z6350,Z2017,Z2017⟩,⟨(R Z2838 u120 120),(R Z7534 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z750,Z4588,Z750,Z750⟩,⟨(R u92 Z1459 92),Z5529,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2226 107),Z6696,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7678,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1005,(R Z4988 u90 90),Z1005,Z1005⟩,⟨Z1603,Z5671,Z1603,Z1603⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7078,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1033 92),Z5015,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1623,Z5712,Z1623,Z1623⟩,⟨(R u113 Z2508 113),Z7159,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3712,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1165,Z5248,Z1165,Z1165⟩,⟨Z1870,(R (R Z5863 u56 56) u120 120),Z1870,Z1870⟩,⟨(R Z2677 u120 120),Z7437,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4065,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5393 u56 56) u120 120),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2051,Z6446,Z2051,Z2051⟩,⟨(R u126 Z2989 126),(R Z7597 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4927,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,(R (R Z5583 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u43 Z2248 43),Z6791,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3239,(R Z7769 u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R (R Z1675 u80 80) u94 94),Z5740,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),(R Z7218 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3763,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1186,Z5268,Z1186,Z1186⟩,⟨Z1890,Z6116,Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z7466,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4240 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1371,(R (R Z5450 u56 56) u120 120),Z1371,Z1371⟩,⟨(R (R Z2099 u72 72) u120 120),Z6486,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z3052,Z7623,Z3052,Z3052⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4948 u56 56) u120 120),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5612 u90 90),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2299 45),Z6825,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3283,(R Z7786 u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R (R Z5204 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1772,Z5782,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z7260 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3817,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1203,(R (R Z5299 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u70 Z1973 70),Z6308,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2809 u56 56),Z7501,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1397,(R (R Z5499 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2201,(R Z6596 u94 94),Z2201,Z2201⟩,⟨(R u92 Z3098 92),(R Z7656 u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z985 u81 81),Z4968,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1587,(R Z5646 u90 90),Z1587,Z1587⟩,⟨(R u109 Z2327 109),Z6864,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩⟩,⟨⟨⟨Z165,Z3635,Z165,Z165⟩,⟨Z1149,Z5224,Z1149,Z1149⟩,⟨Z1833,(R (R Z5828 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2648,Z7418,Z2648,Z2648⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5342 u90 90),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2023,(R Z6368 u94 94),Z2023,Z2023⟩,⟨(R u113 Z2928 113),(R Z7538 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4660 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5539,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u107 Z2230 107),Z6741,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),(R Z7698 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u92 Z1017 92),Z4994,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1607,Z5684,Z1607,Z1607⟩,⟨(R u16 Z2455 16),Z7103,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1022,Z5001,Z1022,Z1022⟩,⟨Z1612,Z5695,Z1612,Z1612⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7137 u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z182,Z3653,Z182,Z182⟩,⟨Z1154,Z5234,Z1154,Z1154⟩,⟨Z1849,(R (R Z5839 u56 56) u120 120),Z1849,Z1849⟩,⟨(R Z2653 u56 56),Z7423,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1258,Z5356,Z1258,Z1258⟩,⟨Z2034,Z6406,Z2034,Z2034⟩,⟨Z2956,Z7570,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4696 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,Z5550,Z1471,Z1471⟩,⟨(R u107 Z2236 107),Z6758,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7703 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5021,Z1044,Z1044⟩,⟨Z1629,Z5722,Z1629,Z1629⟩,⟨(R u113 Z2515 113),(R Z7193 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,(R (R Z5254 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1879,Z5972,Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7443,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,(R (R Z4105 u56 56) u120 120),Z512,Z512⟩,⟨Z1314,Z5409,Z1314,Z1314⟩,⟨Z2060,Z6464,Z2060,Z2060⟩,⟨(R u43 Z3015 43),(R Z7602 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z898,(R (R Z4933 u56 56) u120 120),Z898,Z898⟩,⟨(R Z1516 u94 94),(R (R (R Z5594 u56 56) u90 90) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2269 107),Z6806,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3252,(R Z7775 u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z5048,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5747 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7234,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3774,Z320,Z320⟩,⟨Z1191,Z5274,Z1191,Z1191⟩,⟨(R u109 Z1924 109),Z6140,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2757 u56 56),Z7477,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4336,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1383 u28 28),(R (R Z5469 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6510,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3077 u28 28),Z7632,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨Z958,Z4954,Z958,Z958⟩,⟨Z1576,(R Z5624 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z6849 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3294 126),(R Z7791 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3606,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1124 70),Z5211,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1782,(R (R Z5798 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z7398,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3825,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1212,Z5306,Z1212,Z1212⟩,⟨(R u70 Z1982 70),Z6328,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2831,(R Z7513 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u109 Z660 109),Z4516,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1446 92),Z5507,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2211 43),Z6620,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7663,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z992,(R Z4980 u90 90),Z992,Z992⟩,⟨Z1592,Z5657,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6873,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 Z1026 92),Z5006,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1616,Z5701,Z1616,Z1616⟩,⟨(R u49 Z2491 49),(R Z7141 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3674,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R Z5238 u90 90),Z1158,Z1158⟩,⟨Z1856,Z5851,Z1856,Z1856⟩,⟨Z2664,Z7428,Z2664,Z2664⟩⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,⟨Z1278,Z5373,Z1278,Z1278⟩,⟨Z2043,Z6422,Z2043,Z2043⟩,⟨(R Z2971 u62 62),Z7574,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4712 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1488,(R (R Z5568 u56 56) u120 120),Z1488,Z1488⟩,⟨(R u107 Z2240 107),Z6782,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3229,Z7711,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,Z5028,Z1064,Z1064⟩,⟨Z1640,Z5729,Z1640,Z1640⟩,⟨Z2522,Z7200,Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3738,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1179,Z5259,Z1179,Z1179⟩,⟨Z1883,(R Z5994 u94 94),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z7456 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4192,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1324,(R (R Z5427 u56 56) u120 120),Z1324,Z1324⟩,⟨Z2076,Z6472,Z2076,Z2076⟩,⟨(R u107 Z3033 107),Z7608,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z907,Z4940,Z907,Z907⟩,⟨Z1521,(R Z5602 u90 90),Z1521,Z1521⟩,⟨(R u107 Z2273 107),Z6814,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3261,(R Z7779 u94 94),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5055,Z1096,Z1096⟩,⟨Z1749,Z5763,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z7241,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3797,Z343,Z343⟩,⟨Z1195,Z5282,Z1195,Z1195⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u126 Z2769 126),Z7483,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4408 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1389 92),Z5480,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2175,(R Z6578 u94 94),Z2175,Z2175⟩,⟨(R u92 Z3087 92),Z7640,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z967,Z4958,Z967,Z967⟩,⟨Z1580,(R Z5632 u90 90),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R Z6853 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3303 126),(R Z7795 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3613,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u70 Z1131 70),Z5215,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1807,Z5808,Z1807,Z1807⟩,⟨(R u113 Z2612 113),Z7406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3848,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1223 u56 56),(R (R Z5323 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,Z6344,Z1996,Z1996⟩,⟨(R Z2835 u120 120),(R Z7531 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4572,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u92 Z1456 92),Z5521,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2223 43),Z6668,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7673,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z999,(R Z4985 u90 90),Z999,Z999⟩,⟨Z1600,Z5662,Z1600,Z1600⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1030 92),Z5011,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1620,Z5708,Z1620,Z1620⟩,⟨(R u49 Z2505 49),Z7149,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3707,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1162,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1162,Z1162⟩,⟨Z1866,(R (R Z5857 u56 56) u120 120),Z1866,Z1866⟩,⟨Z2674,Z7433,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z486 78),Z3889,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1299,Z5387,Z1299,Z1299⟩,⟨Z2048,Z6434,Z2048,Z2048⟩,⟨(R u126 Z2983 126),Z7582,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4924 u90 90),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1503,Z5578,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6787,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3236,Z7721,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3540,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1070,Z5037,Z1070,Z1070⟩,⟨(R u92 Z1658 92),Z5735,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2526 49),(R Z7206 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3759,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1183,(R (R Z5264 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1887,Z6012,Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7460 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1330 u28 28),(R (R (R Z5439 u56 56) u90 90) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2096 u120 120),Z6480,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3044 107),Z7619,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4944,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1541 u62 62),(R Z5608 u90 90),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2277 107),Z6822,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3270,(R Z7783 u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5201,Z1102,Z1102⟩,⟨Z1768,(R (R Z5775 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7257 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1199,(R (R Z5294 u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z1967 u6 6),Z6300,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2783 u120 120),Z7488,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z618,(R Z4440 u90 90),Z618,Z618⟩,⟨(R u92 Z1393 92),Z5491,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2179,(R Z6586 u94 94),Z2179,Z2179⟩,⟨(R u92 Z3093 92),(R Z7653 u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z981,(R (R Z4962 u56 56) u120 120),Z981,Z981⟩,⟨Z1584,(R Z5640 u90 90),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6860,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7822,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3620,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u70 Z1140 70),Z5221,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1827 107),(R (R Z5819 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7415,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3860,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1238,Z5335,Z1238,Z1238⟩,⟨Z2018,Z6354,Z2018,Z2018⟩,⟨Z2893,(R Z7535 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z764,(R (R Z4608 u56 56) u120 120),Z764,Z764⟩,⟨(R u92 (R Z1460 u90 90) 92),Z5532,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2227 107),Z6735,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7683,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1008,Z4991,Z1008,Z1008⟩,⟨Z1604,(R (R Z5676 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2435,(R Z7086 u94 94),Z2435,Z2435⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5016,Z1034,Z1034⟩,⟨Z1624,(R (R Z5713 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2509 113),Z7162,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3715,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1166,Z5249,Z1166,Z1166⟩,⟨Z1873,(R (R Z5865 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2678,Z7438,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z498 78),Z4084,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5399 u56 56) u120 120),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u8 Z2053 8),Z6448,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2996 u90 90),(R Z7598 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4928,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z5585,Z1510,Z1510⟩,⟨(R u43 Z2249 43),Z6794,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3242,(R Z7770 u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3551,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1082,(R (R Z5043 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7223,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3765,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1187,Z5269,Z1187,Z1187⟩,⟨(R u45 Z1892 45),Z6118,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z7468,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4244,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1374,Z5453,Z1374,Z1374⟩,⟨(R (R Z2100 u72 72) u120 120),Z6488,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3063,Z7626,Z3063,Z3063⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z4949,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1572,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z6830 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3286 u56 56) u62 62),(R Z7787 u94 94),(R (R Z3286 u56 56) u62 62),(R (R Z3286 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,Z5207,Z1110,Z1110⟩,⟨Z1778,(R (R Z5783 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R Z7261 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3818,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u8 Z1204 8),Z5300,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1975,(R Z6314 u94 94),Z1975,Z1975⟩,⟨(R Z2810 u56 56),(R Z7503 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4460 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1403,Z5500,Z1403,Z1403⟩,⟨(R Z2202 u110 110),(R Z6597 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3099,(R Z7657 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z986 u81 81),Z4974,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1588,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1588,Z1588⟩,⟨(R (R u109 Z2328 109) u110 110),Z6869,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3322⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z1150,Z5225,Z1150,Z1150⟩,⟨Z1837,Z5829,Z1837,Z1837⟩,⟨(R Z2649 u56 56),Z7419,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5347 u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2025,Z6372,Z2025,Z2025⟩,⟨(R u113 Z2934 113),Z7552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4661,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 (R Z1465 u90 90) 92),Z5541,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),(R Z7699 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1018,Z4996,Z1018,Z1018⟩,⟨Z1608,Z5686,Z1608,Z1608⟩,⟨Z2456,(R Z7109 u94 94),Z2456,Z2456⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37004 ok37004)
