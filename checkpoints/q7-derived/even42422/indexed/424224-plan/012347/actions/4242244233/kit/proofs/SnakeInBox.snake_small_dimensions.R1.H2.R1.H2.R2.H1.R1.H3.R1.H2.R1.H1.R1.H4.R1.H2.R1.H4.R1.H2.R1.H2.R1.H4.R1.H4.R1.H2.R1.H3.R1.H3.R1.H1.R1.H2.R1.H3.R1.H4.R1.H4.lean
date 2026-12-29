import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s25439 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13421544225816) (lf 3589) (lf 3589)) (node (lf 10766857) (lf 12392068042780) (lf 10766857) (lf 10766857)) (node (lf 62233291) (lf 32804497464) (lf 62233291) (lf 62233291)) (node (lf 32139746991) (lf 9023580025183294) (lf 32139746991) (lf 32139746991))) (node (node (lf 22722978441) (lf 22591371304) (lf 22722978441) (lf 22722978441)) (node (lf 21009) (lf 6415121812836382) (lf 21009) (lf 21009)) (node (lf 8599858840176788) (lf 8316450161850382) (lf 8599858840176788) (lf 8599858840176788)) (lf 126583)) (node (node (lf 27955371144) (lf 5921851526102032) (lf 27955371144) (lf 27955371144)) (node (lf 7664849433) (lf 7190003980462120) (lf 7664849433) (lf 7664849433)) (node (lf 32815693) (lf 9018903611069476) (lf 32815693) (lf 32815693)) (lf 17346916977)) (node (node (lf 16530959) (lf 8948395816800280) (lf 16530959) (lf 16530959)) (node (lf 67206332) (lf 29966233608) (lf 67206332) (lf 67206332)) (node (lf 6489413298765219912) (lf 7331291494119466) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 209221))) (node (node (node (lf 99987) (lf 17476664491032) (lf 99987) (lf 99987)) (node (lf 31182899336) (lf 17065815596060) (lf 31182899336) (lf 31182899336)) (node (lf 8389164252632262) (lf 16247781644368) (lf 8389164252632262) (lf 8389164252632262)) (lf 15195230801)) (node (node (lf 40705675) (lf 24470419510) (lf 40705675) (lf 40705675)) (node (lf 15718443571) (lf 11978427882526) (lf 15718443571) (lf 15718443571)) (node (lf 126663) (lf 8596276678510612) (lf 126663) (lf 126663)) (lf 16271069753)) (node (node (lf 28635900563) (lf 8948807059921936) (lf 28635900563) (lf 28635900563)) (node (lf 49637019) (lf 12392892229678) (lf 49637019) (lf 49637019)) (node (lf 117443) (lf 16789594468388) (lf 117443) (lf 117443)) (lf 208137)) (node (node (lf 18979) (lf 12389939439640) (lf 18979) (lf 18979)) (node (lf 28642216581) (lf 14523743364132) (lf 28642216581) (lf 28642216581)) (node (lf 32407655081) (lf 8599303288299562) (lf 32407655081) (lf 32407655081)) (lf 207763))) (node (node (node (lf 43330181) (lf 28505319452) (lf 43330181) (lf 43330181)) (node (lf 89647) (lf 16517131430940) (lf 89647) (lf 89647)) (node (lf 29663761) (lf 6625950216243208) (lf 29663761) (lf 29663761)) (lf 16593399697616)) (node (node (lf 4865508142411944966) (lf 17487002139760) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5552520258378024980) (lf 8949358694788126) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 65385161) (lf 9019451219403796) (lf 65385161) (lf 65385161)) (lf 128635)) (node (node (lf 40185479) (lf 10878086297624) (lf 40185479) (lf 40185479)) (node (lf 32799285) (lf 14180403944500) (lf 32799285) (lf 32799285)) (node (lf 28625477) (lf 8317827504185380) (lf 28625477) (lf 28625477)) (lf 207141)) (node (node (lf 15690632610948) (lf 8458288505067544) (lf 15690632610948) (lf 15690632610948)) (node (lf 14114132551) (lf 29974097958) (lf 14114132551) (lf 14114132551)) (node (lf 65918635) (lf 8316454993688626) (lf 65918635) (lf 65918635)) (lf 205173))) (node (node (node (lf 70153) (lf 14044987168798) (lf 70153) (lf 70153)) (node (lf 32123999911) (lf 14596199980060) (lf 32123999911) (lf 32123999911)) (node (lf 108227) (lf 9023435338471432) (lf 108227) (lf 108227)) (lf 16807938645)) (node (node (lf 27829026447) (lf 8736188997316624) (lf 27829026447) (lf 27829026447)) (node (lf 7664854567) (lf 8458839066191902) (lf 7664854567) (lf 7664854567)) (node (lf 128735) (lf 6696460157996068) (lf 128735) (lf 128735)) (lf 13449243308649534)) (node (node (lf 29165431433) (lf 6414433812757528) (lf 29165431433) (lf 29165431433)) (node (lf 50163359) (lf 8458432386473032) (lf 50163359) (lf 50163359)) (node (lf 27577895) (lf 7331290957248550) (lf 27577895) (lf 27577895)) (lf 210231)) (node (node (lf 31050256007) (lf 17062863892504) (lf 31050256007) (lf 31050256007)) (node (lf 8177095005538440) (lf 16383600024618) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17075330667) (lf 16386939738168) (lf 17075330667) (lf 17075330667)) (lf 211867)))) (node (node (node (node (lf 71301) (lf 12528862129176) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 14178781253660) (lf 14103628297) (lf 14103628297)) (node (lf 58038981) (lf 14527776202812) (lf 58038981) (lf 58038981)) (node (lf 34288279215) (lf 9023170124238928) (lf 34288279215) (lf 34288279215))) (node (node (lf 5921439234722948) (lf 13770113454126) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 91699) (lf 7470652983365662) (lf 91699) (lf 91699)) (node (lf 60999) (lf 8388193296097294) (lf 60999) (lf 60999)) (lf 65400563)) (node (node (lf 47000211) (lf 7047751441333264) (lf 47000211) (lf 47000211)) (node (lf 16255314473) (lf 14041354377256) (lf 16255314473) (lf 16255314473)) (node (lf 58042572) (lf 7330603494040612) (lf 58042572) (lf 58042572)) (lf 34560930545)) (node (node (lf 15281266963606) (lf 7471064494922776) (lf 15281266963606) (lf 15281266963606)) (node (lf 35395) (lf 14522663851022) (lf 35395) (lf 35395)) (node (lf 6489413298765205544) (lf 8597928898754602) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 210255))) (node (node (node (lf 9703941) (lf 22591328284) (lf 9703941) (lf 9703941)) (node (lf 61693611) (lf 13768073439260) (lf 61693611) (lf 61693611)) (node (lf 8389164117101710) (lf 16799283079276) (lf 8389164117101710) (lf 8389164117101710)) (lf 29676113)) (node (node (lf 53813899) (lf 16519569137736) (lf 53813899) (lf 53813899)) (node (lf 15717393957) (lf 7190002638284830) (lf 15717393957) (lf 15717393957)) (node (lf 111193) (lf 6274520420209684) (lf 111193) (lf 111193)) (lf 6777925770114281528)) (node (node (lf 28635900549) (lf 8738250581634064) (lf 28635900549) (lf 28635900549)) (node (lf 50161323) (lf 8953346571952174) (lf 50161323) (lf 50161323)) (node (lf 118467) (lf 8316453114640420) (lf 118467) (lf 118467)) (lf 205077)) (node (node (lf 84643) (lf 7471614250740760) (lf 84643) (lf 84643)) (node (lf 8036632797480068) (lf 14525085546532) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8460291869348008) (lf 9023165023965226) (lf 8460291869348008) (lf 8460291869348008)) (lf 217441))) (node (node (node (lf 10228231) (lf 42792988) (lf 10228231) (lf 10228231)) (node (lf 29122091) (lf 14045636759580) (lf 29122091) (lf 29122091)) (node (lf 28105874065) (lf 11425701448712) (lf 28105874065) (lf 28105874065)) (lf 30729779)) (node (node (lf 23526186635) (lf 34142485628) (lf 23526186635) (lf 23526186635)) (node (lf 32930883237) (lf 8739489411272734) (lf 32930883237) (lf 32930883237)) (node (lf 63069) (lf 16787446984724) (lf 63069) (lf 63069)) (lf 130811)) (node (node (lf 41758343) (lf 12527360030744) (lf 41758343) (lf 41758343)) (node (lf 97855) (lf 8742241143152692) (lf 97855) (lf 97855)) (node (lf 26511909) (lf 8601226628356132) (lf 26511909) (lf 26511909)) (lf 204071)) (node (node (lf 7394316839) (lf 7473263518194712) (lf 7394316839) (lf 7394316839)) (node (lf 14114132489) (lf 16246160021542) (lf 14114132489) (lf 14114132489)) (node (lf 16806894157) (lf 9023990731434034) (lf 16806894157) (lf 16806894157)) (lf 214393))) (node (node (node (lf 4758337233298133510) (lf 16514593382430) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 32128196263) (lf 16521157978140) (lf 32128196263) (lf 32128196263)) (node (lf 15725791765) (lf 5992632319232014) (lf 15725791765) (lf 15725791765)) (lf 33484564149)) (node (node (lf 7259959083474566) (lf 11564209944592) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 5588619561984085014) (lf 8742238190362654) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108187) (lf 8385310030842916) (lf 108187) (lf 108187)) (lf 34560929471)) (node (node (lf 14863981684872) (lf 7469964983286808) (lf 14863981684872) (lf 14863981684872)) (node (lf 66944671) (lf 8742245438120020) (lf 66944671) (lf 66944671)) (node (lf 64869095) (lf 12254898578474) (lf 64869095) (lf 64869095)) (lf 201017)) (node (node (lf 8104385361822854) (lf 11978407427100) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 20748875) (lf 17620550615082) (lf 20748875) (lf 20748875)) (node (lf 17074789935) (lf 8317006091683900) (lf 17074789935) (lf 17074789935)) (lf 219519)))) (node (node (node (node (lf 71303) (lf 14182424550424) (lf 71303) (lf 71303)) (node (lf 14107824649) (lf 22581104668) (lf 14107824649) (lf 14107824649)) (node (lf 14919441991) (lf 16246165788732) (lf 14919441991) (lf 14919441991)) (node (lf 8953355324464302) (lf 8390129521055848) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 7048439728771718) (lf 26218133550) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 63793843) (lf 8948396622106654) (lf 63793843) (lf 63793843)) (node (lf 111303) (lf 6274108103346196) (lf 111303) (lf 111303)) (lf 66973427)) (node (node (lf 11416121877) (lf 8455126335372304) (lf 11416121877) (lf 11416121877)) (node (lf 5624718383880622104) (lf 8742239532539944) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 66129) (lf 9019453366887460) (lf 66129) (lf 66129)) (lf 34560667888)) (node (node (lf 8141337) (lf 8948808133663768) (lf 8141337) (lf 8141337)) (node (lf 100933) (lf 14521860114452) (lf 100933) (lf 100933)) (node (lf 33481412265) (lf 8175853869497386) (lf 33481412265) (lf 33481412265)) (lf 211285))) (node (node (node (lf 18106885) (lf 24201947164) (lf 18106885) (lf 18106885)) (node (lf 31275) (lf 16516862994460) (lf 31275) (lf 31275)) (node (lf 21274185) (lf 5780425768183816) (lf 21274185) (lf 21274185)) (lf 34557255405)) (node (node (lf 53551242) (lf 27431598156) (lf 53551242) (lf 53551242)) (node (lf 15719494197) (lf 8738115021727774) (lf 15719494197) (lf 15719494197)) (node (lf 45641) (lf 7330051590738964) (lf 45641) (lf 45641)) (lf 34559355625)) (node (node (lf 7471476828873860) (lf 13763255242768) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 65889963) (lf 8456780434664500) (lf 65889963) (lf 65889963)) (node (lf 120483) (lf 8316590553594916) (lf 120483) (lf 120483)) (lf 212253)) (node (node (lf 84517) (lf 8949357889481752) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 15972892200996) (lf 54366919) (lf 54366919)) (node (lf 29152811) (lf 9023577340828714) (lf 29152811) (lf 29152811)) (lf 201065))) (node (node (node (lf 43848327) (lf 13422887981086) (lf 43848327) (lf 43848327)) (node (lf 16539151) (lf 17069305270300) (lf 16539151) (lf 16539151)) (node (lf 28105347729) (lf 11700579357704) (lf 28105347729) (lf 28105347729)) (lf 64874163)) (node (node (lf 27821153927) (lf 6132545443344400) (lf 27821153927) (lf 27821153927)) (node (lf 32932981397) (lf 8458289310373918) (lf 32932981397) (lf 32932981397)) (node (lf 63051) (lf 8598063384919060) (lf 63051) (lf 63051)) (lf 16807942717)) (node (node (lf 78361) (lf 14588952197144) (lf 78361) (lf 78361)) (node (lf 17062190623) (lf 8953897133076532) (lf 17062190623) (lf 17062190623)) (node (lf 61196965) (lf 8315216432485414) (lf 61196965) (lf 61196965)) (lf 220461)) (node (node (lf 5299825683971458054) (lf 8951007156935704) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31327621829) (lf 14525087119402) (lf 31327621829) (lf 31327621829)) (node (lf 32823885) (lf 16792815695928) (lf 32823885) (lf 32823885)) (lf 201607))) (node (node (node (lf 27015844487) (lf 21918971934) (lf 27015844487) (lf 27015844487)) (node (lf 16380782793894) (lf 17074673999900) (lf 16380782793894) (lf 16380782793894)) (node (lf 29181184661) (lf 8385169639098382) (lf 29181184661) (lf 29181184661)) (lf 33484548789)) (node (node (lf 8719) (lf 13763241588752) (lf 8719) (lf 8719)) (node (lf 16930540709030) (lf 8953894180286494) (lf 16930540709030) (lf 16930540709030)) (node (lf 8811378329097370) (lf 11704337454116) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024756338244798)) (node (node (lf 41760395) (lf 8947708622027800) (lf 41760395) (lf 41760395)) (node (lf 50159263) (lf 8953901428043860) (lf 50159263) (lf 50159263)) (node (lf 62770855) (lf 12942094397482) (lf 62770855) (lf 62770855)) (lf 197951)) (node (node (lf 10767909) (lf 14039999593500) (lf 10767909) (lf 10767909)) (node (lf 54367883) (lf 14525089216562) (lf 54367883) (lf 54367883)) (node (lf 34288819943) (lf 8599305704218684) (lf 34288819943) (lf 34288819943)) (lf 26210220048)))) (node (node (node (node (lf 75403) (lf 16518886776856) (lf 75403) (lf 75403)) (node (lf 31317117577) (lf 14042147085340) (lf 31317117577) (lf 31317117577)) (node (lf 11759150178276366) (lf 15352410447934) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 29679213) (lf 9023998516062316) (lf 29679213) (lf 29679213))) (node (node (lf 73355) (lf 17068649934900) (lf 73355) (lf 73355)) (node (lf 92725) (lf 7259959066123294) (lf 92725) (lf 92725)) (node (lf 126675) (lf 6907426805663764) (lf 126675) (lf 126675)) (lf 64868023)) (node (node (lf 4973805503337735172) (lf 6344751189086224) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 50166443) (lf 8953895522463784) (lf 50166443) (lf 50166443)) (node (lf 6381115388755739682) (lf 14315683868708) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198921)) (node (node (lf 15889) (lf 7260370577680408) (lf 15889) (lf 15889)) (node (lf 5840189336935760900) (lf 17620544847892) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33481411241) (lf 7331841249937450) (lf 33481411241) (lf 33481411241)) (lf 221525))) (node (node (node (lf 51712645) (lf 26894700572) (lf 51712645) (lf 51712645)) (node (lf 31269) (lf 13768341875740) (lf 31269) (lf 31269)) (node (lf 29663821) (lf 5851894024521736) (lf 29663821) (lf 29663821)) (lf 34557254377)) (node (node (lf 6316368399) (lf 28505339988) (lf 6316368399) (lf 6316368399)) (node (lf 8201194005) (lf 7471615056047134) (lf 8201194005) (lf 8201194005)) (node (lf 31765017) (lf 12251945788436) (lf 31765017) (lf 31765017)) (lf 17625670871256)) (node (node (lf 14430743) (lf 8953342545420304) (lf 14430743) (lf 14430743)) (node (lf 17205419922586) (lf 13768087081012) (lf 17205419922586) (lf 17205419922586)) (node (lf 8530729332999330) (lf 8176265381054500) (lf 8530729332999330) (lf 8530729332999330)) (lf 218399)) (node (node (lf 30783394469) (lf 13764328984600) (lf 30783394469) (lf 30783394469)) (node (lf 54365831) (lf 16797525927972) (lf 54365831) (lf 54365831)) (node (lf 62248619) (lf 14317562916914) (lf 62248619) (lf 62248619)) (lf 209263))) (node (node (node (lf 52240007) (lf 13424498599966) (lf 52240007) (lf 52240007)) (node (lf 14910510607) (lf 16520084232220) (lf 14910510607) (lf 14910510607)) (node (lf 16520780028048) (lf 16785836371976) (lf 16520780028048) (lf 16520780028048)) (lf 16807945813)) (node (node (lf 23529856651) (lf 7188076613873680) (lf 23529856651) (lf 23529856651)) (node (lf 16792832795796) (lf 7473264323501086) (lf 16792832795796) (lf 16792832795796)) (node (lf 113355) (lf 9023986704902164) (lf 113355) (lf 113355)) (lf 6849983639568037948)) (node (node (lf 7656974857) (lf 17475181230104) (lf 7656974857) (lf 7656974857)) (node (lf 97967) (lf 8953897401511990) (lf 97967) (lf 97967)) (node (lf 64342725) (lf 15965226037286) (lf 64342725) (lf 64342725)) (lf 207153)) (node (node (lf 24606232199) (lf 8951419473799192) (lf 24606232199) (lf 24606232199)) (node (lf 31329723081) (lf 14527771484202) (lf 31329723081) (lf 31329723081)) (node (lf 32274502860) (lf 16244131530808) (lf 32274502860) (lf 32274502860)) (lf 215421))) (node (node (node (lf 20573393541) (lf 12529536101416) (lf 20573393541) (lf 20573393541)) (node (lf 24105) (lf 17488066179100) (lf 24105) (lf 24105)) (node (lf 32939281045) (lf 8315213211259918) (lf 32939281045) (lf 32939281045)) (lf 17075377121460)) (node (node (lf 41489) (lf 16512031143952) (lf 41489) (lf 41489)) (node (lf 8668436843023510) (lf 7259960408300584) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 64093) (lf 7330053738222628) (lf 64093) (lf 64093)) (lf 17347443313)) (node (node (lf 16005653) (lf 7048439709847576) (lf 16005653) (lf 16005653)) (node (lf 34275683999) (lf 17486992439408) (lf 34275683999) (lf 34275683999)) (node (lf 119401) (lf 16240641863722) (lf 119401) (lf 119401)) (lf 222127)) (node (node (lf 10767881) (lf 17063668104220) (lf 10767881) (lf 10767881)) (node (lf 14651005509) (lf 17622163324978) (lf 14651005509) (lf 14651005509)) (node (lf 34288819887) (lf 8388199738548286) (lf 34288819887) (lf 34288819887)) (lf 12528860032016))))) (node (node (node (node (node (lf 9735) (lf 13423691717656) (lf 9735) (lf 9735)) (node (lf 27546149) (lf 12529507520540) (lf 27546149) (lf 27546149)) (node (lf 54893253) (lf 32807643192) (lf 54893253) (lf 54893253)) (node (lf 34288291535) (lf 9023580830489668) (lf 34288291535) (lf 34288291535))) (node (node (lf 27017945737) (lf 17477338463272) (lf 27017945737) (lf 27017945737)) (node (lf 57897) (lf 7048440515153950) (lf 57897) (lf 57897)) (node (lf 8600133718083732) (lf 8386818906552334) (lf 8600133718083732) (lf 8600133718083732)) (lf 33354359)) (node (node (lf 13380115) (lf 6132957760207888) (lf 13380115) (lf 13380115)) (node (lf 16255315497) (lf 12392086923304) (lf 16255315497) (lf 16255315497)) (node (lf 24418845) (lf 12254093272100) (lf 24418845) (lf 24418845)) (lf 33880697)) (node (node (lf 10066995192540174) (lf 6345164579691544) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 67206332) (lf 14525078206472) (lf 67206332) (lf 67206332)) (node (lf 6489413298765219880) (lf 8175716430542890) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 212301))) (node (node (node (lf 6836920372497540) (lf 17480959458328) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 87595) (lf 23386414108) (lf 87595) (lf 87595)) (node (lf 7825252091006094) (lf 16383609986128) (lf 7825252091006094) (lf 7825252091006094)) (lf 29678185)) (node (node (lf 44899979) (lf 17479217511478) (lf 44899979) (lf 44899979)) (node (lf 8201201189) (lf 8948808938970142) (lf 8201201189) (lf 8201201189)) (node (lf 102039) (lf 9018489146722324) (lf 102039) (lf 102039)) (lf 6777925770117435480)) (node (node (lf 24333593221) (lf 7190000759236624) (lf 24333593221) (lf 24333593221)) (node (lf 65895091) (lf 7261747920015406) (lf 65895091) (lf 65895091)) (node (lf 117411) (lf 17614231334948) (lf 117411) (lf 117411)) (lf 197903)) (node (node (lf 20003) (lf 8949220450527256) (lf 20003) (lf 20003)) (node (lf 7473132551373956) (lf 15348377084964) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 33481396905) (lf 9021515756511274) (lf 33481396905) (lf 33481396905)) (lf 211297))) (node (node (node (lf 51718789) (lf 32263430172) (lf 51718789) (lf 51718789)) (node (lf 12342823) (lf 17066889341980) (lf 12342823) (lf 12342823)) (node (lf 6056784125626454032) (lf 8174062599686152) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 17624595028176)) (node (node (lf 4866635141830415366) (lf 17487010528368) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5552520258781464596) (lf 7261745772531742) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 56988313) (lf 12939141607444) (lf 56988313) (lf 56988313)) (lf 33356411)) (node (node (lf 48050839) (lf 11565283686424) (lf 48050839) (lf 48050839)) (node (lf 16793233949) (lf 8458842018981940) (lf 16793233949) (lf 16793233949)) (node (lf 28625445) (lf 8599302482993188) (lf 28625445) (lf 28625445)) (lf 208165)) (node (node (lf 8034428933981316) (lf 8739763483875352) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 14114132549) (lf 14525086070822) (lf 14114132549) (lf 14114132549)) (node (lf 61707947) (lf 8597929972496434) (lf 61707947) (lf 61707947)) (lf 203659))) (node (node (node (lf 4757210232804084740) (lf 14182426123294) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 25681548943) (lf 16520352668700) (lf 25681548943) (lf 25681548943)) (node (lf 124627) (lf 5991532807596046) (lf 124627) (lf 124627)) (lf 16807930421)) (node (node (lf 6132957785691270) (lf 10464720334864) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8470687271) (lf 8740314044999710) (lf 8470687271) (lf 8470687271)) (node (lf 114331) (lf 7329778860313636) (lf 114331) (lf 114331)) (lf 13449243308645438)) (node (node (lf 20574709896) (lf 7047752515075096) (lf 20574709896) (lf 20574709896)) (node (lf 66944695) (lf 8742243827507272) (lf 66944695) (lf 66944695)) (node (lf 31252071) (lf 8316453383075878) (lf 31252071) (lf 31252071)) (lf 214327)) (node (node (lf 31052353159) (lf 8953893374980120) (lf 31052353159) (lf 31052353159)) (node (lf 8177644761352328) (lf 16385210637354) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17075330639) (lf 16799258171448) (lf 17075330639) (lf 17075330639)) (lf 213375)))) (node (node (node (node (lf 75397) (lf 13424765463576) (lf 75397) (lf 75397)) (node (lf 14963209) (lf 14591099686940) (lf 14963209) (lf 14963209)) (node (lf 62233285) (lf 15352409923644) (lf 62233285) (lf 62233285)) (node (lf 8953355324476622) (lf 8390126299830352) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 7047339141565572) (lf 14044991363118) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5516420680164066322) (lf 8455815409192990) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 12041175985327126) (lf 8601223675566094) (lf 12041175985327126) (lf 12041175985327126)) (lf 66974455)) (node (node (lf 7400970914441363) (lf 7188488930737168) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255314457) (lf 8950871865464872) (lf 16255314457) (lf 16255314457)) (node (lf 114383) (lf 8175028430464036) (lf 114383) (lf 114383)) (lf 67501817)) (node (node (lf 15281266963598) (lf 8456226920750104) (lf 15281266963598) (lf 15281266963598)) (node (lf 101059) (lf 15347297571854) (lf 101059) (lf 101059)) (node (lf 6489413298764681256) (lf 9020141366966314) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 216399))) (node (node (node (lf 18092549) (lf 26216517660) (lf 18092549) (lf 18092549)) (node (lf 61691531) (lf 14042952394780) (lf 61691531) (lf 61691531)) (node (lf 107089) (lf 16799286225004) (lf 107089) (lf 107089)) (lf 33874513)) (node (node (lf 53813893) (lf 26894727240) (lf 53813893) (lf 53813893)) (node (lf 15717393941) (lf 7260371382986782) (lf 15717393941) (lf 15717393941)) (node (lf 45653) (lf 11702189970452) (lf 45653) (lf 45653)) (lf 6777925769845846072)) (node (node (lf 12389946041476) (lf 8949356815739920) (lf 12389946041476) (lf 12389946041476)) (node (lf 50161307) (lf 17065816682542) (lf 50161307) (lf 50161307)) (node (lf 118435) (lf 8597928093448228) (lf 118435) (lf 118435)) (lf 206101)) (node (node (lf 85667) (lf 8456776676568088) (lf 85667) (lf 85667)) (node (lf 101959) (lf 15349719267364) (lf 101959) (lf 101959)) (node (lf 8741766846058664) (lf 8601227433662506) (lf 8741766846058664) (lf 8741766846058664)) (lf 218465))) (node (node (node (lf 10231303) (lf 51181596) (lf 10231303) (lf 10231303)) (node (lf 16539175) (lf 14183076237340) (lf 16539175) (lf 16539175)) (node (lf 32401366729) (lf 8174200038640648) (lf 32401366729) (lf 32401366729)) (lf 64875251)) (node (node (lf 27821153931) (lf 10464695169040) (lf 27821153931) (lf 27821153931)) (node (lf 32930883221) (lf 13765134290974) (lf 32930883221) (lf 32930883221)) (node (lf 47643) (lf 17612083851284) (lf 47643) (lf 47643)) (lf 128755)) (node (node (lf 48053911) (lf 13764315330584) (lf 48053911) (lf 48053911)) (node (lf 8470158879) (lf 16516866170932) (lf 8470158879) (lf 8470158879)) (node (lf 62247653) (lf 9023439096567844) (lf 62247653) (lf 62247653)) (lf 208167)) (node (node (lf 5298136284355380230) (lf 8458425944022040) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31325523653) (lf 16795915839526) (lf 31325523653) (lf 31325523653)) (node (lf 32825965) (lf 14318905096248) (lf 32825965) (lf 32825965)) (lf 215971))) (node (node (node (lf 4758337233298133508) (lf 16518888349726) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 32123997839) (lf 17070915889180) (lf 32123997839) (lf 32123997839)) (node (lf 6128983214411523140) (lf 11289067800590) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32947153589)) (node (node (lf 7259959083209862) (lf 11976528377872) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25683650215) (lf 16513913380894) (lf 25683650215) (lf 25683650215)) (node (lf 128715) (lf 8596416264948772) (lf 128715) (lf 128715)) (lf 34560925375)) (node (node (lf 29031214216) (lf 8455127409114136) (lf 29031214216) (lf 29031214216)) (node (lf 50163375) (lf 16521161138260) (lf 50163375) (lf 50163375)) (node (lf 61198023) (lf 8315766725174314) (lf 61198023) (lf 61198023)) (lf 202041)) (node (node (lf 8104935117636742) (lf 12390725860380) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 54368971) (lf 17622161227818) (lf 54368971) (lf 54368971)) (node (lf 6597218146260130862) (lf 8177093236006972) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 221567)))) (node (node (node (node (lf 75399) (lf 14590446446616) (lf 75399) (lf 75399)) (node (lf 22726658697) (lf 17477328719900) (lf 22726658697) (lf 22726658697)) (node (lf 14919441935) (lf 16247776401468) (lf 14919441935) (lf 14919441935)) (node (lf 8953355323415726) (lf 8601235755161704) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 7048439728771716) (lf 17480965225518) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 48064147) (lf 6345165384997918) (lf 48064147) (lf 48064147)) (node (lf 126681) (lf 11289873106964) (lf 126681) (lf 126681)) (lf 64874167)) (node (node (lf 11415071237) (lf 8736601314180112) (lf 11415071237) (lf 11415071237)) (node (lf 10985778093510680) (lf 16515255558184) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 24206459842640) (lf 12941289091108) (lf 24206459842640) (lf 24206459842640)) (lf 199939)) (node (node (lf 8141329) (lf 6415945641256984) (lf 8141329) (lf 8141329)) (node (lf 11428729413) (lf 14522665423892) (lf 11428729413) (lf 11428729413)) (node (lf 31333388969) (lf 8316591358901290) (lf 31333388969) (lf 31333388969)) (lf 212309))) (node (node (node (lf 70277) (lf 26219669532) (lf 70277) (lf 70277)) (node (lf 55851) (lf 17066620905500) (lf 55851) (lf 55851)) (node (lf 29663823) (lf 5991532002289672) (lf 29663823) (lf 29663823)) (lf 34557255401)) (node (node (lf 53548164) (lf 17482178690124) (lf 53548164) (lf 53548164)) (node (lf 7664323093) (lf 12390744746014) (lf 7664323093) (lf 7664323093)) (node (lf 62041) (lf 8174476527162388) (lf 62041) (lf 62041)) (lf 33484559065)) (node (node (lf 14592727393412) (lf 8458287431325712) (lf 14592727393412) (lf 14592727393412)) (node (lf 13081980261530) (lf 12531136490548) (lf 13081980261530) (lf 13081980261530)) (node (lf 124611) (lf 8386959298296868) (lf 124611) (lf 124611)) (lf 217373)) (node (node (lf 13914661) (lf 7261744967225368) (lf 13914661) (lf 13914661)) (node (lf 60658375) (lf 16246159497252) (lf 60658375) (lf 60658375)) (node (lf 62773995) (lf 9023989657692202) (lf 62773995) (lf 62773995)) (lf 202089))) (node (node (node (lf 52236935) (lf 11979107884062) (lf 52236935) (lf 52236935)) (node (lf 29130287) (lf 26876088348) (lf 29130287) (lf 29130287)) (node (lf 32401365649) (lf 12937530994696) (lf 32401365649) (lf 32401365649)) (lf 65922739)) (node (node (lf 23529857679) (lf 6343651677450256) (lf 23529857679) (lf 23529857679)) (node (lf 32930876053) (lf 8739764289181726) (lf 32930876053) (lf 32930876053)) (node (lf 38427) (lf 8601224480872468) (lf 38427) (lf 38427)) (lf 6849983639570143324)) (node (node (lf 6565397) (lf 16513104885784) (lf 6565397) (lf 6565397)) (node (lf 21861263498270) (lf 17478939375668) (lf 21861263498270) (lf 21861263498270)) (node (lf 64346853) (lf 12254361707558) (lf 64346853) (lf 64346853)) (lf 198961)) (node (node (lf 24607806119) (lf 8458838260885528) (lf 24607806119) (lf 24607806119)) (node (lf 28104297097) (lf 15349720840234) (lf 28104297097) (lf 28104297097)) (node (lf 32408721101) (lf 16243326221368) (lf 32408721101) (lf 32408721101)) (lf 211325))) (node (node (node (lf 22722974343) (lf 26213939230) (lf 22722974343) (lf 22722974343)) (node (lf 16378768215182) (lf 32244817948) (lf 16378768215182) (lf 16378768215182)) (node (lf 32940337813) (lf 6626088460504078) (lf 32940337813) (lf 32940337813)) (lf 32943483573)) (node (node (lf 21242383) (lf 14038120544272) (lf 21242383) (lf 21242383)) (node (lf 16930540709014) (lf 17475986585630) (lf 16930540709014) (lf 16930540709014)) (node (lf 113245) (lf 6626366291203108) (lf 113245) (lf 113245)) (lf 8989227831901374)) (node (node (lf 81563) (lf 6133646028722200) (lf 81563) (lf 81563)) (node (lf 66944687) (lf 17483234342996) (lf 66944687) (lf 66944687)) (node (lf 64868007) (lf 13491852308522) (lf 64868007) (lf 64868007)) (lf 203071)) (node (node (lf 7661178405) (lf 14177439071260) (lf 7661178405) (lf 7661178405)) (node (lf 61707915) (lf 16246163167282) (lf 61707915) (lf 61707915)) (node (lf 32409243343) (lf 8319479992864828) (lf 32409243343) (lf 32409243343)) (lf 10877022256144)))) (node (node (node (node (lf 83595) (lf 17068642594840) (lf 83595) (lf 83595)) (node (lf 22726396040) (lf 14179586563100) (lf 22726396040) (lf 22726396040)) (node (lf 11759150178274318) (lf 16246167885892) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 15195755089) (lf 9023998784497774) (lf 15195755089) (lf 15195755089))) (node (node (lf 79499) (lf 26219706420) (lf 79499) (lf 79499)) (node (lf 8202250803) (lf 7471065300229150) (lf 8202250803) (lf 8202250803)) (node (lf 108183) (lf 7329639273875476) (lf 108183) (lf 108183)) (lf 8953906156129462)) (node (node (lf 4974933053049678340) (lf 6415119933788176) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 50166427) (lf 17477328762920) (lf 50166427) (lf 50166427)) (node (lf 118501) (lf 15964957601828) (lf 118501) (lf 118501)) (lf 200969)) (node (node (lf 14873) (lf 7471476811786264) (lf 14873) (lf 14873)) (node (lf 28642218693) (lf 15346766466084) (lf 28642218693) (lf 28642218693)) (node (lf 31332864681) (lf 8176266186360874) (lf 31332864681) (lf 31332864681)) (lf 210263))) (node (node (node (lf 76421) (lf 27431573532) (lf 76421) (lf 76421)) (node (lf 55845) (lf 14043220831260) (lf 55845) (lf 55845)) (node (lf 21273105) (lf 5992631513925640) (lf 21273105) (lf 21273105)) (lf 32408720081)) (node (node (lf 10611335695) (lf 17074685276272) (lf 10611335695) (lf 10611335695)) (node (lf 15719492133) (lf 8456777481874462) (lf 15719492133) (lf 15719492133)) (node (lf 56994505) (lf 7330601346556948) (lf 56994505) (lf 56994505)) (lf 17144231350488)) (node (node (lf 14433815) (lf 17061790150672) (lf 14433815) (lf 14433815)) (node (lf 17205148865690) (lf 14042964990004) (lf 17205148865690) (lf 17205148865690)) (node (lf 117349) (lf 8317002870458404) (lf 117349) (lf 117349)) (lf 198949)) (node (node (lf 30783392389) (lf 8950594840072216) (lf 30783392389) (lf 30783392389)) (node (lf 8106588688450694) (lf 17622159654948) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65920747) (lf 16241715605554) (lf 65920747) (lf 65920747)) (lf 211313))) (node (node (node (lf 43855495) (lf 12528863702046) (lf 43855495) (lf 43855495)) (node (lf 14910508559) (lf 17069842143260) (lf 14910508559) (lf 14910508559)) (node (lf 16520780026000) (lf 17610473238536) (lf 16520780026000) (lf 16520780026000)) (lf 16808995413)) (node (node (lf 27824823947) (lf 7258445358575632) (lf 27824823947) (lf 27824823947)) (node (lf 16792832788628) (lf 8739901728136222) (lf 16792832788628) (lf 16792832788628)) (node (lf 128733) (lf 5992772710976548) (lf 128733) (lf 128733)) (lf 6849983638762731580)) (node (node (lf 14955017) (lf 5921852599843864) (lf 14955017) (lf 14955017)) (node (lf 97951) (lf 17479207811126) (lf 97951) (lf 97951)) (node (lf 64342693) (lf 16240104992806) (lf 64342693) (lf 64342693)) (lf 197939)) (node (node (lf 31052354215) (lf 8742237385056280) (lf 31052354215) (lf 31052354215)) (node (lf 31327621769) (lf 15352405205034) (lf 31327621769) (lf 31327621769)) (node (lf 31871060172) (lf 16245742149688) (lf 31871060172) (lf 31871060172)) (lf 219517))) (node (node (node (lf 22720877189) (lf 13770111881256) (lf 22720877189) (lf 22720877189)) (node (lf 57903) (lf 34124396572) (lf 57903) (lf 57903)) (node (lf 8600134121530564) (lf 8596688190067726) (lf 8600134121530564) (lf 8600134121530564)) (lf 8742593090398388)) (node (node (lf 38084233) (lf 17061789054992) (lf 38084233) (lf 38084233)) (node (lf 7664855593) (lf 8456229068233768) (lf 7664855593) (lf 7664855593)) (node (lf 47645) (lf 8174478674646052) (lf 47645) (lf 47645)) (lf 33881725)) (node (node (lf 9998691925767188) (lf 8455814603886616) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 67468989) (lf 17488066181240) (lf 67468989) (lf 67468989)) (node (lf 16270021193) (lf 16790399774762) (lf 16270021193) (lf 16270021193)) (lf 200005)) (node (node (lf 27546151) (lf 21238922268) (lf 27546151) (lf 27546151)) (node (lf 11688645606021706) (lf 28369254456) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409231023) (lf 8601230118017086) (lf 32409231023) (lf 32409231023)) (lf 21917349912))))) (node (node (node (node (node (lf 4650039322884967428) (lf 12391423174680) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661177353) (lf 13766462820380) (lf 7661177353) (lf 7661177353)) (node (lf 58041037) (lf 34418262072) (lf 58041037) (lf 58041037)) (node (lf 34288291503) (lf 8319482677219408) (lf 34288291503) (lf 34288291503))) (node (node (lf 27022140041) (lf 12530341407790) (lf 27022140041) (lf 27022140041)) (node (lf 57873) (lf 7189178004557854) (lf 57873) (lf 57873)) (node (lf 45639) (lf 8597925140658190) (lf 45639) (lf 45639)) (lf 31780407)) (node (node (lf 39660179) (lf 6344063994313744) (lf 39660179) (lf 39660179)) (node (lf 16255315481) (lf 8949222598010920) (lf 16255315481) (lf 16255315481)) (node (lf 32815645) (lf 6626916047021092) (lf 32815645) (lf 32815645)) (lf 33880689)) (node (node (lf 21381328527) (lf 6415533324393496) (lf 21381328527) (lf 21381328527)) (node (lf 131262) (lf 15972884860936) (lf 131262) (lf 131262)) (node (lf 6489131342348980264) (lf 8316453919946794) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 216397))) (node (node (node (lf 68101) (lf 21918923804) (lf 68101) (lf 68101)) (node (lf 10492233332311050) (lf 17478134029340) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8389164252632206) (lf 16386966215788) (lf 8389164252632206) (lf 8389164252632206)) (lf 29678161)) (node (node (lf 53288587) (lf 14045667956808) (lf 53288587) (lf 53288587)) (node (lf 15719492147) (lf 6415946446563358) (lf 15719492147) (lf 15719492147)) (node (lf 126615) (lf 11427312061460) (lf 126615) (lf 126615)) (lf 6777925770117435448)) (node (node (lf 28628560517) (lf 8738113142679568) (lf 28628560517) (lf 28628560517)) (node (lf 49632923) (lf 8951010109725742) (lf 49632923) (lf 49632923)) (node (lf 120551) (lf 7331290688813092) (lf 120551) (lf 120551)) (lf 206095)) (node (node (lf 22051) (lf 7190139271932952) (lf 22051) (lf 22051)) (node (lf 8036082504795268) (lf 28362960932) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8742248285587656) (lf 8319477576945706) (lf 8742248285587656) (lf 8742248285587656)) (lf 213345))) (node (node (node (lf 51726981) (lf 33328787484) (lf 51726981) (lf 51726981)) (node (lf 16539179) (lf 24460160028) (lf 16539179) (lf 16539179)) (node (lf 28105874121) (lf 8314800089090056) (lf 28105874121) (lf 28105874121)) (lf 17624595026128)) (node (node (lf 4866635143709728266) (lf 33337178232) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25414690469) (lf 7472852006637598) (lf 25414690469) (lf 25414690469)) (node (lf 65385113) (lf 14313536385044) (lf 65385113) (lf 65385113)) (lf 66975475)) (node (node (lf 41758355) (lf 11977602119704) (lf 41758355) (lf 41758355)) (node (lf 32799261) (lf 8740316997789748) (lf 32799261) (lf 32799261)) (node (lf 30722629) (lf 8319476771639332) (lf 30722629) (lf 30722629)) (lf 197927)) (node (node (lf 15692243223684) (lf 14039206893592) (lf 15692243223684) (lf 15692243223684)) (node (lf 10890807817) (lf 15972892725286) (lf 10890807817) (lf 10890807817)) (node (lf 8812479994762410) (lf 8601228507404338) (lf 8812479994762410) (lf 8812479994762410)) (lf 211321))) (node (node (node (lf 4758337232222555140) (lf 14590448019486) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32123999887) (lf 27681397788) (lf 32123999887) (lf 32123999887)) (node (lf 108179) (lf 6624851509913614) (lf 108179) (lf 108179)) (lf 6705586425683814452)) (node (node (lf 7259957204161670) (lf 8947295231422480) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8470160935) (lf 14589768017950) (lf 8470160935) (lf 8470160935)) (node (lf 108235) (lf 8174203796737060) (lf 108235) (lf 108235)) (lf 13449243307596862)) (node (node (lf 14863981684872) (lf 7188490004479000) (lf 14863981684872) (lf 14863981684872)) (node (lf 50159263) (lf 16519550525512) (lf 50159263) (lf 50159263)) (node (lf 29150759) (lf 8386959566732326) (lf 29150759) (lf 29150759)) (lf 220471)) (node (node (lf 6415535501558918) (lf 17475181279256) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8177645701663880) (lf 16795916888106) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17075330607) (lf 17623895038008) (lf 17075330607) (lf 17075330607)) (lf 215423)))) (node (node (node (node (lf 83589) (lf 13770107686936) (lf 83589) (lf 83589)) (node (lf 27554345) (lf 16515252375580) (lf 27554345) (lf 27554345)) (node (lf 62241485) (lf 15971287879740) (lf 62241485) (lf 62241485)) (node (lf 8953355324476590) (lf 8601232533936208) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 7048438653193348) (lf 16518892544046) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 48065203) (lf 8737290388000798) (lf 48065203) (lf 48065203)) (node (lf 111315) (lf 5851895635134484) (lf 111315) (lf 111315)) (lf 65400551)) (node (node (lf 76309) (lf 7258857675439120) (lf 76309) (lf 76309)) (node (lf 16255308313) (lf 8458428091505704) (lf 16255308313) (lf 16255308313)) (node (lf 130783) (lf 8315765919867940) (lf 130783) (lf 130783)) (lf 67501809)) (node (node (lf 15281266961550) (lf 8737701899557912) (lf 15281266961550) (lf 15281266961550)) (node (lf 102083) (lf 15352397864974) (lf 102083) (lf 102083)) (node (lf 33483510503) (lf 6909216464862250) (lf 33483510503) (lf 33483510503)) (lf 218447))) (node (node (node (lf 9710085) (lf 23396637724) (lf 9710085) (lf 9710085)) (node (lf 16103756350602) (lf 14180391872540) (lf 16103756350602) (lf 16103756350602)) (node (lf 10892384841) (lf 17624188387438) (lf 10892384841) (lf 10892384841)) (lf 6633810031209926736)) (node (node (lf 37819524) (lf 14183643782220) (lf 37819524) (lf 37819524)) (node (lf 8202250789) (lf 7471477617092638) (lf 8202250789) (lf 8202250789)) (node (lf 31765077) (lf 6626364143719444) (lf 31765077) (lf 31765077)) (lf 33485089513)) (node (node (lf 14588969297028) (lf 7191375148781584) (lf 14588969297028) (lf 14588969297028)) (node (lf 65896115) (lf 8953896327770158) (lf 65896115) (lf 65896115)) (node (lf 124651) (lf 9020140561659940) (lf 124651) (lf 124651)) (lf 208149)) (node (node (lf 87715) (lf 8738251655375896) (lf 87715) (lf 87715)) (node (lf 20746823) (lf 14526159292452) (lf 20746823) (lf 20746823)) (node (lf 8742248285573288) (lf 9023439901874218) (lf 8742248285573288) (lf 8742248285573288)) (lf 220075))) (node (node (node (lf 37556871) (lf 34142485532) (lf 37556871) (lf 37556871)) (node (lf 12340751) (lf 14595394670620) (lf 12340751) (lf 12340751)) (node (lf 28105872017) (lf 8314937528044552) (lf 28105872017) (lf 28105872017)) (lf 65923827)) (node (node (lf 21378702983) (lf 5569595485728784) (lf 21378702983) (lf 21378702983)) (node (lf 25414683285) (lf 8950595645378590) (lf 25414683285) (lf 25414683285)) (node (lf 63059) (lf 8316450967156756) (lf 63059) (lf 63059)) (lf 128747)) (node (node (lf 48049799) (lf 14039194286104) (lf 48049799) (lf 48049799)) (node (lf 17062194735) (lf 8953347377258548) (lf 17062194735) (lf 17062194735)) (node (lf 64344805) (lf 9023988852385828) (lf 64344805) (lf 64344805)) (lf 207147)) (node (node (lf 5299825684777029154) (lf 8739900922829848) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31327621831) (lf 14523744937002) (lf 31327621831) (lf 31327621831)) (node (lf 29678157) (lf 15968178829368) (lf 29678157) (lf 29678157)) (lf 219513))) (node (node (node (lf 20573393543) (lf 17064349200414) (lf 20573393543) (lf 20573393543)) (node (lf 32128196239) (lf 28486707228) (lf 32128196239) (lf 32128196239)) (node (lf 6128138514200037396) (lf 6696319766251534) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484557013)) (node (node (lf 74257) (lf 12388846811152) (lf 74257) (lf 74257)) (node (lf 33199842983) (lf 8953344424468510) (lf 33199842983) (lf 33199842983)) (node (lf 104091) (lf 9018628733160484) (lf 104091) (lf 104091)) (lf 9024756340350174)) (node (node (lf 29031213192) (lf 8736602387921944) (lf 29031213192) (lf 29031213192)) (node (lf 50163359) (lf 8953351672225876) (lf 50163359) (lf 50163359)) (node (lf 61197991) (lf 8597241703982122) (lf 61197991) (lf 61197991)) (lf 205113)) (node (node (lf 8104935922943110) (lf 12528165338140) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 61709003) (lf 28366630962) (lf 61709003) (lf 61709003)) (node (lf 34288819947) (lf 8317830725410876) (lf 34288819947) (lf 34288819947)) (lf 13420736819216)))) (node (node (node (node (lf 83591) (lf 14594741413912) (lf 83591) (lf 83591)) (node (lf 31317118629) (lf 12392873352220) (lf 31317118629) (lf 31317118629)) (node (lf 11759150178276422) (lf 16383604743228) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 8953285932850350) (lf 9023448223373416) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 71179) (lf 12531146714164) (lf 71179) (lf 71179)) (node (lf 63794867) (lf 6415534129699870) (lf 63794867) (lf 63794867)) (node (lf 111255) (lf 6625951826855956) (lf 111255) (lf 111255)) (lf 66973415)) (node (node (lf 11422413333) (lf 10877037198352) (lf 11422413333) (lf 11422413333)) (node (lf 10985778092986392) (lf 8953345766645800) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 52837) (lf 13078728568868) (lf 52837) (lf 52837)) (lf 207763)) (node (node (lf 15901) (lf 7049264343574552) (lf 15901) (lf 15901)) (node (lf 5840188786643076100) (lf 14525081352212) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33483510501) (lf 8386960103603242) (lf 33483510501) (lf 33483510501)) (lf 214357))) (node (node (node (lf 39129733) (lf 24470383644) (lf 39129733) (lf 39129733)) (node (lf 16012837) (lf 24191723548) (lf 16012837) (lf 16012837)) (node (lf 21274129) (lf 6624850704607240) (lf 21274129) (lf 21274129)) (lf 32409244369)) (node (node (lf 53551236) (lf 16521179750484) (lf 53551236) (lf 53551236)) (node (lf 15718443557) (lf 8949221255833630) (lf 15718443557) (lf 15718443557)) (node (lf 45593) (lf 8315214016566292) (lf 45593) (lf 45593)) (lf 34559349465)) (node (node (lf 14592728181380) (lf 8740312165951504) (lf 14592728181380) (lf 14592728181380)) (node (lf 17205419926698) (lf 7191379980619828) (lf 17205419926698) (lf 17205419926698)) (node (lf 124579) (lf 8598065532402724) (lf 124579) (lf 124579)) (lf 220445)) (node (node (lf 5263726380768838660) (lf 8458013627158552) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 52792967) (lf 16247770109988) (lf 52792967) (lf 52792967)) (node (lf 65919723) (lf 12943168139314) (lf 65919723) (lf 65919723)) (lf 209257))) (node (node (node (lf 39657095) (lf 13423693290526) (lf 39657095) (lf 39657095)) (node (lf 29122063) (lf 17481623703580) (lf 29122063) (lf 29122063)) (node (lf 32401363601) (lf 15961199505416) (lf 32401363601) (lf 32401363601)) (lf 8813030826419378)) (node (node (lf 27824824975) (lf 6414020422152208) (lf 27824824975) (lf 27824824975)) (node (lf 12943601780884) (lf 14040012199966) (lf 12943601780884) (lf 12943601780884)) (node (lf 63003) (lf 9023436949084180) (lf 63003) (lf 63003)) (lf 6849983639570143292)) (node (node (lf 6564361) (lf 17062862796824) (lf 6564361) (lf 6564361)) (node (lf 21869721574430) (lf 14043233425462) (lf 21869721574430) (lf 21869721574430)) (node (lf 62245573) (lf 12941557526566) (lf 62245573) (lf 62245573)) (lf 201009)) (node (node (lf 23532490375) (lf 8740313239693336) (lf 23532490375) (lf 23532490375)) (node (lf 31329718981) (lf 14525355555882) (lf 31329718981) (lf 31329718981)) (node (lf 32408718029) (lf 16380765699128) (lf 32408718029) (lf 32408718029)) (lf 212349))) (node (node (node (lf 27017941639) (lf 17480961031198) (lf 27017941639) (lf 27017941639)) (node (lf 16380782793870) (lf 17486992433180) (lf 16380782793870) (lf 16380782793870)) (node (lf 29718055573) (lf 6626363338413070) (lf 29718055573) (lf 29718055573)) (lf 17075377129684)) (node (node (lf 8713) (lf 14175560022032) (lf 8713) (lf 8713)) (node (lf 16929599868054) (lf 6345166727175208) (lf 16929599868054) (lf 16929599868054)) (node (lf 47701) (lf 6696735035905060) (lf 47701) (lf 47701)) (lf 131713)) (node (node (lf 79507) (lf 6344752262828056) (lf 79507) (lf 79507)) (node (lf 66944671) (lf 17074675052656) (lf 66944671) (lf 66944671)) (node (lf 60657319) (lf 14316489175082) (lf 60657319) (lf 60657319)) (lf 207167)) (node (node (lf 5513169417) (lf 14589757504540) (lf 5513169417) (lf 5513169417)) (node (lf 8247326714725514) (lf 16795918985266) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32409243311) (lf 8601229849581628) (lf 32409243311) (lf 32409243311)) (lf 13421542128656)))) (node (node (node (node (lf 99979) (lf 21917399064) (lf 99979) (lf 99979)) (node (lf 31182900388) (lf 14591904996380) (lf 31182900388) (lf 31182900388)) (node (lf 32132931215) (lf 17620557430852) (lf 32132931215) (lf 32132931215)) (lf 29679209)) (node (node (lf 87691) (lf 14044993460278) (lf 87691) (lf 87691)) (node (lf 7664330277) (lf 8456227726056478) (lf 7664330277) (lf 7664330277)) (node (lf 126687) (lf 8174064210298900) (lf 126687) (lf 126687)) (lf 127609)) (node (node (lf 24333593235) (lf 7048438636105744) (lf 24333593235) (lf 24333593235)) (node (lf 65896125) (lf 7190004785768494) (lf 65896125) (lf 65896125)) (node (lf 120549) (lf 16239836557348) (lf 120549) (lf 120549)) (lf 204041)) (node (node (lf 14865) (lf 8456639237613592) (lf 14865) (lf 14865)) (node (lf 28641168005) (lf 14522669618212) (lf 28641168005) (lf 28641168005)) (node (lf 33483510473) (lf 9020691122784298) (lf 33483510473) (lf 33483510473)) (lf 214359))) (node (node (node (lf 84613) (lf 27700010012) (lf 84613) (lf 84613)) (node (lf 55869) (lf 14180660309020) (lf 55869) (lf 55869)) (node (lf 29663817) (lf 6274106492733448) (lf 29663817) (lf 29663817)) (lf 34557254353)) (node (node (lf 10615529999) (lf 17074693664880) (lf 10615529999) (lf 10615529999)) (node (lf 15719492117) (lf 8738252460682270) (lf 15719492117) (lf 15719492117)) (node (lf 65385173) (lf 8315763772384276) (lf 65385173) (lf 65385173)) (lf 17625670865112)) (node (node (lf 40185491) (lf 8953892301238288) (lf 40185491) (lf 40185491)) (node (lf 17205417301146) (lf 8950873476077620) (lf 17205417301146) (lf 17205417301146)) (node (lf 27576901) (lf 8598477849266212) (lf 27576901) (lf 27576901)) (lf 199973)) (node (node (lf 12392097727620) (lf 7262019845134360) (lf 12392097727620) (lf 12392097727620)) (node (lf 102985) (lf 14522670142502) (lf 102985) (lf 102985)) (node (lf 62772939) (lf 16791473516594) (lf 62772939) (lf 62772939)) (lf 216433))) (node (node (node (lf 52252295) (lf 13424767036446) (lf 52252295) (lf 52252295)) (node (lf 25681548967) (lf 27412961308) (lf 25681548967) (lf 25681548967)) (node (lf 43603) (lf 8316449356544008) (lf 43603) (lf 43603)) (lf 16808995381)) (node (node (lf 23529856647) (lf 7469551592681488) (lf 23529856647) (lf 23529856647)) (node (lf 93751) (lf 14177451154462) (lf 93751) (lf 93751)) (node (lf 113307) (lf 6274247689784356) (lf 113307) (lf 113307)) (lf 130687)) (node (node (lf 5047131659050690568) (lf 6132958833949720) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 130751) (lf 7262026287585352) (lf 130751) (lf 130751)) (node (lf 60132005) (lf 16789862903846) (lf 60132005) (lf 60132005)) (lf 214325)) (node (node (lf 24607805063) (lf 16513108074520) (lf 24607805063) (lf 24607805063)) (node (lf 8177645701663940) (lf 15971283161130) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32274499788) (lf 16248963387448) (lf 32274499788) (lf 32274499788)) (lf 221565))) (node (node (node (lf 27015844485) (lf 16518890971176) (lf 27015844485) (lf 27015844485)) (node (lf 29646377) (lf 6133646834028574) (lf 29646377) (lf 29646377)) (node (lf 7755433910044820) (lf 16236883767310) (lf 7755433910044820) (lf 7755433910044820)) (lf 16868812368052)) (node (node (lf 54862479) (lf 19359873040) (lf 54862479) (lf 54862479)) (node (lf 7664855577) (lf 11979770059816) (lf 7664855577) (lf 7664855577)) (node (lf 32815701) (lf 8315216164049956) (lf 32815701) (lf 32815701)) (lf 33881721)) (node (node (lf 81439) (lf 8737289582694424) (lf 81439) (lf 81439)) (node (lf 97468) (lf 15346490689544) (lf 97468) (lf 97468)) (node (lf 16270021161) (lf 17615036641322) (lf 16270021161) (lf 16270021161)) (lf 204101)) (node (node (lf 7661178377) (lf 17475986537500) (lf 7661178377) (lf 7661178377)) (node (lf 54893259) (lf 31197024312) (lf 54893259) (lf 54893259)) (node (lf 34288293583) (lf 9023442586228798) (lf 34288293583) (lf 34288293583)) (lf 26212317208))))) (node (node (node (node (node (lf 69253) (lf 13424497027096) (lf 69253) (lf 69253)) (node (lf 14107824677) (lf 14041341775900) (lf 14107824677) (lf 14107824677)) (node (lf 62235341) (lf 14526165583932) (lf 62235341) (lf 62235341)) (node (lf 32138698415) (lf 8389851421921360) (lf 32138698415) (lf 32138698415))) (node (node (lf 27022144137) (lf 13424771230766) (lf 27022144137) (lf 27022144137)) (node (lf 20905765392400) (lf 7259546749259806) (lf 20905765392400) (lf 20905765392400)) (node (lf 61017) (lf 8317824551395342) (lf 61017) (lf 61017)) (lf 33353271)) (node (node (lf 40708755) (lf 6414432739015696) (lf 40708755) (lf 40708755)) (node (lf 7664325145) (lf 8949360036965416) (lf 7664325145) (lf 7664325145)) (node (lf 58043085) (lf 6908391025828900) (lf 58043085) (lf 58043085)) (lf 33878641)) (node (node (lf 15277104901262) (lf 7259958260816920) (lf 15277104901262) (lf 15277104901262)) (node (lf 131260) (lf 16246152157192) (lf 131260) (lf 131260)) (node (lf 6489412817325690920) (lf 8386822664648746) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 218445))) (node (node (node (lf 5509637) (lf 26213891100) (lf 5509637) (lf 5509637)) (node (lf 45962891) (lf 12531118139420) (lf 45962891) (lf 45962891)) (node (lf 8389164252630158) (lf 16386969361516) (lf 8389164252630158) (lf 8389164252630158)) (lf 33874537)) (node (node (lf 53302923) (lf 14183106911304) (lf 53302923) (lf 53302923)) (node (lf 7126927893) (lf 7049265148880926) (lf 7126927893) (lf 7126927893)) (node (lf 8670640303869078) (lf 8596414117465108) (lf 8670640303869078) (lf 8670640303869078)) (lf 6777925770117427256)) (node (node (lf 28635902613) (lf 12388865697808) (lf 28635902613) (lf 28635902613)) (node (lf 65895083) (lf 16516060864558) (lf 65895083) (lf 65895083)) (node (lf 124647) (lf 8175715625236516) (lf 124647) (lf 124647)) (lf 199957)) (node (node (lf 26147) (lf 7260508016634904) (lf 26147) (lf 26147)) (node (lf 8036632260609156) (lf 29973573668) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8742248285587624) (lf 8600952555753514) (lf 8742248285587624) (lf 8742248285587624)) (lf 215393))) (node (node (node (lf 3936775) (lf 33337176092) (lf 3936775) (lf 3936775)) (node (lf 12342799) (lf 17479207775260) (lf 12342799) (lf 12342799)) (node (lf 32401366733) (lf 9018487536109576) (lf 32401366733) (lf 32401366733)) (lf 17624594501840)) (node (node (lf 21378702987) (lf 17488084270200) (lf 21378702987) (lf 21378702987)) (node (lf 24340417173) (lf 8458014432464926) (lf 24340417173) (lf 24340417173)) (node (lf 47691) (lf 16237689073684) (lf 47691) (lf 47691)) (lf 66975467)) (node (node (lf 48049811) (lf 12389920552984) (lf 48049811) (lf 48049811)) (node (lf 96949) (lf 14592720807988) (lf 96949) (lf 96949)) (node (lf 30722597) (lf 8600951750447140) (lf 30722597) (lf 30722597)) (lf 200999)) (node (node (lf 85543) (lf 8950869717981208) (lf 85543) (lf 85543)) (node (lf 14112033289) (lf 16240105006630) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 9023440975616050) (lf 121453) (lf 121453)) (lf 213369))) (node (node (node (lf 4758337233296296964) (lf 14594742986782) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 25681546895) (lf 17482429013020) (lf 25681546895) (lf 25681546895)) (node (lf 109141) (lf 5851894829828110) (lf 109141) (lf 109141)) (lf 33484564181)) (node (node (lf 7259959083474570) (lf 10877012555792) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 5588619561984091158) (lf 8951420279105566) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 128723) (lf 8314941286140964) (lf 128723) (lf 128723)) (lf 34560931519)) (node (node (lf 29031214228) (lf 7258858749180952) (lf 29031214228) (lf 29031214228)) (node (lf 66944687) (lf 8458432923343948) (lf 66944687) (lf 66944687)) (node (lf 62771943) (lf 8319477040074790) (lf 62771943) (lf 62771943)) (lf 198969)) (node (node (lf 8104935923207842) (lf 11566088993820) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8177645701662856) (lf 16797527500842) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15195741743) (lf 17624968783928) (lf 15195741743) (lf 15195741743)) (lf 217471)))) (node (node (node (node (lf 99973) (lf 14044985595928) (lf 99973) (lf 99973)) (node (lf 27546121) (lf 17065010286620) (lf 27546121) (lf 27546121)) (node (lf 8318658068976836) (lf 15972898492476) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8460704723606702) (lf 9023445002147920) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 7048439726935172) (lf 23396677678) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 47539859) (lf 11566111019038) (lf 47539859) (lf 47539859)) (node (lf 114393) (lf 5992633124538388) (lf 114393) (lf 114393)) (lf 65400503)) (node (node (lf 7121154581) (lf 7469963909544976) (lf 7121154581) (lf 7121154581)) (node (lf 10981448363298840) (lf 8951009304419368) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 114335) (lf 8597240898675748) (lf 114335) (lf 114335)) (lf 67498737)) (node (node (lf 7824008685366414) (lf 11977622576152) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 104131) (lf 16385203297294) (lf 104131) (lf 104131)) (node (lf 33481412297) (lf 7331428933073962) (lf 33481412297) (lf 33481412297)) (lf 201041))) (node (node (node (lf 18098693) (lf 26218093596) (lf 18098693) (lf 18098693)) (node (lf 22053) (lf 14592710305820) (lf 22053) (lf 22053)) (node (lf 21274189) (lf 17624990548084) (lf 21274189) (lf 21274189)) (lf 32409246441)) (node (node (lf 27418236036) (lf 16520106008652) (lf 27418236036) (lf 27418236036)) (node (lf 8202250773) (lf 8456640042919966) (lf 8202250773) (lf 8202250773)) (node (lf 23374361) (lf 6907839122527252) (lf 23374361) (lf 23374361)) (lf 34559356649)) (node (node (lf 14592728181394) (lf 8458012553416720) (lf 14592728181394) (lf 14592728181394)) (node (lf 50157211) (lf 17478134069294) (lf 50157211) (lf 50157211)) (node (lf 120515) (lf 7331428127767588) (lf 120515) (lf 120515)) (lf 214297)) (node (node (lf 91811) (lf 12527378394136) (lf 91811) (lf 91811)) (node (lf 19172871) (lf 15352403632164) (lf 19172871) (lf 19172871)) (node (lf 8742248285049000) (lf 8601364872617002) (lf 8742248285049000) (lf 8742248285049000)) (lf 197987))) (node (node (node (lf 39654023) (lf 11566791020574) (lf 39654023) (lf 39654023)) (node (lf 29122087) (lf 16519547359260) (lf 29122087) (lf 29122087)) (node (lf 32401366673) (lf 9018624975064072) (lf 32401366673) (lf 32401366673)) (lf 64349875)) (node (node (lf 23526186631) (lf 5921439209238544) (lf 23526186631) (lf 23526186631)) (node (lf 32932981413) (lf 7473126884546590) (lf 32932981413) (lf 32932981413)) (node (lf 42523) (lf 8597925945964564) (lf 42523) (lf 42523)) (lf 17346914877)) (node (node (lf 6414433838244998) (lf 14176633763864) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17062194719) (lf 17066621988916) (lf 17062194719) (lf 17062194719)) (node (lf 61196997) (lf 6626366559638566) (lf 61196997) (lf 61196997)) (lf 212269)) (node (node (lf 5299825134215644166) (lf 14176645848088) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325523593) (lf 28364533802) (lf 31325523593) (lf 31325523593)) (node (lf 32823909) (lf 16243057784888) (lf 32823909) (lf 32823909)) (lf 199555))) (node (node (node (lf 22720877191) (lf 17068644167710) (lf 22720877191) (lf 22720877191)) (node (lf 13080233331854) (lf 17483234322460) (lf 13080233331854) (lf 13080233331854)) (node (lf 6128983214411523092) (lf 8314800894396430) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484556981)) (node (node (lf 4464137) (lf 12526286288912) (lf 4464137) (lf 4464137)) (node (lf 13081309170838) (lf 17063669198878) (lf 13081309170838) (lf 13081309170838)) (node (lf 128667) (lf 6274522567693348) (lf 128667) (lf 128667)) (lf 9024756340341950)) (node (node (lf 41760403) (lf 10878110940184) (lf 41760403) (lf 41760403)) (node (lf 66944695) (lf 17070916956244) (lf 66944695) (lf 66944695)) (node (lf 62770887) (lf 9019454172193834) (lf 62770887) (lf 62770887)) (lf 207161)) (node (node (lf 86569) (lf 13765120637980) (lf 86569) (lf 86569)) (node (lf 53843595) (lf 29977243698) (lf 53843595) (lf 53843595)) (node (lf 32409245359) (lf 8388199470112828) (lf 32409245359) (lf 32409245359)) (lf 19344930832)))) (node (node (node (node (lf 99975) (lf 16514591809560) (lf 99975) (lf 99975)) (node (lf 31317118601) (lf 13767268129820) (lf 31317118601) (lf 31317118601)) (node (lf 11757088458443790) (lf 16795921606716) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 123505) (lf 9023586199198828) (lf 123505) (lf 123505))) (node (node (lf 11279883) (lf 14594748753972) (lf 11279883) (lf 11279883)) (node (lf 8527149196461202) (lf 7048852832017438) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108231) (lf 6696320571557908) (lf 108231) (lf 108231)) (lf 66973367)) (node (node (lf 11422415381) (lf 8947707548285968) (lf 11422415381) (lf 11422415381)) (node (lf 50166451) (lf 17065011376168) (lf 50166451) (lf 50166451)) (node (lf 58983) (lf 13491047002148) (lf 58983) (lf 58983)) (lf 220075)) (node (node (lf 15897) (lf 7190001832978456) (lf 15897) (lf 15897)) (node (lf 5840189336398889988) (lf 16246155302932) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32407669417) (lf 8598066337709098) (lf 32407669417) (lf 32407669417)) (lf 218453))) (node (node (node (lf 43324037) (lf 26220194844) (lf 43324037) (lf 43324037)) (node (lf 28604971) (lf 17478939338780) (lf 28604971) (lf 28604971)) (node (lf 21273161) (lf 8313700577454088) (lf 21273161) (lf 21273161)) (lf 34557255377)) (node (node (lf 73231) (lf 17070935568468) (lf 73231) (lf 73231)) (node (lf 15718443541) (lf 7049402587835422) (lf 15718443541) (lf 15718443541)) (node (lf 31765065) (lf 8596688995374100) (lf 31765065) (lf 31765065)) (lf 17625670871272)) (node (node (lf 77335) (lf 16512034332688) (lf 77335) (lf 77335)) (node (lf 17205419926682) (lf 8739492364062772) (lf 17205419926682) (lf 17205419926682)) (node (lf 100003) (lf 7331840444631076) (lf 100003) (lf 100003)) (lf 215327)) (node (node (lf 24337795717) (lf 8739488605966360) (lf 24337795717) (lf 24337795717)) (node (lf 60661447) (lf 16795915315236) (lf 60661447) (lf 60661447)) (node (lf 62248651) (lf 13080607617074) (lf 62248651) (lf 62248651)) (lf 205711))) (node (node (node (lf 43851399) (lf 12391424747550) (lf 43851399) (lf 43851399)) (node (lf 14910510631) (lf 14595931543580) (lf 14910510631) (lf 14910510631)) (node (lf 16520780028104) (lf 16236078460936) (lf 16520780028104) (lf 16520780028104)) (lf 125557)) (node (node (lf 27829019279) (lf 7047339124469776) (lf 27829019279) (lf 27829019279)) (node (lf 16792832795812) (lf 8950870523287582) (lf 16792832795812) (lf 16792832795812)) (node (lf 114397) (lf 9023574388038676) (lf 114397) (lf 114397)) (lf 6849983639570135100)) (node (node (lf 14955029) (lf 20433614872) (lf 14955029) (lf 14955029)) (node (lf 97975) (lf 17066890424374) (lf 97975) (lf 97975)) (node (lf 62245541) (lf 14315952304166) (lf 62245541) (lf 62245541)) (lf 203057)) (node (node (lf 31050257063) (lf 14588962711576) (lf 31050257063) (lf 31050257063)) (node (lf 31325522569) (lf 14526160865322) (lf 31325522569) (lf 31325522569)) (node (lf 32274502884) (lf 16793084132408) (lf 32274502884) (lf 32274502884)) (lf 213919))) (node (node (node (lf 27022135943) (lf 12392097146920) (lf 27022135943) (lf 27022135943)) (node (lf 16380782791822) (lf 33318563868) (lf 16380782791822) (lf 16380782791822)) (node (lf 32941386389) (lf 6907838317220878) (lf 32941386389) (lf 32941386389)) (lf 17075377129652)) (node (node (lf 21242377) (lf 14587878455312) (lf 21242377) (lf 21242377)) (node (lf 16930540702870) (lf 6415535471877160) (lf 16930540702870) (lf 16930540702870)) (node (lf 47693) (lf 6907841270010916) (lf 47693) (lf 47693)) (lf 17347443321)) (node (node (lf 79499) (lf 6415121007530008) (lf 79499) (lf 79499)) (node (lf 34275684015) (lf 8953905186140272) (lf 34275684015) (lf 34275684015)) (node (lf 8671741968485542) (lf 15965762908202) (lf 8671741968485542) (lf 8671741968485542)) (lf 209815)) (node (node (lf 14963239) (lf 16513910193180) (lf 14963239) (lf 14963239)) (node (lf 105037) (lf 16797529598002) (lf 105037) (lf 105037)) (node (lf 34288819919) (lf 9023442317793340) (lf 34288819919) (lf 34288819919)) (lf 13423689620496)))) (node (node (node (node (lf 83603) (lf 26212366360) (lf 83603) (lf 83603)) (node (lf 31182900360) (lf 16516057685020) (lf 31182900360) (lf 31182900360)) (node (lf 32132404879) (lf 16246171031632) (lf 32132404879) (lf 32132404879)) (lf 29679185)) (node (node (lf 104075) (lf 17066900647990) (lf 104075) (lf 104075)) (node (lf 7664330261) (lf 8737702704864286) (lf 7664330261) (lf 7664330261)) (node (lf 114327) (lf 8314801699702804) (lf 114327) (lf 114327)) (lf 17345866297)) (node (node (lf 28628560531) (lf 6415532250651664) (lf 28628560531) (lf 28628560531)) (node (lf 49637035) (lf 8738117169211438) (lf 49637035) (lf 49637035)) (node (lf 124645) (lf 16377276035108) (lf 124645) (lf 124645)) (lf 206089)) (node (node (lf 12817) (lf 8738114216421400) (lf 12817) (lf 12817)) (node (lf 30791801541) (lf 15347303339044) (lf 30791801541) (lf 30791801541)) (node (lf 33483510441) (lf 8317828309491754) (lf 33483510441) (lf 33483510441)) (lf 218455))) (node (node (node (lf 100997) (lf 28496930844) (lf 100997) (lf 100997)) (node (lf 20630354285604) (lf 14592978742300) (lf 20630354285604) (lf 20630354285604)) (node (lf 21271057) (lf 11288262494216) (lf 21271057) (lf 21271057)) (lf 34557252305)) (node (node (lf 10615537167) (lf 32263436400) (lf 10615537167) (lf 10615537167)) (node (lf 15717386773) (lf 12528183700510) (lf 15717386773) (lf 15717386773)) (node (lf 56994457) (lf 8597238751192084) (lf 56994457) (lf 56994457)) (lf 17625670340824)) (node (node (lf 41759383) (lf 17474107537424) (lf 41759383) (lf 41759383)) (node (lf 96829) (lf 8458429702118452) (lf 96829) (lf 96829)) (node (lf 27576869) (lf 9020690317477924) (lf 27576869) (lf 27576869)) (lf 204069)) (node (node (lf 15692244011682) (lf 7473126079240216) (lf 15692244011682) (lf 15692244011682)) (node (lf 10890808901) (lf 15347303863334) (lf 10890808901) (lf 10890808901)) (node (lf 62772907) (lf 17616110383154) (lf 62772907) (lf 62772907)) (lf 218023))) (node (node (node (lf 6977933276680327) (lf 13770109259806) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23533014671) (lf 17482160576540) (lf 23533014671) (lf 23533014671)) (node (lf 109267) (lf 8598474091169800) (lf 109267) (lf 109267)) (lf 16271059509)) (node (node (lf 27824823943) (lf 8454714018508816) (lf 27824823943) (lf 27824823943)) (node (lf 8470687283) (lf 8951007962242078) (lf 8470687283) (lf 8470687283)) (node (lf 114379) (lf 11429459545124) (lf 114379) (lf 114379)) (lf 13449243308649582)) (node (node (lf 20574972553) (lf 6344065068055576) (lf 20574972553) (lf 20574972553)) (node (lf 50163375) (lf 8458294947518536) (lf 50163375) (lf 50163375)) (node (lf 29151847) (lf 17614499770406) (lf 29151847) (lf 29151847)) (lf 220469)) (node (node (lf 31052357287) (lf 8953343619162136) (lf 31052357287) (lf 31052357287)) (node (lf 7614145052117128) (lf 16246161070122) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 122479) (lf 16798721298488) (lf 122479) (lf 122479)) (lf 210303))) (node (node (node (lf 22722974341) (lf 17065021599784) (lf 22722974341) (lf 22722974341)) (node (lf 29646353) (lf 6344753068134430) (lf 29646353) (lf 29646353)) (node (lf 8600134121530516) (lf 6909075267811342) (lf 8600134121530516) (lf 8600134121530516)) (lf 17075373451444)) (node (node (lf 54862473) (lf 17474107488272) (lf 54862473) (lf 54862473)) (node (lf 16255315509) (lf 8948810281147432) (lf 16255315509) (lf 16255315509)) (node (lf 24422941) (lf 8596691142857764) (lf 24422941) (lf 24422941)) (lf 33881713)) (node (node (lf 8138255) (lf 11565305712664) (lf 8138255) (lf 8138255)) (node (lf 67206332) (lf 14522662278152) (lf 67206332) (lf 67206332)) (node (lf 16267907625) (lf 6909079025907754) (lf 16267907625) (lf 16267907625)) (lf 206149)) (node (node (lf 14963237) (lf 11979749609500) (lf 14963237) (lf 14963237)) (node (lf 53843653) (lf 31730751544) (lf 53843653) (lf 53843653)) (node (lf 34288293551) (lf 8601367556971582) (lf 34288293551) (lf 34288293551)) (lf 11222520970264))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ec8be23e490322f89011fac71e1fa47471c587451d2c7161d2484728588451ddc71a1dd445b0d68459212ca1621248432858841213ca1621348532858851379ca1a3794ddb2868dd9378ca1a378452f0d7852d70ec35e70e5e930a19c5d0c6ca1e0c6430f287830d0c4ca1e0c44ddf2868ddd716ca1e7165e8f09e82c90c7ca1e0c75e8b6f188d26ec5e871d8889a1f25e8306982e61b88317287831579fcf8a3535e7b019811179dc8a21ef5e7327c8d863419de9174c2721745e6f25282cd79ac56e15f9a25799c2ce0b5823e77e42e328782e1798c79e2535d5f3319d5d3c3cfb63d68f0d757c8ba28286867575e5f3cb8fb5796c2860b45d5f36b822e757419b063819a0115e5725187c977ac9663819de9794cd0637b8d86282868632e9deb7868dad3eacf8e3514f273418dee361895a32d8d4e3e38fae3c98faa77a5dc70d49dc53f0c8922074e6b3bc8e693efcfc23ef8dc1793cd1e35e5e4b1819e473428d51790c15601148db22e88d978fcd7a2b5894d78ecd1635c5e3722a8201749ca1a7495e3326181060808132059807e01d87be25182c93cbcf5a3cb4f133f08f1178bc0660565d830d69d8178ac69a7874f7775d8f75789c8ba256822e32f89fe23748f722f88f52bac8be2ba4f7b3df8f79788c92a2528d7174dca1e74d5c532879c51787c39217448ff22f88fd786cd4e178c5e23ea5e1777f8d4d090c2520908045784c7d627845e33eb8f8d177c5de25285e1783c286782c97e0b35e0722e8cb62375d271b79d25073c83a0735e030419c6d77fcb163e35dfb03c80da0115df732f8d4d1b6ca1e1b65ccb3619d6d3b0dcca3b04f8b75d8f893cdcfc23cd891577ccd2234a8a713c5cf7e3c55def32e8d4d77aca0a22e8cb636b82f22375de709f9dbd778ca1e1ba9c5123fc24e23f5ddf2bd8d51763c6a27635ddb258887a2895dd723189e1774dc460115dcf227884d772cd1e35c5dc72a8837d76fca1e76f5d2f28786c27629d2e0b78045770c93a2529dbf1ad9c5176ec1ae7194ec73e58ec5397cf963975db73468d1229c4d8f28686d237789de0c44d8b3638d8a29c5db301d825676bc0320594e5722f8e5576aca1a36486ea3795da722f8a0e23f5da322f88fd23dc73623d4f572a58bad35fc8be23d41273d68f55048c1220038125337cace2a58d7d2ffcbfe3028a71334ccd23378a71767c51a1995d9b146866d765cbda2f88a71764c98a0b35d8f2f28dc5762ca1e1b082960c45d4b2629d490b8c2e2063830d3b2cef23b25d872608b3a35e5d537548f25760cb721165d7f75b9d7b3d19d773f08fbd75cc51a1795d6f343869e37045f30ef85f175acb3a3225d673c68dad758cfae3ea5d5f3ec9d5a2374f2b3ca8dae3e58fb1756cf963ca46db1b682967145d573ea9d533eb8fc5753cd923458a1a38586ba3774f1b3c68fa9752c2860b35d4722f8cda2de8a7139ccf5a39c4e633eb8e61750cf563d68f9974fc28634b85e574ecd8636b5d3709f9c5174cc97a35c5d2f0b883112baca0e1cd88f92b9caea2b9894d74acb7e3065d273648d2e3775d2301d8165747c13a0565d1b01d9c460565d172ac88f233f5d132a58b4d742cada742416b2a98bb5058c1620048169743c9822535c632b88b7e71883d9742c0ae0f65d072ac8ced740c1c602a894d73fc33a4a15cfb0cd91d173dcd1e73cc9822d18d7573bc9e271187fe0594eff3d08efd73ac80220689e1739d3d6738c32e4a35cdf0849cdb01d8255204c8122785cd71da80451cbc712234872d734c9762534f6702188f20994d7f3178b5135bcd6e2498d7d3abceae3e18f65733c2ee0ba8045732cfc23e25cc712f80ae1168a4a0f64e270ca9209002ce260025cc32ab8bad728dca214347531c588161d447331c48a8a234873172fc352020859a0e24eb73e78eb572ecd6a357894d72dc7161d45cb302e894d72bcace2d34f833be8f6e3e05cab0d4807a0de5ca702b83d13a2cf9e3a24b6f2da8b6e2785ca33a28f9e3a943c729c80460f18a720118d32727c29a17b5c9b0d48ab6327838a005852d725cd6233b5c930d48ab601e8389723c7160228aba1d25c8b1c5808a2ae874d395c97a2404e2b38a8e55718c022116526b24a85ed39bc3520228aba0e04bbb01e81592eccbb228e8bb9074c91639b8f963ce41cf07380220744b5f492926a33192752d6cb5e28d8b591eaca1671847971ea87962535c872df8c1d720cb821165c7f2de8c1571ec67671dcd9a3658a711f3c2e201147c31f389221f04b7b2de8b762785c7326182d171bc9860b55c6b3d28b173eb8f252c4cb1628a8b113c6cfae3d24e2f38b8f19719ca161d887d62228845718c7622134c273648de1308cc262928c21717c98a0b54f1f2e189e10b6c64e27842c70b6892a0b1466b3bd8fa23c7466719a89de1995c5b0a282de0c75c572a68b49714c2e60c45c4f250892604387c5712c9721828d4d711c13604f89e1710c062015988970fca6228e80820e25c3b084852d) (ReplayFast.packedGroup 6 0x4e0611346f887246c610f0ce928d842c08601156a35a78df65a8610727b8a25840c6d206641bf27b887228941b706f81b601160ff32b88f583ec08224160f75588d0a55260f3020808a23e60ef2948a5e30760eb2b38b4a28e8c1d839c33641960e30f68d2a2b88de559dc9f227b9675837cb962e69675836c9a220a60d7327a0d32a98ced831cd7e8319da1833ccee2ac88f9832dda235f8212831c0860954f8b22a8b421f24d4f37b8d863538f8a36f60c32b983d982fc9460a4884682ec7e20114aeb25d8ae982dc07601f88f9066e07206660b30ea84dd066c19a82be0720c683160a487cd700cbd270060ab064819e01160a703d80de01160a301ea015827c132072609b36486ba3868ddd825c32a4a36093275881d823c6b60b9866d822c2e60c5608724a89461f141a31dc81a2211608311d99e981fd552217955581eca9a32360770cc919580fc10a80f60730b7828a0c4606f37d93c581ac54a1734c073018729819c28a76f606335385e236d605f1f48831816cca614b5eb70a49eb5815c1a60c560533428d06523604f1b281a60c6604b1b48ddd811c1c20c560432e88db180fcb4222a87c180ecd0a34196b580dc45e11d84726c26033020a02f2ad838980ac1ae0806027343935975ecdca1ecdd7a289479b1ec879a25360232b58ad2253601f27a88d5806c96a4ea426b09a8a25805caae0e25e5f7979d39804ccbe4935e7f32e8d8679f8dc1803c126289600b353a0077508a25800cd0634293617ffc66e72086653f5c0121164ecb3b28fd57fec95a32d89fa7855ff732f8cba4eb5ff3043828671b4fbf2fc8de109acfbe3d1425f09a80160975fef32d8d4d7fac9822ce87b97f9cada0f65fe314a851a33e5fdf0518045145c1461455fdb3619d5d7edc6ae1a39fb57f5cb7e13084597f4cb727305fb73479fb61468d7617785b216b80822a8842a0e05fcf04e84597f2c88e2125fc72ad8ce97f0c6ba2fc8c25761ce1e7615fbf2fb88417eec94a0c75c9f0e99c9e17785260115fb724a89261ab9d717ecc07a0e25faf3418d4d7eac3a610e5fa72c98b3629c5fa32a98b6629c5e3b3859e397e7c51a364866d7e6cb7e29c5f971148671301cf023a14bfb3018bfa29c5f932aa87497e3c7762535dff77f8d457e2c2767328d0e2458fc97e1ca4e33b5f833268ced7dfc2820465f7b04c81597ddc5fe3535f733648de57dbc7622105f6b0a182d57d9c2e23db5f6326887f57d7c10e0b15f5b3448ca97d5c07e1d15f532629e6e7d05f4f01f9f4b2ac874d7d1c75a7635f432628b3e35e5ebb27a895621b87267ae5f3f08081527cec1a201141bb2cf8d6d06cc1b206e80457cdcafe7925f3304082c57cbcd163765f2b04082d57c9c52a32a5eaf3439ead7c8cb3229c5f1f2ae9cb57c6c94a0b55f173c58f511bcc6f20c45e1778588d57c4cbbe36f5f0f01f87497c2c9fa08a8cc62355ef73808d863419ef57c1c6ea7bf5f0300982557bfcd923775efb3618dbd7bdcbc636f5ef301d81597bbc9a236f5eeb11386717b3cd0636189163cf8fca3ec8f9a7b35ee73618d0636f5ee300c825538bca4e33a483f38b8fb5045c02204547eb2de883e1fa5e471829e457b7c7622115edb2a98bad7b5c7da2785ed304c81653dfc29a3df5ecf36f8d463698bbe2bc8b8e3205ecb71a83697b1c10a2608b467a15ec30aa98ad7a7c9ea32f9e9d7aedeba2365ebf24a82e17aecb163d28a257adc28a0115eb33419eaf3618dc17aac2e60c35d2f74b87c57a9cab21d24cff1f5884133cccfe28f8cf17a8c9ea3818cb67a7ca2671a88d57a6cae20f65ddf3839ddd79acd2e3775e672a7874978ac3a617b5c9f0ec9c9d77ac13a0595dcf0228aba0e25d8f1f48829751c51a1775d2f2508d75731c7d62115c632f2869a3724faf0e985dd3e8cb461f04f9f3619d8d38dcd1e35d400b032800a38d4f9701a807223e40a7029894d3e4c73e35f4f8702089013dfc28e0114f733339d453dbc97e7994f6b27c9de93d7c29674b4f5b3439e293bcc57a79a48df2859dcd145c35a73143970d69c610d1c3460e5434f0d385150e7c3460e7439b0d18399112c34a112472b1c48729235c8ba237436b22e88d50d0c3420da4ea33bc8ea13afcef23af4f3f3d68f3d3b5cf863b5400b3e880093bdcfa23bd4e4f3e88e4d39ecfa239e4f0b3df8f09245cf962454f433e58f913aecf963ae4f073eb8f053a7cfae3a74eef3bb8f713ceceee3da4f033bb8f01392cf423924e3f3d08e3d3b6cf6e3b64e533db8e5128ccf9e28c4ee33e78ee1391cf9e3914a333d78a31245cf3a2454f3f3cf89157a5cac20e8c3460e85c972a69c9523dc97628388f5712cd0a7125e4f2629e4d1ccc05e1cc5d0b0d59d09729c3567295c9b1649c99720c35a7204c272868c250e2c3520e243870d483851d3c7161d34cab2318ca9085c8ca085437f0d4837d0e0c3520e0437b0d483790f5c3560f543db0d583d90f4c3560f443cf0d583cd0f2c3560f2490722f8905)) (q (ReplayFast.packedGroup 6 0x7b75e9f276830d777cdfe85d4d4f3418d4d5b0c96277755f72599e9d0f0c3560f055f357c95f55aed6ba5b05c633439c61859c28a0c35bff15b9bfd806c9668065f9f1b79f9d3e7cdf23e75e4725c9e45693c9ea693614b2b3a149836c13a85946f30a586f17c2c95e7c24397130839580cc5a680c60bb2f1a0da371484f3418dc11dcc84e212877282e5d9714683720dba195734cd2a3488d8a7658de120ac8be73447eb218875a20a414b278814a1fa5e1b3419e1a74e62af16d85aa3278ce98aac27e0b582e277e5bdb1f49b716cfdb3e1189bd945cce1e1c3513744d9172158857668e51736e79bea15a9a5144ddbc66a4855a6fa512f45c912e32d91358a9ca522908b5689c8b4d45cccbe32e91718a8c1022d44f2b3318f29803e00e3ed629f25589fa32d8e063cacf2a235629b3f19d6236962973f1a2937589d398a3e1ca7ac628b1a48709893c8a289362871c58a66290897e23e8d7e0938ced78ec98a78e62830af894d3decf7a3165c0f043a269702dc0a30c9c0d89fd922664853a650627b306885189dc6b20f6627322aa24d89bc6b21be626b1c5871a26187c5899e08671b62630ca83323f8625f0ca8fe1896c32e895c32a3fe62532cf843d88ec53a456c45e11d9af1453cd2e88e514b452885e21b914d452d15a2189149893c7161c6810626187bd892c89e1c7871a7ef5feb1c5871a7fa62470ca908d363ca723838d8d890c97a23e623f26288c21c68d1e88ec2862534d8f37f8e0a37a918a4649096345832a0cd90e640f827e363619717783b20ed9cce71d866d1f8c1961f88845693c95628943eb69383e97c8c3a61b585ed36dcb227c84b772b38b7629c4dab36a899236d5ea32599ea1760c1462dfa195609cdea1c357a760986f95d5d7565e984725cf57571189755609c13a1ac9d81448c0220564beb609847211e97691d4c07e2aa87512f7cbea2f78a71447d11e4488a7188dd19a0ce928181dc32a0cba075587d61e58d62335ba96ef37d96ed88bc13a76044d3134843d561ca16287921a21f958588ac1fe320622707f81595d5c45e5d562230068165609d82611d9755850c07a850621f28e8381886caa2885c07a0e062135dd845e5f561ff2b683cd5fecaa210c970301b8381108c42e87f4413108974e5c084125fe620f0cb904d87be1ee287832a882c3364b762072b883d55e2c32e4f857835e297820fd97f95e2c3ee10697890f0ca520f08045880cada0f5573788097360ff9781880c3ee0f8974d87fcada87ec0a20f561f70cb92a587cc6ae1be61ef287a1eb4aba1e70cb93f5878d2060ca91d5877cae20f35d9b02b83c95d8c52232a565337d96515c2d28a0cb93d15bec9c62709d99108d6fa108840a5d856fb5c2840e5be61d7868a1de86883de5d383ee105973687596f9877c3de0f883fe10097828759701876c0a20f4571f02883c95c5d7165c761d7028961b2b683d157cca1628695f258695fd874c58e19d561f37d8dfa58b561b2858a1a57c8bce58755f32f28bc657c55f72858a1a58a95f62f49619583e1d2548869658361d31a8869a540563337d9631873d05677e91d1872c6921be61c735d8e21870cd6233a57c72b883d15dfc0920e8571f5f1848e5c757172858a1e120849212784aa5df971602b813207561bf02b84ce07561bb02584b62b2839d86dc32a54761b30cd92b586bc32a4a161ab4f3832e4a161a72b89ca5868db5e5fe84065d3619f2628d796ffc55e1599a556d7c3fe10697616cbda421019bbd129c4a66ff84926cb44a712284a66d7619b05184be11661971328459815c6ca81561932f48dc56dcc75a218882d662cbce219883165dcc9e14b56cf65d998a68c854e6dc56c35b096be21896cd65de19265d8566684619314e853e64d5a1b864856614f9a19864da3a1539b755aec872219887a5ae56c3217886e5b04be72f9876e210618f28387d62238baa862c73e2075eb337b9eb101cc7ae2a780721d35d2f2609d2d861c9622188a25050c20e0508045860c96285fc9f2289617b02ba0e185dc8662f1a17236f890e2448a267c5882985ccfce3f48f16049882a2428a2585bc97e03c824a0b2616b258887a09a474b01c8a9e1eb8749859c07a05952ef18485fe18592ed858d3fa857c3364b8615b0cd92d5849e1264b6d3f20cd92d90fac3ea68d99ca0fe98850fac3ea0f9840a62543eb62a83ea6ac61573de8f51527d49e2be9409854d41a2bd9409693c4060fd841e61c59f767d9b061179a4d67dc46211c99f5853cb7e7f3614b3179d11851c03a0078165850caae0e0437f2ad837d84fc01a056613b2349ae584dc32a552613367f84666a460078018d5184bc46666d612b03f80e601161270ca832e4aa612368884766e3611f0ca948165fd97e119845e68659df00c826565fdad611d99dd65cdc4682d8159648d97265f9a1e15b992165fc56a159997d65cdb7a65c857e681611b01d8265845ca060bd60272b48d35800cdba800a025844e11221d8882) (ReplayFast.packedGroup 6 0x8a4e29286164d71a0a49d934cd1a35e64cf331a4013cac9f22558f298a4e2923d264cb010801e09864c72a8a4c302083892c7cb1e35e64bf2a98cf91cfe02e1cf838992ecd963668db671d8d1a35d64b7369856236c64b33618db192bc8ca231852d92acc1291d60bb372891282e569b92a96a6382969992acdfe37d9695929cf5a4ef8e0a4f24f5b37f8df64ee46031808f595bbe4a638296ed929d6ea37f96f5928cdb61104fbf3868fbd927cb9636c649b25e9da5925c02e00e871a07188458c2c9668c264938b58c817ddc8727d8489b2269f750b2c9860b2648f1a89eb1922c9f236c5fc77f185a9921caf631664836fa84666c4647f27c9d3991ec526085647706b889291cc7d6212630b27aa3093bece523be618f27a83697f2c7d67f24be722f8a161f5888e2f9a18d784ca16784646f1d088f93d8c7d646d4c0313784ea0ef8c0229c4ef73bd8f618f1c7d62229f6d863e18e8f15dd729c9c767755fbf1f5888e7ef646b2238cfd919c89e7ef64630bb89e17cfc8927cf55f721e95f577fddfe2355dd324d8282774645f30481ae13a645b02187bd8d5c9ee8d55eeb7339eea0115e4b2be9e4917cc6d617c5cd37118165377dcd237764571d08905914c0522a183417c6c0c210f4eef2499f193a5ceee3a55ea723e9ea6768644f02083798b8c23a8b8644b261a0b5911c35e0d68665910c1ae2fd88dd90fc0ae011643b28587d68638be671d89e290dc1a273364338f28f8e758a2f590bc612794642b17fa061909c2867805e1f09d86967875e3322a9e31908caaa2a98d7d907ccba7b2641b01d8259905dfd61995cc72249cc5904ca4a2eb640f3f28f4235163e3184a3e1754deb27549e05902c9fa3ca63c32e5a3c277664072988bad900c6823c263bb27ea3b98ffc69219f86f98fecfb60499dd98fdce221c063f302680457fbc95a7fb5f3703c82c525bc96e7cd62e30baa2e103fc0fe8fbc2460b15f572019f55887c07a04ea21e116473f1cf89058f0e3c23d262fb25182d53c2cb9636a4e673998e6a3c28fba8be63eb11686797d1c85a7d146ef0e98d2e1bb85ed781c9fa78163e70869e0d8f8cafe35240e31cd897673580e21ef63df3ec8f428f263db25fa2b58f5ca722e987da1148b898f4ccf227589b67e0873e2a9881d802c9f2259a009741c8fa7419da18f2c6128f24ea33a88fb91b7cd2e1b79f718f3cd0a81862c71d8889a8b15c730439c718f2cafa35263c771d89e18e7d82e11e98515a1e39e5a19695735c71a73563c37588da977bcd0677b62f30e9a2f18efc3a610d63bb08a8f29696c45e69663b72a58b498abc5b62a9a2ad8ecccb636b63af34a8de51eac89a1ea63ab04287c98e9ca4629a8ced7e1ca367e145736e8857269063a32908a6633b42cb82182c98e7d68632f96d58e6cae60f563972908a522d260238088b49742c436742844189eca521c68a5e1c7a279785c95a7855f1f0229f1d599c61618296658e4ca3a2928b4d8e3c0820e1602b226a0298e2c10a10f6017020a015616c3ca0f380b62b955f357c98598e1c0de0ec84357e9c4427e9a3857b0d86e7b0638711084362b69c558e0c70e1be86ba3885e671c386fa1b18e211e8c7a2799466f084866d781c95a781637f08485e56fdcaae0e1591764583026fd637b249892a179476b1da80ee1f1637728e8a5a33b629b361a29979ac6c679a5cb728e8a5a33a586f0ab82b661b5bc36ee8c3a6f04ab32ac807e72d6373686998e64fa36f14e99798a6e29a7ac636b24789e18d9c3a61376313327a3118d8caa62aa89057b0dec2663635f0d9a35b1849a418d5c7d22178bd28d4e172372634f1da87c97f0c85e8415f3b3869fc1065c1967ce634b38687098d1cab60e15e7f3419e7d8d0c366161633f2a98ce9173c60a3428f423b19c4a1738cae14485b18cedb1611c9a018cdcbf606b884920aca161d888298ccc6ba309632f25989ee32f87258a7c2ae8a7632b3869d258c9c6927ac526b24992698bbe2ee6d263231ae9efd8c7ce1a1ae86fd8c6c6d2388631736182697ddc7621f85ecb3429f751c9c86e1c99eca28963132ad8ced5a1ccb632e96858c3c86e09a525f21b925d8c2ccbe23563070dc85b5598e306182861659863074ce85fe4d56303249892a7c862ff32e8dad8becdb27d8c9927d862f732e8b9236a62f31b59d45178c5e236962ef6bc8d426d562eb1c688c2253615321b885e525549f5278afe85462e727b9dd97a3c97e08f9e8d8b8c51e08562df24689360b2613384ca2db11d845e6d55c2770984666d362d728e8a4a2d5421709e82158b4c91a24d82cd79bc92679b43c30f083d58b3c28202f62cb31ca0a211062a70d7835617a626b041a2a689a62c71f287be2a79cb58b0c09a019811977dc95a77d62bf41f908201162bb41b906a0114d5730b8af652740d70939f31034c0d200080d5352cd4a2438d558adc2867ca5e2b1bb8d2e0a19e298acd0b642e8045865d0e2439804585dc6e27145edf06b889a))) (q (q (ReplayFast.packedGroup 6 0x7e3e0f280b5cb372c9f8d986c33a46e4f1f3c78679985c6b21c25aa766f854e6a945973278595960c2860b5a5828765fa30a082d52c6cd1a2c68d796abc59e0df4c8b3468d1232259c76719aae0f89a31671c3fe0fb99c5322cc8e7e88c89180c272180661362483e261f660f1ad8709842c10678080ea0b1827a842660b37a9d25101c4066ac66070f6843d980c6ba8d24be72838be57dbc3ce76683ca294800e82b48972259f6d97fca4e2d54ef72a58c5e2eb4c3718d863a73a4b0329e878630d872a3bd8b011e8c8061e85cef01f9ced112ca9e7c3418704b84b2209818611265fb38c80c597dc07a976859a058815a2028032099825697cc97e35f65ef79ba19d949c2069494efb2348ef997aca5a33e65e78dd8bb5978d1da32e91f9977ca5a2ed4efb3be8235976c59e80b65d70409c5d974ce6e2405f230a19f21973cdea1c2657b387870983ec08a83e60437ad894d7bbcd2e17b5b7395e9a4d263cdfa25988622639b723c48f163d18fce2898992213498f2598d06268898e09a5577282868a81054838618bd23d18f1275d9eee1fa535755d93560cd9481972cd167bf65c782d81993c3cf0e36c65c3338a49996ecb4696e5da30909da1847c7b68675577779a11e55d619327b885e86465bf09e9d91038c1562288aea735820e9408152038824196ec9821f25b872ad9b8596dc94e1e782d596cc35e0d585dd8ebd4264ff86a21a693ce1b69405877c3ce877a3ad96bca0e1cd881d785ccbe785527b37d927996acdf647f4ca792b9c3a32989e1969c10e71b65a309e823a764659f32f86167856413110843e0db83aa7ba48b322c88f622d51339049131966c35e0d6867993cc27e0c36013904956144ce012559512f44b9131904e4125778cc6571641332e8cbe572601332d9559453ca1a4535d0f0a080a572dca36904516f72d9ed92d7cb5e74391b944cd16e44c8cc64625df732d8cba55656eb5a196ea5a48cc65b45dd309e9dd1743ccb68045b6b3419df5694cb522d38d1e74359e780d9a5211999e53bcc80e058457393c8ef215c457715d9a05152c54a14d5a0b6da854215a9a096dada261549b69965cf1275d9d8e2448dbd964cd1e179649f0a185e5487ca0a1a2a49d47bc68e87c47031a3870146ed1ee46e9de6487658f7529e9201a82657f8cd1e1ab8286179898a7729e4e2a69fe1962ca362b68cfa35d65871b286f9960c6be1c251ef0cd91ed864cbd21f4a17286464f77b58a71050c14293d5d733479d7195fc0ba0f4521f487832a47b657b20c8f4503ac28203a9c6d95dcbaa29c5ea73e59ea595cca9635b656f3618df236f656b1ac8459956e3622419da220589767c34f832a7874d332c7f21e287291cbc8d21cb8f8233247af1eba559959c0220048119958d1da0cc93d53a6cdfa381927d2a3ca8e15f805a0d041870618e4a3a64a7f29f8341949c5c2949655f0f98341956ca9e2d560471b2a045546d51a4be8336507653b086a01d546e53a779951982edd763c48bc620c830282e644b026a09d0b7c2de0c35cd7041898628387362ba88a291287be08f81527355f7f0b39f7e0b1598366085661539b7d660d99614e9981955c20608c45971659c39954ca9a3568ced953c02600c81c970bcc3a3119c2d90cce0290c56235888e0e381962558bc32a57656235888e0a58b654b3818dfa53d65475788df657765430ca950194fe2b20caa2b994cce0694c50bb0d4835610d4d4b43990b242e90de17f8d49801c966801600b3818cba342a009352c96627c8e062898f4e3d08d523528cba83d653b0ca941d90cccba90c65373818e0e539653332ea00994bce0e575652b110843a02883d90c7c6ea0b99efe309894a760831d949ce8a3ad977e28b834d948c6d28d2414305083118e3c9662bd9dda7508d45050c2d60b3809a01a814185ec06e2a88385838df320409cbe10d5fbb23288be09956a737e8e065a95c1330f8c3a7045ba36e882c5765df320409ba372f84416e1c5a68e35b7b0529fb9695e0e285e82920c748ff25f88fd151c6ae765453714d9a1e6e1855a6de453714d9a5614e9ba114dc5361519a41947cd1e7c848333c49d7620c60cf25f8a0e8339da5946cb722da8671945c0220f465132628d71943ccfa8908ced0e7c096126839d942da360fd99bd941d9261559a417e3cae67e359b366c9bce1599a99940c20e09564ff22f88c633e64fb09f9ea9787cd0a1819e1d39ccd2e379483320d88322449eed267ca962d543072fda475074c1d23708fca3f4891639c899e0c141d326a899a074830593dc27e0c65acb1a683926b24ddb3648dd993cd986664857664964ef2e184597f1dfc616c64eb0a18d1e8a94f93336897a3e44fbf1b38fbd807c956807647b0baa479863c9568635f273499f258b0c1f68b061670b7a165727c6d67275d970d49d95873d052873597322f997185acdfe85a60bf0a2a0bd939c7da2e264e33278cf93d6cf5a4f246e71b99f71937dd6293564db2ad8cf9) (ReplayFast.packedGroup 6 0x43588662978e0e25989f62898f4e3d08a52290a64e20d8c1e242828647b9eee89a914e78aa3a2130a39644c90f62eb9c25242d0d6383896634e801e010803a290802e8ac9e4a42881028e0868e6e88af235248371ae801e010803a00b86de7dca2b2249894a7929f2a42842ff2bc8afa70390a109bcfc6758921d072d0360728e120bf883609b82e640887d22978a6629b8a52290890a24491863639de61ada0560c59046449816e25a998a7c581bd244de8283b490b8919de6941904509bd0360728e120bf8836408826e0a5cdea983426f21789ee1f489122648d0e8d48d0e244829621789ee2f1826e25a8272289826a3d1899a3cd875a7a0890909bc9120a58dda258875a21789ee289826a3d18f4e2668f126f6891605b826e93e831a1b89005376cdda85d903298c9019376d006446a27244449930a586da7a0910d244c6920a5885e27b9e828229d36401816e25a8a263d18f1220c9bda2f1890b8ae91110a5c85e27b8bd285c8d86242a35652086921a6a08a05b88323d191567f0898225a829674d9015242c85e27b890e2448a267c59d8d20dd02237686da7a0913a83b91164598bd21a68d0e41d89923728fce3f48f160498a26242896a20d901e05ba4f941dcdf64584ddb4088866452a632457499326489f286442ff07290360bf8dda430832a41d50c340d81ca0bf9d4e376a64637690c20ca9099430d0220e1832a4254ddb40890c24359d4e43a838643942ff38481ca40d902298c914a8979f460bf8dda43a8bd244790a90bfd02240d81ca384a632452a25e0bfa53f387a1071ab87090bfc32a376909a98c832a41c9076258875a0ca9bf28418f463c49bda0bfa53e75d8d0e75b899a3cd5f4798c8dda7d1832a42690720ca9bf28418f463c49d7620c87ea0c089a23716107258a10686091617d1e63243090be43a89ee7d18f123d1a18637d90e5897ca5e2949d4e4478c29384e25e9934ddb3458e12376617327b87d285ca59636f8f462438a25988c9821f1625f779a25e0cfa655897e25e779a6510e1c9ee1f48d8677741cb40da6220e181ca897e25e3fa41cb0e1803a00b81ca99466230cc833e0cea1cf3fe9de6413511f387a61540fcbc63438dbd0e1d11e988903e88f89ae0a1898a0768716007804200e8a421ab9f6a8ad9d72963a1ce0e18d7e8688d621c2503f0ca903d988e25a40f62bb98c91195d7df0a419503f40f911e408801e29086ae890898a893a23e0a19f6a8ad90be75c81fe0e090a221890b20d9975d890d04e648c336400511f753911e408801e010803a00ba63a890a622648909a8ae869e3439096361826a258a665988c32a890e63a753911e40f9022007804200e802e41390ea8ac8d0e4398d8689090d6387a63242f8962218a28a09a62432f1a56e3f481260cd9dda400a24e42f59131c5801e010897a2838d7e9889153283a241447d11e37aa615447d03e7538a5e2948c2a44790ea0ca9bf1447ca6629b8a422978a523638df600e802e07590222978a662948a42439911e45f817e2f488a698d991140fd0222978a527a0a0ee30a91527799bf20cd903e37d90456fcd09637d9099454c6da7a0a6264549de60cd9015454de821b6a6266fc9de6454666b1a386f96fcdbf27799feb0cd90056fccd0e98e869a2f494820cd9de640686b67fa88a26fc662798e801e010803a00b9096648909a8ae905e7798d0e361869a9898ff9999d07225aa24e3fe60ef345a24683b9da9891cd163849f0540de246437908e0cd9de640d66632349999072e4fa85d81c9454c33641150fb09fa04d43dd0f62bd8afe43e50f74548afa43d516b45a8cb645f6193458a19246459f36c0847267c665f32d8fa989ac9868ada2696fbc1be7c59f456c5db161199bed8a1ca0e8a1514f230871a25f914d3eacdae7588fa9996c4d607247272558725995c33a3fe65070cd9099648c862219907298c9085153c54e6488542154a505895e25640066533f683363f8664f8988fea0ce904d15dc5369928576682664b14d8562682663f3879f41865c01e010803a00b90be865886298f66470ca908594fc01e010803a00ba53d98ec9f298e66437889d9198fcdf609a5feb21588667fa90313eecebe3ee663b27d909598dd02221888567fa915598cc8aa7fa662333882558bac97a347a2e9431cce289f507b25f88f9408d07a0ca83364319de6408627f25fa621153d92289f853e1539a4185ec43285e42973478a1e0a5a2e9592c9ce270894d05dc1765925e7f0ca95e1795c082166837971bdc6e2619e55782cdee79f565b0939e09595d65637e8e0659756575968df65955987686998d61ae63266182b661a66330ab82aa6295fff7ff845a98bca5a14b5fe710d9fe6110662b8b88045989c96a09a5b732198bc66dc5fe31a6a35514acd2614a85e53dcce1e7f84c0f3038f71988c24e240641796385269645f9f1a386ba1b79f9e1469d460bba415987c24e970617709fa1758f3c95a32da3cd76bc07676b8259)) (q (ReplayFast.packedGroup 6 0x1088a960478b5616e8621030c77a1e387925eb9f565ec405b01297260ab804a8b480ce001977a01696fe0ff92ea10b81de15d8a85016c04a5c980ce22f893624680c210282b20b4933601697ca2a388d23a097ae38f81de22f807e3e087a21de97b207b80d1077d7ca24c891a5ee8d76350933d016c0ce246804a24d80c20b497260ac840a4ba805a001977a0d885765efa4523a08efe38f83465c4808e07780c50d1d7be030835627389ca23088ca02b8132011807e5eb8a825ec99ae2e288c623088be110a4a233d41cf01a82d5033c5321599726012c0767ee40070128006156853a5e8862e5e6400722f84960128006170979a18b80cb11c97a1001ca2a03397ae0188e8238f8e763ad8e8a01283e60e383621d184da00196fe024977e0d18aca5f080ca1269711032d6fe5eb80ca5bf89d210d839a073883a31a8c221bc81ea48d439b5bf97ae24b891a5ec87be1e281ee48e40cb07681fa032878a5ec40071368006126849e07d9711001c39a0d18a2e00180960d397125e6835e417449f24c8936126849e5c497c2026905e827883a8a997b207c8ff1136c4820e683462b280965f084da5c447470e3893224d97ba2b09e965df80965bf9712417a2a610e90f1188c2a234e8621033ce863ce8e8238f83e622f807e1d197b22c197ba01c8f825bf877a01480920ad80cd1d1c07e22f87a220197ba2ac87462b097ca1de8d422c34b0722f87525ef807e2b08c422c28b061de8d427d297c928ac8be28aa55e01897ae1d48a8711d97bd28ac8be125404b22f804a125ca922a197ae1d497bd012c4963a48eda3a38e7a24c89360e385ee42a97aa17183e622f88ca957804a016972618782a2096449724c89360e385ee42a97aa17183e622f84963ad8e765af9e960e897ba28aa55e01880525eb80725bf56bf0f988be00080929578a7e5bf8a925ee80725eb50ab14c853a92b9799125d7aa17183e642a84960e650ab5ea85c60f98a2e42a979a0d380065af50ab5ea85c60f9835e42a96bf125834542ac09602497125bf905f01988c223281328fc4e975ca82b25c14887246a36919ac72a19a88852f5caca86e8e962f545772a9a4fd15cc87e22096bd071c02e00e81c5158c54a18b854d152c5721589bfe64a856a66745371529a0a14d454b152857533dca9a33d456315c9bfe156856265047b327c89661ec98a93fbcfee42a832a4174fef3fb817e06a86b60c6905e09f9fe93fbcfee0ce905d66bc13207e883a02ba659648ce0e8e34ccb0a19eed2a0ca823324c4f3139c2d1c9c9ee1c94ef72d98ef562acdee7b94c97325a551457c71e457589789e817d053c14e93b4f932838f91624e24a05f519f12f9ca6292a199464cdee7b351879289fa5173c27217343c796c83c5459c95a77f473f283873d458cdee8a643c30f083c9380ce028bd515f925817d455cdf691f4f8b0428f8917ccd3217c514f1668082095514b0ef85ed44ec0667de51274d1822251b511b3659f25445c06604ea225444c4d6869510f1908b79406d01a46f833a4a9501b0cf901943dd4460cd931d42fd0c242f91a5430e10e42fc33e0cd91d942cc3f20fba611428ca0e91b50776dd85ca6e9506741990761068416625507741998921079ab1419c3ee0fc83f662a440710183e20fba509101d0660ff8405419d9be10699c9411ca1e27889360c450372dc816940cca3a97a50230d6801200e814682b501f343a169406c33647c500740190170cf9cfd401dcfa4674feb51a8df651b4f371ad81aa8224d4f2559d5d266c26601182823db42ff1a3a38105fc17e0ca82fd20bc6ba1c241cb3818dfa464417f85182fe896909627c81ca38182fe34e9022007804200e802e8a1a2be32d899a8939072218a1867a88f463d28f4e0868f127588f4220b817e41786b21be9f321a390568f8906520bd0721d6882e2688dae11e8da5266e2620bf48fb32d8d4d20ddc3620d9c050bfc2fe7798999169cd7e16988f9376c58e1648905352e3a22bec256241499b1ad81ca34e9dbe24a899a1ad86da072a66a2998d3a2908cea007804214ba4ca0e2854e839900d266e66a264c7160078042095a3a224049171a389131ad86f920dc8d266b470376a894a77842ff07282fe38190e50bfd0e640882fe890891624490ea010801e00b803a20da2b2072896627c8a263d38f4290790b238686ba1c0491721a88623faa27242f49130728042007802e00e88368ac8d0a89082fe259902237e90e627c8d8624490aa1a6826a865886a89c8fe9244c8360728042007802e00ea2b2439896624290b217f9e52413490b1aca66920dd04e07282fe8ca90ea37ea24225990e6361a1f21a390b27949d5e18490ce993a3da42842ff890883640890d621981ca38389660bf90ea43989f21ec9ef50bfd0d60bf8966007804200e802e749a2b2342904e27d8a263d38f422424837413883664842ff2bd82fe42f490b439896634e87163528d4632b8cb689f90cd20dc1ca34e8e221ae9022) (ReplayFast.packedGroup 6 0x614c13a95a584b0cd832e4f341873218ace32340970258b6206158471c697aa05f583f2fd817e2f7583700da2214bcc03200581653b6ceda11792f15f4c06605957cb1269a9d5f0c7ca73957bf4a8832e4fa52d30cd832a4b457bb11d9b595ece1620ca977d5ebd33668057ab22788455e8c2c27eea2815e7c32a53f579b009800e099577f0cb92b15deda0611d9b7506cc1b282b574301d807a153573b0de9e567cd57270ca95595c4c32a55a57070ca95515bfd6fe0aa82ae62856ff61982b665556bf01b97fa80b8d6d58dc06e1098379583d60e6559af61559ad1583d60e65b853e6b6560f15b854265455ef7e38d7d4cdc45e1199a95456d15a678846668e52f33b6846664f525311d9a1a8db99851cbd9821cb99453e0c21e3e0524f1059a3948ec032005815948dc0126775203150974142ac06a095505f15f845e6554ff366c8ff215a856e6514ff3665857e6914fc32a89cbd3e0c60e6494f773dd9a621179b253ddc4668204f5b6e9847668a4f3b6be845e1199a468289bc93c3c42a7714ef301b83793b7c98a7724edb65a84766474ed366384666554e2f28d8e2d3b0c50a4934eb734299213aadd4e1ae8b4e72b8d2a7dc4c0b1929ce91b9cc0a34a86e5332c6c63324e9309382c53a3cae68764e8b3828f593a0d41a5088df2509484f361a2962134673199a05a19c4e2b3a08e2a4804e8738296353a0c32a0cc91d10d3d60e0d395ed39fc51a0ee85dd39eca0e25e8d7d39dc4161009a35396c5fe7944e4f08b88d538fe5425014e2b0cc833a4f34ddf3648ddd367c9867a14cf7040a0e210d8aa210f4c93003836e7f94c8b1f58fc131ae12a0b14c5b95b8f763164c4336486792e2c53a1509a992c3c45a053a4612c2dc467484b0724c9b792b2ce1e06e8c8a35e4ac336d8d6d1e5ca1a2858c211d3ca9e1e5894e2d2897a1d34ab32839e112a3c9821ef4a872ab9cbd2a0c9a626a8f0e1fd4a7b255a01928bc9d626da18928acb964d549cf32ea125016c05a2d649cb0d5835a13848c306e8ab694a47cb0ca87a51edc00e7c047a70cd92bd1dec33a48947470ca90ad1cbda4614f9a211bcc33a48243b70ed85ed188c0127b8461f0cc91dd168cec2787459f3858709166c61608a8cbe664439f24a839e788458b0ce9229156ca9e2a68d7d136c32a4b744970ce91c50e8c32a51a439f2a68d790e6c39a30c8c4a611439b6128c3e60f434f57f869e53e434719486f908dd72e61488d260d41e71709355078c63e17941130d688c62308b722ab8a71032c4ce7664053109a1d9001c8c622f8a9a8704003001973a01497fa001973a0148352417971200081e20444003001973a014806e000a5da5f280ca5eb97ba22f8932246804a5c9979e35d88d215b8d425a24113001973a014806e000a5da5f297ba03297ae29e88be14c859a162979e5c9979a35088d20178c9246e872e07f87865ec40cb5ee80065ce805201b80020d488be24c89362469c8a2ae87a65ec905e7ec83829769712162842604297ca35d81e65e7979a17a977a35085c249440535e796fe00080065ce893624681125c982d20ac80ca5ee823601e81de014a5da4ca856e5f2423703297ba5bf80065ce800204497260ac891a24d82d222f893216797ca35d8d424ea88d25eb81de722411322f88ca24d891a020859a04440cb001973a2a896fe105800201ea21a0e29cbe10a853216297265de979a0aca5261708ece1874003001973a0e6839e5c980065ce839a00085925f280ca0d382365eb88d222fa2d24eb42375e888be1d48345032d7ca5e782ae001973a5e88da25ef88be1d497ae23480ca017a1420f78d9e5f4839a14c82363968e2a3c08ede1cc862a1fb8d422ec8c725ee40035c980020d3c2ae5e7400313683de12597265e682065e7839a14c855a5de85c21878ece3b48e8a3ad8e4e0d3a55628b80020e8455b1368496001973a24d891a109842a5bf82d207797ba0149295136c39a001973a16c8ab6885449703297250e7c9d2273a1d10e6d7a2001973a828834711e97bd07ac93624682d5077c8be24b891a1f187ca2019f1d044c2d609840cf2b0839d032c2f25e840c33a08efe1cc40a32a58c762d44007001979d016ca9e1ef405322f80c1001c0ca0ff88be24b8936246805a5bf82d60ad81ea01484765ef875200197ae5ee87c61e392f1014d6fe0ff83621108a86001c0065de8ada01480ce22f87522a597ae2a4834239f8e823b68e3e18a80d234e877a1e28b4a31d97b1016c0065de8356417971207889d224d830e23080a201983fe01680ce23188be11d97be1d497ae0188a920d08e7e3a08e7a3b68efe3aa83461ca87ee0448ada10b8a9607783d229c87b61208b665ec850e30f97c1044d7ba0e681120a8a2d218a85a235097c9044c06624b891a047811207f87b90e6c39a125849f0428161125c06622f88ca09697260ab92c6102c32a4a5439b04081610d1c8be1d497ae019877a07797ba1e197b207f8ef1077c0a22b6842e)))) (q (q (q (ReplayFast.packedGroup 6 0xc48df638196e6537431309180fe28492a242083122c194de1b6947e34386b60b980fe309833e82291ba81581aa50e9fe2530508309194da4a8896a03f8c2653481be3d19d760c482e64c4947e42094d675394de0e19c62530a04650e508351f86b603f8c2625a908206f53131b683135ef82470c483360919d4e4ea46d75b49d4e1b552d33439fe10c4c0fe3098a124b496e20cd93ae4d483124c493a50c4e61a1ad82e62878c2682283123cd89364e483864ec8d9205287014c4cb064ec8d0e52b93127f893920ce8f3646e54af0b9a0569864b073868b0503fc7ee03f50cf1ada57933ecd6e3448cf9432ca0a1a18cba3ea507f6e7847668950271afa5911d6c1068a846d752b8dfe37d96d5091d3ae37d93b103fd0260918c2603f9de64fa937e1d6947e1b5a4261be91ee1c2949a19f945e37a94da27c8d525358cba41f9b0e534507f27c9f3a0c194de8a494c1354c286905475b77993ea4df86b21d694d62598d525348e0e41f94de92a94da53089f22198a26420cf4e3d0a41e99a945d41fcd521ac875a36e8fd33888709354dde64fa875a5358d0a259907e4209f3a0c194de56794da530869e27c9cca3618fca09a8f42218a41e526945e0419e36055a2e282a475b1d6a1764fa475b75394de6ac9d4e53786b21be911e1a394d2536945e2e589f269240ff1d680fe77993ea354937e5359abe534a426526887a53691ee860945e3d28cba5b74d533f3875b77993ea4df947e1d6943a77993ea1a58d5253786ba99a94da535945e33c85fe32e9bad354c75a5358d0a03f94d2383896650e87ea3f28f4279294160408d5217f82fe5174d5338389665b08d525268af22289c6d1d6d43a77993ea03f94d275394de6ac87ea3f481260cc91ba53689f2776949a04188a271b8b4613e941503fd43a77993ea53680fe1ab8f728ca94d6537a48e3f19d6247b86fa517867e32e915503fd43a51f80fe074e60253740ff77993ea1a58276536907e4209ab23439cca3f18fca7588f423b1833246e88a643294d6259a41e787945e505a2e204080fe05482028af816e06580ea07494c21d69499432cd8627c8e1e45c870a19f868e18c862e4558db25178f3a11985426b74e7f1088405349c6c616747eb37f9c6117ccba695d457b54d8bca57043772a88ab635d42474098c2677987ea0a186ae96c90ca544832a433857a146868e8b89d9e39f85e617c844e1148d2629c8046091837616a457b77995c627d955a6de95ca44c8686986a4265629b26909958a8ca8306573a29256c455f157857a7eb5b93214817d544cc2640990ca1fa9de60ca953647b9de65729b7a571a61a7799df655689f6909958a54495ce8ca9b275709b0f7768f4a5b7dd629005513556868677d896690b91565448fa68ad9d7624896de62a50cb1fa8fcf1ab8f170a19d7290547eb7799b261fa832a57386ba99a9de657295725718d0a2599b0e27d955a77d85fe1a1a0629808b9657047eb6c39de60ca957277995c625995ca39687ea54d86b299a97251fac33a46e9de65728d86571896634390ce43289f61a69eae09a8fc63f28fce2158e623d08f1690797268b8868a13c95127cc810203f8152086820201182f606580b203a89a656c96de1fa95896c9dde67539b262309b0e779832a55c95ca570826e54d8d8627d833a46e921e3e98fb675d812640f9dda56c9dba562426f361826e7185b7f1a39171230ce1e2628b1a779833a0ca911e46e953645c84f25448b3e04088c26e85b0f7799b0e0ca9b7b5728e065715b0f7799d4e6c39b270ca95cd6c3dde637d832a5725abf37a8dfa74994dd6accdf65365aa72f498a920cc86620c56df2ef8bca2f495c291a95b1567d59e37d8dfa5b756e31b692d140ac152790431b2518319409cc26409902a41f90825ef833e5b856e775394d540ac336409cc264a8902a40992d20ce96e31ad91ba5b6c15606653ab4ea8e064eb56d35b68e0a38196d15b6d6d638396dd567d6e238196e552bd6da38296e54dfc33246e4c2752b832a5679de64df4b073648b052b2cb3e2b24b070b98a1e1ba9f062c18c25367c106367537f0cd937d696c24a7cd5a4b3618d0e09d869e75b8fc63f29d623b18da636ca4b681a5a23101906601b9bf567cc86e4a559e706a984622799f26799a0b0198201652daa665241a306887d666559f306a99f225197aa1f5983567cc1aa7aa59e706a804682f9e9e06859874bca119660c9ba19d446b67c998611a9981661d98669259df04e9d212e2cb8a6df9a2215a9b91672ca3e97f4b8b2e29a461549bcd66be13266b997d66cd97e456853e3b659af1509159033c49a72880cd665c00e008816512adb0e12a98e9611c71e611442366b999610883fe0f89abd66bda4610583ee6238422676599f6659a46105988d665c4020ff98b5661c46267c59831179b01654e33a1189a59210c71a1c7884205f592b679a036118847a67e58671c6871e05f889e61957d304e97d1619c8427608bf60538845) (ReplayFast.packedGroup 6 0x484e8721488b512ace8612a55ff5bb96f157ed5fa37d95fd204c33a0ca92051ffc7fe2045a5302d9a513a1cdfe3a1474f271874d729d1be0cc92d56f7d3ba38193b55bbce0e5bb5b0317097e13a5ce965fd583f299871e15e983d6b0dac26c084ae6f757cb5f29d01728c3ce0f28a360038381641c8d203f58eb3339d31639d42237d9425156ca0e15652670d4926560bd1ca37d91c55f2ca1e810448f7498395121c48e63a8486639448f12397c9603c43a2b8a529594cf7e17a527396a91f949bd27237d926d593cdfa5795627594964d12ac4aa589527b95294f237d94ed49dd4ea37d94e53a6ce9a49e92755cae06e4f0412304681222629d0d5bce2323818dfa5bc562b60b980e234972912acdf658a449312a849212399056e4c066747583f1c69b91499cab660f525b2ab8bb51fcc7f252440cf31480cd15cd25a21d85713acceb2143525f0ad80d1496d25a21c925d496d26621e925950dcaaa7c3485b50c9436216942d2f3cbce2f18bca50d5c9f52f94aa21694cd723d3ee4fc8af64f74bcf53a944a2f394cd722ca0292c5c6f28f8a5a2eb5c673418d8699749ff27f9e063cc9d5a39a8fb20bd89aa8ec466f095a50219b411701981160565c5b283a0c570dd5e27f695dd257cd862574c0b1938c09676c3f26764ef33bc837a02082c570be1d63165c0f28fa5dd161c3661848585701c97e7739f8e97c514b34c91496ffc69a7ab47d722487d690d9e116fddbf64ee8ba24e05bf72e58b9a4e25bef3319ff64f05bdb4af9fda4b75bcf084a1196ebcd1e70e42830548f6e09e828240a5ba748ea1191e8e0ca831828e96441771e894d905cc17205d5ba318d86421795b7b5b087bd6dbc7d696b4ae722f8ae559fcbca2f4967d5bdccc632f96f56c9ca0a74e484f282884d5efc5fe5ef43b734c83b56c3c17e06a98466255adf00da13d65cc16228399716afdda67235ab3361921d20ccbc620c5a2b1e68b49094c252283a455689c95a32d8b01679c5f220757bf27f822e78550c307690c15d8c85e85c513344ca0111dcc8421dc47b338187b10fec53e0fe46eb36486e95b9cd965d8513b07d91390e7c94a0e754af164a3111e8c97e52b407f01f87a12f8cbe22f68bee05f8a714e9d0ba9044c034e98c01461d0ba46156e3261a5b55b7ca4e96256d79119ee9399ca0239956d327ea3cd5b0c71684255cf24f9dd1151c68e15155cb2589bed0fec3fa94955c70d59f6d570caa6979513334e9131257c95e8ee4bdf08aa59d2f5dc762f7a3d5209c82612d8bd556ccb5610142ef0bb87de775559f06993a6971558b1568b4955cc3a67278f9683c8435556c23e91e553756d885e5694d8b3628de5544c27e7d954df1c6871e6e443b33dfa37d0a6c29a0ec85e9536dcce50e4fa30428fa1431dbae68a85526db474b2628ce2093a61e43182c679b8749535c17e2278841530c17e285a2e952bc24a428549b2839f8d51fe54e71646e31b881c20c68845517c97a3389da11d2c74a35d4ae72b9943b22f8f92283941771da4f54facd1a76d9c767b553b3042a5b94ebc7e2679421708f82154eac84605f507741d9ab53e1ddce3e153a70d5835a137539323d8b514dfcb6e2eb535305fa0a90b7c2de67941e318c81e14c4cd1e927422308b82224ce512712e84353d3c28203682d5367c32a4664d533479f21316c94e2b9a57d2ffc22e4494b0379788d51bac6ea2afc2e619e4a071fe880a27848c32af8b0115ecc1205f8bfd0e1cd8a7cb424706a9cc5052ca1205241d30709c6503fc24615e80fe77993e903fd37e0e180fe309857a5368a02074a57a1ab947e7539b7e537945e37d86d72e89a49074c57a091838653680fe30994d63819e32526886e8608f463d29d7675886d651f9cca07446d715e8e0603f8c2628086ae8ca91ee1be94de517867e361a2fd0e1ca0615e94da2309d4e5378d865348df2091898a03f8c262e48a020e194c23f3947e1a79a4a343945e85a80f21b59499281c0fe05848c34dfa38215e94d253694d603f8c262e4824619f868e2ec945e33c8cba90c9bc650585fe33d947e0e984f650e457b15e82462818f722304a079868246779832a281957257189666de95ca15e80fe3099e32562886e8608f463d39d763d0a41e556868e98086fa8c995cd281c2460ca857a03f8c26281a32a9869de657295ce36186ae6de95c690991ee1be958a77d867e21b9d6686046d7041a2c515ee61a1b5824677980fe3098a063168d520ca95c2572955a55c8b921a18d9e75395ce0e18d8634395b236c8fa63ed9d76049a56e8b9857a0c49589367d55a57295c644c8966342a429354c0fe309824631686d67798a061aba42635490823648e720ca8bbe57095ca56295c62e48872776a1569214c5b1b59de6281868e47ba26e0ca95c2572957254d8b9221c93125738386361857a343869a56ca16a316958a2bc8d9d4c4c68e1ae86f94a8c1320805083388a1052c1c89e8cd40f303ca3ed0c4c10680a424709194da)) (q (ReplayFast.packedGroup 6 0xb987027789e82695892a24d883203f825e33c82e208b9ab2664867266885c665348332838b7a722a0c519cd356219934d0b8c0fe0a49c6a69342970a5887279642974e088664de428b245818e0a2a5224ce428b245818e1b4859e4cf89664d089f63828f367a0a08a4cc930605b88662898f463d28f12758998a268921d063c29606342475a996a1063c3367a08246063828a6c386da1ad82e24f2936241093a206690ce4f189669079d424e342e376f892a81986b6245828a27d90ce80082e219c869a20c8bd24b48dca3f18b167588292233903a5b69389233c68674e8cae32ea0c6283938520cd39e0b7939919cd31e0b793190b8d0124d7819a361815656742df2598e590a2c89e0b789460a293ad0b7c1aa0b882dd0a4c9f603f8a7a6ac8e4d091de82245900a4d1900e4c186da4c986b63cd819a4cc92d2055932d088c87a2bda005063c91627d82220b986b61b68f367a0a0660c5816e063867219f833630882464ef93564ee93164bd939637d9c01091c4f63a28831088c3363888dea24589f61b6822203f897a0b986b63cd9e8276fa0660c5829205b818e19c867e091817e28788ce27593be40b96ca4e5819a82992d27f99382283a0f1275c4f620cd0f64c8930e2e5a4b220c8fa5233c67e22f985a2c185064bf93024b98b961fa42474d584f64c242232458e221b68dea09186b63cd9e8276fa08a251816e27582222ff88ce4ba93be79796c9091c9562458e221b68dea1ad82467a09dbe822894605b89d623382222ff92ea4ef9fda4ee52eb25589f64ba9dda693932a21593b14bac9563d18f4a75d8b162358cc64c79c627854bff4ce92ea4d142232ff822208b92eb6949331233ce221b682e61ad9e82819a08a063867276f892a77088ce09795c62c192ea08b937519cdffe19c53774dd837e358840613d92e54ddcd76771854e18f852e71b8ed94bacc224ba93064d1967e6b2532b4ca93767f69371275c9d64d547eb73187e9567d30a4d3934a2f49761362c6ca813959e81543af0eb84c23624e8b30b8e8902ec42a02e5ab32339bed694cdfe6dc45d318285d1656cdee656483b5fe9a51132c4ca20e4df337c9ab1068c1a244855c31a395c1767c68e8c156f313096f163acd1263a5c971a39d9d5bec68e5be5a231a39c9516cc68e16c45b71a385b516bc68e16b45ab1a385a950dc81650d45771a38575012c68e01257a31a39ca94e9c68e4e9499b26682554fac9324fa42ef00d82ed5cec68e79945cf1a385cd3c7c06a5e84a831a39739265c9962a04d9b3668f1d417c56a41756e73469e3d5b7cd1a5b7536b1a39fc546dc68e8ab50b30f79a213d8c38e42c487f5b98db635d486b3669f95074d1be844887e21a936a07493951b8c8668448f6221588661b891b5798d1c647291aa3619ab23e99d7640fa04646d5e5f4e592d24e05e5b21793954bdd3be1a693152c1cc224ef93164bd93962f49ac9275d3626dc934d0c1ca160c1a4422278b0606b892e26c89d66829cd1794c8a60805093424832a4385dd71629dd5050c27e0505d730a19d7162dc86e759424706a82462519ea9627c3d61014c9303d8c910f9d89e62383e662d5e4b39fa1fa6675e43790832a0cc91fd790d3fa0ce922d204c8124f483324755e3722182cd78ade2a0cd833e47f5e2b4ac9e1f0ce91c9786dfc205594bd4e3dfc2055938d785d4f6782c3364f25dbb4a6928a4a59dba4a741c307091d577fcd8637da29e65641c307091e977dddf687d93ed77dc32a8565dd74fd833247e559f26e892a5675dd3338897a38d5dcb81da2360cf83364735dab0ca92a5768c3364fb5d9b76384da4ab5d8f0cda1e5760c3360cb8a264fb887a4f75d672e88a0a2898f4a3c19d627d89575162c32a162477b0ca877974dc45e6a3425332b8cb609480fd0c6c1aa0c6824574ad3366d657bf34297bd20fce0220fa05d743c2ae3b64e67399a115719cdf27195d034df9bc9689d5666899569213cdee2135a2737b9a25280c9fa2805cff2e58ba25685667599934217f935d73ed3d617f93d9166c59a53b43770dd9fb1731dd5692c58fb07e98f9166d46a16692ad72bc69e4d556d32e596d106ce07206c5c8b7e18c1d174cd0a17454d309794624a9859a5345bab2f49ba9719cb927224c271a785fe7824a032808c252c0c9fa2c05aff27ea3b1656c9fa32d895a78656172569c65582ca362928bb507dc1f6912527f6bf995a2349b1149bd27e49b56075818df658253ab1c6871e4ea56135858df6584527f37f927d721cb3e2ce8119597cb3e10e527f382927d589d62637f8e0a5975b9b2a9a5715b2d3160cd943d02ecaa202ea1fd5b1d6c638196c92b8cae21309d296a7c6ae0e55a532a8842a0e0800e0209e5a88040bb2b6961a02e9a515bccae29459fd5448c00e44856ef1199a9d391c07a48e82561cf4e3304e8bb91c1e56a1c1483b2b3883a72140a73918e31027c09e029563301ba345587d61e3819631359c3f60fb9b99048cd5a3599e62) (ReplayFast.packedGroup 6 0xbd47635759dda565473b03e89f65579566553868a8f042930c4829113ec0fa1f2429309b80fa44c83364af92de4b582927568fb2900431309b80fe25580fa753831238784fa0e49172262a6162c6814a0f38a8239f94fe5489fda5474313753826e03f895603e89f613e83920c4956a579822e1a18cc61badd5e23589aa3cc8e6a0bd431326280fa27d86ea55995d655f822e343873a550a26e19f876226989aa77795ba0c495967769eba3d195aa75d9f1291d476303e89f61f395ba0c495961d89dd91f3c9f62199a4e1d8cf4a39882f51cecd0e2558bca1a69c6275e8fc6215886621e8b1656e959623681061d887222a346eb25580fa27d9fda361955e55286ea5498df23e98fb675d812640f9dda555831255346eb3438bca1a6873a75e44fb753826e03f87020e4c95603e83366f697b10bfd226381922909bc2fe1a3a31e0ca80fe09b83921a380fa489922e2ff92290e4c2fe09b868e609832a1a3a31e1a3a26e1a380fe03e89f613e86ea03ca2e247b82e21be86921f390ea579958232d8d0a0e481027cc821a7a8849745988562bc92a2080a43e10f439303e9582342954654886060e49ffa08682c65c784951f3c95603e89f6341852255090e61f3804622692a2040883d226c8562279d7a2f495b920fd5421f7c4f254747cf43980da03a82c6565821a5209eba56e9f3e56a46eb13e80fe03ea66a1a4883e0cd92e2148ccb62fb44fb1a380fe25580fa27d95e243790da577953e36187de03ca2e247b86fa55e8692343826a21584fa03680ea0809592065948256d44fb21590da43780464a88106564886e40a95a513bca4260f43ab38289d50dbc6b21a385b276785b6148851e0db96d682a80de0ea93a613b84de2b39f99114d2d64b09c624ae42ff0bf826f6df9d4e03e845209b832a4888dfe48b426f114832a03e922a75380fa48b92221ba84fa09b890a481426f03e826e48344fb1ab9d71114c32a13e43bf1ac9d4e751a2f272583be2b89fb646784525378cd113edd4e03e84fa19cc6725758dfe57946733828df657644fb753868e03f895603e89f647b84fa89b87ce55f90e257595e6343898a3d3a5a203c95422f2869a75e8856219887a19c8046565889a56e47cf262a5a21a3a26e75380fa1f38de257684f65514de33d380fa3618d0e378953a1a68dc23f19d6203e90d64348d8655d902a5684de33d380f2255826e3438d8603e89f64298fee011a66a1a4826a85a886654b889a54c47cf03e9356560952a3618bca37887ce3714de33f19d6237c44fb20f91ee03f895675380fa0cd9df65ec92c236184fa372c90a4ae44fb343833603e89f62f2869a75ea16a21992c61b89ec613e92b52ffccb61be86922fbdd520bc884d2e4d5665ef957d2dee546381964d2c1c0fa37d97b12acdb8658c82c529ec0fa76649d794b95dd268cf2e94e82c5233d2be5ef92c120fc0fa882483355397be55b47df03ea1251f3c69299a473b21590ae85a8866553955604187622269b791c0c98a3d3a2b60a1a4ea9638d1e75280320058042084902659496de0f446eb03e833646646e303e83360ca92cd19cca522978c1a21045c721ba181132d3563828e0e5ab40fb77980f9063c18e381818e37d96b106cc6ca06c44970bc9aa9003c00e00989990c7c27e0c3a2ce1f342e30d78a460d48a6a33a85ad03ec33603e428b0a2969e38396950a2ce0a3819691074c9263489d05063d6b637e96ad052c1ba2cfa52a2ad838a5af800e0f6a25103ec6b605281d203e818e364859e3ef9bdd03ec1d20528dea1ad80fa245818e364859e79aa04a3789bde3488bee51f852e0c786e9063c14a03e818d074c14a1ad80fa3828e0e074859e4f041d337f9e1d052c6b603e89160528d9216786da0a28fbe0b881d24d588324ce42e3245814a364828a3ef86da1ad859e03e833a47191a647091aa1b885fe802428b05280fa0a2833a94891bd0a2c33a0a2429722f8ab10a2cc2e1b682e61ad89160528d92966859e03e8a1e27d91c64698fda47091aa1a189663428cba5ef85fe64880fe94ca06246b88be778a08a77088568448b8e25d894696b8a0e1f7a0b65f2414b03e9e2a1b6814a0a280fa12580fa0ce91c20b791a90a2c28a03e84950a2c33a05280fa4728d8635380fe25e86da46a8686245a0660a2901a0a5869a44791a10a5cd867ab8fc67589b2655d8cae71691b10a2c0fa46a91ca0b9828a79891a10a2cd0e36189f61a69c621faa16a3f18b9246b9d6246ca0fe6c9418f0ce982d052c0fa24590bd03ec18e948833606386d216780fa6f78e0a38393c103ec6da0a2891606386d2167a0723648a1e27d82e20b987027788f367a0a08a9668bbe24a8936251817e0a5816e840814a171883219c873a03ea0861ef8ace1328c1e98b86e920cd3b64ee9662802467319c883217f8d0a94c82224dc48334db95ca4e146734e7939a4d98cba3ad45c74d5935e4d6934e4d2868620f42e31b6828a245818e1b4859e81c8d92287831a))) (q (q (ReplayFast.packedGroup 4 0x19c95e633186868078f323af86ea56083364b8898a9858b1a052952217da3411bac29275380fa19c95e609b87022c14673148829237a826e03e8df619c8a7a262a6162c6954205287dd19cc26e03e870276645230a480fa1489d4e0eac32a27583aa38195d1148c29203e83930ca86710c4c29209b80fa0ca956637d8e0655a9d4e55842f75a69d4e0a242930ca826e03f895603e89f60c4829233c91320e487620bd822e1a186e90bdc0fa0e487620bd954a148a60255a452303e956227d8dba1488f261a486061be94fe19f9f320869a250e4c95603ea32a1ab873a08b839290986fa19f9c361e489fe579479327d895608b88d62c58f4a2898f8e03e9fda3419b6a56591661848af21e1879254781021109dce62f473b0cd895603e89f655892be559956a9098d86341954e1a29a263ea821a2bf9f3253f429303f873a08b826e0c4829225580fa27d91322358b167568f8e3ec87621f39eca90093551f3e40257447632e495dd1cec26e0c4829203e955e03ea0f655880fe0bd89f644c8b926488832041868a2e58daa2688fb50bdc0fa0cd88ce84942930a4a4261ab831209b80fe25580fa27d91321ce822e2358f322c58e6a3d2876275789aa1be867e) (ReplayFast.packedGroup 3 0x46147931a28f090efc5b60ef85b11d8c58e6af890113bc17e06b84ed0efc58e97440bb1ab851a17796fa1a3a44622f8ce277483be02e85ad1cec86e80147031b18d9239c8cca34b8a1a0a1a4268ad9cb23048c591bac12617146734b285c64b14523553959a90b9505114c97a1e843130a190250bfc4524b842930ce826f0c4829209b80fe2d7832a25580fa48292260bf922a78997be7f68686756920e48b8fb28ca8daa2e592210c4c32a753829209b80fe03e920a48b922a2558df67f642930ca8312148829203ea6022de43130ca9d4e14880fe0c4822e0a48dea09b80fa)) (ReplayFast.packedGroup 1 0x187c32a187483394d94ee38294e11f7c9660cb92b24a48c264ab47cf2739d99071c1c662547a352b8c9e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,34558300883),(2,174397363760381440808979460),(3,3501137650407249031),(18,55409301),(20,15828877396617),(22,1173364702467462453088392),(28,31328406153),(31,61186757),(37,3911037361070095),(39,8670640303837831),(40,8354738748100776),(41,139017),(46,17143417892533),(48,20150530116117),(50,13149891808911),(51,3699930725883919),(52,9293627408785417),(53,14661586334353),(56,3844293517493483153),(58,52769415),(60,24333591173),(62,81437),(63,108628),(68,16317441463973),(69,26883465353),(72,603204191008669731530019460),(73,220001),(80,7613181493591705),(82,2365677321927311580329),(83,53304491),(88,104592),(90,32945591500),(92,4582917176167244303),(93,603189996239213113677263494),(95,105667),(97,17624594501328),(99,17488080863798),(101,3735817411837107844),(102,6838846670840452),(104,54632071),(108,13355109138052),(109,3735817413582200452),(110,17625670345385),(111,24206465347661),(112,2869365749954656272),(113,8953349403131024),(114,34142487161),(115,14863981685381),(116,4602414347490519188),(119,15971291318920),(120,16930406487702),(121,8456771293439527),(122,55390856),(125,27694538377),(133,14661179749011),(136,2310108442325455416),(141,4403831274281687125),(144,3843905110712587398),(145,17488080339508),(148,7225252387287669),(151,28501422229),(154,1182883749942779748414),(155,55589392),(160,7508384828437137),(162,17074689737268),(164,108573),(165,17208511928986),(166,16929599869575),(177,40183944),(178,8176613286291592),(182,4006951489216272026),(183,4477021444663837),(184,33341663907),(187,2162420405603340223627),(189,32259506740),(191,924821024166267912087157784),(193,32400826001),(195,21381065870),(196,17135758302873),(197,25543128206),(198,14252496207505),(199,479652297668765389659115652),(208,10280715587439108),(209,49374891),(211,4582072756907572776),(218,11970670340647492),(219,1182845624668134690072721),(221,17144223983781),(222,24203315844),(223,32930615461),(224,30645766788),(225,2365785690349556040866),(226,30648912516),(228,17487000830493),(229,32125834919),(230,16386966265969),(231,34425129623),(232,24191723551),(234,17074683970077),(235,617715976588561605152034466),(236,1163494918146692035187844),(237,15899748553366),(239,8599858832560276),(240,3284542999021292676),(241,1144975072032787807147140),(242,12530342776454),(243,15829952975015),(244,15828877659782),(245,15829951401606),(246,15829952974470),(249,4617537912475505160),(250,15965241806889),(254,13690644608068105),(257,31182112809),(258,13764315332120),(260,15972892217385),(264,9023235363504169),(274,31326310597),(276,2301022905637810301080),(278,31452649098),(282,14318928742480),(289,6626366581143599),(291,17626474305191),(292,8386822673037359),(293,16531827401800489065633713145589703942676),(295,27433194121),(297,8601367571130415),(298,17487003451944),(306,17074690261558),(308,8425033529381512),(310,10878110939672),(315,17549684982929),(318,24199063581),(325,24472538767),(328,314921191884676541559896816669),(330,32664809110),(331,16654588274322),(333,16792832002101),(337,13356187865765),(338,16792828323893),(339,16791486146613),(342,16042430671565),(343,3470298205608748542485),(344,16793230977077),(348,16520107335761),(349,32945579709),(350,8988677133917858),(353,5552700029469479444),(354,21244213277),(357,32931145365),(358,2291798122028531231260),(359,66974398),(360,13272830728491551),(361,7755433906367141),(362,24340154516),(363,32796664996),(364,32796664980),(365,32796657812),(369,24206468487753),(371,3886305449745495649817),(372,10915478740159513),(375,25549431974),(376,6795940444041697372),(380,4367980190407951522),(384,10915890115400217),(391,24465402911),(392,24199113355),(409,25550742698),(410,529828845200978394488836),(411,4510297601528113796),(412,1664158178314928749034520),(437,1182883853707167689247),(438,93855),(439,66968759),(440,27688737821),(441,66965167),(442,29497868196425),(443,17548074373782),(444,6344063994313757),(448,8986886523400849),(449,17623642363530),(457,8811684600393),(458,11406618723912196),(459,9019453372170293),(460,22280833894933),(462,1182775521852158939704),(463,7508382950172804),(465,12391424747549),(466,33476143769),(467,595927024402684864226995332),(468,62236869),(470,4331669437093847689),(472,4403127724824422053),(474,8177644760814215),(476,4294759441364491396),(477,15833181032070),(478,17063674441757),(484,13378874294460957),(485,32275021486),(486,4439755275993715350),(488,2291818253130551612040),(489,6344065068055581),(490,16383071298190),(491,8741766837915785),(492,8744182537296),(493,24199113351),(496,15970888681608),(498,12390752086045),(499,17063676537397),(501,1182624552886484941218436),(503,4582071238743309852),(504,14321486209675),(506,605636533839076942442031),(508,3681981671665601052),(511,8811376985606810),(516,23395377198),(521,2021525393510518287),(522,16933634019990),(523,131327),(524,33348977180),(525,2365587142040608627797),(526,16040672971417),(528,62496963),(529,14321487285390),(530,16383207117966),(531,2292234987857541149),(532,16383071587470),(534,3718157472129899548),(538,16174627774106),(543,1178142607516856808198818),(545,17209454072986),(549,16593392080073),(556,8601508107361424),(560,2165640512876349956),(565,11970670340647444),(566,11969020535539732),(567,8495816743920270),(573,32805067465),(574,2292234987059063352),(575,16797136153241),(576,16796599290004),(577,16797136160916),(578,92847),(580,96415),(581,92831),(599,2310320025827830297),(603,13238136257932841),(611,4476740934335502),(612,8740596324591768),(613,2310248488185919515),(614,1792582477008647558276),(615,8742042127143080),(626,31993716387),(640,28507699805),(641,8811376986659482),(650,16517134866998),(651,8847525982609613),(652,7011619336587609122),(671,10281059184822788),(672,13010573013649),(673,31859231381),(684,16860475116185),(687,17205417301151),(688,2365677428312044556962),(690,4494079533909627554),(697,308833240240205019025142002838),(698,28642218644),(702,2254473452429122806916),(704,1182883855357919393812),(706,8811378329098389),(707,4511848055746157739),(708,12674635349135400),(709,213845),(710,17625669553880),(711,9024343482675401),(726,17074703667368),(731,8354875116201114),(733,4530145099213014178),(734,17488074572318),(738,9023990740877365),(748,63036108),(750,43327626),(755,4584115650305515036),(757,2236405611060827610786),(759,2310108439505037849),(760,8988677405264034),(761,4348978564537336986),(762,31733938340),(766,4602202692574348450),(768,1144919353498197986989198),(769,10315903189158404),(770,8353980148447915),(771,308840574130819530966811100314),(776,17487022103726),(781,8353980148448957),(784,17549014684826),(787,17624191787625),(794,3500750622851933322),(802,8318657934755985),(804,6416017343718021),(805,33216123572),(809,2051558879628159169685),(810,17212950832818),(818,34273578137),(823,16455825723560),(828,33350330548),(829,13010707493521),(830,4620463931986651316),(831,16383207119558),(841,66974391),(850,1173179873576224009823364),(851,4512205958834717),(852,17135757513369),(853,7048435559879196),(857,15968167285287),(859,34425137384),(863,16797136956100),(866,14663332740753),(867,4367733418487251569),(870,4241209726852490394),(871,5569595485466640),(874,13378874294458428),(877,4494115958587740834),(882,6379249438571544),(886,7755225462302373),(887,4620674625356528802),(889,17557085609150),(892,26130479637021),(896,6849877810357762101),(900,99984),(905,6344063994313232),(906,22590070824),(907,33350340308),(908,44911248),(909,17143959761079),(911,12529534790696),(913,7508382950174864),(914,207631),(916,204565),(917,17143954770068),(918,2292234984097606173),(919,215833),(921,605617779687009685877780),(923,51728549),(925,15964957594121),(926,17143954774724),(927,9019728522706985),(928,8953345767395356),(929,2217904083132399296654),(931,2051487102957728377993),(932,28635902600),(933,7436841672275993),(934,17488070902288),(935,213805),(936,195373),(938,17555740018856),(939,185137),(940,27777713066000),(942,215861),(944,12388865729076),(945,215863),(946,196407),(948,16240652349460),(949,203577),(950,16240656590868),(951,17625670315673),(952,199487),(955,64828040),(956,24203315865),(957,62773993),(958,2999706027902262848004),(959,207685),(960,208709),(961,213837),(963,31320002213),(965,17139653766809),(966,195425),(967,4439366594592057993),(970,2310249450925222420),(971,219989),(973,54345361),(974,17616389865528),(975,15102216357055510),(976,215929),(979,29031211655),(981,32274502889),(982,16243340901432),(983,6838365634497668),(984,22047380007),(985,16862759955090),(986,2256100638004901944),(987,3843903803834835594),(988,17143551848089),(989,16243342526526),(990,7660630746250399824),(991,6838365632402564),(992,2959572290268838425),(993,8599858832296581),(994,8494304110138001),(996,33480354509),(997,15147331818117),(999,13449174318341663),(1000,8775229330510481),(1002,310076433066994231655051324),(1003,13081309175465),(1006,195381),(1008,31322360469),(1011,33475882649),(1012,34156437694),(1013,31452649093),(1018,17478940125212),(1019,51207214),(1020,9023988857634869),(1025,22588497960),(1029,22588444689),(1030,32252174448),(1031,2292128881767119927),(1032,25546276491),(1034,7226149638316678),(1036,32945055924),(1037,32945576107),(1039,6886012574027259447),(1041,8811238468959898),(1047,11702205966885),(1049,31182098473),(1053,4258095333309968439),(1054,15146924716692),(1055,16243072464952),(1056,34156437687),(1060,42810492),(1064,14872049166469),(1066,12389946041481),(1068,16317701770281),(1070,44385928),(1071,24199110708),(1072,24199063569),(1073,4402210521105330229),(1074,605618033333971493874205),(1086,23529861777),(1091,4313724856513952435),(1092,32122162831),(1093,54875785),(1094,64087735),(1095,65397423),(1096,73863),(1097,6732263973013640),(1099,17070935599221),(1100,8740317007768094),(1101,8601229862164533),(1102,73353),(1106,15899748556438),(1107,13010166950546),(1108,17139791923348),(1109,26130479638588),(1110,31720032312),(1111,14319869312144),(1112,2292234987869616190),(1114,8458844034624112),(1115,17075376610004),(1116,65397436),(1124,298847063504384990979989998614),(1133,8742039295707284),(1134,28491950096),(1147,93877),(1152,3807312189445138980),(1159,13378874296033821),(1165,28501420683),(1166,75408),(1171,8314796313430025),(1172,8315765930355237),(1174,31871047845),(1175,9293629694681097),(1177,8636833684348581),(1178,29175148198),(1179,17486997160464),(1180,17474108274704),(1181,17486993219612),(1182,34156380700),(1183,2254040225464574048298),(1192,27955369608),(1204,4512337624329775),(1206,17063676538910),(1211,6415121025102389),(1212,104595),(1220,17136699139225),(1229,17623904485419),(1236,3717134510257938052),(1237,32260022326),(1242,8742382893098132),(1247,4331810036355540122),(1252,2254834446429674904232),(1258,54625934),(1274,1178151542236581403903130),(1285,586208347920316431466054810),(1293,62230725),(1294,1178105461404713112650906),(1303,2300590312476094567558),(1312,2310319545736008239),(1318,8635043210946725),(1319,8458015777018396),(1323,33350313637),(1328,17139789295254),(1332,2254833704111662489628),(1333,32408962705),(1334,603189996239213113677253764),(1348,7507624618439313),(1350,33330098216),(1357,4474832851012985374),(1366,28636426899),(1372,595832419968894086435652746),(1377,7859878219783198),(1378,2291727934576021056200),(1388,2291547612600489035817),(1392,17075375806653),(1393,6697561039654559),(1395,4511353542591983236),(1403,7755433906366629),(1404,2365515086305496727592),(1405,2310108094964984340),(1406,8948810281933864),(1407,34156437633),(1409,8949222598797352),(1410,62246604),(1411,8597241712372266),(1412,8950871866251304),(1413,1182883855703666108988),(1414,16035036089990),(1415,17488077193768),(1416,17074686591528),(1417,17487005024814),(1418,4402950633113561660),(1419,8953344424468509),(1420,16860475116169),(1421,24203053705),(1426,17281662946454),(1429,17488078766638),(1430,28635902614),(1431,17143540567204),(1433,6415945659642425),(1437,27427650100),(1441,8458842021358192),(1446,17487006597684),(1454,16520376848465),(1455,17625653529225),(1456,7085618310226570),(1457,8742243829866568),(1459,7330603511881781),(1460,1182847685616844435511),(1463,8776811895941287),(1464,4439755275991593622),(1465,4620462831129699478),(1466,8742245453851248),(1467,6626366572492838),(1468,32122949799),(1469,8953889882942005),(1471,11702210941977),(1472,30645766793),(1473,7190002638284829),(1474,11978435222556),(1476,8949221255833629),(1477,16385210653743),(1479,12530342776457),(1481,7471477617092637),(1482,8953893375766552),(1485,29974153257),(1486,33349004981),(1488,32795855413),(1493,29979923620),(1495,6131768832086521881),(1496,4512343404355149),(1502,16241730285618),(1503,17475181231644),(1504,31197056041),(1506,14039999592473),(1510,28501420679),(1511,6344753068134429),(1512,49631397),(1513,62224555),(1514,8493685769052814),(1515,9023439911321636),(1516,34132799614),(1518,9023439901840421),(1520,24200687668),(1521,16447352950406),(1524,53565065),(1534,61164169),(1539,8425032321159844),(1545,96385),(1549,104611),(1553,32397664910),(1554,22590017561),(1556,61439659),(1561,32397678225),(1562,12939161532441),(1563,8313700577473049),(1572,34288797329),(1575,4187445389316656169),(1578,26267918594670),(1581,4512201393345053),(1593,17477329506332),(1594,34425136853),(1598,8317893673512974),(1601,28484864533),(1604,17139791922840),(1605,4403829823916529695),(1610,31724754084),(1618,3212414830327654950),(1620,17617463625856),(1622,4477021452531768),(1628,17209722251920),(1629,16860746704530),(1631,16241731913778),(1632,17209580676266),(1633,28507728021),(1637,104583),(1639,17614233468969),(1643,8601228521588789),(1644,8315766739904565),(1649,14315974336553),(1650,17075106320552),(1654,4617537911378954249),(1655,53565077),(1657,586260312361920717789430946),(1660,7047330670065688),(1661,15968196184168),(1666,27955371141),(1670,8315765919869461),(1672,17693852422845),(1674,600791126498393804704948886),(1682,1182883854808692582943),(1683,47278238288),(1686,28628558469),(1703,32128194215),(1705,13449174320455215),(1707,32932974757),(1712,2198916166027973785647),(1719,83600),(1727,6849983639571442236),(1728,3807664987588292135),(1731,17480965242513),(1733,9023442328813628),(1737,6849983777411725341),(1739,8600951750422569),(1743,8317830741678160),(1751,15972892176937),(1755,8318177033165513),(1759,65397429),(1764,44900489),(1766,34425133797),(1768,16930406479510),(1769,28501420688),(1770,4294120613946617903),(1771,8777914888840853),(1776,8390129521842232),(1779,28501436053),(1788,34142487068),(1789,16520094734872),(1791,13449243309403695),(1793,15146920528537),(1794,4295746327935242320),(1795,63822540),(1796,9023170124243567),(1801,8601235769321576),(1803,1163698192303228418337833),(1806,16654588274325),(1807,31588436629),(1808,8314800089106949),(1809,17209723298955),(1810,13238136269205017),(1811,8706509853774489),(1812,49888918),(1813,8742592823282888),(1814,4403127725495234706),(1815,33460399240),(1817,13378805574179388),(1819,63824109),(1820,13835337804948),(1821,17279518606498),(1822,2125489690048142591130),(1823,1201699009486669683989658),(1824,33734350474),(1825,4494080693535837316),(1827,4476028844782140444),(1828,64317605),(1829,25549433514),(1830,32931145381),(1831,4582919247708594716),(1832,12530342776485),(1833,8455127417544728),(1834,47272101),(1835,8456773321129503),(1836,2272956331818542517910),(1837,63036135),(1838,4638477367076555926),(1839,30651271829),(1840,32274502821),(1842,13449243309403679),(1843,13353362459780),(1844,8811378329098372),(1845,7508385767961233),(1846,24199113362),(1847,24206192789),(1848,12389920554524),(1849,12390752086044),(1850,8812409389685402),(1851,8811378329094810),(1852,17144231334569),(1853,17143951617705),(1854,3284964589634337820),(1855,8458289313798686),(1856,620105494534354737947531320),(1857,4476100595728869524),(1858,6415535634980488),(1859,8315216174543385),(1860,8742248823245992),(1861,17075365308565),(1862,8811378329070224),(1863,44900484),(1864,53553802),(1865,67239607),(1866,9023439911321708),(1867,8777707393747080),(1868,17625670871253),(1869,8600951750447147),(1871,17549015999641),(1874,33468265108),(1875,130809),(1876,4477021452532756),(1877,196477),(1878,215893),(1880,213885),(1881,4512201394133533),(1882,9024342813417673),(1883,13449243308617247),(1885,211839),(1886,1182883608655535579198),(1887,12428896518041119),(1888,3250957460364455882777),(1889,33484825289),(1890,48053914),(1891,41482265),(1892,33460399252),(1893,8178467776836241),(1894,41496700),(1896,16513910193177),(1897,16796599294612),(1898,16513104887320),(1899,28507713685),(1900,27427680405),(1901,8777913827689634),(1902,1404567386999179720728),(1903,81558),(1904,126623),(1905,31320002725),(1906,41496720),(1907,51734693),(1909,41492604),(1910,24206465349705),(1913,81561),(1914,53565060),(1915,3470298205888062713909),(1916,8989020060222626),(1917,32253751408),(1918,3500503712831706249),(1919,4477021452531737),(1920,27017948305),(1921,23381431069204),(1922,17475181279261),(1923,28636426900),(1924,8811239547181722),(1926,1664618355243594618543644),(1928,34425137303),(1931,37819529),(1932,16588827079313),(1933,4511354091274054804),(1934,34290919577),(1936,34132795518),(1937,13238136266059289),(1938,4619790953544220713),(1939,17625667169945),(1940,16588946611336),(1941,25411275413),(1945,33349007543),(1947,64828052),(1948,4477021460658232),(1949,3898336713567707784),(1950,11565311005318),(1951,8953894180286493),(1952,45956753),(1954,4403830231661834261),(1955,28628559496),(1956,33468265096),(1958,16448428265094),(1960,8606197260308),(1961,3970782161138690185),(1962,41757838),(1963,13449243309407287),(1964,26267918594622),(1965,6836922120737924),(1967,29167002251),(1968,16237696440345),(1972,53550724),(1974,32946379498),(1975,14252096446097),(1980,39133322),(1982,13449243309436014),(1983,34426711230),(1986,23381421615641),(1990,31182900233),(1991,28507736741),(1994,14866129955985),(1996,22722979985),(1997,20574184069),(1998,66970287),(2000,9024343485272729),(2003,32939020485),(2004,9024342795301524),(2006,17213353486002),(2007,27022144148),(2010,29039080072),(2012,34290130110),(2013,22831404734541),(2014,37822084),(2015,3898158517912150148),(2016,17281938999476),(2017,33350340276),(2018,1182883853432964804127),(2020,16313948932740),(2023,66940597),(2024,29031207047),(2026,15967526408868),(2028,59861157),(2030,28367202948),(2031,17555867409094),(2034,16593392081550),(2035,61430955),(2036,32274470565),(2037,32122949258),(2039,3500820990655270020),(2041,6415535634976902),(2043,6777926045398510136),(2044,27025822361),(2045,7469548514339352),(2051,26199324667984),(2053,31856872085),(2055,45664479764),(2056,1173364702432691474763926),(2057,8953906156130998),(2060,64309909),(2062,17479207285367),(2063,16588423123601),(2068,17479206497820),(2073,81555),(2076,49888915),(2078,9024067934997200),(2079,3718156095592884254),(2081,15969947823752),(2082,49888910),(2083,33603806367),(2084,8847524773337796),(2085,12389920554520),(2086,66972913),(2088,62220453),(2089,3500750621911618697),(2091,6838846670838916),(2092,6697079466695815),(2094,7444458926604590623),(2096,2051487103508289498246),(2097,4403268670215762066),(2098,4403268670215775896),(2099,4476100113207472788),(2100,17075377134260),(2101,17075375794355),(2102,53565093),(2103,14042962123316),(2106,4476031534934626478),(2110,16797136145029),(2111,28642218613),(2113,131255),(2118,28501420690),(2119,4620463860173058697),(2120,9023440985063474),(2121,33327493240),(2123,5992772728540196),(2124,16799272355956),(2125,6415946446563357),(2126,3536811502715556885),(2128,62214309),(2129,104643),(2130,17074570515112),(2131,62741675),(2132,14183077026332),(2135,8947708622027805),(2137,41756302),(2139,14657823253125),(2142,31320001161),(2143,24206468493392),(2145,24206459838025),(2147,45664479812),(2151,17625670865049),(2152,31197055017),(2154,11566118359068),(2155,11565283687960),(2156,5921852599843869),(2157,11566111019037),(2159,7261128526208650),(2161,4638654185250869464),(2162,96319),(2163,26180335640),(2165,29976250409),(2166,15828877659785),(2167,4602480794114019495),(2168,11978433125392),(2170,21246310428),(2171,58536060),(2172,96439),(2176,16036109831814),(2177,16448426692230),(2179,26213890073),(2180,17622161246336),(2181,59855013),(2182,61165733),(2183,23398797477),(2186,8495820645147273),(2187,62217387),(2190,16240627443237),(2191,17140997254809),(2195,14114521690769),(2197,26213953560),(2201,15969947824776),(2203,96431),(2205,15831163031174),(2207,16796192172697),(2209,17071072446105),(2210,131135),(2211,26276106402425),(2218,3897947000169374865),(2221,14868013200017),(2224,26887659145),(2226,9058976877597320),(2228,55390868),(2229,17074032578728),(2230,16799272331301),(2231,28360124552),(2232,47526547),(2235,4403832713893959722),(2238,29043274376),(2240,29173309097),(2242,23380884744724),(2243,605636479970703230407230),(2245,1182883855495896014910),(2246,17694254530207),(2248,67239670),(2250,66970295),(2251,4511926112784949),(2252,67239662),(2255,17075377134292),(2258,66970302),(2259,8177645701632135),(2261,2310319543990647855),(2262,4401291803976028708),(2263,8596273054640681),(2264,16317309627028),(2265,6697629893874318),(2268,8315765930383413),(2269,33350342324),(2270,29175148210),(2272,65134780),(2273,12598390104711),(2274,15969940753553),(2276,17074704208552),(2278,2051487103507484191878),(2279,16799283116148),(2281,33350314147),(2282,4186954599251923601),(2283,8948810264629276),(2285,8742248823246024),(2287,12599196731528),(2289,31998188233),(2290,6777925769848187433),(2292,8848352762501812),(2294,14661854769809),(2295,6867997762395597353),(2297,28636426773),(2298,4511845851076310154),(2301,17488096099516),(2302,26199330175049),(2303,32317),(2304,13378874294460981),(2305,32274499747),(2306,1182847719083229604372),(2307,6904026559683809368),(2310,28494080658),(2311,6777926045390630453),(2312,16317309628629),(2313,27025814161),(2315,2292234984097075741),(2318,298876484633130354230061245060),(2320,16589228957329),(2323,24203315861),(2326,3898442266671648901),(2327,8986265361667217),(2329,8988604112669841),(2332,16383207119502),(2334,24602028179),(2336,8601229863741500),(2338,13378874296031292),(2339,13449174320438815),(2340,2291746125310719004840),(2342,17143954774676),(2345,17486999257624),(2347,28367743155),(2348,6849983777409644604),(2349,3507191623458835427893),(2350,2319560567163282084514),(2351,16868814727348),(2352,30648912533),(2353,31320001173),(2355,13378874293660213),(2356,17625667194584),(2357,6849983639569348661),(2358,16868808157349),(2359,7516516384420182069),(2360,16866929109171),(2361,8812479994763946),(2364,21381067406),(2367,32943220404),(2368,12390349482628),(2371,4422057950488651924),(2372,17625670871193),(2374,16318107056282),(2375,17135757513366),(2376,66970271),(2378,8178604277584548),(2383,65397431),(2390,16799419706004),(2392,12390749988892),(2393,13766481745545),(2394,31457105546),(2395,13449174319686254),(2398,65397438),(2400,4619793292020764313),(2401,49372831),(2404,17136699139222),(2409,27022144150),(2411,8318177032639689),(2412,49901219),(2415,33460398227),(2416,17139791915668),(2418,34426712766),(2419,97409),(2421,17133872688273),(2422,32932973188),(2424,6343098851670032),(2427,17625667154580),(2428,16797136160921),(2429,7367028194486928),(2430,6990995647979850756),(2432,130801),(2433,4187445390123274374),(2434,66940545),(2437,131247),(2440,8776878598490248),(2442,3501172835314371716),(2447,17144230531737),(2448,17625670300308),(2450,8597929985077813),(2451,51199120),(2456,2180107722959275461180),(2458,97461)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25439,get4 s25439 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25439 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f96f2177466f1f297b284989fe22646276e885bb22f8a0e784910e30744530c49dc90e9ccba1849e710c4c0ba05d908106bc77a0ce832a7908e2a259a42e482417725f88be2868d921c0997102ee53e1b68d2605d832a02e81ae349817677d833613d92b902ecd2605d832a02e8d2605d86ae347828617b81ae25e88be27c8312576955e1a0845232b8d763c38ada16e958e1898f4a758a4b273f83a621a46271ab8d1e0a185ee25e8d762b6833a1719222568a2b621a45bb0a18d1e73c9c2e54544531ab9312144897a114836654583a78ad883d0c4cd2627c868a0ce8b960c49dda3d284f6758a4b2551431313d9206909952d06bc0ba34981761ab897a34788be27c81ae0a18312354914a144832a0e995da55795161a083661148cae35d9dc621a8bb273f95a25daa4b25b88fb61ba958d114c6826c98fb23aea3e616043a702e8d2605d81ae0ca86ae0a1914a35482a225e8d1e2e583a635d9dc621a845214194fd114cbb212086ae3478d3a16e91360788f7645686a63b98ed614186250e9c33a1a283121448d5225e89f232b87923ed8fb20498eba77683a6482a42655343a70a182ce08685820d98e2a909950506bc0ba34981760e99df61aba5b2349845206b87a5114c6ae349845228397b237c8fb6049833619c9cf60eec50622641af0ce89f232ba4020cd8fa63ed90024b8919a75d812677692c606b92ce2198bc62438a250e9cd260ca817705d83ba0e9817625e866e26a943e8ad84f2506466f05d83a62e580ba19b86821ea84f651247ab27ca4b23e98fb675d81263e79dda50ba426204466f13d9429064cb967388682064977d0e9c1760e983bb4fb84f64f443a777d817602e8b9673886825ec819327ca4b23e99d763e78a8d05dcd1e1af866e0a185ee0e9883a02e866e1ea81923338cae1af8d1e0a185ee0ee914a530a5b21f9817628589a6958a4023e988ce790833282e91e91f9c0ba19b87aa05881930a194c233686be96c914a3338a7234785ee0e9837e0c4897a22f86fa90982ce3db863e19086462d488ee05481921f98c0227896ba22ba1a260c971a0c093cd1eac6be347866e0a185ee0e987aa20ed3ee14193cd1eac6be19b82864528d1e17b83a625e8d7621a883a530831202e87aa058486b3e493911eac6be0a1914a96c86fa9098f6e18f8b520648a961eaa1323dd915a15a8302637846663447ab5188506500466f1afa5b202e89f219b8cae1ea93ee4f59282413a40225a8fb60499dca3e89d8221981ae4f947ab772866e32b86be96c80ba27c832e4a38ffa4ac92a69008fa63ed8126776929606b929e219a0b906bca1606b9ede1ea89b22768c0d1fcd15653a466f1af80ba27c8452283866e4fb93d64fe92824f8868225a88728039c6519bddca1af80ba1148a0e26e89b625e8d1e35da5b2446866e1fca51e3eb828e18fa3664338f8603da3bd1fcc32e4a985064a1466f2ec897a21a866e36d9dc60cb928e4a98b9644d466f007871619b89011a5c8121a5861d168d4224fd94ee522944616894a51c9c95627c8cb61c98d863418cd27ac916209a8fc62c5836a1e187f11c9d4aa1c994bd468d9f24a6519f50993fa52394f251285a252a5187519945251b94562598d06361a30d1ced48651c9476259a0528c3468752885c652d452318385f64a443f3259869227d80fa1a18cba0ca884e148958254895ae2bf85f634287390f8daba0f883f20fd9a4262ca17a6ef5167181944e1849485181c5f6181946543dddda06f949143ad78a4a650e7831a0ca0a385e5438c3528e9854d437ce7e5c7999d435ca0e97c4fa325aa17d1cdc7362288fa1434d3d67c29281433c1ae4d4501f4a99292407929542bd28e4ac9a4a4a450430cb938540ed2a68f292852c8cb2210f4e7303e946d2b8cae239c502f03e91dd409c0fa4ac4bdf27a8bdd404c0fa4a9500f83f93dd222c88a6db500b0ce93d93f6c29247f4fbf0ca91f1243c90e95b4c5b729832e3164f8f57895a65d895b53cccf3218485f655e4f3355286065584f277799dd53c4c29251a4f0b2c8a4d133eccfa35e4ecb617983a23497313afccb64584eb7513869e4f54e8b03ba34d393c0e67e84ae339392061a68ae139cd25648b86964904e6b5d78ff92c7cd6e4199632101498334689822c74e631849ded37fd2763988dfe53d461b186860e519495b25686f92acc98a2ac8d6e35ca17a3bb4e633829275393c69e2b84e0f248a2f9378c2924fd4cd33418cb69039eb1316c33e4884c270ca92c1168c5a225b4bff2199db92fbccba79c4bcb0cf92ad2e4d402507940e8cb9409256c6b677243e70f9840267648fb25688f92d7ddf27bf4b075d69722234976d2b8d23e1a8920d178cd063618dee32d85e27fb4a8f0cb9289180c6021a68eca7ab4a7b180869a3b18fca7ac49ff259a42d273c77a27349d70a4941d273d1f60cc93f126ad3ee269c33247c48cf219888247a489b22688cd268dda24b548cf86c93cd226d84a86b483f0ce9221) (ReplayFast.packedGroup 6 0x1480ba03f82921ab91ee3c586fa33c82ee3f483a653c83b68ad9f326f3a3790edd46e5098ef28d743a7014a10619f80ba0a480fe1ab8f1647b82ee33ca5b20a189562c091560868fb27cd9f3291e9e6e3d0837a078a13231884a606b942a5108e624ff41af43384e9014c6da47b9dca014a32a02e80fe255829227c81ae9589e427fc8cc61a08b02455821a3ed9d4a0498f2e2739a4e86396161e193de0cc91e106bc0528ca80ba0a48f720e940530149dc9053d4d2538405302e829203f814e1b1859e0bb8d9233c828606b83b633286ee34b8a1a27ca5627fc86fa6e881e20148fb693389a9014c9560498f2e69388d615c821a8b482c60149cea84c42ef32d8cc6519414f02e80fe25582929589e4233186820538b023e9821a75d9d4a38889ce8a29eb106bc0ba03f82921aba5627728e2a3bc8cc63c5836633ca35a273414f331868293387f102ed1ee02e4147391816102ec6da02e40f7051814e72089e102ec5da77380f60bb81ae1aba32a02e89f21be85821e9895225da3028de852652b87aa283a1265ec9ce60c186163418d864a0928a46886a209a45831ab86fa19f83620a1897e8ad82ce7da821a58d85de14489ce9589e4232e91563ee8581176c5da03d82ee06b86ae8ca80ba27c86fa19fa1265ec9ce60c189661858d0636187ce4a08faa4558af23e99faa75da48e4a245db1ab81ae25fa2b603da5b20bba32a02e86fa19f81620a1897e0b3824a39389f28a19cce2f989ce9589e422598d0632e8d863ea91562bc8fa67ea9d76204a48e6a993e5171c8a63238b2e7ec4453055902a733852619e40f7114868a0bb81ae1aba32a02e89f203d9dce77287ca0cd832a84997b280f87ce4b189666c98fa63ed9d7604998aa28986728618bbe2158a0e1b887922488cfd03dc68a96c9dca1f283360caa1265eca3861f390022598d863419b264328fa63ed8af275d81267ea84424ae80f60429aa673386722f986e1114c6ae06b82860ed852a25fa2b61a2a5b20bba32a02e9ff239382ce09288be27c877a0ce832a9939e42259920a4849cce3618d0632e90ca4558af23e98fb675d812636f85c6289a1862ef921621595863208a0e2ea94150c1e1265ec9ce61a08bed06bc6ae1be97a20bba32a02e86ae06b86fa19f84520c1862617985da2e890e9179c6ae1bea1262268156179892624a81e2456861a184928d179ca0e05488a696c88be2648f7e14a9d06940899a08485e624e8d32505855a28b8c821a98679189cb8e176c9f2849889a5ec896692c8fb23d08e6273944530c182ee06b86ae96ca32a02e88be0a1897e5568f4e9098ef27daa1061bea16e19f85ba0ee8f7644e81fe611828211493ce503940a0c08ba221b990d114e5b26119cce07f8f7645689f21148c8286884062ef97c62fd9cb234085da19e997e36086263e98fb675d812636f8686184946d189cdb236b8ba21509455114e5b231984ea1dc961a18999c672786a221643bb0a1a16e25f9f6a3d3955a96c8c7a3188c7253583ba582913a13a87720f490b217b940e50993fe8eb9412340a3550eee5b240a43070bba32a02e866e02e82ee06b83ba1ab870a8ca86fa96c88be0a1897e780a16e5568f4e3bc9f6a0ca85ba8519ed207f9cce114915a0c186265469506542896662d46278758e8e17b8406671894231988de81f861254d43070ca830613a84de2ef8c66189951a541952254388621ec46270ca9b5e72c85da19e8d823e38966184970681f9d65114e5b227c960a3188c7213a87720f4845217b45bb25f9f6a0a1a5b222f986618f81e23db85de24e844e3a3445342c8d025419522543948253e43bb1aba32a19ba5b225f955a3d3a28640a41af0bba32a02e81ae0e9c9ce9588e2a79086820e941af0bba32a02e81ad0bbc6da0bb80ba5ce43b316487610c4d41e14194e10bbc31202ea1262599df62e584520ee85ba27c86ae8e0870a3888a1a34b8d921b782ee24a89768c0a37a49a86261498bb222290f645384263d29ec275888390bbc0ba11483ba1ab870a3888d9234ba5b28e0831277d85ba26487020bb888a773879226e86ea2408f8618883b2453488b1b7828e853915a76c8eda0ab84f64a2428f1aba5b21bb8fae8ef828e18f80f6433a36520ed28e4aa92a64a6868238046271ab83b618986f90eec3120ee9df51f9dd824a542ef2648d2e286a5b228390e67e1a3761f99d064288a3e14a82ee3df47e728389921b78d2e18895727e1a3767458c8a30747ab83e8af91e9ddce1e489b626e86ea24086224539c3e0848fae8fa46eb8dd94ae9768fae3f5867916ec6ea1ab831202e870a1be8e222868d2e36486de1e9892a25da3028de83b66e885ba77d87ca0cd832a1f3a4023c686711e9c6ae96c831202e89f21c09df61f283360caa1261f3a4022598fb604981be85f9dda4b288664b1888a4b3479377395ed1c0cbb2283899271b9cb6834a422832a0c629c9c760ba8b7219e46eb02e831277d87ca84987ce226a3de90046a7)) (q (ReplayFast.packedGroup 6 0x6c3a20078a6200f838a0cf801a00d8a4629a86f60f1835a0d4835e3868e162eb8cee456997e3dda13216f854244a43a30078a6200f838a0cf801a00d8a4629a86f60f1835a0d4835e108915a65f8f7616f83a1108c01e298803e0e2833e00680362918a6a1bd83c60d483562eb8c72387843a42c90fe414910643b91020b790f10e8d06a03e832a42d433f0cf870a0e8838a0d4803e00680360d5835e10e86b60568cf6095872e4388b3e10843a313b86b213b83a212d89ca0d5835a13783520d7836644e83ea3bd997e0d683520d58f76172a12e67344ef12d84f241680fa0ca90a512dd05203e832a42743a312d83a21ab91410e8c3a212d83520d584ee43c8e7e37d86ba45144ef1ab84b50e8c4b61ab83520d5843a2988a4613b8b3e2eb83a112dc3520d584b696c9142176965e13bd14229a8a4633b84ee44f45db0d683520d590f213c910a13789ca2fc914637d913a0f944ef0d6835232e8e066d9845e6a644b72988a462eba5b20e8c35a0d491420e893562e59d29108d0923828df6381918275391750e8d35638291410e2c33e29a8a620d68352291835e64a8bae0e28e1e83485350e2c35a0d4992a2918a622ed880e11a8a22654433f41880fa1d1429751880fa557832a51841cb26da091071c01e0d69fdd05fc35605783c900ac02a036803a0b1415f7cc810200e802e7f983da28da4c1010d46a0e880fa559403b0078022003402f10fa4c610d401f057802e05f87160078a5e010803a290a146056a286283889232288422eb8c621c3868e352415f0a4842205781c62e59085071ca5e00e8a6e071802e05781ca2908bae0cf8e2213b845a2998cea00782966d5a132118838a1a39be90a5c1c62978a6e00b815e0728a422eb833e38884ee3fb84f60a5433f299802e2908cea297803a70c912e1a3870612d429700b916a45e41c70578292179415f0a48a662908a6e0a5815e2f88e1a8cc415f05785da0718fe20be833d057c01e00e815d0a5c422072829200b817e1c681da62494d69108bbe3fb9b0e851817603f909a423904e0a5906e22e89561ec86a23fe9f8a334a24e1e09071108c29242541cb299802e2908a5e29b8a5237a8d8e17b918a45f842207245ef00b817e007871e1c6803a3818df645e918e9199fbe05744232f8a3310cfc33e873402f8518e1205f8892210802e2978a5229b801e01093aa4339d4e306402f1c6817e384a4426249b0e076802e0a8a146644829709ba20d00bc71a05f8e1291098926c3a2561c6817e384a44262481da285801e2948a4200ba23e26283da38791721c2868e33d863a18d838a851829609b8cfa6fc842241545e73f8850a42145db05f888e2fd8841071c17e071888e45745d31f68b6e20745cf1858cba3da455f3618cbe25589ea3f18fca2c59d623d0a30a1578dad0e3cf227569d763ec838d0dac85632d88ba781836a0a9877e46445bb3d18f4a75d9d620e3cd867aca3fe6bf42cb25f810e1109dce701a08671382ca1f09f2a20a88ee22c42bb17385d2791821a0e38af27c682b9166c9f28c545271498571162c47a1199b066c48d426b844b76c5846211e9b5912cc65264a44af12b99b612c98cd12bc4b612b98d1160c5ee18b85e915cdc0a30f8c4a708452730e8c5270543132738dfa79041770538dea841414f05383121b6817614981760ee9d4e7e7a32a0c4814e0a480fe3c4857253b94e69099f32529821a57d45278f69d9905dc14e0ee9d4e7e7a32a0c4858290981760a48f1253b942253983661848ef2149458305386da76645272d68d5668d43bb05386da76683121ab814e47ba5b20eea3da8ad9f320a4a37a48d9096149807626643bb47b8ef2053a1061608e1e0ee829203f8f1233c94ee508836632fa3590eec312841858238786ae1be91ee3bca42605386da16e858a0ca946a53b94220ee8612456458b559951e57795960d986122bf915a31c9a35160c14e1b68582539850650845830ca95d6141951d15cc29203f825e33c8599120c25e15243130c4814e47e8bca0538f250c4c14e0c1c0fa162414f05380521ab830649ea57a37f430705386da0148e0637d830694f9e7d0c1c05205386da37d8e0a58b414f982805102ed6fe7b0846e61a40531b683068ca83061b186fa02e83067539f9e33c911a0a480fe0bb86de0c486c6014895627c867e96c814e2e58daa3ed8fb20498f2e3d09a4e77690d239aa18e739a12621588661f9832e1c8903a4a7810a2fe8b361f043130c180521b19d3e349a4260a18d2e02e80fe0a49f9e1498cf20bb86fa07883128469f310c4cef20c48b5a5279d366d343071ab86fa12086ae0e9805202e80fe0a489f219f868e95e82ee5ec91563ed9ce60c1a1260498f2e25786125859a4e863889a1e1872280f9295120c0ba0a480fe01483a687c81931a381923319ce5064c68e19f97b245585723ed9df61208f2e06490d115cc68e19f895627c91563ed9ce677d81262579a4e06f9dda2ff43b772d8a961d643a7) (ReplayFast.packedGroup 6 0x2408291073c68e19e854e26e82ea35f8266073825d0e1d5fe37a8aae2eb8b668cc42cb1a39c6e8349a4272d8012203881668c9a2e31596ea23d96c68ed878668d422b0079cb62eb8a622d98385004c3aa00481821a380a601b822a72f9c3e28f82ca6fd817613b86a20079de61a3801a2b0870a18c86b21ae815e57f89ce17f8f390b2c22a1a382a276c422b0b280fe01b801206080a62ec817613b822a6fd9f32058422b08a85fa8368ed10b2c3aa004868e0299dce24082ca24a9dbe134c32e73f9d8d0b2c90225f9bf501bd7a2029401300780a62ec868e00682ca37a84d26ab8ab680ca5da004801601b8c6a144801e00686ba972a3762d745137b0a4a5134c4d20608bb2144862e0a2451397382c9134c01e0b28dea029868e0069cbe7959c3e28f8ac2176428b0a284d26dd85566f1450f1438eae2c444d30a2856e14f9b890b2c1820298bb20b286f613483021a883026f1868e7739bb266388d203f890224a897e25e9c521f344d30608bb20ea84d2144853e1a88289134c3aa06080a62ec84d21a8c0a60208fc279586f61a39dce05899968369ed2059998676c810233d8eee899a3da25f92a205f8d7622b84ea3048e21134c68e1a8856e13482891a8c68e6e284d37ec92f228f84a305d852d0eac0a60c0c68e72442cb6f283020b299a90c0c68e80c9cbe70c8a3e1509b8e0bdc17670e42cb1a3856e7249c310a2d9a665e854266341bf1a38289060c01e02997a21a39c927ec8a3a28f81822a882968378bb200681be6f29c322b09c2a13d850a3138c52350963e4929c1e07f84d21c241bf007868e59d80a65e89c927ec8a3a28f81822a8807a0a5a0de0d8801a1bd82f638881be13d963a06c970651541bf1a3829619f88720c083aa3d29dda06f8fa269389664cf968a0b2966d0eacf067589f7636c43031a3829621c867e0c08f4a3a78f0611f87f611184f63b087d2590a45e5a042f71bd868e38582f601043031a3829621c9dda06f9a4e59c896a5a382ca4d042f71a3967602997a27249fb228e8a3e0608aa20a5a0de773867e0bd967a92c8fb60499dda59a850a74b810a49142f7007868e59d80a65e89c927ec8a3a28f818201e8296837801a19f88724bc99968368052733852e19e89b63608db23ed812606f9a4e254879203f4183007868e0068dea2b08289029c03606080a5062d44e03ea135029c0a600d868e0a5a0de2ec818a1bd83aa698868e837850605882f60109de61a19f32040821a74881324a898de215830212893d51a1c68e5e794010eacbb200d868e0a580a61a3a0de06286f605882f60109de619b8f760ea82c60869d2204c92a221584a24f5830211798f1128c68e19f97062658e650eac162040868e0ea83fe50043ab1a383fe5e742f71a3a0de76c82f661b97d274342f71a3821f13e928d062c68e6a5845e6d699de04e99aa05981625f49f3618f8632630a1226fe82b216f81764c941831a382f5029c0361a382962ec80a504ac68e5a640a745685e61bd8f5a1a3a0de45697d26658162677850a14184f602981767f9868e7cc9e825f040a757a92325809e8221c94fe6ed830263e40372ec8036029866e45640a700d9de60878bb21a3816219b84a20ea9a965d9976a1bd8f76029997e686854216f8eda84c998674885ca04c8d9636498de6888e220c09a8a33693121069d9654040a72ec84a200d83aa058866e67e821e6a586f63dd848a5da976607692f277982a21a386461a1a13215b8eda6619d222c2897e04a813223a98de69d830205d852e28f8a4e32881823888d761d6988a710841602380a5060c1da36e8e161aa8f323ba8ee23928ea6062818214388660239a8207f98891a1d2f21a3997617286737529e0e33c45cb1728b090eac66e4bc868e88e856a65f83aa8b644a300d866e4bc8bb21a38176128a23a15a997e65da2d9128c0362ec866e08797ae1bd8f7605d84ee17f85f600d816219b81da4bc8bb21a3801a16f997e191997614ba13228f8a4e328856e3b69986748897e04a813212881021d68d7654644a3007897e01d82a20b595ce23a8466634987667b808e0c084a201580a706080a6031466f67797d20b144ef4d58b9a2e596a900dcbb219b85ee18f80361a39db25f4867264f84ee618467314f9a1a13b987919bcbb200d868e4bc9db23b6862714f856e65fa1320eac17665d40372ec868e45685ee68e9bf676c97d200d421f2ec8dea087866e75384ca20c85f60ea862645643ab779866e75383aa20c466f19b9de60e4466f37f833692946270d99a3a6fd99de3e0421f37a821e179c6321c2421f17984aa37a868e0068162087861b841a616057421f2ec8dfe1a39db23b6821e92945ef18f83a1179dd4e176c83203e83a90e4c39237f44cb74984c90eec3ba0d345cb23b8a1113bc2b66fd44cb75384c912dceda84c856e456442315ba1310f1d73e11997690e8d9de494438b6849a861509a310cfddb215342ab03e832a56b403f01aa45900dd9260aa987d))) (q (q (ReplayFast.packedGroup 6 0x7801a143828233c43ab1ac83a90c2c4f21229de602583de03681068b0817e101830a13983aa144430b8528ace2d587ae2a690d684c80fe0a484c60c245130f7848a03681068b0817e22984f2779809610185122678b563218a9a143451313c83de12280da041a2c205f840677980967e1870a143c01e0068c720a0a1320bb8f7505fc17e88186b213a42ef0a482ed13cc3de3bc448b12283c9132ceb651b44c744c8cbe331832a53b448f31f81fe0fa43cb0f78ef20f2448b779801a02583de18c863e3bca60200a83e2007828219b43ff01d82c50f8ccf20a491660f8830a0bb90c50f8c3de6cba2020f842ef03f91320c296f60bb869e52243cb1c380ca1be40a309e90cd025ce1e0f79b7e2ac898a3d38b1a0f584062ce9e4a025877622783c9025ce1e1c286ba77983de2628b1a6df8ab279280960108fea37d9711025c3de3879b7e2ac898a3d38b1a0f584062ce91720768366101973618b863202599ba66f854214f8416675991a61c8c963c7409710183de3d883ee45699e233780a28b09a3e671809663543cb28899c50eac3de03286ae43786ba075c4f259540cb1ab8e1e03281060ea8a46295835656c40cb38786f6032992a04ea56a29281d631f840612e83cd075e56a2e18b7e0808c82131a2d6779889603a81d5032cc7231e840603282010eac1060368e1e1bd81fe0ea80320f2992a95a8b7e92443cb31c84061ac83c90eac01e0369dfa40a813a64a8c72582989d0d3c94624a9e750d0dc3a2e2422b0ff841661c4193053974a60085525f6414f05392025db414f14e856a5fa412b602977614e97f1030e3fa37c406353a93ee0539cad017c0fe0a4868e0a58f1227e805e07690c2779a561017c68e19f91da51b814e92c944e3e987ea75d84ca7ab9e823ad400f12386f6004868e2068802828800e2dc864a88b864e7b68f5607388860178d763888a1a7dc89e2130840610e804a8b48899017c93224e9ce9003c68e82880122058802203881a12386f60039eda3d58bae29d812a8d8805e7709c52073892a364a1c5017c0121fb868e0d3805e117822a0189af66bb905e064406311783fe018996665b905e0ea406301885660ea83420309b4d08ac0621a399626ba9b4215f8229017c0121fb868e1229a8664d805e68c448b00487ee1a3850e1228c5264e9a8e017c05e15b822b23482ae5c98229122c296122993a15b9a8d143da426419925122c7860a5841a1449942647992e5a181f2122850d144c05e15b872a69a99fe3bf81f21228eb10d3c34e69c993269e9a2e69b8c5215b82950d3c45e6b9995e6cd9b321598193314829504ac00e2eb8f567b6868e82880122058802203881a12386f61fb9cb6012812a27089de3648e2234e8f92846979a097923a082a0663c5a5d626283d635d82d6101894244e88461379c7e0d3851211781926c6451367a9a5e69999c26368b6230f8825064c45e0189b1e6c888c26ca412b007804a01d800e7b6868e0048816200881a12386f604a801a07381927469cea00e9ccd003cb6a1a3a0a20048816200881a12386f604a81ce003819214488be000804a03f845e2c145130078b6a004880220681ce2d98816203868e00685d271186420ba851201d899a7464513007868e8288012206801a956854e0a584f614284ca13a84e202b902a38991d9132c68e0a49429064c68e247893e28689c635f867a03f9bce0b39dca87b8292064400f2da8a3a0048816206848e1bd9cb671b868e15da0d292fa50e00389c619e8176165448f04a9c6e004868e12385768349eda92f897a2dc949a88484ed123c12a004868e103848e20385120a584ca3bd8f562dc9b4630f9b61144cb8a3fc8642191863e01297d673a44cb0048816203848e103812a1fb9cb61a3829670485122dc84ca2eb45136be9a026ce9b460ea9b51132c0122058802206864a193888690880fe1328eca20d89e27848a1a305448f004812a1038816206848e01284ca35f891e13bcc361c244cb01280121a3801a846825e48ea1061c286b230d8796057a1d657c448f95680fe1179a9a69f88d2651440f1a3a0a10eaca92018840e1e18c0629f430b1a380fe0bb8f1108acefa1cc41bf28391528348905003c01e01d8a0e00694da7469c46003412b06f9c6e1a3812a92f897a0048a0e1e4857637a9b9a2eb8b722da8b6608a870a1ac86ae18d8c365899e12875971607d9d0a12a41cf82290460c29c5104acdea06f9b9a2eb8b722da822a04a9cb671b868e12381ce6eb83a9123cdea06f9b9a08a8dfe004a49a0a441cf0078a860e19e2235b80121a3801a0ea892624c9cea18d82ea07342672218d71073c1ce0219cce095826639388690eadd32944825d0e1c91e24e8d710b2c56a1549ad106fc3aa06f82ca0d9838657f8dea2dc8f568cc848e13b42cb0e195fe06f82ca0ea8b723d58dea8cc84ca12385f613bc43a58843ab0e195fe1a39c6e83481be37aa3228cc9d2636486ba20c89262528b662eb8aaa0739c3a) (ReplayFast.packedGroup 6 0x486b21c2805e19384c2379902a388806309e9c5d017c0a609e820e084a5d63108e21016c0520409f3214c802e1c386fa1b384ba388805214c81023bb898a0dd805a2ec9929016c01e014802a04090ba05f9f29014c01e014805a01881c6017897e0b384aa05080da735806e502941a50894264f3896221e8d860e9a17e75f9405030ca0a030405f0a480fe0718062014805a50694223a094262e589fa0e99de650193ce692805e1be41c71ac805201681c601bc29201482ce01b830a2ec406f0079a5a0b380520bb828201b41c70d99419018c6ba0148062036c0121be406320b8e1637a80520169de68e086ba19f868e006802a0188cca0c280fe275829238f8686506942217f96d1014e60201682ca0e480fe09f81da03681c61a486fa95e867e58789d6014826e656940217f9405071c0da3bc827e01682ca0e48d8603f81c62758e1e45ca57a19f862e0a494026398f2a086872d071c0fe37b9eb20a4855e50040db007805a0b283920b8827e03f81c603ca66a6df86922759d5208682c6036815298a43930a494250b8c01a6df82e10b2c2ca0b3c35e0d4801a09385a90b2c01e0a081c509fc05a0b29421071c1c60169e3203f827e95ea66a8d2961e0a48b910b2c0fa86d427f1a481c60169de698086ae09f868e0a4942250393ce6399426501940228086d509fc1c603f9e32016870e45c8dea27582921c99421071c1c61be86ae0b341c700783be0168392071827e0b2801a544979e86d88be98083aa18c862e1bd863a456997e88e85425eba13258485ca2e897690eac01e016839278c81c609f82ca00695120eaa1b50efc01e016839278c81c609f82ca00695125e7a1b678382ce0ed83ab95e83aa54643b718c862e66c42cf00781c609f82ca006951201683929809e325e7a1b645c86fa60983f254642cb1a3a66a09384b216a427f25f8ef203c824e0ef8ce60e041c70e49e3225f805a0719f360b19e6e0b39e0e7e4827a09f89029808aa65c082ca1d2951a0ca83aa54742cb703852e8348e1e35e8c760b2872e5e742cb5818a225b341c7703824e05d9c3a007897e093801a08fa2aa913824a5828f4e0e4805a0f5a60273381c61ac9dea0ed86f60f088ee7b482ca2e2979d0b2d60658795fa35b8c5e0f4845e0f282ca6bd43d312b99d212698e10f2c56a14e845e6b643c322fa4222ed8b662db979e04a95fa7b497150edc01e19d9c7a26da421071c01e25f8f4e093801a0929cce9809e327e4823e2669c0e58286fa95e870a5708d3631e8c6297c92a226b89b226d8f1e19e877607188490eac32a54295062598e0662d4393007805a4149e32508940e544940a05d93ce21b8962501a60263994261a78d0e16642ef0bb805a506a26e0d9c4f64ff42ef0bb82920c2c01e0a042ef076826e8e0874a3bc9dea64a41d7118a2ed028ca4690140972628eee0b182d6944827a3d9405b0f7805a1be80963bc80f20e08a3a2ab8aa20289852041c1060fb8d660fd847a6ee41070419ace1069ab5041c47a5bb40a70079029028c0960f7805a1be80a21ab9ca1028c05a89b409701686fa02583de028992a04ea56a28e8a4a0298b4e10184ba1ab83cd029c13a0d683de2628f4e02984062d4875a78096c20b1834e74840a712e83d1028c05a02583de72d80a202984060f3a1da7a49e65029c01e2ec9cb67448f560ed8a962d4898a29882d622880ea055827a4a88045028c0962ec9cb601686fa1c383de1af86ce388898a3d383d61018f560ed8ef62988b720b584e605580a1016c05a1bd83de2a080968419de61ac86ba0e490dd016c01e0f78a82016a1a210180961c2868e00680a600a806226281060f582825b74107007898a1a3801a0a1852a3478fce6e88ae5018ce2205d8d9287786e60f5405b025870a0f78a8202980623888b5a3aa898678088a20418946016417f09e9029018c01e1c28d6238583de2a0868e02580a60068282779870a37a80960f78a820a480fe05f836614180625398cc669a417f1a382960108b96017409705d8095032d06630aa229025c01e05fa66a0f7868e1c380ca0d4a2e203c83822a8890a728906677e810603697827798aae28e8a362ad8e6e89f8e1a37a869202580fe22e81fe40a8c822848c2a1f88922251875624b82ce734821a360829246785a227c89561ce9d527e293f105fe6020f2830a05f81327b49d227cd417f00784f202583aa12283de0c29e3205f84060f08f764bc99ca14b844a6659de600684de07583e668283e27338b5619e8a9a26da13297c82ed0f9c1fe12383e50f8c01e025848a13c83aa0c283de05f84062b59e324bc99ca14ba0266659de60069a0a0809cce19e97360f889b63c7897e7a943c3582899d05fd99688183d6880817e58281fa320430b007809613c83aa779801a0f788a605481560c28202143911202ba2020f09cce1048c822329e8e73a86460f8450f229830a080815602584f20ea848a779801a07683ea13183e649e81d64339e8e09b44c7)) (q (ReplayFast.packedGroup 6 0xf4c22278d43cb27489c6277813674683c378b82c50ebc3ae00ac02a0cc8fbd0ebc3ae03e83bf00a883d0ebdde64fb43ab000846211797510e9d27e119a6626f443a36e78d426f94393118847a6d2438f38a802e22643770a497090dbcc264a4436b14885f61838c250d9c15605f434f03e91d10add1227bc913a79e81360af830d087c21e0d382b6456868e00b83660ab928d0d3c21e4bc82b61a38626456421f0ad821a18c863e04e821e686870a18f854e004836e1a3802e387a3761169e82766a1262e88041087c37618c801200b82b60d397d21a3821e973838e38783690e3da460ac988d0ddc02e0ad97d2086868e17b84767b0821d0dbce1a8cc9f3a2f684590c7cb7e01742b700b868e004831e18c834e05d863e95e82b50dac02e05d863e18c868e06283665159402739946a1819e825718ba241d42b71a3831e5f49db20ad8366515928e51a8ba27b043671a384f90adc3a264998624bb82b610592f90d3c0120d385e631f97d210d820205d85150d3d7d211040eb03580e90c7ddb23b6401f007845106dc01e06d41b300781b10c6c01e0db430b007831d0bbc01e1e842e300783ad0b3c01e362414300781410b2c01e1f542bb0078ae50aac01e50542a700799e50a0c01e2f5427f007945d09ec01e4fa4273007943909bc01e2b2426b00785f1094c01e76d42470078ddd090c01e266423f007a0a5065c01e06540e300780e1089c01e7ad422300795cd078c01e15141c7007a4b906bc01e2dd419b0078db5060c01e733417f007819905bc01e82b415f0078f5d036c01e09040c30079c7501bc01e71e405f0078a71011c01e0114053014804203086b6007802e01780fa05d806e0068dfa341831a06680da51a92ae5328bde76f9e8282280fe24a944605b8a0e1d08f961a6898e0d394a5036c02e01780fa05d806e036928e32e85fe1a09e71036c05e361a07200b80fa05d806e341860a1be867e77f8f6a76f80fe32b892a716406f3419292522806e51340c324580530108052057802e017817603a80da136832a1a282921a380c2872884d030c02e3ff89f637e8d0632b825223d92c60309df605f86e25208dc905fc01e2298a0e22fa439057c01e00b80420178dfa259805205d80ea0368d064a492ae3fd928236189f21a7859a215815e32b825232d80fe22f8a0e23d9296407886290e929d057cdfa00b81764a492827328fc6758869e27c916211e915503ac0ea1f7928103ac9661368e5a30940db82592bd014c0da00b97c2007804203c89f200b805e37e8d0634e832e057860a0cd904a0148e2277d8b9608885e24f780fe23d80e222f8a0e339980a7404053010805e03c832e057833600b8dfa30b80ea03f805286a817e3d09c4a25b900d05fc68e0178fca8a340532598dfa99a86927ac80523f2415f05d83364f640f300b9d99036c05e00b9d9a035cd0601bcd86036405f01794f600b9e09017c02e01790265ec405f0cb833601789164fe405f007802e05d8e06259801a01793fa523946e90786b63cd8f9a06694ce0499e19017c0fa857404301082aa52f4043035806e035805e3418d86036832e03c833652c93e203a80fe007817637b897203e8d8a51d943209c8a7a1a69bfe010940d03cd45603e955103accb622e89f237b897207685ba0e38fa2807a18e0da885608982ae0a9919223e85e22088b9e19a40db1a085cd035c02e4a680fa0ca92c9017cc2e34e8e22017406f0cd94b9017cc2e004870d016c9fa3af40430108fc9014c272010cec63978f4218282b900bc05e43e805200aa6020408eee98f9f3205d806e00ba26e1ac870a01092a2080a2ca74884d612f80d9010c01e014805e1ac870a0408eee00aa63e980805a01b8246010817643e90ba7cc88aa31b8c7e229844202080d60a4823e06b844e26640d727c84ca461406f242805f014806e1be86920178dea00aa6020408eee98f9f3208690ba77986ae05780f2035823a03f829204089ea255817e53b94f6511a03a03a88562279d7a2f494c903ac01e4a88202011819603a94ca52094a505fc95627a88ba05f94424fc948653c9f8a6ff8d863438fc609a8b1623687221dfa03e528417f00789ea8149ea232d849501bc05204090ba1a38176057405f014810242e870e1c2868e1ab815d00ac01e016805204090ba00a898a7178e4e09e805e89b902a060405f00780520409c5e09e898a3939e923bb90ba7cc815e3249fe61a383727338046163a03292e887e115867500ac05204090ba8e0868e18680528e0868e00a8cf601681820408eee42e9f321bd8e227dc806e0e5805d01bc6f6014868e00a805a06081023bb90ba7cc8286078805d016c17614c805204090ba057805a7cc86b21c2806e05f807674892f24a88c6e06b417f14c805204090ba057806e1ac870a89b805a7ce8eee98f90fa7cc802e22982028b284d6036cc823c384c501bc05201681027cc853200b844e12f9e52748405b0078532014802a0409f3200b8eee42e805a) (ReplayFast.packedGroup 6 0xea97560bb9d1a0db8bb2203846a35883bb67d8c52316436f2ec880e11a88160bb907a45b83ae3588c5267d433f0bb937d0abc01e0cf828e058881620683aa5d582ae16d85ae746865a1be42af05884b20ab854a4359ba50dac5b615284b10cfc2ba0a383aa5d5801e0cf85ae0db8c720da960a1ac86ae94a83ce101838d0dbc2ba0cf85ae0a383aa5d5801e2ec836b196865673a433f0a386f90bfc7ee06342bb0ae84950bbc81a2ec42bb0a3802e0abc53214d9cde152428f0ab802e0a3801e0038e1e386818a1a3a12601487ee703833e4bc84a10abc28e007800e3878c621bd818a7729dd627383fe32e9f7a12984ea204428f007800e3878e1a1bd868e2a9a0d605095c27e0867a06783ca772419f1fb80a700b818d007c01e0298037286992a1a3923a3649dca0158035029c01e64a915a1bd8f76062868e37a9dca77583fe7de851213a8bbe05d9e4227c8d86029819e0ce920e34385fe36f89ce3f18e1e93783ad067cd867728dea73e93da2738d0e38783ae36f9d5693540a71a7861d00dd15a64a818a1a38eda15b853e84c997e19c9975007d92a456802e062801e22681760da401f64a8dea456801e00d802e08787ee014a12638783be055868e00686f606780a606088ca0a382ae3b68212097820a19e8f9225e8a0e2708d96030827a0ae894e2b784e10a3c17600b87ee014a1261a3867e76697b22e589f292c8fb60499dda0a392824b187360a4428f27c832a42b403700b818a385a126184861617f838e0a3836d007c02e64a915a1a3801a1bd818a0bf8e1a38580368498d9218486160e383ba00788f6038810a8dd82ee31043bb64a818a1a38cf27fda131007c15622f8a0e0b2801e7dc86de2498d2a562a529007e0ea110980e037801d0bfd92a0bf80521fb821d0bfc02e64a915a1bd8f76849802e062868e37a8e1e00d83be05d9d9a5ec836a2e589f2361a4b60ee8fa63ed9d760499dda149810a0bf83360cb85fa4f642ff10282fd149c1767f984421ed8b4635a8d627699ec20a49295120c4825f044fb220887a13e45230a491e10b6c2da629451305d88121a59e422b8869a40244d31349bf5143dc52408822513ed2621a291e113cc3ae137cb9677540bf248892a02f417b058815a20681364df417305c95be05e9545136dc0e8cf44bf2628b1912cc4be12c81da0cea5610ffc0660ff42972a988160a544bf12c81da77990bd12cc4b200b84be00b84f912fc18a2449ce512cc4b248280fa47644b30ca91d9074cd2270e81d10fdc8aa75a426f09b84b10d5cdf616641d334581d1033c3f6033419f067a0b1071c35607140f70d680f50aec3560ae4243006824109ec93a09e44732f383bd11bc9b666043e7000846211998210e2cbba64a431f163a0150b6d8ae11b98a10b0d95684e9af5083c20e5d9847a5d4420f11c847660841f75e49796368978507bc1ee11d847a62041ef622847262e41c704c80ae01141b70608675069c8ae104418f014a125053cc7e68a41430508e1e57041431a38a0e3878cf103dcace0c740570f9816100ec0f6015854e00e806a992814e14c801a09790aa940897a08281421bd8e1e819a592004836a0e38a0e3e48e7a0719ced050c54e14c803a03d90aa0828056097897a01aa502053801a63a96e609c833d03dc02e083405700e84d668780f600ba64a15380561bd8b8a34f86b627340570b0802e14c801a050805632e9dd503dc4d600e854e01a9a1e14c801a03d818e84981b205ba07206d81f5063c53232e8616184966635092fe177842e68540f71359a1e99286f62e28d3e84986d21b0972a17e818d015c02e0b08142273403b135803a083854e14c9a1e61e838a5d0805665f99de105814e00b825e9408a0e08080f612f81a610d8899015c2da07b84161fb88166838a8a015878a1ca8f02390925d083c54e14c9ef20589236188813a23d90d650d997d00ec532992814e153801a136803a08382db00b9db1083c80a1fe880e029997e08382d9136def20589236188880643544d714e856a053a64a5d084761179b8a6b68c0a77a44cb132856a14e97ed132d7721509745131d806154974d130d976165a5bd12cd886106987d12be15221d885e3e291e908acf6208a9949107c86e21793650a5cc9e943426f1078e7506ac32e0fc418b1a384b212b80fa0b986b6779831642f81a650a818a94884f60a5418b12c84ae03e868e77990be0b986b60c581a650a81aa516928e25a9dbe24a86da062946a0068e723fa8d0e1a692d2180859a01494022158866519826e0a544b30be832a1a3849695844af1a393d61bc868e125c02e5f0448f2a89fb1122cd9a2c344530d486b60d9444b21e886652544131498c4615c43f376a90124b543bf05d93560fc82960ef802a4fb9de64a985fa53a86b64069e823cd943e5318c221a69ba900ac2fa00a43f30ef891600a93ed0efc3be03e80290efc0fa0cd83be4b543ef1ab9c950f9def201292362839c450f8c6b605f402b00a9df5)))) (q (q (q (ReplayFast.packedGroup 6 0x25181de095808600fa48a4558ba232b8e7a479403f27c80ee0cb91ce3e98fb675d81266ff8fa20708856861803e47841df03b80f6043832e062833647386b60b9831619f91fa25791ba03591f625e868e00681de3e98fb675d81266ff8fa247581c206c885e42891e5077d1fa361867e03ba48a4558ba232ba49a479410f477902e483832246a40f703d810e03e80f1043c17603d80fa04381de03e818a0ca82de489410f03d80fa04381df0ca920d043c16203b818a03d8d8635391ba03e868e2839c060438d9663a8cce7d6811318f828d043c68e03b818a03d8d8635391ba2839c063e4832a34380fa27d801a36e810e3e98fb675d81267ab9efa2b88bbe044922240f9dda486a3c6484411338784be0a0410f361818a1a3867e36e921e6c983be32b8e1e0d0a49903dc18a1a3867e03b8dba779817647e91ce4778d8627c9d6e6928fc62e58ba275883be479915632ba5e233191f646e8e1e283a49a63a9c060d040ef36e8df60c19271022c08a0ca8fdd022cfe603e8fdd01cc07239b826101cc1de22f82627c78352231892e24c9dce1a3810e0fd80720449fd209a9d862bb936a31886521bf40730989dce1a3810e0fd83aa24d9c72096808a22f9f1e2ae835223188ca246880604e80463a280ee01c8b4203da39e0f58da25cb970e0e682b20fc410f09881de02288be23281e6043843d079c262773868e0ea893224d81de16385ea80c825a2d081128e781f60798b963689b024d541e70989dce1a381e5077c42a10981dd096c25a1a38299096c25a0da807309888be01c8aba2319dce80c8e6e04485922d083f603d83d611e81e50dac26222f9f1e39b836a38c83f50a6ddce098425b0a6840609641130988e6e0fd8b260444407098851a773429b09682620a688c62ae893239b9cf22d083f619480f67dca3f50fdc8be1d483e50a6c25a92b858e098893224d891a35d8e6e71c829a0ead7f622f847a1d497fd0dac92e24688a28ea429b22f82920da425b098808a22f9f1e0d488ca24c891a39b825a0f981e611e97f65f8880604e98120118c4a0a68e8a2d0842a4d585c25e1425b09888be1d4410f0438259079c26239b808a22f9f1e2ae835223188ca24c891a5ff97e60f9880604e80460a68e8a2d0842a03d97920e681e5098c3f60ea868e09880420f943f7098a0d90eac26224b891a72a9fb22a8849e1f142630d488be232892e24683aa01ea0a27249caa7ec8aa21f1876a0438046098813a00080fe11982350f5e2de6088e9660a8c320fc43ab0ea880e1a388a238c83e50eac92e24687be5fe87b90dad4ee522860a4ab4197681974600e40f303c9dd5047c92225d88ae0658851045c11e60598122db40432ec83f6019816604d813e05881fe44e97d200b98360458b8e58283d637a8e1a31c8c62387884a1be836a2aba0a2850842604284e605d86b601089ee01b9c9a1638406254840a1078a260ea8f463d29d763c187f61f482f287a94ce4f99cca51e441f8548336107440b124840a217886e591440b6f89bd66e58d42849440704583f65f498360da8aae582806605981360f58c62058913a850842613986fa3868e1e82881fe04f884a04299961dd86b601b8042496802e0ec8a120a484ae0479ac25c243f7045870e0da8bb2058807a0598c7a4a843ef24b833d0fac0fe0ef9a4e0a48f5211c8f790f5c1161c3436b04598365829c0e0f58b7277a805e01d8aa60da43d7045870e24480a10eec6ba19943ab118996108ac93224e833d05ac5d689d411f0478b6e11897b5047c46200041171a3a0a2062816200b9db2045863e40d854d045c68e058802e76c80124bc9c0e828818a045811e1588709047c0124bc9c0e05881161a3802e76c9996582a0a2062857605aa3762a9a4be2da8b6625e83f650da50e26b89ba0ea867a1ad86ae1ac829e052a39a0e3822a019811d0eadc0e05880124bc81160bfc62e1c242ef117996d045c68e828801a06280a21bd8e1e1b6817e834852e5d040e3215811608f87e205496b9028c01e0ab80a23868e1e0bb80e25829f861fb881a205824e063c18e772424f09390790bbc01e0288e1e38682ae2a9828e0ea975633c8cea1368c9a206819e74691b5038c28e00780a23878e1a0ab83aa5d582ee0db8cd60ee82fe1fb826a01480e10bfc01e0ab80a2387828e5d583aa0bb836e0ee8aa62ed8b6e279802e32b8b8e84982fe76691621a4a5190bfc0a238697b1010c02e01082fd0eec1623359ade09a436f2a9a0d27e09cea70342ef0a3801e0ea975626e89de0bb9d1a058881641e9dc90bbc2ee00782ae0288e1e2a98bb68dd813631c8166665806611083ee0f583ea0e342ff41095a50bbc02e0288e1e38682fd038d0da0ca9089028c01e0ab8aa60a383aa5d580a22ec9cb60cf82ee0db8d6271580e245b436f0a3801e0bb802e2ec880e11a99f63149df50bbc28e00782ae2ec880e11a9eda2da9cb60bb83aa5d59d1a0db840645b8aea71583b9101c01e0a382ae7b68b6a) (ReplayFast.packedGroup 6 0x4582921124047010880e200802a8288aae285804691c884631883ed011c1a201e835e04c851e011405b00a804201ea142001805a04c913a7de84521bea1be10f8c7238840f7828a1420c7835e88b86620c68e31016c02a010880e828a1420d7805a0548202147823d016c05a0018959016c02a01080820c7881a95680fe205807a8508b8e001802e7de8e323888c627f280f61bea4f20b189ce1a480f2109805a13981723f640f7044846203d411363b98f623498c503eca0e376409f00186f9020e03232785929369dce06f403f2df87da28e89e22818a0e33a8d623858e1e096402b00186fa1ad8346028401f105907d001c01e0be80820a3803e001813a00382fa00a85060e3843a1109fd64458411020c03e02780820c0868e773836200f801200782fa1bd80ea7bc824200b82ea084825e39e8e2206a8c4203c844607340eb18890d648d403f00f83023878e1a00786f603a81122a1808203e8189044c0ea00f83023878e1a00782fa1bd818a044807a03ec02e0be80f21f380a61fb8ba27b4991503ac01e38680e903bc2820a2403f00782fa03b803e03e9dc900fc03e00782fa0ab40fb00782fa0a38e1e386819e67740ef0078e1a03b403f0078e1a00f80ef00b80eb0ca833203b403f01087ee00782fa00cce1e386818d007c6f61a38032007a0727799cd9007c0fa00c821a001818a1a3867e0a3864e00f825e22f801e2868e1638680120038a0e09580f21f3a126050817e2e58fb23ae85860e3843a7ea83966f0861617f92c1007c0321a3803e09780fa0a3863e37a80ea004800e38883be3e4801e7728cae06280f227ca4023ed8506049838e77687364b183364f740eb05d803e0628e1e766a12603a97b100fc02e0518216387817603c803e062868e19f9e42273833a3618d0632e9cfa3da4217051802e00f850a0ef414700b80fa0a3864e00c868e286805503ec0321bd868e9308a3e05182f603e414781c9de645340fb0c0868e77380320868dea08580fa0ae9dce76c81461fb8e7a01492d9085c03202083621bd868e2868d92386805600ba502310844676689a2073c67e2e5847e3a8817f3868e160628dea1f3a40205040fb062867e03f8de20a489569028d864fe403300c809f03e800e0048006062868e03c81422e5809e0c0828a18f86461909dce2e5807a1cf80fe33182360b29c262818c52706409f062809e8dc41430eb9df503ec00e00486f61a3801a05f859e0ef80fa0d9850a03b4033387814200c817f1bd9de61a3801a001818a76fa08a24a817e0278132153a372089913a33c8476110826e4289016087834d05fe08a1a3801a01e817e7de40330508e1e386818a0ac830200c828a073828100cc68e7ec8a3e05d852e00c92f21fb82150b2d7ce11998550acc1420abce1e386828e18f818a8dc81cf04e80f22e88215050ce1e386818a1a3804231e87ee10381ce050a3d215da0d65b381f20ab80a600f42af28780fa03b82ae7a08255073c40e01086f6062854e0738113103818a15381120ac9dc9044dde604442b33868e1e0678041073c81a200864607341a72b7876e069429b062868e75284c28dc4283119960d064c68e6f3a5f2737403b062868e01584b5001c03a1a3829a0019fb2027c63e190818a1a3828e4569de68199d8a73799761088ed9001c68e1bd81923588cf200e829a0019a222938c9a0c082ae2969fce0ac813a325801a0a088ee23999de7bc87ee0298a1a7ce8eaa0b8809e10d42831a386f60648d6233c803a0a69a222938c9a0c082ae2969fce0ac80f204e818a8dc82822e88e1a08542b30069de68199dbe14382ce736892a42881610abc6f62af828d0a0c0122ba8b49085c0a60f09dc9027c256113864a1a3801a01a809e143804608282162539dca1e7821e0b28775064c29a00e868e7ec801f062868e153801e779a066736401f062819615381921bd8282007429b31c800d0a0c64a193868e006818a677974204e87ee056802e0978a0e09587fe39e8d7e84989260148caa15e9f71065c4ca0b9403b062868e2a88a9a00e86f61b682ae18f854e8de99de5d0813a156815a00b825d00eca9a2a58aa228f868e006818a0a69c3a0ac86f65d0828206584ca00e84d684c9a9269a850e03c85be28a428306297421a3801a456977a0a082de143855200b80f277d8b9668e42e713197dd0accaa22a6829a2a78b2a0ac42df456974274742b31a38e1a0ac9cda84682bb00b90d605842b300ca0660ab99de0679ef10a6ca3e2a88a9a1a3818a153852e48e818a153863e1a3a0660ae428369084766f1419715a8542065426306280fe3318cbe0a494ed096c4120ef425718c863e192848907dc98a3c241e70d4835a64a41df2c6805d070cbc228c410f010830208740f764298fe23498c900fc03e48b40ef00f91fd035c3920e99c25021e17a35e403f05d80f600f919603e8d9d00fc0ee03d810e062868e19f832e0cd91ce47e82e61ad8d86035895e47d91ba25e9dbe8198316)) (q (ReplayFast.packedGroup 6 0x1b80522e880f1002c0060088cae01c802e002805a0209df63868e1e0678045020c47a3128c466f5405b002807200b805a229806f77d8b96766405b008807200b800a32b804638784d1002c0720168006000992a0089c922ada2161648cae01e81e6002a38a042808222881667c78136011a6221d9806d020c002001992a0089c922ada21604286fa01e92a2080816686f80ae133a3c60789e99002c0720168006000992a0089c92164807a0799f4e020800a07e9ed202b81ca06d400b000800664a802280c9c922ada2160168072020842602e9f4e00b81da0f786fa1648202215808a6f99b0a6669b826409bd262e834a013820604b87121e3808e002408b03f89560019d9a1a4868a0ee86ae4ac92923438355020c0067d3802e64a8ab68859c92164807a079843e03781fe6cf81b603081ca38b92f238780e20699df501cc006000992a0089c921648ab6885807a7dea03277286fa0169f5e01c9f4e2ee813e04d816203f869232b81e637a80f227e846e20783ba01b867638b8d8238783ae7648da622d89463e9885275d8bbe371850a3f64073001992a2ee81367729c921648ab6079800613c8e1e38b806d016c006000992a0089c921be8ab6885a0321648cae01e81e63388cd601187ee283805a7de9dca41e965a3a4880608884263738e22320926601c847a121881101cd92a01e9f7a6cf807211881f263c9aa2126a1e101cdbe66409ac607c80cd016c0060ee80a5011c0f200186fa1a4816200ba1260508e1a01489ee2e891625ec4023001800264a807a008808200b808a059804677386221238e5601c8112849404700186fa1ad805a001800264a807a022816602097fa4a88c7e01183721be813e4bc999600b80220f981e6028973a388829e2868dd2375879a047a021028c00601f992a25e8b4616983b211b405b01180061be800202292f2665808200b80220f981e601c81128498e1e25e8e3635d84d20a7893a250805a10fa38a07f80e26cf405b1aca0c1011c0061be800264a807a022816604f81367b4808200ba216886805a28d8a3a01c86ca1b486c20c383ce24a89462528d76011951a5ea80c9022c08200b8022001800264a84520229dce1238e7a01ca125022c022283800600081e664a8082114815200b808a01697fa037807209fa125022c08202282020088a0e0018002079992a01e8452054802e0f9805a0dc80a28498e1e9708e7a09f858e02a80b202b843e2c8806e357874d028c002001992a02081e611486fa016808a080802223d81521fb83e634e805201c80a202f9da616c891e00180020f9865a19587fd02fc3722d28ad62b4858e03688e202aa02259289c619d40a3000800664a8022283881e03e81ca2768675022c022283800600081e664a8082114815200b880607e85a639e890684980da02f805a10a807301c858a07583a1020c022000800664a8162283808223f9c05020ddca000800664a807a07986b603d402300186fa1ad80061be8002008802e766800601c802e03f8cb68498e1e77d84f61ac8375008c00600080220f78072001800277282a21be869203f8dea03c89fa32d8cc632c8cc22738e1638783ae13c84f6142808a3f68d860209b0a6e78db20d2862a3e98ece75d8dc63708ac607040831a286b24754073920847a1189b55008c006000992a03f80221bea21628da21a01e837a079805a1b286c20f38072419808200b823a3839f7a0c2408376b8452401407344e82b6859802e906405b001992a886838e01680726e7841a6f940730e484621069af1016c00611e84666c1841a6b84023000800664aa21a39b807a03586fa008838a059802e114889a1068ed20b084667a2402364a807a0de85b28858a36886802205a86b6041838d011e31a84940030008042001881a016804600b812602883522ab83ca01c8e1e72d806d01cc05a04980a2011802e010881a82880020d483ca205824e01e880201c85b28cf8c9a0f440730168126028a0a2011804200b881a273881609380fe99a8692086807238680f27549e4101cc05a04980a28288046010a142205881a093802e00183ae01c8082247893e0b5a5a604597fa051981d01cc04220680460168126028a0a20eb8816093802e001893601c81ea04581465fe9819051c9ce2bd85220cc829272341170168126028a142011a5a6010880e20683ae00b83ca00184fa0459cc1049c04600b804220683fe0f29f7a93c4047016804600180021ad8665011c042772805a028a1422ab807a0d4812620380020019cb67308b6a051806e06d89d227182ea037820202a81c602c8045051c126050c0068e0412701087ee3868e1e0638113001891103ddf7a05b408301e8aae05e405b00197a5014ce1a014404772e843d000c00200186561be400300a8042020831e206a55a2058aae00180fe03d8002016833e3868045016ca1a0114003000846258a404700a804202080f60c7881a956880e8508aae00180460168e1e08a83be7309cf2) (ReplayFast.packedGroup 6 0x880520599db209889027af87cd00fc01200b868e00fa0a20118baa2e9805e1a3804e00d825d017c04600f8baa015801205587ee016c02e1a3801a0f8818d015c68e00680061ae8245011c00e00fc046004802e1a3818a724845200887ce01440130588056004868e00f9c927738bba03a82c500fc16248e80560028012001818a1a3805a7bca11a04f813625f8a0e7da82d624f8ca62e2803e011405b01580120b14057004868e48e9cda7728056001818a1a38ff21cb86427629975015d1221a3801a7ec97a201e848e28d81b2057a605013c006062868e0118ff21cb881a0a54013001868e019804e724a0a25af9dce01480122ee816203a873e0984013013868e724a0a201480065afa17a06281fe00b8c8e00484521f3405300780066d9846670c404f0118042206881601380060628ff20648b89013c042001818a2a985760038ba6013812a13b404700780065eb80465ee404f1a3a0d600da4e1011c0064cd403f1a385760db40371a3801a00198ea25e81dd008c0061a3848e35b401f18c80170018709002c006262801e0028d1e79382861608ada960400b005868e130802e00280220b1868e6e9400b1a38016007837e008898a001800a2c6801a3338cda01780c200982c622f88ee06280361159ef100dd97e4569d1a14e83c5009c26a0104023008911e0024023262800a00780220098b3a0199f7d009c00697b402326280060028b1a007a1da1a380222ce8b1e7798e29008c68e01a9fba0af898a001800a2c6801e876801658c811a0269eaa00881222c78e29008d73638a400b008898a3bb82d624f8006867839e38382c61a38016003801200680960ff9f7a056805604f8c9a030800a07289823a14023753801e004800e779868e00596320ef8022005801e1a3801a001806648e912278b8182046813e8468cda23ba5ae09ea11d008c0161378299005c01e001818a1a3802e78e8d6e77180160088b8a009850249b4027001a5123bb802e062868e007800635b9dc6008854e2cea5667bc4023001a5123449e223b7868e70e9d91005c68e007800635b9dc69448d127889e3a00b8ede262818a008852e70e80260058ff20b49c8612a40231a3800635b9dc634683860628b8a12a8b2a062854e1a3801a0308055007c006007a642008801e0c08033001818a003802b0ed8709008c01e0019f51007c01e344868e3479c3a345800607d802200a8d5a001868e1c286b25afa52900ac102001818a06e8d6e0ef84322e2870a1ac926e13f9625008ceee007c0068678b321a3801a07d80c27d0800e2628d7293f8076007810203982be021842e0608582130802204e813e04c923619e830e63a88ee06689e205880369398a161ac8c21008c01e0409ef1007c0068678b321a3801a07d898a35c801e0178cce018a119007c076001a19e2cc868e00681f6030898a35c903223b8222717400b2a681ad000c00a0079b92008801e0028006000813a01981fe027985228e8b7e5c0802a5f480321b2804500cc7ee00b8032292802e77d84128e48d6221a804d008c0061be86b20018002002801e1be80225fea14e38c91161ad802e320841277d402300186fa007800a000802a04e9852014804619780222e08a5a001806604e820e2fa803e059405300280061be9852292801e019813a1b284ba10e805a358815a059802e04287ee8498052715405b00280061be86ca007802a008c5ae14d8021013c02a16b8006056802e120402304e849678b401f0028006008801e016801e008844200186fa0028006000802204e845a2968a4a28e804e01b801e0838bea1ae86ae10da0260f69d0a02d814e080404f01b802e013801e001802200a844235885ae14d97c101bc01e001802211086fa10d86b21ab8ada44883d9016d1261be404f0028006013401f001801e002804f008802a04ea586011dc82823401f0e38006000802207b801e11e8402493402300186fa1ac80061be800a1ae86b6008985228e807a0e0843e013802e0118e1e31f82027b487ee063404700186fa00286ba1ad80226148a3a01e838210f8af2013800237a8e223588046080807e215802e7669df68368b962248e7a0fa40471ae8e221ad865e6148b7e2968a4a00b800607981fa7b49d9a77d8b960168272011405b6108c3e613404f38c8009008c00a00186fa12ea21e10a800a00186fa12e813a6149c82292865e1ab83da1458022246891e4488202281a0d9008c00a00186fa6a784ba1ad86ae145985229283da8878e4e0088a3a7eca0da38c880a20188a61699df6011c4f60dd402300082021048c82316400b00186fa1ad8006000992a0088ab688583de724853280c859232b800a2bc842a5fe8d620b180ba8499dca0768046016806e01384626b5406f1189969013ddca076800637a82f2081928205d89664a482763428d463e6804e0b685c2626404f01382323948e3a03180d21d780925e38f3d016db9e6669b826b198ba0fe804e024a5f9011ddca358a126))) (q (q (ReplayFast.packedGroup 4 0x6801600a8cf2833824a283802e779802644881820c4801e001868e1aea09a74981d2310402b003801e062802e00a915a66ba132191856a0f1803900ac00e00280260048baa015927a00b800a007818a1a3881648e881a97c80fe098a11a08b82ee650401728f800e002802600b8a5a0158036004927a77983262de400f1a3802a01d804a736825e76ca50248e820a1fb800e009801628f80560164027004800620b95fd005c02a1a39cde0979db2736923a0128076940820a003803200188a6009818630d8015009c68e00a9db2736923a2299cde097804a01da502082800e00c8a0e007801a001818a00982aa81e99ad00cca0e004868e006818a28689be06595fe7e188f222982a5003ca0e1a3801a0018f9225e98ea09e8d7a00c801e1a3801a001870a81986b218ea1d62268b3e066800e1e5a4e500cc00663a897a1a3801a5b9827100ac68e0068006062803200a80422ea88162068ba6011825200f854e15da50e0058c3629386b61ac86ae875814a226403f010881a20080061a3864600f8642099404700c80422ea80561fb80161ad818d00ac00600a818900dc0123a6927200d829100fc2960104013004802e062868e00f8042087810e01e9dce) (ReplayFast.packedGroup 1 0x2840e0028302007818a00380ee00182fd003c68e0029dce0018fc27958c8e97d802e1719db1002c00a003802e058400b003800a004868e)) (ReplayFast.packedGroup 0 0x870e002830200180220094007))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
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
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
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
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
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
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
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
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h96 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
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
  have good : Claims4 f s25439 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u24 Z1001 24),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u70 Z1979 70),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2829,(zp false [30,54,63] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z184,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z184,Z184⟩,⟨(R u24 (R u22 Z1213 22) 24),(zp true [14,19,26] [] 0 0 (by decide)),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2205,(zp false [6,29,53] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,14,19] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1421,(zp true [19,25,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [11,19,62] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨Z2649,(zp false [20,29,39] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,62] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2043,(zp false [39,53] [46] 0 1 (by decide)),Z2043,Z2043⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1311,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1311,Z1311⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z495,(zp true [7,22,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u93 Z1498 93),(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1775,(zp false [17,24] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨Z2673,(zp false [20,39,57] [] 0 0 (by decide)),Z2673,Z2673⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1148,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨(R u48 Z2069 48),(zp false [3,17,29] [] 0 0 (by decide)),(R u48 Z2069 48),(R u48 Z2069 48)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨Z321,(zp true [55,62] [16] 1 0 (by decide)),Z321,Z321⟩,⟨Z1332,(zp true [14,26,62] [] 0 0 (by decide)),Z1332,Z1332⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u22 Z1537 22),(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z932 u86 86),(zp true [11,37,55] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1843,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1843,Z1843⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [14,37] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1187,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,53,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨Z346,(zp true [7,11,59] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1362,(zp true [14,41,55] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u47 47)⟩,⟨⟨Z606,(zp true [11,14,26] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R u96 Z1604 96),(zp true [35,38,55] [] 0 0 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z981,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z981,Z981⟩,⟨Z1886,(zp false [20,54] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2789,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z2789,Z2789⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u70 Z1987 70),(zp false [29,39] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2833,(zp false [39,51,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z188,(zp true [22,35] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1254,(zp true [14,19,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,35] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1428,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1428,Z1428⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [17,24,39] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨(R Z773 u80 80),(zp true [11,22,41] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,20] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2653,(zp false [20,29,57] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u93 Z1083 93),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,(zp false [53,57] [40] 1 0 (by decide)),Z2048,Z2048⟩,(R u24 (zu 55 0 [51,39,23] (by decide)) 24)⟩,⟨⟨(R u70 Z277 70),(zp true [35,55] [32] 0 1 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1316,(zp true [14,25,37] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2242,(zp false [9,20,24] [] 0 0 (by decide)),Z2242,Z2242⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨Z505,(zp true [7,26,59] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R u93 Z1503 93),(zp true [22,55,62] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1782,(zp false [17,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2677,(zp false [20,51,63] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z1152 24),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2079,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2079,Z2079⟩,bk49.2.2.2.1.1⟩,⟨⟨Z329,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z329,Z329⟩,⟨Z1342,(zp true [14,35,59] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1572,(zp true [25,55,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 18 3 (by decide))⟩,⟨⟨Z941,(zp true [11,38,41] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1856,(zp false [18,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2748,(zp false [24,57,63] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [14,55] [16] 1 0 (by decide)),Z166,Z166⟩,⟨Z1192,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z2175,(zp false [6,17,20] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z351,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z351,Z351⟩,⟨Z1385,(zp true [14,55,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [11,14,41] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u96 Z1608 96),(zp true [41,55,59] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.2.1.2.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z985,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨bk45.1.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2807,(zp false [29,33,53] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1009,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),Z1009,Z1009⟩,⟨Z2002,(zp false [29,53] [40] 1 0 (by decide)),Z2002,Z2002⟩,⟨Z2837,(zp false [51,53,54] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z192,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z192,Z192⟩,⟨(R u93 Z1287 93),(zp true [14,19,62] [] 0 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.1.1⟩,⟨⟨Z472,(zp true [7,14,55] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1437,(zp true [19,55,59] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨(R u48 (R u16 Z2455 16) 48),(zp false [17,24,63] [] 0 0 (by decide)),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u126 126)⟩,⟨⟨(R u16 Z778 16),(zp true [11,22,62] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1731,(zp false [9,17] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨Z2663,(zp false [20,30,51] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u48 Z2054 48),(zp false [3,9,17] [] 0 0 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1320,(zp true [14,25,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [9,20,39] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z509,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z509,Z509⟩,⟨(R u93 Z1510 93),(zp true [25,26,55] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z883,(zp true [11,26,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [20,54,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,19] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 Z1156 24),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2088,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z333,(zp true [7,11,22] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1352,(zp true [14,37,55] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z565,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1592,(zp true [25,59,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 21 5 (by decide))⟩,⟨⟨Z960,(zp true [11,38,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1875,(zp false [20,29] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R u22 Z2754 22),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z174,Z174⟩,⟨(R Z1196 u88 88),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2196,(zp false [6,17,54] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1408 u92 92),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2328 109),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1612 93),(zp true [41,59,62] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 30 0 (by decide))⟩,⟨⟨(R u24 Z990 24),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2818,(zp false [29,39,57] [] 0 0 (by decide)),Z2818,Z2818⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1031,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R Z2020 u47 47),(zp false [30,39] [46] 0 1 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u24 Z2844 24),(zp false [53,57,63] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [25,59] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1307,(zp true [14,22,38] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z480,(zp true [7,19,25] [] 0 0 (by decide)),Z480,Z480⟩,⟨(R u93 Z1494 93),(zp true [19,59,62] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [11,25,38] [] 0 0 (by decide)),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1756,(zp false [9,63] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2669,(zp false [20,33,39] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u48 Z2063 48),(zp false [3,17,18] [] 0 0 (by decide)),(R u48 Z2063 48),(R u48 Z2063 48)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨Z308,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z308,Z308⟩,⟨Z1324,(zp true [14,26,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,55,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1516 93),(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2521 113),(zp false [17,33,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z924,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z924,Z924⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,25] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1164,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R Z2099 u112 112),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨Z340,(zp true [7,11,37] [] 0 0 (by decide)),Z340,Z340⟩,⟨(R Z1356 u92 92),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z579,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨(R u96 (R u93 Z1600 93) 96),(zp true [26,59,62] [] 0 0 (by decide)),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 23 4 (by decide))⟩,⟨⟨Z970,(zp true [11,41,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1880,(zp false [20,39] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [19,26] [16] 1 0 (by decide)),Z178,Z178⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2201,(zp false [6,20,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1412,(zp true [19,22,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(zp false [17,20,39] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨(R u16 Z683 16),(zp true [11,19,35] [] 0 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1617,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨Z2628,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u24 Z995 24),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1955,(zp false [24,63] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2822,(zp false [30,39,54] [] 0 0 (by decide)),Z2822,Z2822⟩,(zp true [7,26] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u24 Z1002 24),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u70 Z1982 70),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2830,(zp false [33,54,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z185,(zp true [19,62] [16] 1 0 (by decide)),Z185,Z185⟩,⟨(R u24 (R u22 Z1214 22) 24),(zp true [14,19,35] [] 0 0 (by decide)),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2206,(zp false [6,29,54] [] 0 0 (by decide)),Z2206,Z2206⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,22] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1422,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk45.2.1.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u48 (zu 63 0 [61,59,47] (by decide)) 48)⟩,⟨⟨(R Z750 u47 47),(zp true [11,22,25] [] 0 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),(zp false [3,29] [40] 1 0 (by decide)),(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,⟨Z2650,(zp false [20,29,51] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,62] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1042,Z1042⟩,⟨Z2044,(zp false [39,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,(R u24 (zu 55 0 [53,51,23] (by decide)) 24)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [26,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1312,(zp true [14,22,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z499,(zp true [7,25,37] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R u93 Z1499 93),(zp true [22,35,38] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,25,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1779,(zp false [17,24] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2674,(zp false [20,39,63] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u24 Z1149 24),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2072,(zp false [3,17,51] [] 0 0 (by decide)),Z2072,Z2072⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z323,(zp true [55,62] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1333,(zp true [14,35,38] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1538,(zp true [25,41,55] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z933,(zp true [11,37,59] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1849,(zp false [18,29] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [14,38] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1188,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,9,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z347,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z347,Z347⟩,⟨Z1365,(zp true [14,41,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk109.2.1.1.1.2,(zp false [17,18,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u47 47)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u96 Z1605 96),(zp true [35,55,59] [] 0 0 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk49.2.1.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z982,(zp true [11,59,62] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1887,(zp false [20,54] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2795,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u24 Z1006 24),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u70 Z1988 70),(zp false [29,39] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2834,(zp false [39,53,54] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z189,(zp true [22,37] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1278,(zp true [14,19,55] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [6,53,57] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z455,(zp true [7,14,37] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1429,(zp true [19,37,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,24,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u96 (zu 63 1 [62,59,31] (by decide)) 96)⟩,⟨⟨(R Z774 u80 80),(zp true [11,22,55] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2654,(zp false [20,29,63] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u93 Z1088 93),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2049,(zp false [53,57] [46] 0 1 (by decide)),Z2049,Z2049⟩,(R u24 (zu 55 0 [63,39,23] (by decide)) 24)⟩,⟨⟨(R u70 Z286 70),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1317,(zp true [14,25,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [7,26,62] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1504 93),(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk113.1.1.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1784,(zp false [17,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨Z2678,(zp false [20,53,57] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u24 Z1153 24),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2081,(zp false [3,18,51] [] 0 0 (by decide)),Z2081,Z2081⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z330,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z330,Z330⟩,⟨Z1343,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1343,Z1343⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1589,(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨bk113.1.2.2.1.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z957,(zp true [11,38,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1866,(zp false [18,57] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u22 Z2749 22),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [14,55] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1193,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2176,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2176,Z2176⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z352,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z352,Z352⟩,⟨Z1397,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,14,55] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1609 93),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 27 2 (by decide))⟩,⟨⟨Z986,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨bk109.1.1.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2810,(zp false [29,39,51] [] 0 0 (by decide)),Z2810,Z2810⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,41] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1018,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z2006,(zp false [29,53] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2838,(zp false [51,53,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z193,(zp true [22,62] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R u93 Z1292 93),(zp true [14,22,25] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z474,(zp true [7,14,59] [] 0 0 (by decide)),Z474,Z474⟩,⟨(R Z1438 u32 32),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [11,25,26] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1742,(zp false [9,20] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨Z2664,(zp false [20,30,53] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u48 Z2057 48),(zp false [3,9,20] [] 0 0 (by decide)),(R u48 Z2057 48),(R u48 Z2057 48)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),(zp true [37,62] [32] 0 1 (by decide)),(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨Z1321,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z1321,Z1321⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(zp false [9,20,51] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [7,37,55] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1513 93),(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u22 Z894 22),(zp true [11,35,38] [] 0 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,22] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 Z1157 24),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2091,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2091,Z2091⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z334,(zp true [7,11,25] [] 0 0 (by decide)),Z334,Z334⟩,⟨Z1353,(zp true [14,37,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk45.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z566 16),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1593 u29 29) u32 32),(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨Z967,(zp true [11,41,55] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1876,(zp false [20,29] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2763,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z2763,Z2763⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z175,Z175⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(zp false [6,18,29] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u24 Z363 24),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1409 u92 92),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,(zp false [17,20,29] [] 0 0 (by decide)),Z2329,Z2329⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [11,19,22] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1613 93),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 30 2 (by decide))⟩,⟨⟨Z991,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨bk109.1.2.1.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2819,(zp false [29,51,53] [] 0 0 (by decide)),Z2819,Z2819⟩,(zp true [7,14] [32] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2021 u47 47),(zp false [33,53] [40] 1 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2846,(zp false [54,57,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1308,(zp true [14,22,41] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk107.1.2.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z485,(zp true [7,19,26] [] 0 0 (by decide)),Z485,Z485⟩,⟨(R u93 Z1495 93),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(zp true [11,25,41] [] 0 0 (by decide)),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1768,(zp false [17,18] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨Z2670,(zp false [20,33,51] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u48 Z2064 48),(zp false [3,17,20] [] 0 0 (by decide)),(R u48 Z2064 48),(R u48 Z2064 48)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z309,(zp true [55,59] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1325,(zp true [14,26,55] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1517 93),(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2522,(zp false [17,33,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 17 0 (by decide))⟩,⟨⟨Z929,(zp true [11,35,62] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1833,(zp false [17,63] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.2.1.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1167,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨(R Z2100 u112 112),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z341,(zp true [7,11,38] [] 0 0 (by decide)),Z341,Z341⟩,⟨(R Z1359 u92 92),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.2.1.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨Z971,(zp true [11,55,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1882,(zp false [20,39] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨Z179,(zp true [19,35] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2202,(zp false [6,20,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1415,(zp true [19,22,55] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u48 bk45.2.1.2.2.2.2 48),(zp false [17,20,51] [] 0 0 (by decide)),(R u48 bk45.2.1.2.2.2.2 48),(R u48 bk45.2.1.2.2.2.2 48)⟩,(R u48 (zu 63 0 [62,61,47] (by decide)) 48)⟩,⟨⟨(R Z696 u6 6),(zp true [11,19,55] [] 0 0 (by decide)),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u96 Z1655 96),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2645,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2645,Z2645⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u24 Z996 24),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1967 u6 6),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,(zp false [30,53,57] [] 0 0 (by decide)),Z2823,Z2823⟩,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,25] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R u70 Z1984 70),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2831,(zp false [39,51,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z186,(zp true [22,26] [16] 1 0 (by decide)),Z186,Z186⟩,⟨(R u24 (R u22 Z1217 22) 24),(zp true [14,19,37] [] 0 0 (by decide)),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1423,(zp true [19,25,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R u48 (zu 63 0 [61,55,47] (by decide)) 48)⟩,⟨⟨Z761,(zp true [11,22,26] [] 0 0 (by decide)),Z761,Z761⟩,⟨(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(zp false [3,51] [46] 0 1 (by decide)),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96)⟩,⟨Z2651,(zp false [20,29,53] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z35,Z35⟩,⟨(R Z1068 u29 29),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2046,(zp false [53,54] [40] 1 0 (by decide)),Z2046,Z2046⟩,(R u24 (zu 55 0 [53,39,23] (by decide)) 24)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1314,(zp true [14,25,26] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z500,(zp true [7,25,59] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u93 Z1500 93),(zp true [22,38,62] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,26,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1780,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1780,Z1780⟩,⟨Z2675,(zp false [20,51,53] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u24 Z1150 24),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2076,(zp false [3,17,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z324,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z324,Z324⟩,⟨Z1338,(zp true [14,35,41] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.2.1.1.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u22 Z1539 22),(zp true [25,41,59] [] 0 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1850,(zp false [18,51] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2731,(zp false [24,53,57] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [14,41] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1190,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1190,Z1190⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z349,(zp true [7,11,62] [] 0 0 (by decide)),Z349,Z349⟩,⟨Z1371,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u47 47)⟩,⟨⟨(R Z613 u80 80),(zp true [11,14,37] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1606 96),(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 26 5 (by decide))⟩,⟨⟨Z983,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z983,Z983⟩,⟨Z1888,(zp false [20,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2796,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u24 Z1007 24),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u70 Z1989 70),(zp false [29,51] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2835,(zp false [39,53,57] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z190,(zp true [22,55] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R u93 Z1281 93),(zp true [14,19,59] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z459,(zp true [7,14,38] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1433,(zp true [19,38,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,24,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R u96 (zu 63 1 [62,55,31] (by decide)) 96)⟩,⟨⟨(R Z775 u80 80),(zp true [11,22,59] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2659,(zp false [20,30,33] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1091 u86 86),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2050,(zp false [54,63] [46] 0 1 (by decide)),Z2050,Z2050⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),(zp true [37,38] [32] 0 1 (by decide)),(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1318,(zp true [14,25,41] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,35,37] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1505 93),(zp true [22,59,62] [] 0 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk113.1.2.1.1.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 9 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,26,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,33] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2679,(zp false [20,53,63] [] 0 0 (by decide)),Z2679,Z2679⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u24 Z1154 24),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2082,(zp false [3,18,53] [] 0 0 (by decide)),Z2082,Z2082⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z331,(zp true [7,11,14] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1350,(zp true [14,35,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1590,(zp true [25,55,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z958,(zp true [11,38,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1869,(zp false [20,24] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u22 Z2750 22),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [14,59] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1194,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z1194,Z1194⟩,⟨Z2177,(zp false [6,17,30] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z353,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1401,(zp true [14,55,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1610 93),(zp true [41,55,62] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.2.1.2.1.1,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 27 3 (by decide))⟩,⟨⟨Z988,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨bk109.1.1.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2815,(zp false [29,39,53] [] 0 0 (by decide)),Z2815,Z2815⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1019,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨(R Z2017 u47 47),(zp false [29,54] [40] 1 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2839,(zp false [51,53,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z194,(zp true [25,26] [16] 1 0 (by decide)),Z194,Z194⟩,⟨(R u93 Z1293 93),(zp true [14,22,26] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z475,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z475,Z475⟩,⟨(R Z1439 u32 32),(zp true [19,55,62] [] 0 0 (by decide)),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(zp true [11,25,35] [] 0 0 (by decide)),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1754,(zp false [9,29] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨Z2665,(zp false [20,30,54] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1100 22),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u48 Z2058 48),(zp false [3,9,29] [] 0 0 (by decide)),(R u48 Z2058 48),(R u48 Z2058 48)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),(zp true [41,55] [32] 0 1 (by decide)),(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1322,(zp true [14,25,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(zp false [9,20,53] [] 0 0 (by decide)),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [7,41,59] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1514 93),(zp true [25,35,37] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z907,(zp true [11,35,55] [] 0 0 (by decide)),Z907,Z907⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 Z1158 24),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2094,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2094,Z2094⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z335,(zp true [7,11,26] [] 0 0 (by decide)),Z335,Z335⟩,⟨(R Z1354 u92 92),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1596 u29 29) u32 32),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1596 u29 29) u32 32),(R (R Z1596 u29 29) u32 32)⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z968,(zp true [11,41,59] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1877,(zp false [20,30] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨Z2772,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2772,Z2772⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,62] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R Z1198 u88 88),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(zp false [6,20,29] [] 0 0 (by decide)),Z2199,Z2199⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1410 u92 92),(zp true [19,22,25] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(zp false [17,20,30] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [11,19,25] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1614 93),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 30 4 (by decide))⟩,⟨⟨Z992,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1939,(zp false [24,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2820,(zp false [29,53,57] [] 0 0 (by decide)),Z2820,Z2820⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2032,(zp false [33,63] [40] 1 0 (by decide)),Z2032,Z2032⟩,(R u24 (zu 55 0 [54,51,23] (by decide)) 24)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [26,37] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1309,(zp true [14,22,55] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z488,(zp true [7,19,35] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R u93 Z1496 93),(zp true [22,25,37] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(zp true [11,25,55] [] 0 0 (by decide)),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1772,(zp false [17,20] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨Z2671,(zp false [20,33,63] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u48 Z2066 48),(zp false [3,17,24] [] 0 0 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z310,(zp true [55,59] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1326,(zp true [14,26,59] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,59,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1518 93),(zp true [25,37,62] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R Z930 u86 86),(zp true [11,37,38] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1837,(zp false [18,20] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1185,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1185,Z1185⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z343,(zp true [7,11,41] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1360,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk109.1.2.2.1.2,(zp false [17,18,24] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z589,(zp true [11,14,22] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R u96 (R u93 Z1602 93) 96),(zp true [35,37,38] [] 0 0 (by decide)),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 25 2 (by decide))⟩,⟨⟨Z979,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z979,Z979⟩,⟨Z1884,(zp false [20,51] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [19,55] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R u24 Z1208 24),(zp true [14,19,22] [] 0 0 (by decide)),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2203,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u70 Z383 70),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1416,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1416,Z1416⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u48 (zu 63 0 [62,59,47] (by decide)) 48)⟩,⟨⟨Z724,(zp true [11,19,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(zp false [3,17] [46] 0 1 (by decide)),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96)⟩,⟨Z2646,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2646,Z2646⟩,(zb 33 3 (by decide))⟩,⟨⟨Z997,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R u70 Z1973 70),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2827,(zp false [30,53,63] [] 0 0 (by decide)),Z2827,Z2827⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1004,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨(R u70 Z1985 70),(zp false [29,33] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2832,(zp false [39,51,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z187,(zp true [22,26] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R (R u24 Z1226 24) u32 32),(zp true [14,19,38] [] 0 0 (by decide)),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨bk43.2.1.1.1.1,(zp false [6,39,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14,26] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1427,(zp true [19,26,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk109.2.1.2.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u48 (zu 63 0 [59,55,47] (by decide)) 48)⟩,⟨⟨(R Z772 u80 80),(zp true [11,22,38] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(zp false [3,53] [40] 1 0 (by decide)),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96)⟩,⟨Z2652,(zp false [20,29,54] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u93 Z1082 93),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(zp false [53,54] [46] 0 1 (by decide)),Z2047,Z2047⟩,(R u24 (zu 55 0 [51,63,23] (by decide)) 24)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1315,(zp true [14,25,35] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u107 Z2241 107),(zp false [9,18,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z501,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z501,Z501⟩,⟨(R u93 Z1501 93),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,26,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1781,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1781,Z1781⟩,⟨Z2676,(zp false [20,51,57] [] 0 0 (by decide)),Z2676,Z2676⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u24 Z1151 24),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2078,(zp false [3,17,63] [] 0 0 (by decide)),Z2078,Z2078⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z328,(zp true [59,62] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1341,(zp true [14,35,55] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z936,(zp true [11,37,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1853,(zp false [18,53] [40] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2734,(zp false [24,53,63] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [14,41] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1191,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2155,(zp false [6,17,18] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z350,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z350,Z350⟩,⟨Z1383,(zp true [14,41,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk109.1.2.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u96 Z1607 96),(zp true [37,38,55] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 27 0 (by decide))⟩,⟨⟨Z984,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1889,(zp false [20,57] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2797,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u24 Z1008 24),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1990,(zp false [29,51] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2836,(zp false [39,53,63] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z191,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z191,Z191⟩,⟨(R u93 Z1286 93),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z471,(zp true [7,14,41] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1434 u32 32),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R u96 (zu 63 1 [59,55,31] (by decide)) 96)⟩,⟨⟨Z776,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2662,(zp false [20,30,39] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u48 Z2051 48),(zp false [57,63] [40] 1 0 (by decide)),(R u48 Z2051 48),(R u48 Z2051 48)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R (R u70 Z296 70) u86 86),(zp true [37,55] [32] 0 1 (by decide)),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1319,(zp true [14,25,55] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk43.2.1.2.1.1,(zp false [9,20,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [7,35,55] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk43.1.1.2.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2680,(zp false [20,54,57] [] 0 0 (by decide)),Z2680,Z2680⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,19] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 Z1155 24),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2085,(zp false [3,18,63] [] 0 0 (by decide)),Z2085,Z2085⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z332,(zp true [7,11,19] [] 0 0 (by decide)),Z332,Z332⟩,⟨Z1351,(zp true [14,37,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z559,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1591,(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 21 1 (by decide))⟩,⟨⟨Z959,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z959,Z959⟩,⟨Z1873,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1873,Z1873⟩,⟨(R u22 Z2752 22),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u22 Z2752 22),(R u22 Z2752 22)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [14,59] [32] 0 1 (by decide)),Z173,Z173⟩,⟨(R Z1195 u88 88),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2178,(zp false [6,17,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1407 u92 92),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1611 93),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.2.1.1.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 27 4 (by decide))⟩,⟨⟨Z989,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨bk109.1.1.2.1.2,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2817,(zp false [29,39,54] [] 0 0 (by decide)),Z2817,Z2817⟩,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,55] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1025,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨(R Z2018 u47 47),(zp false [29,57] [40] 1 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(zp false [53,54,63] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [25,41] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1304,(zp true [14,22,35] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z478,(zp true [7,14,62] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R u93 Z1493 93),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [11,25,37] [] 0 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1755,(zp false [9,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨Z2667,(zp false [20,30,57] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1104 22),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u48 Z2060 48),(zp false [3,9,53] [] 0 0 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z300,(zp true [41,59] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1323,(zp true [14,26,35] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z512,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z512,Z512⟩,⟨(R u93 Z1515 93),(zp true [25,35,59] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk113.1.1.1.1.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z923,(zp true [11,35,59] [] 0 0 (by decide)),Z923,Z923⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1161,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R Z2096 u112 112),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z336,(zp true [7,11,35] [] 0 0 (by decide)),Z336,Z336⟩,⟨(R Z1355 u92 92),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨Z969,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z969,Z969⟩,⟨Z1879,(zp false [20,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [19,25] [16] 1 0 (by decide)),Z177,Z177⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2200,(zp false [6,20,33] [] 0 0 (by decide)),Z2200,Z2200⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R u24 Z372 24),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1411 u92 92),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u48 bk45.2.2.1.1.1 48),(zp false [17,20,33] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [11,19,26] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1616,(zp true [55,59,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2626,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u24 Z994 24),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1943,(zp false [24,57] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2821,(zp false [29,53,63] [] 0 0 (by decide)),Z2821,Z2821⟩,(zp true [7,22] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2038,(zp false [39,53] [40] 1 0 (by decide)),Z2038,Z2038⟩,(R u24 (zu 55 0 [54,39,23] (by decide)) 24)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [26,59] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1310,(zp true [14,22,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z489,(zp true [7,22,26] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u93 Z1497 93),(zp true [22,25,59] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(zp true [11,25,59] [] 0 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1774,(zp false [17,20] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨Z2672,(zp false [20,39,53] [] 0 0 (by decide)),Z2672,Z2672⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u22 (R Z1120 u6 6) 22),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u22 (R Z1120 u6 6) 22),(R u22 (R Z1120 u6 6) 22)⟩,⟨(R u48 Z2067 48),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u48 Z2067 48),(R u48 Z2067 48)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨Z320,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z320,Z320⟩,⟨Z1327,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨bk107.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1519,(zp true [25,38,55] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.1.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z931 u86 86),(zp true [11,37,41] [] 0 0 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1838,(zp false [18,20] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [14,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1186,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,33,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z344,(zp true [7,11,55] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1361,(zp true [14,38,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.2.1.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47)⟩,⟨⟨Z593,(zp true [11,14,25] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u96 Z1603 96),(zp true [35,37,55] [] 0 0 (by decide)),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z980,(zp true [11,55,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1885,(zp false [20,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2787,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [19,59] [16] 1 0 (by decide)),Z181,Z181⟩,⟨(R u24 Z1211 24),(zp true [14,19,25] [] 0 0 (by decide)),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2204,(zp false [6,29,33] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u70 Z392 70),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1417,(zp true [19,22,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R u48 (zu 63 0 [62,55,47] (by decide)) 48)⟩,⟨⟨(R u16 Z729 16),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u96 (R (R Z1673 u88 88) u92 92) 96),(zp false [3,20] [40] 1 0 (by decide)),(R u96 (R (R Z1673 u88 88) u92 92) 96),(R u96 (R (R Z1673 u88 88) u92 92) 96)⟩,⟨Z2648,(zp false [20,29,33] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u24 Z1000 24),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u70 Z1976 70),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2828,(zp false [30,54,57] [] 0 0 (by decide)),Z2828,Z2828⟩,(zp true [11,14] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
