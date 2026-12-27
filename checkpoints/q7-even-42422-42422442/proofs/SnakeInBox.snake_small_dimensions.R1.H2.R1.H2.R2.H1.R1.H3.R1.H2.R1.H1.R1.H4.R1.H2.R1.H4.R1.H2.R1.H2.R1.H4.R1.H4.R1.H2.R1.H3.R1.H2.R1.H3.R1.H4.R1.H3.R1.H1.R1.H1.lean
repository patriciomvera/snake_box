import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s32108 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408183) (lf 101166881374256) (lf 90119)) (node (lf 87421510402190) (lf 918813493921431568) (lf 87421510402190) (lf 87421510402190)) (node (lf 846779546229620890) (lf 837764092583591980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272277) (lf 1098994316682887176) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187370119) (lf 3309929) (lf 8560136017098110894116) (lf 110511187370119)) (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 116553870114862) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876133) (lf 6493992579054663139336) (lf 1876133) (lf 1876133))) (node (node (lf 113809185431687) (lf 92362466721827) (lf 6936804531906789441586) (lf 113809185431687)) (node (lf 26941189365801) (lf 8265096191712208519192) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344237589254090412032012) (lf 1080973869248479284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 6936768482219049484300) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 1008916280780783688) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 7600959365160463040542) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 8265096210403906191418) (lf 123709085556937) (lf 123709085556937)) (node (lf 8120967233) (lf 114359142055956) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 127555697705016) (lf 2483101701)) (node (lf 125355869667493) (lf 7822239221555506102288) (lf 125355869667493) (lf 125355869667493)) (node (lf 35738356244535) (lf 94566053478444) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 14161412144) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793767399558) (lf 3473785) (lf 6936804525309719674918) (lf 7379454317793767399558)) (node (lf 32438747504683) (lf 927825091356901400) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 927847081589604398) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8560136001704948105224) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 94566053412899) (lf 9002857885863061717048) (lf 44533509398543)) (node (lf 62126769446929) (lf 7600833264370896437278) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 7084387493895012302902) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161873) (lf 9002857861673805905932) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330428896601853558792) (lf 6346364587667236257808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642841239) (lf 8855446048566051340318) (lf 105015642841239) (lf 105015642841239)) (node (lf 942163) (lf 918839885153534016) (lf 942163) (lf 942163)) (node (lf 3244301) (lf 9002776801278559600660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 6789149506826970382372) (lf 13221666949)) (node (lf 126456052375686) (lf 864770301345923088) (lf 126456052375686) (lf 126456052375686)) (node (lf 12819325111) (lf 837764096744439852) (lf 12819325111) (lf 12819325111)) (node (lf 15101264080) (lf 950373881590972452) (lf 15101264080) (lf 15101264080))) (node (node (lf 1155085) (lf 954870333050617872) (lf 6936777505910978658346) (lf 1155085)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 1008922871206674478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 9002677717688710758412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697043081) (lf 109955995164724) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564863656) (lf 837756396002246686) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071971074416623758) (lf 918834387595395126) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 130851414065166) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667656) (lf 711647909451644944) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339638497305) (lf 1080956277062221864) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098997070630109332) (lf 8265069196502723313736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522841) (lf 9002857866071852417044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 9002803831672416895012) (lf 13355835527)) (node (lf 57728185999397) (lf 954842293893496848) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304816) (lf 7822347323339725979692) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 7674476113383164837896) (lf 1925315) (lf 1925315))) (node (node (lf 13758505101) (lf 1080971123154092056) (lf 8560172049193664806954) (lf 13758505101)) (node (lf 11611185293) (lf 7822284261949826400280) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 927843783054671924) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 6936714439023520940044) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 900827140340645946) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 819742001653530654) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192781) (lf 864793391090106426) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 6936804512115580141582) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845205) (lf 8264898028930557345808) (lf 12684845205) (lf 12684845205)) (node (lf 105565532782744) (lf 7822257249148155150376) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728663) (lf 8855392031758801862734) (lf 1728663) (lf 1728663)) (node (lf 3309863) (lf 101166210285606) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 114361021104176) (lf 1204357)) (node (lf 855771350710796430) (lf 79172890640400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504365) (lf 927836086473179180) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272217) (lf 950356287794053132) (lf 15101272217) (lf 15101272217))) (node (node (lf 110510650499205) (lf 3375473) (lf 8560226089090658467876) (lf 110510650499205)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 837769590141796398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 6936723444023752441864) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 900827139132686376) (lf 9002839868166017318962) (lf 711647915559436422)) (node (lf 35737416622121) (lf 1008889887468552216) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249052440094493409292) (lf 1008918473160097844) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13503516619794991923246) (lf 9002803818478277361676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691175943) (lf 1080976073842098252) (lf 3691175943) (lf 3691175943)) (node (lf 31339772796967) (lf 900806794946347038) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 1008908579166224442) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 6567779561946705330196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 127555966140476) (lf 4630618117)) (node (lf 1368103) (lf 7379535378184181071888) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 7527091331768779194412) (lf 35738356211743) (lf 35738356211743)) (node (lf 14094516378) (lf 12751462462) (lf 14094516378) (lf 14094516378))) (node (node (lf 2885804043) (lf 3219847) (lf 7674692302657953431590) (lf 2885804043)) (node (lf 90068884532267569981440010) (lf 819738698689445912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 105561169854510) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 5460875833932270125068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 44533509398537) (lf 107214866432046) (lf 8560226100085774745656) (lf 44533509398537)) (node (lf 91882494649641645491159056) (lf 774706005379743774) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100949364644900102929432590) (lf 837769594302578742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194345) (lf 6493920524759159963662) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573028832560988168) (lf 6862873421732043227152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 6715389554328785485864) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 927847084408291392) (lf 1990867) (lf 1990867)) (node (lf 3457297) (lf 9002803822876323872788) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 22542605918217) (lf 8855337954478412857360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 950362887279837232) (lf 843877) (lf 843877))) (node (node (lf 9887652990688889487364) (lf 878288798956634136) (lf 6936804527508742930474) (lf 9887652990688889487364)) (node (lf 33538393350157) (lf 819738703118647320) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035271) (lf 131949449314350) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 101164465455116) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936828446616682632) (lf 123151745187875) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8855301943827363070096) (lf 927828389891833886) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750412365) (lf 8265096208204882935862) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528305913909) (lf 7010510423617259749390) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080595979) (lf 7526983229984559317008) (lf 2080595979) (lf 2080595979)) (node (lf 66524816023593) (lf 864783491727261736) (lf 66524816023593) (lf 66524816023593)) (node (lf 974937) (lf 954873080219074632) (lf 974937) (lf 974937)) (node (lf 3473695) (lf 93469494558756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3391835) (lf 7674647265562168016932) (lf 1122313)) (node (lf 57728185999369) (lf 6346391613663047041048) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8559928836122088685576) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758734477) (lf 107212987285534) (lf 8560090987698906873904) (lf 13758734477)) (node (lf 61026184060971) (lf 7527172385566955733016) (lf 61026184060971) (lf 61026184060971)) (node (lf 7181279307) (lf 102262634922036) (lf 7181279307) (lf 7181279307)) (node (lf 1925325) (lf 6936723446222775697420) (lf 1925325) (lf 1925325))) (node (node (lf 46732801155093) (lf 1008913531397734458) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 7822257243650597011486) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 8265042167208377647162) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121032761) (lf 7231970431693979353102) (lf 8121032761) (lf 8121032761))) (node (node (lf 12617728148) (lf 6862963493724590800912) (lf 12617728148) (lf 12617728148)) (node (lf 33539064422427) (lf 8265006128515753967656) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108004269683425430) (lf 1080977168320561230) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326251) (lf 130853024677926) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 101167015591986) (lf 1597575)) (node (lf 417827) (lf 900799095143563280) (lf 417827) (lf 417827)) (node (lf 12685107373) (lf 94566053429292) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 950356287928270862) (lf 761931) (lf 761931))) (node (node (lf 92919001391241) (lf 3506545) (lf 6936741474914936373286) (lf 92919001391241)) (node (lf 128105521160329) (lf 7527046284777389129752) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 1080963973643681838) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 6936741458422261956616) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764486) (lf 878301994438541356) (lf 9002866889763781591090) (lf 927828394321764486)) (node (lf 62126769446959) (lf 8855193846986918133790) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 1080977167783411764) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 6936804511016068513804) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 113262784872526) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 8855355976573503766558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178546321) (lf 7822320312737077985344) (lf 132505178546321) (lf 132505178546321)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 127556100358206) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8855274904083629555728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 8855256905078282829868) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 14161674320) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 878288798419763216) (lf 6567833617236861780010) (lf 11476770955)) (node (lf 128654404575370) (lf 918817891967991832) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535120453641) (lf 1080973869248479278) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 6789041407241773760524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605734408) (lf 116561319460910) (lf 8781532987974186729532) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 864777994169073694) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405666967751) (lf 864791192066850870) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 96766553096206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462601) (lf 7600743184681767469072) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 7527046293573482151976) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 8855446067257749012544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178773) (lf 7231925398996240449556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 7674611236765148987428) (lf 4764852231)) (node (lf 57727649128487) (lf 8855355968876922372112) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362543153) (lf 7600959372857044434988) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1098994319904112696) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483268) (lf 878301993096364056) (lf 9002839863767970807850) (lf 9887797121270329483268)) (node (lf 11611234469) (lf 7600896311467144855576) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 918834384642424884) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 114358605185036) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 936845489248239752) (lf 13087211572) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102266796662930) (lf 86869472083998) (lf 102266796662930) (lf 102266796662930)) (node (lf 62127843434569) (lf 1008906380142968886) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443547861) (lf 8560054940210190172174) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 8855148803294062952464) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 954855485616848936) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 8265069198701746569292) (lf 974871) (lf 974871)) (node (lf 3195173) (lf 103365099356196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 7010591500505180471332) (lf 40134926016521)) (node (lf 128104447402149) (lf 7526983234382605828120) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 1008900882584829996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517))) (node (node (lf 43431850270727) (lf 878307491057238046) (lf 8560118009296671146032) (lf 43431850270727)) (node (lf 25841409253391) (lf 900803496411463704) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 954868679756480564) (lf 13893214411) (lf 13893214411)) (node (lf 16175112365) (lf 6936741460621285212172) (lf 16175112365) (lf 16175112365))) (node (node (lf 117108257235091) (lf 918841539252813888) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286613) (lf 7379562407478526738462) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573325) (lf 7822338323837052616762) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577847487) (lf 8781505941087655018510) (lf 16577847487) (lf 16577847487))) (node (node (lf 1302559) (lf 7822194185559232315408) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 7600959370658021179432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 1080987063925211232) (lf 8120901717) (lf 8120901717)) (node (lf 3506479) (lf 103365502009386) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 873778601320824964) (lf 3473729) (lf 103366441533496) (lf 873778601320824964)) (node (lf 88255274414891845003001860) (lf 1008885487811067920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 900814488306352172) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 14161330214) (lf 679963) (lf 679963))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6936768496512700645414) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 8855211858086892765208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893181639) (lf 1080966172666970158) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 6936804508817045258248) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 1008900880973791267) (lf 7010609525898806263864) (lf 26939175854093)) (node (lf 62126769446957) (lf 6862963501421172195358) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432077) (lf 116556286296116) (lf 14027432077) (lf 14027432077)) (node (lf 7584211049) (lf 7231970430594467725324) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282224791) (lf 1080987068958376032) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 8855364983772758523934) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 7600977398250670227520) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293449) (lf 6567806583544469602324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 130857453863016) (lf 10000375941)) (node (lf 100066833784966) (lf 7600923328666862616592) (lf 100066833784966) (lf 100066833784966)) (node (lf 12953575611) (lf 7600896322462261133356) (lf 12953575611) (lf 12953575611)) (node (lf 6510321753) (lf 950356289404665892) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 7674638261661448142890) (lf 13624270987)) (node (lf 26941055131685) (lf 1080947480969248792) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 112158239719470) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 6051198665889813790732) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 97316511015049) (lf 107214597963828) (lf 8560226106682844512324) (lf 97316511015049)) (node (lf 132504104607913) (lf 1008893184392413214) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532684431) (lf 900819989085880374) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789224625) (lf 104463134605326) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 828746454143238280) (lf 684626316250775568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136281) (lf 774711502937882664) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704738771093) (lf 7822338331533634011208) (lf 134704738771093) (lf 134704738771093)) (node (lf 3408153) (lf 7674674278363839266836) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 6789194542823244169252) (lf 11208302727)) (node (lf 31339370061861) (lf 8855364976076177129488) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691389105) (lf 900814491527741484) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351))) (node (node (lf 9731940485) (lf 900803493190197272) (lf 8560136020396645777450) (lf 9731940485)) (node (lf 103915728511117) (lf 837753101628162072) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769540) (lf 100063611633716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958123) (lf 6272631652368769122316) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322962) (lf 7527091324072197799966) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62127843434513) (lf 7600923351756606799930) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023667) (lf 7674638246268285353998) (lf 2023667) (lf 2023667))) (node (node (lf 12550660251) (lf 756683905725431824) (lf 12550660251) (lf 12550660251)) (node (lf 105565532897448) (lf 7379517376979811090472) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023641) (lf 954875279242330188) (lf 2023641) (lf 2023641)) (node (lf 3326245) (lf 127554355527716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 8781478931584518651940) (lf 84122371432583)) (node (lf 101716168335497) (lf 711652312061558808) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 105557411659822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 1008913529518686238) (lf 8560136023695180660784) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 918817894920978456) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8634004080183119200394) (lf 918844280247222324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876173) (lf 8560054939110678544396) (lf 1876173) (lf 1876173))) (node (node (lf 117108257235077) (lf 1080971125838446656) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 8265006123018195828766) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858284177) (lf 7822347331036307374138) (lf 114912858284177) (lf 114912858284177)) (node (lf 16510730430) (lf 96766955749396) (lf 16510730430) (lf 16510730430))) (node (node (lf 10551960982613777367054) (lf 79168327237648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 1008898683561574440) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 9127583752) (lf 6510288921) (lf 6510288921)) (node (lf 3244337) (lf 127554758180906) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 103365904662576) (lf 77978150488493595035746308)) (node (lf 104464276209814) (lf 954842291477266448) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548349) (lf 864785690750468140) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 14161117196) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261111943) (lf 3342697) (lf 8781496945983028166692) (lf 110512261111943)) (node (lf 128104984289445) (lf 756688308335345688) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 123151745187886) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 6936714436824497684488) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 92363473453096) (lf 7231952437086679138354) (lf 113810124972175)) (node (lf 35737416622125) (lf 8855392002071987912728) (lf 35737416622125) (lf 35737416622125)) (node (lf 12248998395249496195084) (lf 109959216431156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856700463) (lf 7231916387398939181068) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691192343) (lf 1080973874818842696) (lf 3691192343) (lf 3691192343)) (node (lf 93091568025198314593337380) (lf 7822320294045380313118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 8855392020763685584954) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584096321) (lf 134150351650836) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 134152767569976) (lf 4630585349)) (node (lf 1026915284316102788) (lf 8855256889685120040976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738356244527) (lf 6863008545114027376684) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 11811938352) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399556) (lf 3506553) (lf 7674674288259443916838) (lf 7379454317793767399556)) (node (lf 32438747488267) (lf 1008889885857529880) (lf 32438747488267) (lf 32438747488267)) (node (lf 15503777927) (lf 954868679756480558) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 8781496930589865377800) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 94566053601324) (lf 7674728341350577111096) (lf 26939175837705)) (node (lf 91880723694654925561987088) (lf 7822194193255813709854) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929465414) (lf 7822257256844736544822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161841) (lf 7674728317161321299980) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330573011789929414664) (lf 684626311284719632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 1008893186003435550) (lf 105015642742935) (lf 105015642742935)) (node (lf 679955) (lf 7822347334334842257472) (lf 679955) (lf 679955)) (node (lf 3375377) (lf 6567833605142233874452) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 6936723459416915230756) (lf 13221798021)) (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 7379562415175108132908) (lf 12819325087) (lf 12819325087)) (node (lf 1843416) (lf 1098994318561935396) (lf 1843416) (lf 1843416))) (node (node (lf 42332338626571) (lf 1008913528579162128) (lf 7010564482205951082538) (lf 42332338626571)) (node (lf 33538124898317) (lf 7822239225953552613400) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485861384) (lf 116556286296110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 90169349013516) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114910844559501) (lf 112163272884276) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080961228892078224) (lf 864777994169122846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1071970524325265550) (lf 7822347328837284118582) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 134149948997646) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 6715326490739862650896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 66524279119913) (lf 92367030173736) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098995421161226388) (lf 8855365006862502707272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3359007) (lf 9002866873271107174420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 6789203550022498926628) (lf 11208417415)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115490054320) (lf 8265069181109560524844) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990851) (lf 78074452492296) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 107212585238552) (lf 8560226092389193351210) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 954865381221548084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 7674584201973245181964) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 918841538850160698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 7084387480700872769566) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 7527172404258653405242) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147497) (lf 7674674275065304383502) (lf 8121147497) (lf 8121147497))) (node (node (lf 12684845197) (lf 8855193839290336739344) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 8264979106917989695528) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 954876378753957966) (lf 2023623) (lf 2023623)) (node (lf 3326247) (lf 103365233573926) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 127555160834096) (lf 1597573)) (node (lf 303139) (lf 819734300642934800) (lf 303139) (lf 303139)) (node (lf 35738221977645) (lf 954857684640055340) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564270233) (lf 950357387305697292) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001325701) (lf 3408241) (lf 9002947946860493013028) (lf 92919001325701)) (node (lf 101716705222793) (lf 6862963498122637312024) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 864791188308672558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600770206283894702214) (lf 1008913530189774888) (lf 7674692309255023198258) (lf 7600770206283894702214)) (node (lf 26941189333009) (lf 1080947481506611224) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027432139) (lf 1080976068271767604) (lf 14027432139) (lf 14027432139)) (node (lf 16175194347) (lf 6789203536828359393292) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893331) (lf 112163273244748) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 7600977379558972555294) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579089) (lf 1080966173204283450) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 6789140490831622602772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 130854501072956) (lf 2483200005)) (node (lf 30239724216359) (lf 7527109330774125920272) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 7600878308063751618604) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 13154017348) (lf 6510321749) (lf 6510321749))) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 8560136018197622521894) (lf 80396297311661228071944203)) (node (lf 102815948431499) (lf 837753097467363352) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 918844280247222318) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 78074720927756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389073414974177288) (lf 107215269134382) (lf 8781695115361749106744) (lf 10035389073414974177288)) (node (lf 91882494649641645356941328) (lf 86864908632094) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100949364644899552838074382) (lf 7527136373262611120182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194321) (lf 90169483231246) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330573028832560971784) (lf 7084234350616960499728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558581) (lf 6862963506918730334248) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728659) (lf 8265096213702441074752) (lf 1728659) (lf 1728659)) (node (lf 3490065) (lf 6789203541226405904404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 6789167521225479897124) (lf 2617319431)) (node (lf 57727112241189) (lf 7600977371862391160848) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 8265006130714777223212) (lf 4362592317) (lf 4362592317)) (node (lf 942183) (lf 828760193541537842) (lf 942183) (lf 942183))) (node (node (lf 9887797105876965343236) (lf 878296495538143256) (lf 7010591503803715354666) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 7084387477402337886232) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013061) (lf 837769590141796404) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461608) (lf 103363488743436) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7674638247921714299016) (lf 123151745310772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 954849988058710046) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 8855392018564662329398) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316468) (lf 8781397854696597929998) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3959676955) (lf 7600770206279531741200) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023577) (lf 900812289283096616) (lf 66524816023577) (lf 66524816023577)) (node (lf 729111) (lf 8855446071655795523656) (lf 729111) (lf 729111)) (node (lf 3490079) (lf 96768029491236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 8781451909986754379812) (lf 13745036271621)) (node (lf 97318121824421) (lf 711652307498156056) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 107212987334686) (lf 9002812845468741419056) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996939) (lf 900825483422728244) (lf 5167996939) (lf 5167996939)) (node (lf 1925293) (lf 6494019602851450667020) (lf 1925293) (lf 1925293))) (node (node (lf 46732801122309) (lf 1080971125435793466) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987412517) (lf 8264979101420431556638) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 8855337977568157040698) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643491687329514818043960) (lf 7674692289463813898254) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12617728140) (lf 7084324422609508073488) (lf 12617728140) (lf 12617728140)) (node (lf 67624059232299) (lf 8855301938875533361192) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 3359023) (lf 96768432144426) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 103366038880306) (lf 1204363)) (node (lf 29140078370853) (lf 918813493921480720) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107373) (lf 819749693805723692) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 950362884998135822) (lf 761883) (lf 761883))) (node (node (lf 110511187435657) (lf 3277173) (lf 7010528451209908797478) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 7600833261072361553944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302198343) (lf 100063611633710) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394254614662) (lf 878304193461829676) (lf 8560172053591711318066) (lf 927828394254614662)) (node (lf 62125695688721) (lf 774706000413687838) (lf 62125695688721) (lf 62125695688721)) (node (lf 13758980237) (lf 113257751363636) (lf 13758980237) (lf 13758980237)) (node (lf 16040911055) (lf 7674674273965792755724) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 918821193455861790) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353681) (lf 8265042170506912530496) (lf 132506252353681) (lf 132506252353681)) (node (lf 3547567) (lf 9002749779680795328532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 130854635290686) (lf 10000343173)) (node (lf 100616656707719) (lf 837748703581650960) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638307647519) (lf 819749698234925100) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 15570985064) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 107212047761424) (lf 6789194546121779052586) (lf 13624254603)) (node (lf 1053944578930204810) (lf 927825091356950552) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729259986953) (lf 954875276826345518) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 6936615359831718608908) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79724190736521) (lf 123158389325870) (lf 8560226102284798001212) (lf 79724190736521)) (node (lf 132504104607917) (lf 900806791724908574) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967695) (lf 7822320307239519846454) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175145169) (lf 97866064740366) (lf 16175145169) (lf 16175145169))) (node (node (lf 101715094446217) (lf 7822104113566684741648) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023607) (lf 7822194198753371848744) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 1008911877701107776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195157) (lf 7674647256766074994708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 8560054952304818077732) (lf 4765048839)) (node (lf 31338833174537) (lf 918813496874467344) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 7822320301741961707564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 950373883201585212) (lf 1925349) (lf 1925349))) (node (node (lf 9731940491) (lf 878304192119652376) (lf 7010609518202224869418) (lf 9731940491)) (node (lf 11611234445) (lf 7822257240352062128152) (lf 11611234445) (lf 11611234445)) (node (lf 128107668971721) (lf 954863182198259764) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992018976014504) (lf 127552744914956) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1204243) (lf 878304194132918326) (lf 1204243) (lf 1204243)) (node (lf 133053390700723) (lf 6863008537417445982238) (lf 133053390700723) (lf 133053390700723)) (node (lf 44535523123217) (lf 1080963974181027894) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706416615636) (lf 8781415869095107444750) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1532059) (lf 711647914015047696) (lf 1532059) (lf 1532059)) (node (lf 101717107875993) (lf 1008898681950601256) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038938879508502) (lf 8855365009061525962828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3227941) (lf 104464611000356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 7231952429390097743908) (lf 40134926082057)) (node (lf 101716705222823) (lf 7600770210677578252312) (lf 101716705222823) (lf 101716705222823)) (node (lf 55531042086981) (lf 1080958476622889004) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 103363220307976) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 900827138461597726) (lf 9002839867066505691184) (lf 25840603766799)) (node (lf 61026049810471) (lf 7600977376260437671960) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1008911876090232884) (lf 13758980235) (lf 13758980235)) (node (lf 1974477) (lf 7010528436916257636364) (lf 1974477) (lf 1974477))) (node (node (lf 14295408787) (lf 927848738507571264) (lf 14295408787) (lf 14295408787)) (node (lf 64325524332597) (lf 7527136360068471586846) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858316945) (lf 8265060181606887161914) (lf 114912858316945) (lf 114912858316945)) (node (lf 2015470) (lf 8560172033800502018062) (lf 2015470) (lf 2015470))) (node (node (lf 10551960965571011592206) (lf 8264916043329066860560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105016045559987) (lf 8265042157312772997160) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385241) (lf 950340894362599432) (lf 5973385241) (lf 5973385241)) (node (lf 3522863) (lf 104465013653546) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1089541) (lf 3506497) (lf 104465953177656) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1080943082922737680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581245) (lf 927836086473228332) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 11409186858) (lf 1007691) (lf 1007691))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 8560081975002093977638) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 774702706844860440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503794375) (lf 102262634922030) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 8560117987306438590472) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 1008900880973979692) (lf 7674692312553558081592) (lf 44531361898509)) (node (lf 62125695672337) (lf 7084324430306089467934) (lf 62125695672337) (lf 62125695672337)) (node (lf 13758931085) (lf 1080987063388209204) (lf 13758931085) (lf 13758931085)) (node (lf 62129856913457) (lf 7674692288364302270476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159239) (lf 123158389522528) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091735) (lf 927828392710619166) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 7822338327135587500096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3391755) (lf 6789167512429386874900) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11074117765) (lf 3539273) (lf 134155988795496) (lf 11074117765)) (node (lf 126456052383911) (lf 7822284257551779889168) (lf 126456052383911) (lf 126456052383911)) (node (lf 12953575607) (lf 7822257251347178405932) (lf 12953575607) (lf 12953575607)) (node (lf 6510321745) (lf 950357388916310052) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 8560081977201117233194) (lf 11476885643)) (node (lf 33538393350187) (lf 83570937200664) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874249) (lf 1008919572671741998) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 6493920523659648335884) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114908697059465) (lf 107214866432052) (lf 9003056057440805912656) (lf 114908697059465)) (node (lf 132503030800529) (lf 1080950779504082974) (lf 132503030800529) (lf 132503030800529)) (node (lf 1071971074416656582) (lf 7822338321638029361206) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367650955440) (lf 107761669537806) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972861642219094152) (lf 6198817656675055681552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 92362466770984) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 8265060189303468556360) (lf 134704470204565) (lf 134704470204565)) (node (lf 3424537) (lf 9002839851673342902292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 6936768495413189017636) (lf 13355786375)) (node (lf 26940786647049) (lf 927820696129224720) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 8265060173910305767468) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 6272523563778688778248) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 918841536568459288) (lf 8781496949281563050026) (lf 95117487743109)) (node (lf 12685025453) (lf 7379562404179991855128) (lf 12685025453) (lf 12685025453)) (node (lf 7969930299079227113608) (lf 864793387331960884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925323) (lf 6493992581253686394892) (lf 1925323) (lf 1925323))) (node (node (lf 10403094675) (lf 1080971125167358006) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 7822239229252087496734) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880247) (lf 8781442890692871716878) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 7084306408210998558736) (lf 12550627475) (lf 12550627475)) (node (lf 105565532897432) (lf 8855256902879259574312) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777815) (lf 8855446073854818779212) (lf 1777815) (lf 1777815)) (node (lf 3162407) (lf 134151425392676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 9002839860469435924516) (lf 92918464454791)) (node (lf 128105521160359) (lf 6346436649659320827928) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 109955995041838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 1080971123556745246) (lf 8781496952580097933360) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 7822347312344609701912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 927851479636181044) (lf 1679437) (lf 1679437)) (node (lf 1876141) (lf 9002776796880513089548) (lf 1876141) (lf 1876141))) (node (node (lf 14295408773) (lf 107215269593152) (lf 14295408773) (lf 14295408773)) (node (lf 33538661720085) (lf 8855301933377975222302) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 8265069188806141919290) (lf 132506252353743) (lf 132506252353743)) (node (lf 16510730430) (lf 97866467393556) (lf 16510730430) (lf 16510730430))) (node (node (lf 86441664369572064459407374) (lf 819734300642885648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 1080956277599633448) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 950349690455752712) (lf 8120901705) (lf 8120901705)) (node (lf 3391797) (lf 130853293113386) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 104465416306736) (lf 1106053)) (node (lf 104464276209806) (lf 1008885487811018768) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738222026805) (lf 900814488306303020) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368537) (lf 950349690724188172) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432581) (lf 3285391) (lf 9002857874867945439268) (lf 84122371432581)) (node (lf 101716168319113) (lf 774702701878804504) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747289221) (lf 131948911951918) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 107213658423336) (lf 7674674294856513683506) (lf 113810124955787)) (node (lf 26941189365777) (lf 954846691940007960) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249052440094493458444) (lf 927853678659469364) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13503521126143666995246) (lf 7674638245168773726220) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691175955) (lf 109964249989192) (lf 3691175955) (lf 3691175955)) (node (lf 93091568025198314593337364) (lf 8265042151815214858270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724066449) (lf 954865383637680186) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 6272631656766815633428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 107764756545596) (lf 1409392645)) (node (lf 125355601207428) (lf 819734305072136208) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738356244511) (lf 7084369473998944649260) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 14161510460) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3539321) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 58827831894059) (lf 1080947480969199640) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 1008911876090232878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 8560172030501967134728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 107213927415852) (lf 8560172056890246201400) (lf 44531361882121)) (node (lf 91882494649641645491191848) (lf 8264916051025648255006) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100948774286038799349235726) (lf 8264979114614571089974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7583965233) (lf 8560226075896518934540) (lf 7583965233) (lf 7583965233))) (node (node (lf 10330573028832560988180) (lf 684626311687372816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 1080950780041494558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 8265069192104676802624) (lf 1745107) (lf 1745107)) (node (lf 3408145) (lf 6789194534027151147028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 8560036937906308562980) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 7822320286348798918672) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 1843408) (lf 950362886608748582) (lf 1843408) (lf 1843408))) (node (node (lf 42332338626565) (lf 1080971122617221136) (lf 8560090984400371990570) (lf 42332338626565)) (node (lf 33538393350181) (lf 8264961083723387158552) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 1080987063388209198) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 93467883945996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559497) (lf 113262784528436) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564863632) (lf 900806791724957726) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1712209) (lf 8265069186607118663734) (lf 1712209) (lf 1712209)) (node (lf 1108019665060905138) (lf 6936714440123032567822) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269787) (lf 7084261372214724771856) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 819747494782468136) (lf 66524279119897) (lf 66524279119897)) (node (lf 778329) (lf 927851482454802504) (lf 778329) (lf 778329)) (node (lf 3408159) (lf 9002947938064399990804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 6936777502612443775012) (lf 13356032135)) (node (lf 57728186064937) (lf 1008885489422041104) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 8855364991469339918380) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 6493893499862860808200) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11610988677) (lf 878294296917508126) (lf 6789203556619568693296) (lf 11610988677)) (node (lf 26941189349415) (lf 8855301930079440338968) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1008908577555300404) (lf 1663051) (lf 1663051)) (node (lf 1974507) (lf 8560027917512914272268) (lf 1974507) (lf 1974507))) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 7379535385880762466334) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418129) (lf 7600959380553625829434) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131113) (lf 8560117990604973473806) (lf 8121131113) (lf 8121131113))) (node (node (lf 12684796045) (lf 774698303832293392) (lf 12684796045) (lf 12684796045)) (node (lf 34638710399027) (lf 8855274917277769089064) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 8855446074954330406990) (lf 1630359) (lf 1630359)) (node (lf 3162411) (lf 104464745218086) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 130853695766576) (lf 1138823)) (node (lf 319523) (lf 837748699420852240) (lf 319523) (lf 319523)) (node (lf 12953559227) (lf 1008900880973807660) (lf 12953559227) (lf 12953559227)) (node (lf 1008925627771322520) (lf 950362884863918092) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110511187370117) (lf 3457393) (lf 9003056033251550101540) (lf 110511187370117)) (node (lf 128105521225897) (lf 7084324427007554584600) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 954863182198259758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 6494019600652427411464) (lf 7047274535) (lf 7047274535))) (node (node (lf 927820697673220230) (lf 1080971124227833896) (lf 8781496953679609561138) (lf 927820697673220230)) (node (lf 62125695688745) (lf 6346436652957855711262) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912724082829) (lf 112158239719476) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 6936777489418304241676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671562903) (lf 1008919579315667022) (lf 10671562903) (lf 10671562903)) (node (lf 93694038668630720082395158) (lf 7822338308443889827870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 7527172407557188288576) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 6936714443421567451156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 134153036005436) (lf 4630683653)) (node (lf 30239724199943) (lf 7822257235954015617040) (lf 30239724199943) (lf 30239724199943)) (node (lf 34638576148527) (lf 7822239236948668891180) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 14161576004) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3383707) (lf 8781496947082539794470) (lf 9597722763)) (node (lf 102266125508746) (lf 864774695634239512) (lf 102266125508746) (lf 102266125508746)) (node (lf 40136939708425) (lf 927851479636181038) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 6272532573176966791180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389090457605750796) (lf 109964249595950) (lf 7674728343549600366652) (lf 10035389090457605750796)) (node (lf 106114751766697) (lf 819741997224280094) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967755) (lf 8265006136212335362102) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194289) (lf 91268994875406) (lf 16175194289) (lf 16175194289))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 7084324435803647606824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 3522833) (lf 6936777493816350752788) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 6936741473815424745508) (lf 4764803079)) (node (lf 31339370061863) (lf 7822338300747308433424) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575929) (lf 8855301941074556616748) (lf 4362575929) (lf 4362575929)) (node (lf 942115) (lf 950360688390766642) (lf 942115) (lf 942115))) (node (node (lf 81000834017446539126980612) (lf 107212584632344) (lf 7231952432688632627242) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7379535382582227583000) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 864791188308672564) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 104463000387596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845489248256140) (lf 123158389325876) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 32439284441139) (lf 1008893184392462366) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 954863184614424630) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724904574675183108148) (lf 6936741461720796839950) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 7822131135164449013776) (lf 1302683) (lf 1302683)) (node (lf 66524279021593) (lf 918826688061014056) (lf 66524279021593) (lf 66524279021593)) (node (lf 974919) (lf 1008916275747618888) (lf 974919) (lf 974919)) (node (lf 3522847) (lf 97867541135396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 9002812838871671652388) (lf 22541666230281)) (node (lf 101716168335525) (lf 7084261376612771282968) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 954857687056285740) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 878301993499017246) (lf 6936804530807277813808) (lf 1171471)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181295691) (lf 918839882200645684) (lf 7181295691) (lf 7181295691)) (node (lf 1974501) (lf 6567806579146423091212) (lf 1974501) (lf 1974501))) (node (node (lf 10182981059645083369476) (lf 107214866939962) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64324987412501) (lf 8855274911780210950174) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 900822188109135930) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007229) (lf 8560136005003482988558) (lf 2007229) (lf 2007229))) (node (node (lf 103364428988556) (lf 7527046280379342618640) (lf 103364428988556) (lf 103364428988556)) (node (lf 94902964506261946789871642) (lf 864783495485456424) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 1008922872817385556) (lf 6510288981) (lf 6510288981)) (node (lf 3408175) (lf 97867943788586) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 114361155321906) (lf 1597579)) (node (lf 55528894341157) (lf 927820693310439440) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548475) (lf 837764092583641132) (lf 1548475) (lf 1548475)) (node (lf 778315) (lf 950349691261059092) (lf 778315) (lf 778315))) (node (node (lf 110512261177481) (lf 3309941) (lf 6567833615037838524454) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 7822194189957278826520) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181895) (lf 864793387331960878) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 6936768480020026228744) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 878307491996762156) (lf 8560226096787239862322) (lf 1187857)) (node (lf 35737416605737) (lf 774706000816341022) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432133) (lf 1008922871206674484) (lf 14027432133) (lf 14027432133)) (node (lf 1080995317913796814) (lf 8560117989505461846028) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 7822347315643144585246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966728) (lf 8855337980866691924032) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178761) (lf 6494001592850987663380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 127556503011396) (lf 11074084997)) (node (lf 127005875314855) (lf 7379562399781945344016) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 7084387488397454164012) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 15973638254) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 107212047810576) (lf 6936768498711723900970) (lf 10403045515)) (node (lf 128655344099466) (lf 954846689523826712) (lf 128655344099466) (lf 128655344099466)) (node (lf 57729796874309) (lf 1008918473160097838) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 7674485122781442850828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015053) (lf 131954482479150) (lf 8781587031169715273788) (lf 97316511015053)) (node (lf 132503030833297) (lf 918821190502826014) (lf 132503030833297) (lf 132503030833297)) (node (lf 113813078204559) (lf 8265042165009354391606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145137) (lf 101164599672846) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428007061) (lf 8264825971336519286800) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 8264916056523206393896) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 1080969471739166784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9002776810074652622884) (lf 9597689991)) (node (lf 57728185999399) (lf 7822347307946563190800) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691421881) (lf 8265042159511796252716) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 1044951125180874820) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 878307490654584856) (lf 7231970447087142141994) (lf 11610988683)) (node (lf 103915728511141) (lf 8264979098121896673304) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 1008906378532012084) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 130851279847436) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 3422724115) (lf 3422724115)) (node (lf 133053122240658) (lf 7084369466302363254814) (lf 133053122240658) (lf 133053122240658)) (node (lf 62128917192783) (lf 7379562422871689527354) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 6789194530728616263694) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 6346436645261274316816) (lf 10671579283) (lf 10671579283)) (node (lf 106115288604825) (lf 1080956277062271016) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777875) (lf 8265096220299510841420) (lf 1777875) (lf 1777875)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 7674674287159932289060) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 7822131139562495524888) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412128261) (lf 100059182432302) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908965) (lf 104462731952136) (lf 1908965) (lf 1908965))) (node (node (lf 43432789811215) (lf 918841536971112478) (lf 7231970450385677025328) (lf 43432789811215)) (node (lf 61026049810447) (lf 7822338305145354944536) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 1080969471201902644) (lf 13893197963) (lf 13893197963)) (node (lf 1974445) (lf 7231889365801174908940) (lf 1974445) (lf 1974445))) (node (node (lf 10268876933) (lf 954870336271843392) (lf 10268876933) (lf 10268876933)) (node (lf 31339638464533) (lf 7600923336363444011038) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573321) (lf 8855355991966666555450) (lf 123709085573321) (lf 123709085573321)) (node (lf 2015422) (lf 90169885884436) (lf 2015422) (lf 2015422))) (node (node (lf 10551960982613777399830) (lf 8855211853688846254096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105016045559979) (lf 8855355982071061905448) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 9127485448) (lf 6510288969) (lf 6510288969)) (node (lf 3178801) (lf 107763548586026) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 107764488110136) (lf 872488965)) (node (lf 95119098552453) (lf 79172890689552) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 1008900880973856812) (lf 1548461) (lf 1548461)) (node (lf 614427) (lf 14161362986) (lf 614427) (lf 614427))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 9002803832771928522790) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 83566373748760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 900825483422728238) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7231970428395444469768) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 1008913530458210348) (lf 8560136028093227171896) (lf 26939175854089)) (node (lf 35737416572945) (lf 7379472335485979164702) (lf 35737416572945) (lf 35737416572945)) (node (lf 936861435992506508) (lf 123153356161076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211025) (lf 8560136003903971360780) (lf 7584211025) (lf 7584211025))) (node (node (lf 6715326495144419672198) (lf 131954482544752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 8855392005370522796062) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609772716176) (lf 8265060184905422045248) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178765) (lf 7231889370199221420052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 6272640672762163413028) (lf 13221601413)) (node (lf 126455112851590) (lf 8265006115321614434320) (lf 126455112851590) (lf 126455112851590)) (node (lf 12953575583) (lf 8264979109117012951084) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 950360687451242532) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 9002803834970951778346) (lf 13624500363)) (node (lf 26941055131661) (lf 7084369463003828371480) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 1080977167783411758) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 6567707499954620760076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844559503) (lf 107215269134388) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 86869472034846) (lf 132504104607889) (lf 132504104607889)) (node (lf 936862535504150670) (lf 8265060179407863906358) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1990771) (lf 114358739402766) (lf 1990771) (lf 1990771))) (node (node (lf 972878684850667668) (lf 6346391609265000529936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 927833887449923624) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098997070630109380) (lf 8855355999663247949896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3473689) (lf 7231970434992514236436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 7674638258362913259556) (lf 10134610055)) (node (lf 57727649128485) (lf 8265096187314162008080) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305118384) (lf 8855355984270085161004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 6493884492663606050824) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 927848735823216664) (lf 9002866885365735079978) (lf 112709673787525)) (node (lf 11879686285) (lf 7527136356769936703512) (lf 11879686285) (lf 11879686285)) (node (lf 8560226109437932765320) (lf 900822184887795764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925291) (lf 6567779557548658819084) (lf 1925291) (lf 1925291))) (node (node (lf 12013707411) (lf 107214598504502) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 8264961087021922041886) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 8265006138411358617658) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 7674647253467540111374) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 7527028265980833103888) (lf 12550627467) (lf 12550627467)) (node (lf 101717040758936) (lf 7379535391378320605224) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728711) (lf 1008918474770874444) (lf 1728711) (lf 1728711)) (node (lf 3211559) (lf 96768163708966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 7231970443788607258660) (lf 110510650499207)) (node (lf 128104447402121) (lf 756688303771942936) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 112155286732846) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007269) (lf 6125057697579801018376) (lf 2007269) (lf 2007269))) (node (node (lf 113809185431691) (lf 107212987891742) (lf 9002857881465015205936) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 8855364980474223640600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 954873077803057204) (lf 44535388872717) (lf 44535388872717)) (node (lf 1679533) (lf 6567833600744187363340) (lf 1679533) (lf 1679533))) (node (node (lf 954846693886673028) (lf 918844288233209928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524299813) (lf 864777997927317534) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085573265) (lf 8855364999165921312826) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121098337) (lf 101165002326036) (lf 8121098337) (lf 8121098337))) (node (node (lf 105014032031887) (lf 864770297587679248) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221098) (lf 94561490026540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973286937) (lf 950362884595482632) (lf 5973286937) (lf 5973286937)) (node (lf 3506485) (lf 134151828045866) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1138821) (lf 3506487) (lf 107763951239216) (lf 1138821)) (node (lf 104464276177038) (lf 1080943082922688528) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738222026797) (lf 918828887084220460) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 950352989259120652) (lf 15101272265) (lf 15101272265))) (node (node (lf 92918464454789) (lf 3342703) (lf 9002866882067200196644) (lf 92918464454789)) (node (lf 128105521160357) (lf 774702702281457688) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 8053489710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 878307491728326696) (lf 8781478939281100046386) (lf 113810124955783)) (node (lf 62125695688749) (lf 8855446045267516456984) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249052438445024641036) (lf 954875276826345524) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110620845065368920025317422) (lf 8560081960708442816524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3691241495) (lf 1008918479804039244) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 8855337962174994251806) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 8855446063959214129210) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 114361826410556) (lf 2483134469)) (node (lf 125355869642884) (lf 7084387473004291375120) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738356211759) (lf 7379517379178834346028) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 12751364158) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3187075) (lf 7231970444888118886438) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 83570937151512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1080969471201902638) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 13086654510) (lf 9002893914660080746552) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 8855211861385427648542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644900102929465358) (lf 8855274924974350483510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 81373390077966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84628054252196339615170568) (lf 6715299469142098378768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651826838) (lf 774711498374479912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 3440913) (lf 6936768486617095995412) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3359055) (lf 6494019616045590200356) (lf 1105927)) (node (lf 31338833174565) (lf 8265042144118633463824) (lf 31338833174565) (lf 31338833174565)) (node (lf 864796144299327646) (lf 7600923344060025405484) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101264080) (lf 950360688256548912) (lf 15101264080) (lf 15101264080))) (node (node (lf 42334217707533) (lf 107212048367632) (lf 9002812842170206535722) (lf 42334217707533)) (node (lf 26941055082509) (lf 8855256894083166552088) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 123153356161070) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 96766418878476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 792713258540826760) (lf 116561319460916) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564830864) (lf 918821190502875166) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 44535523156041) (lf 8855364996966898057270) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 6936723447322287325198) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 7379409277394614468624) (lf 2080595987) (lf 2080595987)) (node (lf 35737953443865) (lf 837761893560385576) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 8855392028460266979400) (lf 729159) (lf 729159)) (node (lf 3440927) (lf 91270471270436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7010564478907416199204) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 1080943083460100112) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 927836089292013612) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 6936615357632695353352) (lf 1876069) (lf 1876069))) (node (node (lf 13758472325) (lf 878296495940796446) (lf 7674647272159237783600) (lf 13758472325)) (node (lf 26941189349391) (lf 864774699392434200) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 1080966172666970164) (lf 5302231115) (lf 5302231115)) (node (lf 16175161517) (lf 9002749775282748817420) (lf 16175161517) (lf 16175161517))) (node (node (lf 46732801122323) (lf 954870335869190202) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325524299827) (lf 7527109338470707314718) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192777) (lf 7822320309438543102010) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131065) (lf 8781478919489890746382) (lf 8121131065) (lf 8121131065))) (node (node (lf 10335977612) (lf 774698304234946576) (lf 10335977612) (lf 10335977612)) (node (lf 33539064487979) (lf 7379562412976084877352) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 1008919574282502222) (lf 2023575) (lf 2023575)) (node (lf 3195179) (lf 127554489745446) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 134152230699056) (lf 1204359)) (node (lf 352291) (lf 864770297587728400) (lf 352291) (lf 352291)) (node (lf 12953559227) (lf 1080958476085477420) (lf 12953559227) (lf 12953559227)) (node (lf 778333) (lf 1098994316951322636) (lf 778333) (lf 778333))) (node (node (lf 110512261111941) (lf 3482023) (lf 6494019617145101828134) (lf 110512261111941)) (node (lf 128104984289417) (lf 7379472332187444281368) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 1008906378532012078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 6789167505832317108232) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764490) (lf 107213926858796) (lf 9002857882564526833714) (lf 927828394321764490)) (node (lf 35737416622097) (lf 756691602306826270) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980293) (lf 1008919572671742004) (lf 13758980293) (lf 13758980293)) (node (lf 16175194319) (lf 9002812825677532119052) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893319) (lf 1080977173353726030) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 7600959383852160712768) (lf 123709085524113) (lf 123709085524113)) (node (lf 3482023) (lf 7010501419716539875348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 114361960628286) (lf 4630814725)) (node (lf 56628540203047) (lf 8264979093723850162192) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148511) (lf 8264961094718503436332) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 13154115652) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 8560226090190170095654) (lf 10403029131)) (node (lf 128655344107691) (lf 900803493190074392) (lf 128655344107691) (lf 128655344107691)) (node (lf 57729796874311) (lf 1008916274136809518) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 6493893502061884063756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090457605750792) (lf 112163272884270) (lf 8560172059089269456956) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 837756396002197534) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858300559) (lf 8855301946572114755638) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 93468018163726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462613) (lf 7526956208386795044880) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136309) (lf 7379472340983537303592) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327135043605) (lf 954868682172563520) (lf 64327135043605) (lf 64327135043605)) (node (lf 3391763) (lf 7010564470111323176980) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 7010528450110397169700) (lf 2617368583)) (node (lf 26940786663433) (lf 8265060158517142978576) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575921) (lf 864785694508711980) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 1098994319501459506) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797121270128132100) (lf 107212584681496) (lf 8560118005998136262698) (lf 9887797121270128132100)) (node (lf 11879686315) (lf 7527109335172172431384) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906181) (lf 900819985864507444) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 107761535320076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936845489248256136) (lf 131954482479156) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 32439284424723) (lf 1080950779504132126) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412361) (lf 8855446061760190873654) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 7674611224670521081870) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 8264852992934283558928) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 927833887449972776) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 1080973869785677896) (lf 581655) (lf 581655)) (node (lf 3178789) (lf 101166076067876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 6936804524210208047140) (lf 40133852274697)) (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 96766150443016) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204103) (lf 878304192522305566) (lf 7674674293757002055728) (lf 17043571204103)) (node (lf 61026184060943) (lf 8855337958876459368472) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 927847081589604404) (lf 5302214667) (lf 5302214667)) (node (lf 16175112397) (lf 6789167508031340363788) (lf 16175112397) (lf 16175112397))) (node (node (lf 10268876947) (lf 900827140743299136) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286629) (lf 837756400163045406) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858317001) (lf 7600977394952135344186) (lf 114912858317001) (lf 114912858317001)) (node (lf 1999036) (lf 8781496933888400261134) (lf 1999036) (lf 1999036))) (node (node (lf 12617678988) (lf 7600833256674315042832) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558541550665770) (lf 7527172394363048755240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 1080980466855444564) (lf 5973385289) (lf 5973385289)) (node (lf 3457327) (lf 101166478721066) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 134152364916786) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 954842291477315600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 864785690750517292) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 14161313828) (lf 680011) (lf 680011))) (node (node (lf 110512261243017) (lf 3252619) (lf 6789194543922755797030) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 8264916047727113371672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 1008908577555300398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 954870334929666092) (lf 9002947954557074407474) (lf 9346855575561)) (node (lf 35737416605713) (lf 6715389548831227346974) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 1080980466318344244) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 9002839847275296391180) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 116561319755860) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 900825486644019264) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 127557308317776) (lf 13221568645)) (node (lf 127004935774343) (lf 7527136352371890192400) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691405471) (lf 7379535393577343860780) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 950350791846445092) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 878304191582781456) (lf 7231916403891613597738) (lf 11476787339)) (node (lf 1417261) (lf 1008889885857579032) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1080976068271767598) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 81373255860236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059469) (lf 13087211566) (lf 8781695117560772362300) (lf 114908697059469)) (node (lf 106114751733905) (lf 954849988058660894) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405532717199) (lf 8855337975369133785142) (lf 131405532717199) (lf 131405532717199)) (node (lf 16174948529) (lf 103363622961166) (lf 16174948529) (lf 16174948529))) (node (node (lf 119309428007049) (lf 8855121781696298680336) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524279136297) (lf 8855211866882985787432) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974708232082422267924) (lf 7600977402648716738632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3375385) (lf 6936804515414115024916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 6567833613938326896676) (lf 10134560903)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 8855337969871575646252) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163))) (node (node (lf 13758472331) (lf 900803493189935128) (lf 7674692304856976687146) (lf 13758472331)) (node (lf 11879686309) (lf 8855274908481676066840) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 1080963973643681844) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 134149814779916) (lf 7449960491) (lf 7449960491))) (node (node (lf 82814444134824463330082835) (lf 927848737836482614) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133053390676114) (lf 7379517371482252951582) (lf 133053390676114) (lf 133053390676114)) (node (lf 53331750412305) (lf 7527136375461634375738) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 6936768483318561112078) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579275) (lf 756683905322778640) (lf 10671579275) (lf 10671579275)) (node (lf 864792845495894168) (lf 92367030222888) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777863) (lf 8855392030659290234956) (lf 1777863) (lf 1777863)) (node (lf 3309861) (lf 114360215797796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 8855148807692109463576) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 102258474123310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 107761266884616) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 927848736225869854) (lf 7674692308155511570480) (lf 43433863553039)) (node (lf 61026049777679) (lf 8855355973274968883224) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 105561169854516) (lf 15772246155) (lf 15772246155)) (node (lf 16174915757) (lf 7674611223571009454092) (lf 16174915757) (lf 16174915757))) (node (node (lf 14295441557) (lf 1008913531800387648) (lf 14295441557) (lf 14295441557)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178595529) (lf 918836586618650682) (lf 132505178595529) (lf 132505178595529)) (node (lf 1949886) (lf 93468420816916) (lf 1949886) (lf 1949886))) (node (node (lf 10551960982613777399822) (lf 774698308798349328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105016045559963) (lf 8855446054063609479208) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967257) (lf 14161084424) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 114360618450986) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 114361557975096) (lf 1409359877)) (node (lf 94569275629700) (lf 7084369458605781860368) (lf 94569275629700) (lf 94569275629700)) (node (lf 1564735) (lf 1080958476085526572) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 11811840048) (lf 1007643) (lf 1007643))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7674647266661679644710) (lf 7379454317793297612932)) (node (lf 1400875) (lf 864774695634190360) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 918839882200645678) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7674692286165279014920) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 1080971124496269356) (lf 8781496956978144444472) (lf 44531361898505)) (node (lf 62125695639569) (lf 7527046288075924013086) (lf 62125695639569) (lf 62125695639569)) (node (lf 1695823) (lf 131949449314356) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 8781496932788888633356) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 954849990474891294) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 8855355995265201438784) (lf 696403) (lf 696403)) (node (lf 3195149) (lf 8560054943508725055508) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 6494001601647080685604) (lf 11074183301)) (node (lf 1035927981128999046) (lf 8855301925681393827856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 105015911309471) (lf 8855274919476792344620) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101264080) (lf 950362886474530852) (lf 15101264080) (lf 15101264080))) (node (node (lf 7453250302387237781643) (lf 927848735286345744) (lf 6789203553321033809962) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 7379517368183718068248) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 113257751363630) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 6789068428839538032652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 109955995041827) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446778294416) (lf 819741997224329246) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1071971074416656526) (lf 8855355989767643299894) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852679219) (lf 127552879132686) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822186296669536392) (lf 711647909048991760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023605) (lf 1008898681950552104) (lf 66524816023605) (lf 66524816023605)) (node (lf 972894631594852500) (lf 7822347338732888768584) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490073) (lf 7674692292762348781588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8560081973902582349860) (lf 11208351879)) (node (lf 31338833158153) (lf 8855391997673941401616) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624304824) (lf 918828890037256236) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 6936606350433440595976) (lf 1990891) (lf 1990891))) (node (node (lf 11611021453) (lf 1008913529116033048) (lf 7674728333653995716650) (lf 11611021453)) (node (lf 12684992677) (lf 7600923333064909127704) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 918836583665713204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 6789140486433576091660) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403111059) (lf 878307492936286266) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 8855256897381701435422) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 8855301948771138011194) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023607) (lf 8781451897892126474254) (lf 2023607) (lf 2023607))) (node (node (lf 10403094669) (lf 7600815242275805528080) (lf 10403094669) (lf 10403094669)) (node (lf 864792845495894168) (lf 7527109343968265453608) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 1080976068808933452) (lf 2023635) (lf 2023635)) (node (lf 3227943) (lf 97867675353126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 7674692301558441803812) (lf 92919001325703)) (node (lf 101716705222821) (lf 7084306412609045069848) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 113254932578350) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 6272631650169745866760) (lf 1876165) (lf 1876165))) (node (node (lf 87420906365063) (lf 878296496611885096) (lf 7674728336952530599984) (lf 87420906365063)) (node (lf 1450033) (lf 927825094175735832) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 1008916274136809524) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080992568731861164) (lf 6789194529629104635916) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1237015) (lf 927851487487967304) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 7527172388865490616350) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595473) (lf 927843785873408058) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121098305) (lf 103364025614356) (lf 8121098305) (lf 8121098305))) (node (node (lf 105014031999119) (lf 900799095143514128) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295844155546) (lf 819749693805674540) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901657) (lf 1044951121154342920) (lf 8120901657) (lf 8120901657)) (node (lf 3359031) (lf 97868346441776) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p32108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207640f881c909b223c42652c597522ee45d683b30efe1e045db8bb50c86191430386090b262ebc0508a7b07be27540378e70974f01bc0d44803830e18d45dc8775083e10e48a18bab0f8e227c401914d174d4b0e387849909e214ea8a6c757075e4532960c439081e118295fcbb7257b164c32252a9a5521dd28a8c44322a14aee2d48628a57302bc00c52b7806601e48b69261256b034c0f552b38afe1502958c5870c7d4abe3728664a55b103c3b752ab80de068a954c5e7254f10dc8a847cd903e1f32952d019205a0ddc7e852a3913e200a950c8710f77227c3dd529f882a1dba94ec5d30f6e22b442e529b8e1e14ea94cc183085e4a52936c631039618f443688ad030210c49365297887a451a937d26f0f854a562fc8631039649f40fa47458b521d12949c2f521f54a46221877aa51f16942e0528d88fa16f2945c0e1251315cc278851ca50f206c92681f6a50b16942de487590ee21d2941c7290ee54a0636c8729246549fe0ae8350a4fb45640d2527b8302497a051c49d0bd102860508005014549e603784bea4ef167c0b485b4a4eb10f43ba52738e161c343325271875a0e42937c8ad10d949b63e181f48da7065c36941d783ae03ec1005267877a499a92cc5f30b3e4962404c81f101149ae43a926990ee206a933c59f0be606040b481a50f6e1ee445688ab0f8621540fa86130b6949960bb81e8887f10fc0cc9150a4c7110491e526182ea05bc00c525f8c6a10940e581f4a4bb130c92dc855106b22ac41a52598b6a069492bc85511561ee292ac4390ee9494e42a88ab0f8949463498772a49f03d4097524d90ee1f2a925c34d202149263e188ad1025491e2fc863c842f00bc10b52458c0616fa921c47d0b7d49061e585ff03511f6e03b87db114e1e5291fc6a30d4217a291ec75f0ee948ee8fa8743002e199291cc059047948de43b87bea46b19d436552338cea1bfa8ffc6dd01620b4c15947d1a3fe1f42906c699241948c605d8628a45f02c415651bd8d3e1b848de8240a45b1b74157522b8dc20aba914c6d705ea02a415352278d3209dc9005225801a0902911c0b70561488633e876ea3eb1d0c1aa482990d620a28c3c6dd230e0ac23e7d1f50f9d487e2898628a43b1444314521b893a0062067c0a7019d486623285af08f1485e30185e8a2e301048b852158e8644fa909c39f24230d441a9800f0cb609028d6c39f2359076e0ee81db0031483e34f920d80be09023cfc8a90f3d482e45688988f0b1e140015209a3a647c616891f08f0f1e1c00151f98d0247e2903c1ff021122568f18328891f11a428d848e8f830e5c1a8479383521e363c987c08e9b1d340b6878d112948163408224912711a4247447b88ca11ec3a68827110b2214449520380760b8410f520180be08f28ffc8a90fed47f605b9160a3f71a1411051f9844e001c8e351f782ba46da8fac8a70fb547ce15b91b48fbf010c34382248f131e243ef51f1800e46fa8f7c03f23db1a1411351eb88d6018429c869d094947a636d8628a3cf02d431451e5864a478e3ed88a70fe947862368628a3bf0d5c00982b2a3bb1a143a1822700120d528edc03b237d1f9e45487e6a3b309ac16b91b4a3af1ec40b651d58d0a001c11351d38dba0ac28e8c2af05620fec8c351cf8076089a8e6c7470edd472e23480430d0e122a8e4c46900861a1c24651c78dba0aca3dac0430d0e089a3c6c78d0f69471633d82208fcb229c3f251c38dba1bfa8e0c03f237f1a0411351bd801a0ac28ddd16d03d946e630185c0912f1e84412c897104946de3a18356a36b1a0411051b380861a1c11147d3912e1f4a8d8c6e3017a0aca8d7c0b70dc20ac28d6c3f306a20d4c0048655044d19063008640a357083c02782f1046146a637e8344a34f1a4c8c551a58bb21dca8d1c7a3234322b43e1519f83f204462e987c7113e217a087c10f001a04428cec7430ea5466e1cb83daa333073c0e98356a32f287455d806f1a054656025868d0461464e8b6801902ba079a8c8cd9715e20ef4681518f8e4212ec6e7518d85360a4c33d86c8a31719d436451898baa07448c3c0bd0c51461605c8628a30715f432251818db211b428986650e2613e28bfc0b722fb1b7415a48a18baa18a23c8ca8517fa05a4605478f9142228c3c7879110721efc26085cf034d45ee4478838a2f3181c2c786408da703fc81e46d18da61944368517786420c3c55251758b4a18042f4517384a20914742503d839a0802267c20d0416083c81e44c5899e13142f444e383ae006226ec4e30bae13728b8c4690b761a0c247516f8dbe18a28b6c1cf03a200628b5c60b03811aee43786b991562152324c6bb0c921ae2280c4e70a01213e3c8884ea2d3181c2ba863ea2cf1264278856f0a79459624c8540a2c7160431f51618dc20ad28afc41d03dd457631a85ff03020f2c0fc915b835245663e188ad0f6d070e15682b103a61b8c31441b98386176c0dc46778cee1b228abc0e101be1bfa8aac6e90df219928a9c6eb0df619928a8c1d90405453e1d58421229b0d341c8514b812e137a1c2c34d080a0e128a4c9510cc9183e0dd81bd01220f622e2c59f0b8a183c2da5147839a080a8a2d147228a34c41d68cf6a28f2b9c56483ab157545161de83b119b1450e0c381f4815f02bc0598628a28300fc113513f82ba0d5289ec20b042d) (ReplayFast.packedGroup 6 0x14a631985288a4718cc29145278c66149a10cc20b043120b643b882c8f5721dc3d54861915221823c3c8a90f0d208e45488228f6722a43d94843911e210a3d4c88f0f5120be44f882e90bf227c44e483f9156217a0abc8ab02ad02ae45580aa902322ac41f47fb91561fea310c8ad0c411fae45687ea8f3720443cd48659022221a431c811110520ae408882a8f5f21ac3d7479990d61e6224bc8a7092d1e1645387848c9f21f4327486190f6193a310c8670c41217e43486208ba721842e9483190ca174a417c85f0ba520b643185d2892f20b424b47af905e125a3cdc831092d055e3d7815681571e6c0555347830e07d631a81f4a68b17e431ec6310c79490e3019242a683073495fc18d040549162d29244a453083c914519d8d0a4672243c469090d1236234848c82c716ac0b145c38b4a170a2dfc5a50b7d13e623684f8891311a4244448b88d2122a252c46b0949458e3ac8744908f181c8b145bd81b2034c050c01924c2062c0dd4071900616f462780a12596310c95e89eb0c8619142ed854500e215ec2c392bf1066311c6228b1b115a18cc24984e7207a211c076852481432a3462785ff10063134356934113d60d24036831f01424d0e3038642a68345e432186451886176430085450afa162403987731892311c622870108e218cc24984e70a464bf426140a181421b4474b533f806e147299ec0e103d54cee31592588f7f06040c187bea673126c2f4533782d2305a99ac6d301a604cc999c0192663064c81e531f81c2079a950c1f30c3a149294ac4990af21382923c4e709fd2ed6007817c907317e431881a92542491a41bc181252916f61f08c4b0b7a176441b8a8d1006310c62786b1079a4c9c3b9870f188e153c394872b225120de6278c4b0c0631243158803106e2a322deca8d189616f46278839176949460c18394890316943a88480a4971d749284839907231244018c17079a245498f87730ebe1d646129331082a30d41a9924aa6631dbc3a8932aa63f24543878c4725f6490c622872b0a92407a97dc7510e9e49ca41cc83910054bbe11590a290ab05a497d48398c5620de1e68c1702d21d2492c931f03021efe61292e1163516f6625885518922a344018c43189e4c9c41b87550b4a01cc35883cd0bf21d7c612818303521ef43df888f10ee20e445192ef0ed616f4261483790062a346279327106e310a997c0d902f6079a996c1e903d605ec0b99324906f01cc35885f90c621dcc380870f188e153c24984c1106620dc456889f108e21c42918611248d21565468803188601cc62786b1079a17e42cf862b182e05a43a485b510aa22ac44d87b90ed617440d3532b8dca4b42994c6950d9d4c9e5da8c4ea64b034c00c5323893217a2990c379070241ba0b8c1bd038205c496a531f876a4c760c19258a637124c28084bf106b20d441f5319a4b612f22dec46f0e8e16f296bd2d70ed54c5e07d80ff00314c560c69150a627164404981bb0bca1382988c635030207d2987c7bb03514abe44f8836a4d31bb495747cb8f9649a4229530d86124a1e3199286a5d74bf425e528781f24a1a3e1c8ad26121f0c623863525d630943af8775083e07dc985c0f918054c2638793078ee61ddc3af8446a60b0c2c981c22b1fb94c060608504a5ff1c3c08192b38ee6178c95952fd835620ca2d9c59f0b654bee3a49258a5f31b649685287a50e114a97bc49309814bd60d587a2a57f151431a92cb0af6161c0388c43188e311441980f50926139c45692be80e34b2c2bd8c4300e2311a979c0f5188d1e2e3e392a30729000e001886b0f154bc60c081a48b8316942e052ef8ab64bb63798c44a58715142ab8563188e4b0c62252eba286300a974c1b925cf06ec0c883d8a28718d42199142a5cb17dc31e8549188e4b8e24c929a90b345ec3de481f90ee21623d6c81f0f594b760d092c58f761e9a95fc8470a4906ae4568846834306ac2e581a0a51b1eec40b52438b4a4a325dcc5a5248501c635885fb00e2124c2a984c0976b1df4626488d911e22325d9c6290dca1bcc27c4481890216f25d8c7ff10d91fce40f87f2975f08ac1ca47ef911e1fba5d6c4f10c512eae0b88018961b060492c4803a58a200a53dc17713ab064430281bc90074b7453d8bb90bfe200c5868181175a0f2c5d88bab24be1f0c45687b703522ed49718607175e01bc95f89d497632ed497186011766181c5d785d503a6200c58692dd14f606045d68bb9079610540f481eb0c520594972862f1762143432252e5977217fc0d287b9115621542cf85b308e2487c5d852e38c862ed2401c80325c306642229146a57f2eb45dc877f257d4b7e299810ea5bb18245dacbad17721e045da52db812645aa96cd16d03cd4b5e35c889aa5ab021403c8018a5a70cf423152c59006482e3af843b0ee946e62d291b89cf72004405c8ab10152ede2cf84710b611ffe45687fe8c1318243214ba9832e02b400c48ffa4161ffa401d2c51772106c4018bb50c8a190c2ec86070c122ebc53d876f0ee619f439586d9176e1b4437f86ab0b122754050806f1cf52176456885d0ba5200e962841b17522ee447f877d176e1dbc33e86e5259a2c3496888030eea072c21c8baaa5a31d643ae8664a59f1dbc36c867d0dfd4b3694b843d0bce1dd22e0c6050b814b2e2c692c98c0e18fa963c3631f9d)) (q (ReplayFast.packedGroup 6 0x1dcc6238701203f15249364ea7988a01c430584e109ba12648b88c470a923a9c84582632275300e038860b25d122b62b185ed0c5618f443681ab10de20448d088ad0aee311c27380f50a4a173c0f981c5039630d420a930103d922b62b185ed0c5618f443681ab115a21bc038860b09b611bc9b98c4e915b126497988ac951b10bc0e593469153461493040a1831e02823dfc61d03e5148e24c859a81a31b6437f407181a227ac54688a90a4601c49658c4f1886190c322806f0c0215142c38c49188a18bc8ca935280e322a429180d113d62a34625901f00e2180c62185691806312c06889eb203e01c43018c430ad22a3403785d91152148c48a85a50ee61c3c5d9872b001a001c04d8e7880e3407c5468c4b1152148c03887bf180707340e98b1b186a4bb4601407181a227ac03885450ad2158c2ab8c43188a311c36388a788fa229a3dfca8d01a227ac3df8c4300de313c80f8c17078a312c4548523258605940d087bb10e24bb49a252c38b4a18a42df81e7007a14449b747bf9152148c5468c4f203e305c1e280d118964b0c0b286f3188a18b431e88710f761efa961c5a517724e6280fcc4b189203444f588a90a464d5c2b492c3188531368ca8c4e91532a342ff8c4e8a474c4c9858c49189a4c4c627934318861aac54680d113d601bc80f8523188a4cdc92e4523951a148c0e68b1b030207146269313189e4d0c62186ab01a227ac037901f0c86176432285710eea311c20f849303ea13048bd87c88a4731349898c4f2686310c3558a8d01a227ac037901f1152497462286430baa176432285710ee6311c31487010926139426092fd0a454976238862f24ba16ca9ccd24503ce120c9b75397a43e07aa9cac03d0915407e2a280d113d615b42b5901f18954e4e0c080f503464e463dd9366a71f041c81e538d815a03aa9a9c5870af63114623847109264d4c2d8538b892603d49b392af09814e2602081e6a5db18b497653878b9e06a29c2c75f0ee54e0e0e9841526e94e0602a809aa6ff0604447c0f5111d4df62218774a643074c990537b8eea1dcc20f870103f2149c9bcc84d0f91028e02e80a2a6ef05a492c53758ede18a433e86db0dfd4dce35c91950b614dc692b81a0a6df02bc07545d38ba645ec260536d8066026a9b5c4c326d3496c2d853678f8e212c44753658b9e12fa9b1c03101d6003404d52c381a24b0c4f55361a2de14dc27c534f83060eb40d448ad8922126445652e583060ee40d4529589261492456d359188d034606885450c8a22b20cac19b032922b60688c4b269e31142ad8c430a8a01c404a93130d8e1524623833b189e2a342fc84dd08de4a543018c49188a18b43189361115a4b9429b873a915b21bc35c88aca6c3052c01e935f8cfe224a9a7c6f326254d2623885b309fe4cce4218856a6431dcc2968628a63308a414b48ab8da604dc06980d9266503466278a8d264203423dec62f08e24c642d940d1951a0344455858f188617f49a78589188a164c626857d188e313c35587bd0f7f1efc0d247bd89261ef48bd84bd08e24d229a7d33726933124985c6010c8540de06c81ee906b12f441a84fe915703445468c4b189e4d2443681ab115605fc2e781830302309458d84450ebe081c0768103188e40dc3bd48ab951a313c62585f901a24d2443887bb11564c840d248ab951a1efc0b280d1122a22a462488ab16361b4c0e6932f03ce04dc0699332a4cf064c00c48ab82ca2a3462580d1189e4d2443681ab234222ac622862d26ba300c61a50378e0214a2455c5850ae6310c62384931155407e9648c4281a32a340689321189d3e06341848a8fa31c0c29440d18c8a312c068930b1636313c48a901f1f02499c9a78c4881a303446278071022a090c80f8e7905220a141458095206e3f5c8048c430d5200ac355913d0fa20caa9acc4e70a49034662580d126162c6c9ac8c49122a407c9a78f80a6b71874292534f8da605ec0b9801907b606640eb530b951a17e40c0901f26160692068d359189224540b2901f01a22c6c0e686d3265e079c06983db003206640b183970405034680f801f02ca01a4625811500e2090c9ae8c3526b618b462280e11da20544068827f051a1e847eb934f206d4d760e9841503d14d6e5468c0390f6300a9accc4b26af313c45492678c562a342fc863d10de1ae493353558326058a9a9d25b097d4d468b78714a69f19b43e9913ca02b0d3480a534d8006193a3d7c7af0c9d4d2e36384dca6934d14316877d188a162c62653278f0a1ec2990c3c5182d4c4e9938c4aa6172a340c087b70f76468443893450c260f6c0fa9309883e48f2971c5cd09794a863878772a4db139c29152678b6a46563a48c16a303495c2d951738baa142c31448ada66e16ca455d30b111d22a699b8a8c914f126426c489f806600dc2df4195832a006244ec4ff0a4606ac41e488f8c664a820b8c60502e1221e97f930888f719bc23d4883816646023c7c5fd0f1d21f6305931290f717e493648778c6a499a1c2c3ab070921ae1bf932090d315dc97142178ce6085a433c24f22e50a9e12b919483ef18d40fb4231841a08c2107c20f054d0aa610782a888ef119423b447988ca11e22dbc59f0b6d086e105821a8a4b18cc29245b58b3e16d22d8c59f0b6107ee31a81fa83e718d40f941f98c6a07e2295c6330a55) (ReplayFast.packedGroup 6 0x307a0d0c1a126394cce003801302f94c769d787750e824eb292cc41b08c12c363158b0c960317dc58044ab8b3e12ac429885b0d7221743c6889b034e12cc3b545c5830249f498844ad8c5e139c9a444ab8b3e17142db84ad034e1edc3c6885d114a12aa256c4ad0972217444c876aa02b01bc9c94fdf830e060c53c4b018be217fc58044d38c5e16d2264c4d3099217a234bc6970d2a17a26a4c6850ea534d63178505266616d20d0c45908364fac1e781a1000a001c0198039008200fc0f586270ede19f43a9865b0cbe1d0412082b50ee60a5c17187290dfe1c5433b856f0a3918ee37986f501d5141e3408d4883430f5420d817d039e07ac2d58013001e0f3c9f5845924fe05941d4876f0e8e19f48ff87530cb6197c3a0824127f618a49cb84e5267635240d0863b1a6a17b42834d359b0a353469a8cc28a0f18c42cf862b0b6a214c35c886f27763f7c2b085630ab6141c5128d531a721b1c04a82968a0f167c283931d15b13f7e6bb85071a8118ee5848d511bda500c6ee46218c5e49620d0c3a9079e0f540b293eb02fa004c2d581cf24fe4cec20d876f0cfa1d4c3a08629272e197c27c93f922e213949fd800f0cb609040f591ff0e8e030422c841f03421884315862d0c7635c480a8d3a8c430f3c1ea816527d649fc0be83a9083e116420d81cf03d603043b7874723fe003c33e87530cb6090400985ab0cbe1d049fd93970c5213948b884f927f24cec0d0877d0bee35247ef80690522188437f93e58e1e1cea310c631083647fc3b78747083e037c37a843d27fe4f94581859f0b6a188442953e5830620e492c93e4a7ff2b1c5af88371a4d3f7e2fb82970d4e3f7c06f86f527fe4e943b58d4b158e174492c53ff9136228c35c88750b6a18f49f2cdd70ac6297a7efd2830dfd352617082268c43188428392a1158d18869508ad68a0f0d348098fed07d60fa431041a19a92141c31781a115aa2b1469a8aa28a0f141c5804d499ae634f465a8d35869a3ffc7f682e51fbd141e2ff8d491b024ffc0c193e4834317fc2da925910ae216c35c85d10306210c3c6889b0ed634f428381a10d4e12e403484dd1a694cee20d93970ede19f43a9865f0c5213e43a093fb0e8e4ceca008d151a12335455b94038c5e4c72a00c77d280618aca0092a115715006a009258a8074a8468b54018302060c21e8b3ea6772aec66c8d191a3a060c99d53ff960235249fec18322994fee3228629272e13e49fcc52d0ee54fde23885b2a7eb001c15853f383022d829f5c3d527d54fc62389194a7df4fb4200457b8af619129f6c2d323a54fae0e9840d03d600e40be815d27d60b4c20053eb83a610340f5803902fa057400991d308014fa601c817ca7cf161c32253e5900e48dc0d253e38c8611542ed82028fef1f9c3fb4eab9d56398c0918f30a7c312642bb84e0a7bf025c1e9819122d54f762c280e102954f6e241817b24894f662a4887aa7af49bc9dd53d589ce03e49bd53d380061f5c89e53d1a5ca456454653cf88724be495653cd800e026a9e5c5ef26914f26189812ea78f4de429453c58de6316a9e1c0b105614f061d68836a77f18b42b1887aa77b4ebc33e81d308721ddc3ba86d90bbe478496844ab89561daa9ddc62b0c794ee618980f3025d4ede2f38208a76b10cc9d9c0f303f11b1621881f68d7f1afc3628664a7634ebc97cc67d0eea4be43bb53af88361dba9d6c67d0ea54eae33e88298db21992327c64f105211da3dfc0f50f7e149a415c0f503e51bbe41587d880e31bbc3048070a7531c4c3888664a74f19fc24553a58eae0ebc3b5513b8ee61dd4380841f227614a2252c4a50bd14e7607a9294a65716c4989d3330a1146563178501266616c289dc8510f9a07da627d13b03e531368d081f698971814625491590da18f2377c0710dde4c4c302891502ee312e9478c49a5f6311e4f58772988b1bcc376848a9887126429d4c3580fe305e0c781ba8f87024c0dc46ef982e4c4c3e186ef189527ae376932a8ddf312431581650bda31342da86b910de18f462180710ad2153c2ad89eb188e1bbc6224c17a6261f0c60b8c4a984b17642f381ba982f310c624862b0bda01c49ae8c350de631142ad8471189e46542d8885310ae1ffc0d5917b273a1dcc3bb85d90bce1d7c20f81bb182e30940349365229931366268c48a74700f424453a18bce06f29cfc68309194e76380870f188e4e6e249926ca733040400c46ef82ea4a2c377848ca6e719fc2465357a2da07a2447c493111d4d4e25a84b91cf14cde937863ca603223439352f3812206e2976c18d03ae1b4c93048ad8d0e224a3e1d3131896312431585ed00e222b40468093010227ac62787c302ca305c3a485b50d7221bc3798c451637158c31e47c3922a45b44f5807103ce4d743798c4501d6158c0568c03186a18ac2f68b1b039618f43e1886c9807063481e48ad989218ac2f68c030d8e22b40b28c1725da01c460186c7189222b4379817509ba1bb444948ad80e2182c0dd887d0bca06344f584e11636160c4568c449d4f21344394c0380e2312431585ed10061bcc601816502ea305c10f8ea725db15146278749230b46142da52e98b66461635c886f0c7944ee2e785249d4f059462280710c16312431585ed189e0f0c3a485b510a61ae40d5889b1d4e1a9c360876b11261d542e684db0932))) (q (q (ReplayFast.packedGroup 6 0x343450e928b1a2521d69d68875157e2d2c1e78cd30eae251c2fc81a107521df468b833908364d7498e8ce3083e2a344f581ef0f8e1dcc283872926312afe0d08fbc90eb34cc43a4795892e1e5403b48a38942040429e4875a63a116422a841f157e060c3ab862b0b3e17e431893ad03420ea421e92c126961a9c3b588991136228c8d0885d0d7221d49f185b1277612a43be8b450d8e2d3a9a5c7570bf20ea49f993bb0a8a4d2c3be8b4f03de4f8c28393190f8d4fce43893190a0e07ba9a5c6f30bf21cec37686f50dca1c3c157934b204e4eec7fb900910da0aec8d08b15151a30529a5c5f907524d2c9f187c72632089c9f8c03b03dd4f8e9a381c503d14d2e5a3854916914c660c187bb254606a41ca806926312afe31585f9275a06841e783a926ba3ef46658abf167e072c98e841f262231d43e287c710f61ae43dd85450b6206a423784b700d21df4667934b19ad4f4619b8460a78f197c3a94eeb812a3baa8afc0df22bd4eb60d083cf263a115421c81e903de4e4e0e7850706a24d569aa93fb06d20d947e853559ef6404c1bd8fcc8a0f00ec283532581b24c929a7c59102a107560ea9354a5af0d4c3a1876ea4eb10bc0c381670396201c92681faa4cf064c95351cd8326451a7dec41b1f6307340f44d438d6a01dc440c79911013236299859a95db139c2934ae982ce35345464ac1a5a21dd255fc18303022cfa4a0c18327e524fe3ba8759275a1dba46cc19724cd235e2f885fb15d9210622a876e8f5f190c2ec92748a0314048ca88410c434abc3b284bc8ba718cc24985d28c2b17c496b85b489d71dbc22a877488eb1624322447380d2136a077c3a907aa06848e68abf15821d5c64685f10c2a03bc23a862f0b3e106c0f78645268603042a2876f0cfa1d1c9958753168a250449f873d0c6a061c2178a8d0f8a1f1c40892a3105e1424282839500a61a4423984e709d21eba23ac6150be2473420d8fb103de19149a1851919f22ac45098d43168d03be1e783d503422afc5608c8d0c2a0d3407781692626106c0f481cf06a23dea077c615239a03ba0b3c18727f103be3a485f10b3e1d5c20d8fb103d207bc3229343038a03042a2876f0cfa14643a9873d0c4229bc46b88d9135a2ba431a8187085e18bc8a68801100e1ffc40886b9249a20b444c85090a0a134c0fd93a508ea11cc27484eb02ce03bc345934c8c4319142a287490be2167c3ab932b14e218d40c3842f229a201c3ff882d1132124c9d28af30d5615ec57b46158be2473498983a908363ec40f78645268603042a2876f0a321d1c7de8615159a4cac56746158be21d5c0b481830c422d945b384ab0c2a34d2310c5f10c6a12ac3108d629f7b17c45068aab19ba337c037862f08e24b9492b85b0991b06846468fb1a57a106c0f780df01c21dbc7cec67d0ea6348e32f86fe99fb073c27c8628991b2b0455f81a1239a4c4c1e78c8d16962da44e6834d0c8a4d0c32185d917064c4c20d93af263a07a43b98459039e1cac59b8351173a4e4c18986ab21d1323655f818715821d5c0d0931307524d0c6918d67191a33f26a6d24d100d348e32185eb15822afc0d0931307aa348c50b8ce3156a350e03793d09a47190c2f586450a8a2afc0c38ac103424c4c1ea8d2315a628b403792e50f6e1e348d081ab114a223c6bc857b1b061aac9d28d338e8e4eba691cabf030e2b043ab83a9191b0d340e5842f0722201c926934695832afc0d091cd26260f545608d191b0a2c145cf93430c8637242f58c8d14c22a3403787c70f764d3a646cac107aa06848e68abf2626361432185d9268637243228545173e10bc7ef857d1bc6124c9898d8503961dcc6618701185b03e45614ac18c8a0f541e781a1157e2b0455d85f3262633a48e683a90a8a106c0f793430182340c616876f0b1215f43a38d0d27e2344a616cb5115763f7c8cb915b15192b0e9e381fa95834c4c20d864303d207bc32293430bd6073c06085450ede0d4428c874715822bc49958af8958303040b48ac31aee2b046b64ac382d20d347bd4abf83424c4c1ea83cf157e34a45648d4d19b205a498e845503d207bc3229343039e34e41a8876f0cfa14642438d4108e23ef47d891ff07ce3e7255fc3cf07aa06848e68abf158617fc5ad93131a46072c66983a90c8a4d0c3218d330bb2106c0f78775083e116464693e3257a037c09b857d1a9630b46a18409060e4ffe07c8f56a7c72b0c0c08a2103ea01bc8ad51cd839a4f8c0f44abf83424c4c1e78abf08364d0c0f78ccf239a19142a280c10be214649958cd0a627074c20681e8957f1d242f881a107aa0f3c1d4841b03d207bc3229343039e03042a283510a322afc0b493ff16ae2d64560c62f08e24c4c2694abf957e2b04995c62f08e24caa9ffc1e90ede07bc322851903a21d240b4940128064af431d803b27fd500e0c086211a7d50060b4867d0ea6197c38b86ff05c24ffe7bd93fb9efe0d8c7ba53f9885e453293ec18724fa4d1a80ac49320294fae78482c12179471e3e987a09dd71b1c2c884dc9db7471c76cced927d63b6c85a82cb1dd54fae15c82c7058a3bc2770c6f50dda089a76dc2bf05823c0276cced920b63b6c16190469db33b8476c82c920993b8615e82bb1dc13bee15c82c71df54e5e0ac819ca72719d436493498cb61d4a5dac00517694cee6428ce70542) (ReplayFast.packedGroup 6 0x34742ff806f25ca1edc035d1a100a74ed40554051809a28641ea8ab7079e33540c18d1d0eae17fc0288e271c52014c67f806f25ca39d43db828b04f20a4442e90051fca40c424982ed05d612bc68790331e7214cc817405380a2013450c83d5156e0f3c66a81831a3a1d5c2ff894d01de0ea402991cd00d6451c0e693e327b6065c0b28019034a02b405b87b703d63fcc3ff845b072a0b94802406b89c63ce41038483011e251c73a828d023a4012029c4a71c52389c50c8183129616b45a680f3276a3ce43e3810f0f764a8c417851f034a06a41ca839100a60554035822f092e475a2f2c5e5032e14f42d0c4f5003111ee29485270926139c23d44a98a9a154c23dcd0919fe036e3018bb880a30f3c66a843325522d32026c3cf19aa253406d84a9009a10cc98b8b4c809b12a402680db066e0f5455b83cf19aa060c68e87570bfe252c4a680ef0b5a0ea41219317200a389c7148b4d08f60e547f2880704da09ec13c924d105a3f4c8188e7503f20144010866d04321a2c25980f90f361f6223dc2ed05d640cc79c81f9026e04ec29987c91d9a39d4687884d003a11ec27393f88953036c19b83d5156e0f3c66a81831a3a1d5c2ff80ef0752107c22a843d169a10e46728a8d0f8e217c3dd92a303520e541c88069045225343b7867d18921d1c68d876b0d4e1c8c14b9003044e0f9c1688fea81ff08a438082ed2809013607f804d015710f45a6404d81fe115402680db066e34741e783d5156e253407780ab029e01ec99640ab883e33540c187570bfe0ea407681f90f8a1f1c3dd92a3034a06a41ca8391003e01a411682e502aa054425481010872343c060894b129216b467281cb02da03843d88d090f0a139c05544b1a43e1b6c27c44a988aa253499640ff81b60f3c66a894d262e2d34219804d07aa2adc1e78cd5030634743ab85ff075203fc0d287b723421ffc0fc82eb072903fe1d483d5156e0f3c66a8d1d0bfe1d5c19b804d01fe059498940ff8306339454687c70f764a8c0d4839500d20bb4172814f02a240cc7f980ad22c1037630184e0809b0cdc1ea8ab71a3a0f3c66a804d02a20374804404d81b60f3c66a894d009a107c219842d169a339493392a71752138a026c0db066e04541ea8ab7079e335468e87570bfe252c07783a9048640147118e1f201203740a78e6f015a12a467f860301fe124402684e109b609ec14386c708fa3f747e58d1b1a1208bc010854b0f2903fe0768183129a20bc41887c70f1a20240fc81a507222d340b2834b01fe07fc0fe8163003112a625384b70976401c80586790a36122a06ece1f1c46060c3ab85ff00d20a4404a92e5201633fc3db84af10b9036e043801b000e0cdc1ea8ab7079e33540c18d1d0eae17fc07785ad0486168406e803b01b600f46848c1d1e76053c0768ffb060e346c7758cff2072151c687810309522d347178e771c5610cc258919e8953060c3ab85ff096e12a49728df91bea4a7281ccfd705724fb47fb4ffb9cde40247e59007096e19cc23c86ef04313cee06d80dd007a00ec01c8087000e001409b9403248a33fc2ca8733052e090434f90390cb20ac479d8ffb1cde12e48034f3b9cc612e479d4ffb85ce0bbc7fd50399e7e402c17790389fd30bac7f454059e623f7417b900ca807307468e85790afe33fc68d86ab060e402c33a86ff0cb21b222d0c007000a060c3ab85ff0752051c0a880ed0b422d3408984330af215fc0fc8cff1a361f1c355885f0f761dac0d2874702ca13ac2ec928e8b43051c07681510036060c3ab85ff0b5a0ea40818d0f08f6139c9fc884b0f7606940b285a10c06120c2df45a18c66060c3ab85ff19fe4fec2498455105e4aa4713447b8c661514684858b0b0a346c67f87030d56124c294884b10be4abc417876b097a168423d5401807200f42df53fb82f640da9fcc5450a4e149438184931a36164467f53f3839a07aa98bd1cd262d4f9633a8296a65b45b49965317a62e138e8e68207040a065c27152a9885a4aa467253e3a28e47340e685db032e08140f385bf015a00f400c53ad83a2073c9a5c08700f6006299ac0ad02194c762a2931d1a06153c2ad8d131a1a1c3c278853b0bc61dca98ec545066e025477586c7263a344c2a48d0d0a36054298ec57727c92c0632a8352956b05340a780d9266921d643187d88a0311c4249862b0a0106862a285490ab62acc557870f0d8e1cea077c3d501de4eb443a8abb16020f3c5548ab5156e068420d935d1f7a2aac535931d269607bc06080e101b22ac43b787470cfa123c7758aaf0ab64caa9a5c9a5151a468443686f32776158c558531d95762afe3be8ab890eb4eb407781a1079e21d420d935d157e07bc0f481cf06a24c7407080df268f3e749d7531d9a36339420d8a19263a116464191ff0626334e7ff900307ce3faa55fc3cf275a03bc43a8cd503423ef45a6935d19ca34546698abf0c5e1bcc6844cd38f8a2a3255fc3a903424eb40778875079e33541ea8d1d16021d5c20d935d19ca3ef45a683390ede1d1c2178d150d7216c40f785070de634242388cff0d8e4c643e38a8c928f176c2f284de90eb06849d68875079e336468c862b030617e41d4935d1f7a33a45a8842f03964d1c3e287c723421ae43dd886d03524eec4a38d330b61251e2a2806908de12dc68184dd0d8e347c2b0856d0aaa)) (q (ReplayFast.packedGroup 6 0x412483282c31db9387e2f185d90af2136270dce1b20fe0b0478d4e1b85860afc7714df9a1ae3bdc16590509beb04d40a1853c99bf092c128905a999f1ca491a47958f2a34a2493c6e1124e0aca5d4c99b0d5626024a5c01125a1249e00a92d08b7717b48c2445b8ed23c421fec5ed27ad0f963bb83e524b20b3c9de922a87cb106c49f83e506961dd42ec920b07fa4ec423485bf02ee117c23083dd009a0cb4489834d12210f9620d87750eba178c2ec8777056e24fc3b784670db20f94230872d0dfe1c542b984f10a7a04d428e85bb03dd0f969d887750eee106c66f82b70bbe4ef42ec893f08ce250436c845b199e33441f28df50de6252c90589270c86233a493c34d1752249a6fac7770db20acc00a93b087cb0adc1f283e71bea0b2c9158ef29beb0adc915904e99bf0adc3bb87750bbe106c9de85d9127e119c4a086d908b6333c379894b19be1df432189692761337e4b593b099a3106c49f87750bbe176428d921f03be16fa667c6d9056e1bfc396922b26de3b625dccec5057e3b0a5d4c42d0542434a4a5d20b129625749d8494ba77a252c1a6896d27612afe07783dc929725449d84949809a0f724a3cc21069a31024a1c42f085a2caa4a0c6d90d0224ee22d822692730ae415e90630a0e3c2a467c9590efa256a453c2a10f612266420877d2675210664182a119c920b6045807f0031202637692728f67095c81f47b18602411a028c1cb02ce10bc028479b85423fb23cacd270efa3492345cc2f0efa30c2271c4e30d1641b41bc8f888d170ddc1ba8fb489c744247d5838120c512be2578edd05723bf2257c2c1057a415a241ceed21620b1c824445b80164b42028c80110160fb2026c05101560134077845b16a223ac3be8b4f0dda12ba22dc0ab009a120c4a8877d129e10f422d44c38a4e12ce308863c890710f407787750bb21ddc36c92d108cf1d4433f928488b70ce492c439393d61dd2108c617105d072608381050031071e01f80430b7d068632e86610e2905b6387857f0e750146055804d08b612cc3be81a101de0e4c22d80ab009a090c02884e302da4ab4275893b13d505b6055804d034218b41c9818708b61d5c2fb863101de16b41d4875109864d1441c886d10e246843ff87bb042203fc0b6841f08661dd43bb8927090505b600f931103f218640e481c7009220bc0b68467264d130e07787510e9e1d1c055804d03420e4c2d285450a92130c3e3868b26220714314846d18911a2e20f84330d161dda261c45b07261d5c055804d0bee0ea442f876b0d4e130a345c70f18fd138e4a793cf19cd014631681870eae17dc2d683a9253210bc54687c723421eec951886d03520e541c8863d003e012c1a785630ab601dc028879689870ce439d870f128a49ca0d0c0ab009a18b41c9845b0bee0f5446793cf15562a348d0886d0c7a1df455c8339034112ce22d80ab009a0f542598ab10de62afa259c45b015601343be80ab009a03bc1c9818708b61d5c1d484c3129e342c9e78ce725322a340b287c70966036c68044b38bee0ea43dd81a910be253c9e7863108361dbc37e86e90e8e1dac259933b055e386c41744c38de6130c19c80ab009a03bc22d83930eae17dc1d48943279e337c94c842f151a05943e3885f09c61a9c361876b09521d1c42044e3a632472c62485c2898703bc30184810de6250c257c4a908aa11ee624876e8727116c055804d01de0f541e78aa9127211ec667839319a2490c3be8c4919ad0e4e667862d0c0624e424093cf19960e4c22a876f18ea312443d856119ad0e4e31689390952335c2b0839289531dd424bc77709071c2c968447b879e24e41ea8aa908b602ac026877d19ae4f3c66586f319a218b42ad839390f631d2108c20d04220e4a22dc0ab009a0f5455d83cf19b203bc1d4845b08f6120c0b284a9083e115498891a110da12bc26184971a3d130e254845b015601341ea8abb07520f3c23d841f26223364241816508aa4684436931d095f17e431e862d1a1a03840f744a980a6116a24bc5670ac2340c06d8d0c890717e493e8433190d11ee22d81cb19d2103421c93d088b702ac02683d515760f3c0f8894119b203bc1d48a1d090611ec22d86030bf21f1c8d087bb10da06949a281650c5a2ee4686447b83e211ea241c5450ac615b42b485571a1a347c6818d130d8e180c453447b943a2d4455d8d03232e17f40d487b72342116e9da8c86840f1f2442687c70c6a081a21bc5ff0d5601bc0d488590985081e07a8493105e185c29240ff8bfe0692055d30b01dd01ae0e981ea80a7106c9e8404d809a320a028c7b302d901361ea8ab7079e33540c18d1d0eae17fc07783a9009a286402880ab19fe180c07f83131a361b1c03587b7034a06a40b2806900a64f84687405381ee107c2548207100e0e54176847b10a21f340294207a49a014a07fc051083e013450c83d5156e0f3c66a81831a3a1d5c2ff83a901fe0e544039237249a06949da81651f7a2d3207fc05108b203bc0558cff0c0601341ea8ab7079e33540c18d1d0eae17fc1d4820711321edc0d281a902ca01a407f86a70ed61d1c94740ff943203fc8068fbd169a03cc798810f093214cc27040ffa0161c6417980ff1a363fac9f0810f086e45fa103c051009a28641ea8ab7079e33540c1806a815701440268a1907aa2adc1e78cd50306) (q (ReplayFast.packedGroup 6 0x182c4938177099a06eaa15c5650ac2152c52b5369a6d212f2742c927284a3a147c05429832202441e981c091db23b400c5427831e02040dd542582ee4a3a5d9c62908da2eca9e3c653278d508e20e876ea7ef1d7c3ac83548f7b05a43de53d18c5e4fda9dac19702b200627f2c2511fc901461a68050a4bb17bc92e47bd8bde1ef28abc5ff22ad4b9636e93d09e133c347844f3b8aaa3cea2ddc62b0b750e3e1bc838e999f061c9da45a38bfe4b920abc5a302ad235e3498cce8747018c1d141ad80ae06b210bc5ff11ad082e1058216a81b0b3c91653c982d217e431585b510a6468498852e98bda18ac97445a18c0216fa240c603090115062a0853f0942168290bc5a5242d4d86314926781724d8244ec4e71139455e3ab83b90ed5452603793c8a0d7139c7dc4e97883a499a475c41b281a07bca0f800b002e05f4985846908365034005941f002e198c74b835703d607149f992d30cc2197432b920b07ca502c8a4841f044e1c548ab942311d623ec47b88e90e0641aaa11c6610cc6197432b93110f8e4a8c766896b129e26740b3895aa84302542ca540d8836503274bc41b25a63a5c035541f88d2249c33186570ea64ebaa0ec1df26e9506e32e86570d9e3a2c365540da81a118aa0cc0c103dd505e3009284a82b11a4235865d0cae181c2c784d909b6025436554138b0a1472a08c4e31f760d747c9540f8502088a8abc8e311be1df44704e978cc2195c8ab4e8b8b224fb2433c7b31d2e219c822825b1d15386e234846b0c16137a6fcce1b1bf1503616e86610cae038419e86fea81710641988462907301b441c54098672118a1fdc3fb0c51452e305846908d61b1c8a554078b4e11ac9e0c75f2781501687a8f6905ce4352493c605124d500e23685a727f3073431453ed88d211ac049860b09b54ec62bf929b88da11ac94d4e978f663a5c82f824921354526945846306621bfa766d3b10f06199449f897b22923ef438b846908da11ac00a801108364ebc0f78ecd02124fb40d0853d0a3216749228752a7db1dcc3a985d90b7d4f8628393549d9b457c7665149a29219929e0c1910bd145260b2920b07ca4ebc9de841f087a452447e895d12da1d4c0bb93c111c50ff61fe81f4a7af11b42d393cea7a30b3c37f53cf83a618a29ddc0b108014ec6332893f133544360ce85e8a1073dec1b58f74a0f30fcc1ab506ba0d6420c83c8363223d420e1ae835b210541ae835910706de44325d4c41b08c524fe3bf877d12ee0f9421e88f9126624fc9d893ba927f1df43bf897707ca24cc008920b048210f447c8717119e11b423581a1277603b4079853d118615e4364898117524f3c22c8337127d4f3e2fd875707ca10e44b4843d11f2106c9d784630e8e0ea44a6876b11fe059a9ddc77d0efe25dc1f2843912d210f447c87172416233c93a894ca76311b423580ed01f2150c4c6461f92e211c44ba43ef879603fa1f6c3ef0c3e0fb29cbd397181203cc4f7539781f203d44f2532b800a0034075448f807a19fc2475327800a001c089531d81ea32ea058c0b127d90a9e10682a6a633196415852ad8cf600ec11152a983964c42280c5fb0a010a2633d8289006a088a3ebc7990fad4a9e32c86fe864f0af4193529d91f625ac41b8998a4fb2ddc2388b70a4df1a7c11d526781be07aa92cc05f0471328665080f513f9490e02c8238a403045c06447cf8f9e465a8f1c04b21a5475e34f823ca33f1b5c1075197809e0bdc869518580b2006241fc83f10dd434e3478230a0eb02b408550478bda4eea81cc8630fc540ce2a489dc8fef02a417383238fee0c8a818c69f24010e3e1b8837521090e361c785d1071906b60d69396912f00a423b8897019540be032805f0a79402e36e82cf24450c9e0538326a00b1b6434f872b0a661c527fdc02722790c9e36b82e9064e1fde3fb820e9fcb013c34682eb064e478c1184fab9fca3eac1bd90629fcb0d941b18f8a9fa7037c0f74fb98926153c292406b882a01aa1d1c5e70ee61dd434f83a304813ed67da8fb920ea0da48824f099e1236f42a78dd29f6b3ed47d9837520d13ed61ae835f1f213c362b08f0c9e77152c2a88dba9e1b15542b38db69e1315242ad8dc29de714ec2a1813b0b393b962f7932a82b7056c05a80189dc7171c2e7863d24de07d276ec0e903d93a16302808502f206ea711c1770c0a16fc9478683265e079c98f80d30916024c05081ba89a300dc33c84d10915334636e868105a21bfa49fc9991336256448589330d5a0edc11590a487cb4ec4234841b0eea17641f2893f124f05dc2df43e587ca4ec4330865708361ddc90592590e5a117c37f832d07b9247e48f9077208a094c742491f923e091c12f8e8a923f3a6c12490a487cb4ec43ba86570eee1bf41f293bd124d0f9637e93b10016195c11386fd19a2106c37993b10eea005c1f287592416247c71193bd06b1247e9d8891f276224943ba85d90c861df448e4ecd81c21bfa743c33d08c139f625386c88a03156c2804e7597aa1aac5e547b38f66097412882671cf91ece3d9826304963a1a3d9c7b31d0138be83082cb1e1138ae71590d921020ae487c4e2b9c560aec16290529c57417c15f90ba9c5338a48408f1d058e43e2714ce291e0e0b147724e2985960b2482f4e278066027a711ce231c4e43041658eec9c4f0afc1608f0c9c47) (ReplayFast.packedGroup 6 0x16faab6c5190a2614eaab5d1670d9121fe411887eaad303d43dfc7bf0b9e14a2ab3c0f322914cfe99f81ec8d8b072c362456f89e215bc621556589e21c4caae55638b4a55862d48752aaab01bc09744b38f924684426886d09661492a98c4312aa931260e98415253e498c9eb86f30dea4ed462486e519fa553c8fa85a92a61557e0fb82fb0fde1f22753c7730eea1c0420f84c303ee184c30e863d1d4e149aaabc5570c5a18f443691a10356555a58dc62d1635557695d8664aab7184c31e55598ebe10ec3bc555789ce313e07a8c4eaaab0c14aa9c2a105f5130e3e491a1109a21b426146c581e61b12434c4f110d155466af8ae919e9553e3b786ed0ea5532ea65851caa9b124c0e58c2caa971bcc6764b0d82d22c32aa4cd91030221561e28854aa77159ca9d55478aaa363a95cc5e1031e4ae2aa2c49f0bd1550e37692fb2a83458c9395451a8a23272a9fc5670ac23632a9ec6f312f154ee2a78da697931c049c24a7fa7624ed21e1cbc914fe0f0c5564bc9878a0f345e45535a2f254d2a9cd24b231554de1d983cb158954d60708589267a189c9b954eb882a074c99e94eaaa671d2443b4c8988523222a98d187080154be43287e29f0316fc7c0928eaa5b00fc10f43c9877e0f241e58a7caa57061c21481f8aa53093c8f15527865e053aa0dc2332835549620e9444aa470e643ba48a39146076a8a1c4930a8e12fa41ac6ab09ce20d25d7c18708662eba3c5c1870866450c115878a90b3069c42c92f683e721443e681f29587154424980f91585548635586b117d510360e9840caa3f0244a8f440d881a4cf2a8fc33b02a14cfe313933f22d9547631381ea958710c43818ac28fa3124c3e8515b8302456c0f9551b8a923562a8cc0550031545e3e287c910161fbc1f682f9069608a41d25515804208629b9d3730a39544e2c48640aa23468c09754d3a9a607daa87c30f025d32262158c88843719b410d550d812a0542a81c05f02114e6e238950325ab151c9cd5177a2ee268c18889b688fb11f44934c179c4618140bb892703a2073c242801925aa305aa85c3cb0b895426188830f1435541e07481ea989b313440955058a6217a2554c3b3077e0f2c5544be78d5a1aac5f35503a98653eaa80c47129f553fe69783af19e953f65ee86ad1ad553ee2f8862f0b6132ee662870f19754ce63b09338a9cb03d427394e4a9f30adc9b754f7913e06fa208c41103d953be305817727b6509c493846929dd53d62238774a9e712642bc9432a9e3074c20a81eca5e70f4c97954efa2da388aa76c0f9227553ae95e945329c553564338802908b1594063884529a953960fc937929c953a637184f8a9cf0c3c0964835892620d2a72c54d0a494e762af84e72739538e94f867d0dfe4e0c36c94e18bbe1dcaa6fc6510e29486e235921a8263157c0984845825a1eb442254dd878a0ee466654db8f4604b296cd33301a64b62a6cc67f0cea1362a6bc79f0f2d53562b280c70a09534e8d1812ca9a302548c547db854e012c3ed54cfa99e0c4418c8c0ca99f33141818c6ea99b2efc181880280cf019c00c477b8eba1deaa65c62703d93126624929e8007000c3f054518a9603e4a284067832a08cc03d81010942019aa64c54b01f207ec9bc9450a98f1dbc3a79152a98b4584a4e81d10c51530e4268856a98305442998146a97f10ac2128c96a97b44841bd907a9f573eac837910106d23edaa5dc6570cba1b22a5cc46d09ea4982906c293241a0a72a5bc0ad296b0154084534f81264d3a5d4c0ef066e2ea2a59c0ef065a118a456c043115952c624493a3008207baa57c72b0ee552b633f8486a957492c91a54a9a58a04baa53c6530cb21b2aa52c03f0449528e04a829aa94302b4084549f82ba0d5a031c2390476018c91f549d817a0ad2284c49d242d140e28186110a11526e9f081eea93310e4a34d4690c85525e05c84f8a92b1c5c3568e74a92703cc189812ca92314bc314548f893a020c26f548d94320c7c5e9548b830220aaa44d1b726a9521e33e867f0b8552168b681ea9d0f103421c8e86a90704040a7539981fa4e62a40c5cf0a5551fe3428224a8fb02bc31d5463a372518aa3dc499242d51e621c8776a8ef105c7e9547588624aa2a39c41b25a551c60b4874909a51b9e3738664a76b1c3c62353b383024eca102c1cd228e081405693b4a8df4f7c3e1452389be148c26e546d81ea44eaa35c52d0b3551a62ec8774a8cf14fc2a184990b3951961dc92f0a8c7472c2e154618ab62922a12c6052849517e07981f68b6b1d242da545d893a50caa2dc2a107e1516689f8d238caa348aa2bd45707720f1466b545795720ebc5635455913e06eaa29c1d301be10440f54aaf877e0f2c55754518e062bb2a27c005000e0422a26c4e701ea07cca25d3790a4921563178854a89305cc0bd8018a88f10940c092a922b249029f4c1e927d207aaa22c1d101aa07aaa21c46b0b4e17a267ec0130b5633f2a20c0af03d550fe2d280aea87b48d433a92a6a877249c3028f81284902862ed80a0a87312842ca460f8bb2179c3af860ea86f17542f081ba8317062c0b154358baa17840de53a18bb24e82973c18f00cd1f0e305809325ce1f0a05fc1d109ea02faa0dc49d00cd386e049941b1c3550ce27084db0cf2224aa18c05500620272a17c60b037606f404b83d8a85b))))) (q (q (q (ReplayFast.packedGroup 6 0x19144f285450ae201bc6088c090d56124c97b8833234206ac9bf8b130f5e1dfc0384a55a7ce085e10b87918c8619142ec94ae842f301c3048a85181e304410b89e50aca4c2c9a18c0b180a1aac037879124b92936931922b0ee5291609a82009477331c21e8439192e10ec6478b3915d2320a0dec60502ee249c93281b9037a07bc01b92b884a7097c129904290d7300443594bc945b0df48314a2186ce41b250bca1706c20ddc8324a17a0de0dac8804435850647120aec15d227e10d41ab4a0388e24daa252c079012606c4252401f803e19a425c85af08f221fc35b483183a6461a2e9c4930bfe174c41887690f1a2e9a4fdc1cd2bd5081601c82048223044451d93bd136527c63ab878a939b124c61649b3936604449058a3a936728b44d989cd1442285c5748a60936704449668a3a918327ac30bc72d0ee504460888a5d0f022982088ca612bda273408884250c1226cc95487c9109a27c4526877f14be4b2c2bd8a4514aa190c96a85d92ad10446516811114be1dfc5304111abda2734931857b1442295450189fb01f229849658a450af6295424995ed139a061c31a85fb0eae4bac460861d0c2e0442460d2cb148a15ec52a84930a4a14ac2a3870111822932975c6351096214441787cd25d557b60e689f12bd7190c2ea85d90bb6574481e55e98b5217a2040c18f010245aaaf3c183077206924f8c9f114c1578e5da810c93e3578c50192cd277a482c4e68a2d14421bf44f882a114c2285c028c40900a1230646095e58dd257929fcc7730eee177c3af93f9088d579637c95d6abc728ec3bf86f314bd578607c955eabbf0ea4231489f913e3e02327c4650c9d5776a4385c3251e146c301939486ff0dfc7bf902d06f240621bfc37f1efa0dcc7c1437f86e20dfc811500d856e1bfa39cc73909921b427f4c36906da3f6a3e7c735246908663e782189fbb3f748068fe91e813f76aee82ef05ee3f72aeecf3105da3cb2aedc671070200ac10c47d780461f5c03b40018462000410755d98e1e575e9688772974f17f45d3415b82a205340f581ef011201f40ad55d58c5a158c9a25535882e03a49f954c3a7a2530c2925513aa2654d2a6dc0552669512e7be927f202108260e682089cef13ec2d68471296239da3dfc0f50f7e536a9b8d37127a13b8e07c842b03ee3b8ca2555d38c0a53bc60b8e84aba34d843b955cf8936137aae6c015001603aa341c6832729572e970835106aa110c3ac8774ab93003c009810ca817514c06f947728160f541988093028e105c0ba917f2b11502e049916b281606bca3b47d78fae082aa41c5792905571e3be8b908fbf1f7c112867b09bd533614e829500b20902184d4cd06120c5460655c5888607643ba87770bce46bc10455c3802a003499655c18be217dc68a55bf99aa320cadec22b17a556ee40583eca92b02dc1564e75a92a39d43588d00ab73031c28054558c0a05e4a2a55b78e860d4aadac1cd2b420ab40eb85e1230d4ede0e58187085e07ea411c66b054e11dc41187dca2433f4415c8ff0a21f015404d8007021944269b093b68b97172c2e784c097fb30346088bfd162541b6890906d221e0dbc8845121ab6a42141ae9120ab6b0d6c1b1907aaae706e40e081750bc2063cab955b3929e43061508409069a430281bc175206d56c61e88a7aa573073c95c55af8a7614fc2508108ab5b029406655ab809e0bac11855a980b209bc04f55a7a0b241dc12890409f173e2c1b6907aab4b3f6c7ba85af1fa9568e2248aa9228956860e68e96989f06ac8d08c4ea29315ac8a455558ad25552acfc563266e333aacec757076e2eba4a4c94907b556461e892daa5d718640fd4111822207ea84ec5572b22130c436955a9f2b0dec1be83631f2a427490a90949f7712e423b4fb785a246fa600cfb71f760df47c54217981e301c3048643261645e410b85d90c8a302c60287730a8a15f435584710e02302496a849325d52ffe380939a8dc71b8c1584bfd97fa567c6004bfd97fa56749058bfeab3f4ef4acec78100e12ffe5748bfeab37072c21281f6ab330eac22955698e021dcaaadc1f903ee172caad47bf83564684ab444c38f92130c42685c70a511de607a91a103564d6c20f87790e021efaacbc0f32a612afe55f83da927f195c49f52678c4e499a9e8c5ef27a150c60999430a84f182ca13549d8dc6527244cc2b7113112ae2fe84aa886f15ac21b44ad8aa212b2103c553040d4cb69fd932c8bcb064c2f2488f8aa6223a9b5c5ef26d54c6e2a3931a927f197449f44b38bea15a407a84b2ab2b29043c18a669bd336a43c18de8ab2703d40798cbe83e703d40f9852693f710a421589fa8967124c25955918aae4d6aac7c0f91d4d56361d68b0cab1705a42dd5589a40a0b8a75aceb502463d62ac3c5ab0b520d52abcc0f92af1551e2aa80f90e06130c0fc553baa8e54ec6ca55478ace551aac2c57302950ed603683b50351560e008801508d6042429e535b8356468407a81f903ee173c9ad5581830207e2abfd325237516d62fb85b4a9bb537455683af157955f61df83cb1561539e07994e6aaf7182ca0346bd8d821af2abcc42b03f155de06f84109a4310c469046bd8d7a19928f0c5a723c155d618b812caae745b431455718cae198c3a945b58c5616d2208c1d308210fbe0c083eeaadf1b1c26c4485890a) (ReplayFast.packedGroup 6 0x5dc0148d4719e100a601481570f0228744a892ed05b1055e16c893d25da283a014c029041a1e0c3c08701262a055c68f420d80521c04625931518f21c0c67a81579a6e063481e93f90dca1bcca4b4029989630d416c8165031a40f4076820d18f2155c3c085bb25d2411c436886f10f206ac3d685290a4e2bb42e784950c3a13bc0ab8029004604aa0abc4650cde11dc4108827110a1d2c326873f02ad08366258557186a0b640b2818d207a03b49a0841f1a4e0c3c2dd92e9208e19bc232886d10de21e43f581ab0f5a0bf417d85290a4e2bb4a87812d041a1a4402580a70b9e1874276801d0c9e11dc39f882102af055c3c24d279896155c0c6903d01da4d0420f931519b633dc3be8cf50dea01c418282a105f61fc44278aed2a95312e69b8c4b268130d669b9341186a312e21e8cef0f02344a61ac54f094e30d43c1878105b205dc0b28d37031a40f40768d271a1a1bcc68f4c35a8064d0421e82d902ee33c49768a0f19ee1df467a86f500e256e4aa547398dea1bcc9c681ea85b33ef430482d919e633dc2fb8d3719de063481e80ed2682107c0e6931519b64b84a178ccd18f233ac61a88491096214440587f30efa33d40f481e70806107403882a107da312c39c8a0e9897124c3ab8633127a312c678859f060a20bc1c5c38b05f130d62a784931f7214a4600c4e50e024fe216cc2d918021e040c68d0325c250ba600c1cd03ce0b6469b818d207a03b49a081cd03d2300408a8569266a01540dd8c250c0a4c5461a8d478f02346261ac41f208e1e044368773083a321c6108ce90fd61c04187955298030b6439c878114391ce60e6818d207a4c7c0998597984a50dcae842d99a6e18240e6894d262a4b840f382d914324c7c36993250a23062c67e865f06a50b660e686091a3a0634970942f19fe33541d981e9207a079c0569315190634dc6878115061e154c39c8d47266a001402a8c350c0a50dc0e681e705b230042cb42d9839a079c67f8ce519060b640748c1d055a18a4150851121723a4c14690e285b3345467f8d0901d64e8c23882d921fd351e69b8115031a40f40e68d4703711ce6a178cff1a3a0f6492c8bd32b7e50d49d090a30d62425c39c90a49a8f015469fd33503cd34dea018163a5c24c549a0843d031a40f40828c8b24c207340f381630baa17645d695d09a5f50c40f34d279a32344c681849309ce530a66bc1ef22be0384691408980fa0224abf4c9190a606ac96a4c31806a06e25edcac72346539a5afc6c50ac64cda563c42b28bd288e229924924f5256e0e991e8832f065c2ec895b0c86353a36fc06f174e11440974197832e34bc36f91c51a9d22a60c6903d039a22a24adc197238a34ba41cc3bd103705a42e246df99ae1b7c5af8775083e182456381971a5e4c2c6a995331a951b7e0cb8d2f19ae182456383bd07b627ec32188470c8a11d42ed8d370ae2288c81e806f221e39c22dac6df09f115be3d5881a832f065c5af85b50ade288c8bc8d531a6e11d49858d3f295a352c5d4847117b61b4435890348adf106c4ad88391a9e065c5af92c3158e0f9420f84391a4e4aa43e487a90f8e1eec64880f3030247342b78d3692b74b0c563819716be0f9420f84391a4e4aa48d0886d1072353caea8d3f192203cc4ad8d47213a1c04af2456fa5862b1c0cb8b5f07ca107c21c8d272552468443688391a9e575469f87c90fde3244079856f0e0254c437e8c30a39b55545d382ff2bbd20e69618ac7032e2d7c1f2841f0872349c95487c70f7606046a993431a6e515c5d34197883610f48a38197239a256c41c8a23264a4fca41cc95b087a4bac22f80ef17b61ebc6a78d4b0c560ea4230914702fe4b0c56381151072158c69f953506854bae9f1820527e54b0e9618b5f0c1216d62da8d4ea587063494b52b7814207022dad3bd0b69497607081cd25da079a2dacd270396335c6a985f72586288c92e841b0b6a2b1ca2b92f68b6b354c92e841b12b640dc2da8c17982e53bca1d45b59aa649749d787470836072c66b895b1a960f9420f867d0ea616a43a1949b02ca4adc2da85bb10a615148d081f701da052407080df28394b0e92e8d2726d6335c20d92c325d64e4c0f4536b8396335c2fb8ac728ae1e04697841b25ef4ebc1f28747083e2c342e28d4b02ca1d3c0f781e923324f82975d2c3083607ba961ccd702ca05dc6a585b510a646849de8d270d8a324295cc65b0e2949763c08d2ea38b1e046a94fbb8d0a529265ec66b1f750ffe0ec844307fd000634786d705e60002656ccad0aba151c65e4cad9962152c65650df846240e43594e93a1be12e4749477b847649bc3bd516f9fd6400c15f8fcaa2d7156c82342118f9221343e38635092603e4108852aa0c7025c8b54163837600c400c85ab02c60d4ca1787590bd247ac3b94c8b831e4e3a644d1b10dba48c41594c2d885210946944c0f82ee4b0a606cb4508e22d2a605c5a906ad30265208db5062632a2603ccc9061e299a602c17501b2079a600c50d0c512d4e05c810c965f3b1c08b8e6e965b365c3578db4950b2a145978b5308462cb2597c421084e2cba589c1cd11e245b2542c425191129867e58feb05823b1a52fc6712a29297664a8b31085e322a52ad16f0a5a13e24f2c1fd2921085e10b8c0c906701bca2342178c122a1410b8847180a17f452a8c0f08ea)) (q (ReplayFast.packedGroup 6 0x55c1d48609183a31bc3af926325c24a8461e8775042e0c245928c63080a107c0e592868d533134229459782ae200c1d4920b00e2165c54d8609184231c43af92630f061dcc62092e10eea31cc38784051652107c63381cb261a30422cbc1572416067c1f041a7a4ae069a036c06d073b072c8ad4157873a055c91e439d873a18242cb45b78be619322cbc39d26162afa1cec157073a01c42cb8c710efe1dd4637891d13d5165e0ab8775073a01c43c1878118e6161e49289ea873b0f940abc157009a0f541e780ef015611541d48459073a10e421e844108f61606473891315d22442220c92508f50e7622092c10739110654d8a970efa2a621cec76f0e9e0d4c966838318e230cc5948c4125320594a4d4383a59a22043be8197164e2ba461f418580de52a45d3415782ae061430483da830b055c0388a5f07a60e5c1cd839d030a1dfc1c18a8711962a6496592a10ee62a3c54987012a862a543a4939b27ce2a421c1c3830c0245d4a21841f088211143b985812a862c9a2c0c6410a6212442a281810b0e1604965858f18ba3194a7289f48b0f1c04aa18c3f18ae55346324383883e0e0c6358441088a1dcc96592a118762c8c3808c5318c2072c0c089cd070b1514322438380e2107c3228545070605a4a9984450ee62c9c380870f2596161c5908b1d09da2c7a1c1c41f183e1104222877325964a8460a8b150e02306460d81cb030227320c2c07118422a6c0c28c6d0be611042228c410c9a2ca20c2c641030a45d20c4d2f5025d06162488545088211143b98c41165214c40e594ed18cd055e038841f02ae0f4c1cb844125c24e140b18925184231c454d8c4116521e0c2fc864d18e6550c63641638efe1e046378c1d152e247459295432a6631a20abc07114be107c1d483db02ae1e043c18925184231cc6248c41088e303c202816318da319c2cb89f7061e155c0b5c45324d6411a0abc3db00e2297c20f8c71123a1dfc6378d27088630f46078c6918e230743a485f107b60634617891d00e240f40b181cd02ae31542cb8c6301da246448d8243075227cc0b581b300fe34fa0abc18d0d8e50bc0b28157070a11bc3fe881f0b6d05ae31987490be2167c1a684050eae124c2a98c250ee61c04294884910961fec405885f105e0e141c183ed274a06140c4816b05461aa49e94c258bbe3094314816509ca0e14292884f0ff9165e0e6818d207a0244976925d0b2d303e30281cd1c46303a693cc49088d338e0379370992310542234c4b8c5a18f252fc217182218dc3c08071259a2ff2440cc2f164a2ba461e4649809212e403b88810c9122161fb921e90c71b6439686fe8fb356bc08747d58d1a1ad481c91aa8e9700f490e936e805b00b490c46b7856e1ed202bc05703620262325c6710972098c52f87d50fb22214431874b0c961ada449c03d091646e44494c358e6a48ca600c68d21bd24f601a940e9153527c8cc81e6806f00dc9d3487990f23f241658ff090f30b0c1608fd090df52940f74827a38207ba39fc2b7238116be7fc82c3205105560aa90230ed240ea0aac7670eca408200fc2b702aa1cfc41388390d021fac8a08043006a007c15e8f771fea39b4091876d1ffa16bca318110803f055439f8827003e1db476b401f82aa1cfc41c87eb006a39640218ecf056e1a048a08eb70b5e46d4121886f02220c5c18d81291da2007c6d68d1701de0de4764401f8e561ccc76a8ed30d121d9400f486f8e8e1a048a09462907320e476282b91d8520e616382bd1f91209e3f982c910430af47f847f39d960aec76247eb856e46fa39fc1550e7e3faa3c2c87f0c911cfe76382c11f960b0c80182b70d0245040f381d1039a3de43b6822728c6403c0028043006a401c2d78111165e04247984155856e141c39f87f3104207940f181550f0a47a437f8415015e1db40758bb30c525774018803d0fd6209c8078fcb070216bc67182a11901209e15c95a51cd6044408e81291e5614bc7eb4821a2de0aec890415582aa1fce71082b91c2d055615b81e50f0a19fc3f5867d0cce195420a80af01d600241ab87f30572403c0aa8ffe8fe73f6c0aa8fcc8fd73f5415c90068f0b3de415c8f748e9b129c04d473f8a0e3fac7e482b7058a3fc40f28f771c3a106c057876d01d63ff4aee803d07023fd42d78111062e33c20aac5af005a055439f836d0e991ce618b84528d231b4c992466fa51a114a327c40728b5193621281cb1071172e33984790dde082a277d36d013600c40f344ed99224f421c5c56b277203cc3d187a723424abc2e581f8837f05dc30281be841b10941d987cb151900a60c686090052083494b8cf285fb124c2a98528841b1824014820d05b3346c3bf8d1c841b182401492e119aa4c5416c8ce5129a4bb450c818d207a05d4641830f089205dc68a859f1a6e343c31980ed2682107c0e686f50e7230742018d1d108257043ab82fd19fe124c2a9820d1092212c428880b105e1fcc1c583ec85fb1824014894d031a40f416c8175262a1bd460e8841039a4bb439c81e5292a4b842248a191a6e182c17e800d00aa020403083d90d8e13842c18d091766031c70342fd8c1200a44a6818d207a0b640ba93150dea307442081cd25da1ce40f29495143222a43798e07018e3422106c529180214920abc60b012e523c26f85dd115100a60c6929705b2) (q (ReplayFast.packedGroup 6 0x3f1a220c16528310e4e73892431fc10e0e80892c7203105c68d1914881ff0e4c038817101fe4ebc2d69571011a0e0a07fc39300e2482c07f84410efa30cc07f8171072601c4220877d08fa11bc608447d8efa4b34594446f830e0f9420f93bd0bda551c62093af0e8e061c1f2841f0c5617b40e58a8d07fa1f142b0856d0d7216c42378c6718be4a2c4fb4441872631cc03893bd187e4b34593920b0f16065a1c9c0ff0f060e4c3c08c72872703fc0b8839318921e04608870f18ce17b4220875f25c22ca4ac785490de6317a220c781124a112422094f50dda49cc2d4878118661c3c04681cd1842251c1d5901106a2004c5d944418f0230cc6088c4108461c3c63389250e0217642f385e30eaa1dc424b9147165217b40e58a8d030e08441fe8c590a8a152436084d908fe317a1c9c0ff0f02161c3b9417181fe02341c9817118da245c3c0877d00e231ac1c1c41b1182118a0b8c7510e9e188422092cd24162ff49de80ff02e21df41c18c1e82e30f9420f92cd241624946198b2918e6061c0b8862d0c72551c62f8c67275257920b8d3bd18824b3459481cb241630cc0c38c7307ca107c23e80d10dfe317c0b887730db653242fa85f90bce178c6338c59153650b429d447da77a31049668b290396482c6198187124a0f9420f95e50e024ea46338555139a21ec62c847d153505c663993bd18824b34594920b1866249420d85a5011a03449ba8c5f0ee607442b0959f0bce21ec4fb8171153511063108581083611022c0d3bd259a482c20d858108f52006316959e8b031604487462181fe01c43c08c21124a1d3c3c18c730ea249cc9c28c33075611ec04684152b6e251c808439381fe18843b793af00e21e043c1892518e627ac37983930dca1dcc9508c5f1822550c633862d07e61524620942519fa2a6cae5887b16511e2e5748c1e8c4303fc6368781151103fe07f8c7082c7188442540ff82c64b3403892e1185e0ecc52f891d011a307407f8a97181e31a43a48c2f187a30741a690232b6e404207fc16325c230bc52f8c3d183a0d349668071080a1dfc63782170eae0ecc210891d011a060c8a78801100e1ffc405923710260fb407f845302ca05a418782e505ce0ba40e68c6913e62ebc2d29543263e4d849088f2c82c7297c60e8c7102c6482c440416390121d643ba841f02c61d0c6098701183a31c447f8a97078a17fc592818114be30f40e580710efe1e2c637925f0b8a1c3c37987c902ca318c62d884d23724b5462a480982c6304c6388a5f123a0d4c90580710efe2024637416382c601c49058c1482c7304c47f8c71164a297c61e842502c5305660e8c7114be2202609cc1d18e2297c9c2888091ff31c460e8a5f11fe22025d7c773220e1d641a948ff98e2482c038877f18de4f143af8c71241601c43bf8c6f2542318c592821711fe4e143808a5f187a139c5d785a918262c8c2954c138922124c9e0860b18a92ebe638920b00e21dfc6379385123a2022591c8510f9a566a58fd4c90a96173c89d4a95804632f2544d3af00e12a1e19b94a294bf4ef40388c4918de1dfc63849f18022005c0ce9442923701bc24980f70aa604bc97a852892330ec4337c66f174d244e852825d212d24461298e88919749ec5468a8890fb42647ab82f12169207e847909907ce42523fec5ab0b4a18949f447b3839617123c5cc1d187a2c943268c6887330e64937477b806605f22b7c56f08a51a9e0b493708b2f063481e81cd1a5e06ea0abc5f903060ed2046c08d0ffa055c401881f18e21ab46378597185e246c10b822b0d4e2c94ace8433100e49343bd46a782ae165c465891a8d172ebc6a68cce811b246c3fe859702ae200c1d4808d12224b349de891317f9023648d881f0ffa165c0ab8803075227c43be8763259a4ef45fe86a7011a1a2c3c58c3e811b1a9c48d92cd0b2e1ff45fe93bd103e27c43b1815710061ac41d4808d184e30dc3c5c1cb0f15023648d859702ae207c04688028d4f246c966881f13e2055c40186b10efa165c5938b1d011b0f9422a847b08b2217c35393af236a24641ee954f0f6607bc43e85a9011a51f24f8c91b0b2e055c4f88c3310060f9442f8c1108aa08ac3798c5f08f64ef49d793b52a9e251c4f58c670e8652bc2a4909e93e3165c619891b103e055c4018c730e460f9442f8c1108b24c0a48dc59702ae0f6240fc59702ae207c1ec491987ba46d40ba81b502ee06cc0b781af1232219c11d865b2a9d246633a87530cb616a43a086cf0bd2127490d916d2881207e40f87fd0b2e055c1f284550de624644888c2f185211ec9d793b523f6553c60989eb18561d0c3b994af0a92235c899908906c6445248cc5970ffa4b345fe815710be4ef440f880307522464489c8e7122624940e589f09233200c11589eb0ee6235c7f3477b91fe4edc61e94791d0e10e43bd870f021e3d2247fc0ed01e603e44f98c630e1e4aca465c1cd087a4afc1ee481f8b2e1ff4345815710060f94966845917fa52ac42f822b21360c3440f8c6e8d171a2c619485f847649bc3ae8772903f1ff49d7874702ae0f94a558597259a2ff422c93bd1006207c3be85f7032e2c9c60f959d11fe4e9240fcc3318e6251c115830d2136484487447fd8b2e055c30483dc8b2f482c2cb47fb88364c4c0f481cf29121dba2cbc15707c2165c038877f0f02) (ReplayFast.packedGroup 6 0xedc07c893287bf2564574894c876f23e44178b230a4908fe4cd88fd130a072c2a786f31316139c3168ee3126d01b6a01806c8133026426d406d91e2072c11f88b912f620bc33086630cba195c03689771d9a17dc4bc955710e101b64bd84b3120e08fc45c882f01ea20c42ff83cd00d908fe259823f12ee241c4bd84690016197432b80110c1245e423a930b11aa25bc367809f0c3e1ac40398ea4847f25ec31b84b3105e25144bd823f11e20edc4b784930bee1bcc4b8883310da46840d58a8d203e2f244aa43b7847e23c470d88d50de625c43168549124908fe483897b0cba00441db896f1c36164446a83cd0de64b844b88955047e0f7c495854925dd0ede32b865d094e1b3c483897b0d6200449708955047e24ac11583b707b24292259c97b105e11a425988b9122e235430489770bee251c775896f0a9e1bcc4b8862d122a1bcc4b884691dd625bc249833b07c606ac80f906b0e024e1433080150cba004449582b504820bdc17782f5211d251e4bd891711aa18244a2c93f12f1245e25988b9105e245c4bc8945257a25da4a2c46912f23bac4b7854f2a7a25c4316940311e2249643d892a922f12cc45c84690cc2198c32e86570e2e245c7669415297625bc98584750c3e40d2491c5a123de505a490c1cb1585245e38b84b3117225ec355896f282a24fa259c97b105e12cc4bc89170c12235423685a70c521564005801116260ed49a1896e922f12cc4bc893f12f520c630488d48b0711a42358830896712cc2c189769063181c2c6956e8a4f072c2934583905e002c23685a700224b2c379862912de25c40e284930aa6182458988d50a4f0604a2644b3905e149c8a5896f0926155c23685a7280618a447881c501ea12cc89d93b70ebe2552293c917105e155c234846b11aa4d14418886d00d201bc0d5896f0d8e137c26e85d90b0625c4273877312561c0407b8526922f18b4438c6f312e120c646a882f0aae25ec9a2886d10e21eec2d189550ebe20bc3bc92e111e1138e41884e306c20dac7c5490f88d211b4a0948ff90da20ca47bcf711ea623dc7a5845905ca3d6a47bcf5f1ece0e247a548dda0da23745168a1691bb41b41b98a16917f07843144881821a40f2419c54918951936326894c8dbf060407a86de905f20bc4b9883311fe2632419c88111ba20bc4b989910efe263c9eb9403257a4b2c4b288f7117e20cc4bf4881910220bc4b988ff8f022642417d3bd105d232e9f9903d026e4cd2417c94512ca20bc4c88ae9259a23da440c609131920c6271941106be0da483d482fa416255a415c1992885202633186570cc21974766478b8dba488a373c41d10611b060c086a7878a4dda046c181011918e637886e6805b19a425c802c8c430254a9346198b5e3b4a0d3c5ef034e4f422e9c1191cb1171e77f8edf05723bba2d8c49308e2139c8a192fd0a49161e58082248b033a0c1279042869f01bc1a74529848e43c2286c183069a49c226cc47124f11256081903c876b01bc2fd818127161da40b84207840e20bc30c882a869f0ef43534217877a05a497841a98bfa4aaa0d0c85d10a654020b8c0f50aa6124c0c09391174d03fe0c080f302e207ea062c6d929be0342061c1c723d902362fe806f2715000e07f800300e2190c98593af0bb21914a5787730db219f4068857126921c52001c0ff011a11240018643257a17542ec946908ea4e0c3b989fb088e190c2ec85db23064af40d084750baa4c2c30480c30b6a18a406281858db21c52062c65b0d3e46641d240c3801a001c96c400381fe1824001864313f607342ea85db0c0218a4322903d175a143427995e303cd000e07f860903522a6c4fb8b29042e319c07a800318b217f40c285290b0e31ca001c21718ce03d407f8609153606044908923108e4b2c62f8c7309ce1534190937b0bbe1d543af9383186630b462083b12a564d6ca7281cb0f8e1edc2e3849529a653240f992a3076a031406183950722434c1a78002842f03fc2bd8c73030a45a462c4185864203fc3048a9b0c6e15ac0c28c4124f61f243d49567042d061607f86091536060431b926318660ec40c280f3042d06a607f86090c6e1dfc26c85810bf616c454c89f5164e0f2c0378181288e06a461f87b724c646840cb8ccf042d16c63bf84d90b0203fc304857b13de2a4c5908c4900de511c61c458181fe1604965857b18a1160607f8c5722d2319226cc77f01fe13642d885810ba6315c42389f50efe317427380ff0c122a640c0854d26f6177c3af9383032e30fc93a8c1e8ba703fc30492cb151e31242ff8c19186e19349858c528b03147c07a85808b632c9c9658b1c89b3147c07f863709b2160407b82168b034e5c4de44d9892617ec3bf80ff0c1213644fa89a1137a31244f389e90c9a49ec4d987c90c0221342c044d98bf61dfc29485b1032e2c9c3ab84d92a5516c629485530bf618cc07f8609089202342c38a69162e31241e5806f0eae060ca7a8b19162a174c3ac834d06a6392a2c3c553092603fc30485870f9221349ce85250c3a44ec2ec87552562081c0c08a908b0f54ac4658c49184514a62a9849301fe182431b9263270a085c380852910a21f343d6950f00de29a4acd8a8a8b0303fc31f92b10a8a4d644f644d9830e081a24bc5ef08e2151c249936888ff135c2ce447da73214fa237cfe704c2)))) (q (q (ReplayFast.packedGroup 6 0x1c44ab2482f8bfa2162415c6e12989206e2ff950a8d9f0c6c422440f881e4eea256c5ef09591ab631793ca8793560c03643c387920f0a326c083283518f679894951fd514a63d187a9234221ccaad426580b2475a06ec03d091e146c06e93a684b341dc3b2907a849b096429495a7049a095482f425984ca244c12c826121350996820903f04ca4112294c245049614a230fc54914b10f3675f8ec106c23af2180d1510bce4a420d0c0f9085607da04fc5f10b3e18cc24981a08133154c80a406da7ae0f3404c806d105e027c4af830112d21dfc4b592cb257a187a180c06d013e257c3c08098813f0f340f8806d105e198400a865d0022027c31e89690d5a042c45b855701ea3cf43268929056a0ce4398823d06011ab604f833d00da18f44b4882f0de6258c2a4864d813201b431e89690bee0f340f8882f0cc2198c00b80150cba00440898929056a0f9490580f92b1e3cbc20f877112a60d641208f3105d223da31ec09f257a027c96583cd013201b4417861f8c12258445b8553076a234a04fc3cd03e20264036882f002a00444b5861f02ca18f44b094bb0d56027c326810b116e03d479f464d92c217ec4b5930b08ea259c25689628c7b01b44b58099268624fa30fc06d12d6026449f806d12d60f3404c882f08d2002c2d089670c12190c46986070c8a2584a5d85450d5640d41da8471116e258c20d9512879b500c1e645f58bce4df2239c757030621721e6c06d07990f7e2fa92d5035623fa1e6d3d711dd027e03686610cc6197432b8ecd12d5026603693d712d901b604c806d013e4b3447e409f8132027c4ce882f079a266c304934311c626140c08921126d0f3604c809f133a1984331865d0cae18dc766409f813220bc03683df079a238c04f899b0de6262c49b862d27b10f36304899b079a11cc905895c88e718244cd81cb08d210bc0c383fd124e265a1efc09911fa4b34036409f813220bc04f92bd25964f9c3678984879b155c2a788c71d162612180cf2d1e5e0bcc7a04099813201b418083cd24161e441ef4301879a0c0404c81f107c620bc3308015002217dc37a82b30006187c08984731199187e03683e30cc2005441786f50566072c0f8801107ca1bcc20f8113262246844368833125e11ce07c82a11e5d0f361e68301013207c4036882f0cc2005432e8011127e238490583e5032e1c54089893504820ee407c8fdd08b23cd21e6c06d2686026418083cd0ed211cc055861f0d561ac4486461f93061ab4484447383e220bc234800b002a0044475901d0216026c79a8e7101ea12e445d43cd80da4c2c9a194bb1a66198c32b875320750c06a0f806c8133500c04c806d07c620bc00586610b4e005400883011162042c37986f511ea4dbc15a88e911ce031c07b82a11d590c0619e83e30cc2198c00b80150cba004420d920b0dea23ac239835904820ad447488e705420c0447290c100990c061158301211d08fe86b90b9058a414204fc06d002208fa04cc06d0022026404f823f8836190c32285db1195027e47d806d01324c2c417800b002a004430488c9268623cca5d86ab013e2ea4458810b013601bc73480f711d1027e9a188f30d561824464800b0022239404f83cd00e63a6c90583dc8133500c47c877d11f501b631e8099047e01b49a1899880db01b43bf861e88e7002c00b80150022500c476431d81c2243a04cc06d0c3e1e0418e861f047e01b4239809911be193423485910ebe4b8447c944700d24a0c26e464d847e11cc04c831d25c208fc40d8603132601b446f861f0bfe193447c481b80da237c461861f079620bc00a80110ebe20aca2188f90216109407a8f3507363ce2239c31d2af608fa18ec61f047e01b4417863d08e64b2c8a58e8b12b2242c461831d103623e410684070dea247240dc0150022063444044738132256446f95371036230c2c883e308d211aca0188f929ea511c2ec847290371084a0186f511f224740e580f5080e0c5c3544099a2f202622c1d40311910266234800b08d6004430385830b1a026231ec61f0f0201b2315c60b2781187e03688b5105e08fc4cd861f1036265c4cd862b0bda182c404899d1d16231c2ab863d10da4684a03940312ba2a3447e48b5a68608fa40dc81b1336180c3214871884a20c60e580f50d51206e40d8469124d206e31b861f91c617e436f86f3131620cca01886d11fa468493d423f8c3e08fc03686df901226743c089988c3f08fc036861f130a1dfc4c1461f80da08fc30f86570c864c2c23a85d90ee60344ab894228c3f005400888710c1220bc30f88e30efe238230fc61f24f61f1c3e487bb0f521b7c463877f11891b7e2a986de8c3f23f43bf88fa847f01b4417800b08da169c00a8011047e187c95e8609013622f437986f501d6000c31481c511b61b3c1e588310a8e206c458806f062e031c72e87371cc1206e2a383cb0bfa11b42d38629038a124c1f18469084a149ca8581650b4226cc40d88b491b722bc46488db0aa60c5c21280f5018e534a45ec015002221c632185db110120c645e817111e91b3e249898b118e23f42a385268c9f1bd4001461f847e187c95e88ba8c3f08fc036882f0de627ec37a897d11e6000c292c54d096710940e580f5018e0c5ca6943b78846193a11fd40300da20bc11f882f00da1e044c088f90de6124c4c384e70a8e) (ReplayFast.packedGroup 6 0x24140de42a5a61618240be42a38ad615b42b28bcb11962f4a117cf331e6a3cdc1f3822d87120be2015c9d917762f1c587843b178a03cc481890107060d441a992112b6e004c004815311da197c39e82b51e5e3d0c7968f2705460a94116822f0056161c795402b8ce200ac9a64383887649fa1bfc36706fe0df48fb88ea86ff0dfc1b3c3670706404c4b1836f06e63f347dd901687070d741b0835b06be40b47e88fbb1efd0d9e80c901107060d941b38f7d1f76408a4b2c43d08bd258e808901306e23dea497cbb12ba923ae47590191fa20dd47bf48eb91d63f3c1bd8f7c91d70dbc1b88f7486fb4a94475837d06e63f3a475d02306de3f6a46fc8df13c615844ee48df8ada158c5fa437f91be0dfc8db800928fd237e01f949f0caa0892465c8471799117e416841708bd20b622c83e48fb7073499741b987aa20b40dc479f85621b8c15781dd0c511e5e9de82ae8c2f2a144658617085a10cc5b146179a422d5225fc06329a912268688765219d083e2ef9108819b033410790eb06ba4182107c37706c2415a066d0f320b20dac87240cb8bfa4abc3dd9387097d01d603a81210252398a03ace6f023e3cc2012c5e90fb6185c2f4813d026a04e431285a512c613ec8058e1d019a00940208489094e1384475819f00ea0b6c0f54075a44e04e408a80751bf60b040014075814e007403a87970f3e032a03ac01d00ea012c00182c11c6d00962d2813d02720094066c2d7239246cc14184e0804b402c70e84fb027204541079227019a00940538e331c2e0b04497821b8cda098c89e40cd804a029c6fd8df31bfe0b0406687a10fa6086c1bd83811bfa1db4700420f827237dc09e900b1c3a045410780252016387405384fb122a38640258e311c2e2594719824909760334a6b88de841f13ec4b28e19004a029c066879d0fca083c71a49638bd2258c30b49659c2e0b048058e1c92c7189409a813d02724e242d294330911083e36b82f3041d185e09e85e90c2e38c24afc651254d243e6e584711bd5185e2f486170fb604d409e86230a3a04e426d8647121e37dc71684b709fa36f46c687831b75243e2f486170fb604d409e86230a3a04e426d8647066e37dc71684b709fa36f45f78dbb1e1a14ec8188e1904ae245471947db826a380a397c01d0fb514e629c86930a66242a33cc15f033914e629c86790e5e1a4c365890f12be14e433c872f065e218c23a895d92ca2572487c72f0a721a4c4858537121e1a4c3b8896123ce255a4b0c679098a1b224afc5390cf21cbc349843d0d961b2419b810f0a6e243c3148771016a255c26245398a72259c19b872f0d2648d24abc05d240d14e64af89570a7214dc397869312c2259c4bf87cf12fa0a3c4b184db0baa147490f81df0ff625ca4bfc67b05061b2a4bec967087a23b422c845712c2257c4ab85390e5e1a4c36c900b0f9e0a0c147832d087610e400184db186a37e42ea921f03be0d447da8977990a1df46434973990a15b44fc496792be1cbc4b2c965194e1e0466449658efa1e0c654496392c615842b68a0092c7281c2b18cb692c31cbc8d3495f92be191451d495f8e5e19144aecca5198a1dfc66349578d26242a16fc68105be45024a1c943167e10bc2188c74925f471c06648e5846a0e9a42cc46b00da216447243ad875a24ba4aac1912b210cd619a800292a754244fc832119092536027868d05d6437a4a3c2f105ea42b24a2c2e3127f3b6400149378d024f9249ac783032d24ce74a825721f124c62d58c0a925f0d34880492d8e3e11440cb8ae5077236d2495c5a90b4e1b7434086649253094448e4925801a4582126c295049a200a012c027004a38523f4c69f04811c6e2d485a727551a2636b89250e361a243f488650e092496174919e838317842ea81c0923b1a34ad546b58cda092c34686b4922f0bb4a9449158d26243a489c5a50b561dee0d9877a904712e4411490f8b52169c33a8828921b0b8c001490b8e5a0612024c049023a01da484c5a90b5641e2244c6230b4a4dcc24449078062169c2d580ad2a311c1e34791972a5e1c1a1e3c3c717ad23fe8d193b891f715a42b68dbc91ef169431441098022005408448f5871e0fcc27148f38bde2eda478cd9110aa33aa477c8ef0aca158452348ef948615b46dd48e9877a0efc585486b8efe2e2229ac5dd0a6a18a21c7c86b11d20e3c7c683771f8115be2b7950e91bb237450b906c91db003c009810891d716ac2d2817c91bb288446e48e990d60e3c1b783731f25239e9c2844691bf0074092807684cb09d413245c78b8e237c82c82bd2095237e16382c1216520e641c8a6091670b6c1a24809926e22cc49988090f0224aa404d2cd00da202446f857f08da11ac472c01500220424387854291bf217440448b380da15ec404c06d101222cc49788cd8ae21912459c809126a01b4234800b0022190c304893722d21804a9c8645119a24b4498857d0d5611c4459809b11b701bc7524809901224d223cc4b908f11cc63988c8c91972a1452e48238046208a464c5ff28c922f63028e84917717fcaf344978c5e125a04cc5fd0131172e01785ca916f1d7c526407d80fa520a45ac0f5213922c609994b6910300d4ad443c988da0f22326c19b0c9921ce3119266817b02f4a7446e3817a1b8a42ed29b00d921669d8806c908b0c3c18280708e23)) (q (ReplayFast.packedGroup 6 0x2a261de8cd4950b0fcc93f4a8381e63cda2bfc06d0afe14ea540c547252912160bc848494fb14f403645b18bde151c2d84a6996a20ef453c4a6188e23fd252fcc0d168d29769318d50949b0a8418195e0923b1dd420f891c945b139c2a48ee294433f8c1788ff0942f11c45c449cd939a1dda500ca01180d27be4f78d29084e326a500c311064228223e8c5510fa127de062829e93eb219c28249f38562001c11149ef8846108464949ed8ee61bac96849e99eae4a4c85a49e7a032114480149dd9ad235ec2768d7293b32adc1d58ac490b311b442c49cd8e1e01b24a6c65b12990b6e16d8002937b0c3c59d4987a752043a4bfd263032d2596ade8cd4929b197c38a491d81f22c7a41dd2dd02551e4e3c9883a9203182c04994f2909715342af8dbe8f5b166431f44c1a8ce166a097c6fd000502362b585fd00de03d4097808c85fb03d42498553227504be38c856b09260bf44258851255e1eb42608723025d22f654682a12b761f123e8c0f90fa1227e30d852a907b150c0364803ab8a0ffa3fdc2dd0685083e3fd8b8d107a366c10793bd1ae1083e3fd8b8d107a366c1078dd5100604440b68dd70efa3762401cdd90ff62e3441e8d9b196603cc9058d3b24ea341a3fdc803259a366a2fac5f522a10ed62a983b4841f27ec5c687fb1b364ef46b88dd9241634ec5748d0683b30764221937d041e1dda401c83d171a200c4fd8dd4907b1fec6ea88038f0237623fdcdd91006375c3fd860915e9200e3bf8dd88ff732cc3fd87811ba91fee21592bd022203cc8ae806f259636e23eac0bd07f51d5673d83ec8a6b01842ee86290a6a2d4a28bc5a10a2e1902282ced905c6200a25fc03524090f1e0b983c3077a0eec541417387862aec1e38cf682db106c0b9816d0a0a4b4c1ea86ed0e524ca43b944a5894a12fc16282c71e4112fe71790fc894b421483082c91dcd0cf6aa095d682db106c3b786f502e6106c96983d5067a46d437286ed0de60f44282816d0cb61d4c28086050b4a12943cf8ed9097d140630281b3113d12963418926847f08fc3aa82bf12fd05b619e816d0dea1b940b9841b25a60f541e8885f259a1bb491d86f30a0a182425287730bce1d0445e8752894b0cf423087710a0206cc0db84a5113e5582280c33d08c21dc439583d5236a053c0a88867015a47ac0608113031e22f438d85e9036a4d545e98bcb17a22f345e7850117ad1d564c3907e894b06dc25246a5870243aa2dece151c760db472145058de605cc19e84af9d1616449a7848381b2024c30585bd29de51720b9c6f502e50e562578482819b171c066835d06c20e220b9c41b0d4a476c1ca8173067a3f2a144c2eb05110e561ca896502e63f221cac00302e60aec7e84289912a24720b9c965000605cc15c82c51fe105ce144833d12ca482c3528173000638ac33686ed01821bcc38b81150ff61f5411b8021120215142c985910afe1cac9ca846308c20ea420f8505097225341ca4505a1ea0afc85b439597e62fc45408bef17b2139c31681830a0a20f43ff83950eaa1dca480c33d12ca482c14486a502e6000c3ea8237004238ac3fd866d0dda1bcc38b81150e7626f44a6926f120126f625384bb09724e5487f494d80961a346a147d5a416259419e8e2b0ff61bb43798717028204cc23184610e760e644808feb0cda0afc7ab897f0faa129c25a939521e91fee19e824b04c6240492182379d2a0afc74641738d4a0a2496980ef0ff605cc90592d301de240cae1894d137a49a411b932c929b0cf414b813311924d2a334c6690eca25323fdd2d30ff6013249fcf4520b60b9c82646a592ca0cf449f89cd0d0a089c01a800b236a0a2419e86e508c60544077826d0e56240c06186650bae176435242efa1b60bbc7a649cd8f6a47044e64649804619224e6d1b50b8603bca3949bd802226ce32e8240919311b446449a1a1763c1c16190f8933743d478182c3216d264e3b490c892fb0af416490d885130cf4399828912f9264674890db131f245c848498d9cbe3c7c48b8ee885130a24231896702a1261e11f82bb20b925fe86b82b921ed25f619e8965000625cc001897f067a25944be497f867a25944bf498192e625f44bfc2bf058a3faa4becfcb05763f224b9cfd11fe20ae4801453b88d611b429d806c92cf0a1c956496588361bd437280b112c70ac405d81ea91e718bc4794905920a41bc86482b921d9241648290b3058a412a482c2bf05764162481c74f0edd2406480909105724262480c2c5057e423a464c46b119201b2476c2eb2121232e1bc8fda914f084c45348c98afe14f2338c6050185140e2ae84710a05161e7f787670eda3ff2237c8a10c85117e156949501760802061c7b50185115e15e8fa31f520d847d243fd87fa3e6c868836d217d0ff61fe8fa106be431a1fec37906c23e62061c0c325090e2677382bd20a90e0e2ab8bce86670d8471d42f9a3620abc15693c7017623da151c2ff0252047475a425584aa11bc7f0425584aa40841238fd884ab092c12a8fce853f4694321422f853e0bea0dec187299100ae22f843912ca117c22b882d06620ccc19682ff083e0dfc5ea89d917762f1c58781cb0d8a03cc3e387c90f761fbc21d8bc5005608bca2788ed0546534c06081ef02ca0a940de8a7d11922f5a0dec37f161e2f140c38bc70396107c5e983fd17a2) (q (ReplayFast.packedGroup 6 0x15fe247851b007a50fc075404b809615fc4df4c3b9c7e392415c8e1c8aff15fc5e1d2cd10b2311a4dfc9bf17832efc5e0877d17851af68408f1d05824362290c6d70e3a148479b40b390f23b2a025c24b009652aa04ec0d724c24d5a025c57f0de61b9437a816d1876251402582452b9a4cac018916d013a18ec35e80b3257530ee39a824a8aff15fc5f48c0f0afe52ac1224c2b80aa304e128895c8aff303c6098505185615fc62349db93b6000a615c6f3183b1b9437a86ed2b9a575a4edc8450606276a609cc0f048a1ccc29d8c468b03426485a82f321f50916122909919be43e2025c04b0b024262607c8c1181b26fc4ae49ed8df627b25f4cbe9181a1dfc3c18bf8981b2fdc3c08bfa8e13147c38449e998761dca174c6992469098e17489e884b7096c82d8e9504c643e2324ce951eae43b487a90f90ed21922603cc1d1d2924ce60389331d293006615920e90fb21f473946cb8d321b2a48bc75f10bd1c166068704912b304c44a8e5f122e3c7a5e7c1191e6d2a560378e7291db23b47414933979e43da177c2ef20051e1625c878515291a363468769203124a617b8c0091db082c74e487d9d96045c79b42eb85d64794494425191da21f2127c93304a2093c750404b8b02303c82d401d809600725f5ce731d96049481342479fa23f8c12390188443088410f865327e92fa65f58be90efa2fb261ed44f044930ee35092250559244634f926f047a003493191608d6b1ad465b48ef94121df450242538ad623ba124c24912224282124cc3b0492094c8374c3b9d06091c74c4c3389e240ba25dce9118663a8a25ac4b5225e12ec74e44b5896a12dc7504a2194423cda125cfd11fc6092c8144c399c3a384c1788e44986f09a4832835f1f1909a61ae83751f59098699580ad294203ac01c8fbc84bf097c8408e8304d241ba12fcc3704be098475043c187860f1c1e08ae6986f44741318e9890eb44dc86c82f51ed91ace78f8ee905e63bc2346cecb1fa208ee346866d0d6621d47fd4239847208ec0069318986b3a4475182f51ccd30ce1798e88937f26fc7f14947928e42b484882f51e8d251e619894705e63dba619d0db05ee3d3260dccdf1801303e1248e948cef491433b85c28e0b1c147804bcf823e3d5a342c0bd0faa2f3a192cc1b181d09763428324848b0974122825121010976821825d215530be06f8002985b435c17290a89857498c8fe4c29a21641fc1b48fbe984f0fec4154c25a25e3da47f290a69847236481e4c21916e46f260fc10f26fa47f2476c8ed1e9a0b947a348ed85ce23b260ece6705ce3a4260dc12902463c6a603cc071d3e04847334c19852a1a7ca6642ef85de3cda60ad0431e8a42043349084832b17c48ca4077832a0e9200ec01d00ed304e78f82ed1dd101260248f60982302dca81405780ae118a607ce5f024e39e2606cc0d1cbe046473345d78bae150a606c11d02463aca43fc1231d451fd60e7817c864b037c8e7426784ce093c85540019d223a8c74482e5064a1fe43fa87890fca0002177c11d1ce50ba617782e905ce3dba12dc25b1d06099c840425b84ba096c75045818b02096c1228e888d6b281c2b18cc488ef19cc017847710fe1ad2605c77318131a8412040e981d2000a245c4a70915301e094811d1ed52ff636c82cf0f3d2bd63708af4819f033c8e38ffa819f009c0674af5859a4f0a377c1b31c4d11fe399847e805b576c377802c94871cac06848fb9486187e2b188fa814b187c5284049803a0294a6b8048927b1a0416b893c912f049427e88969487290c2b09460948729442b38a42955f19fc9ca40a5814a4802534caf514d12a26557919093b327641d88a88921f243c6ed4bf3856e03aa492c9250fd12fc679d8dc10aba37425f7c55d149d29be538855f14dd2cc65988ca101e603e451c4b31938a2dd407b8b30942f2e4c50b8b9e97b32dd48b48b7097a31b74a4e8bcfa4620ad2548cd891522331a5e5ca7114ea11c45374bc99b2e36842388dae978b49f45b94b8d80de17f495787bb17192ede1638fd097633c4483782c121912ea615b8ba8914715cc27888a317592ebe676847119d52ea676c846723852e369b281a891cb1d8447249bfa0560bcc7f8489f937e0c444e843f1913e0fc25afd19d08012d5674a90f7096e43d25a9c0f301ea32ea54dc30f15351c1674a81171ead08c636b804b0d1e0bcc118952f0e092cbe15b82b9057a3f448ed8eca88b7116c78e4b298b4a1424a1c85e882c74e6c0b192d4964f0a84af04b2589921b22591c6eb22a61afcae74b218efe274258fc77f14612c763bf8a7696331dfc56b4a818efe339a0d0c1a101f2295654087c8940318b45af466b94023022311c62314a9150629d8540878f11241e344798cd611e2398c13d0e612c5e0b6888684374c2c5d440218042086a242c60509091c2e386870b0e1e01b43324b15894e39da589c56b2acd2c064aa946e88e717fc23945278a9a149a2e9ceab165e04742e94af5877e0f2c53549bd864226f2383d21b09c1148629082f70e0d2a064268a809587564c59e80f717352a6e07986a895331d84aa24a8189ce2a02460c8c10e6e217254bc41300052a4e1978002907b11ac236883c95230a846384a8ba23e432417a8f60898f131c04e4233884a2a2a0cdc19b04660e92547d37925a92a2e98883bd0f95) (ReplayFast.packedGroup 6 0xa5c28380ef0b4a180c90b81472ba2028c33c42258002135c29985790cee089412283e5178210e412880b122c2003423181470dde07ba112c00109ae19dc299868119a209441128bc08cef14cc3898677052e0a540a080ef08c225142d2843917a119de3408cd101a209444049153120652ca26bc6d90d2648d48c5871509ae14cc2bc9167277a19a414982ef01de133c2d28bd104a119a6668850704a21c1426746678a3221ba2f1c13723fa14122c0c67d275d05860b083508a5f09fc05942618f6a147406840e3894a038c130423b88e208ea27ed1331d3e12e4896446b88d640a43919002894b1294392872121f1129687b8723226511fe7868bf088db3a441608e8285130914340822484174204105912e81c7009c1958c250ff21f4c105904321020a247a2404f809e038c23f446ba0523cdc80182eb1fc50896122801d006a0892130cf011dd2098478e423b9e32429c83e823b225d0c9e283814a85db11ac2368a7c858f32240ed955c809f0c9c75940158dc648b406193ce8003000400a947922fe000436e801528f20abc41e89ec802b5384000801505a2099a00ac0010dba005402780b723a61dcc3ac875d13da1bec118404f802a0b1c00084a5048620f436e877313da1d643ae92d10006455433a867d05da013c71444a5802a0b1ca55824517d1013e0278765094912ee33a95d6802b0054000447f9eae046c87b4015988e1bd400a91d286531b74aeb42c780021b7416794e123a21dda133c6dd0f3d013e71480a90cce19f42528267058e426487d8f57009e24a2163c2c718290bb68ff86dd05d90c9e78081211e350c8e0908f3685db1bfc33e929e854f00349e64287979e400a133cf011dd219a4759426185123aca127d3cf005f14bc05e4027a0b600bc7ab90f5004e082c8e395ac81c7049c08c8f6a818738fc72482c71c1902a613080c2803b093c00e9098805f43d427e90f6800300bc054800104ce0a1c0714267805e000401a867704ce46fa143c28508c5099e3b9875d0eb21a0437589ed04633b3436f897881c700bc25f8000818743ec38c90f8800302a401780010462007413080c3022a099c22485070652038a133c0c3022a0004054823104c219dc017850712ba0bb400180e30dbe27b2061c001015200bc1338287053603bc2838773259a176419180c3101227b2143c0a904ce0004118801d0cee00bc90183e5178210f41914267800202a41188261003a19dc0178507137e1acc3c3812309763a441938ea08463426485a90fb1d2a43e412787190461098638f8723226d038e00e82a701c500761278266800319dc054802f00021ad4a554001805e02a433b800104c2007408a8c1317d20a1c925918d0bc604dc2bc806d13ce27b4001832986521c7c86d82bd1e3d098612194aa803b000408a86770152426487d85811d2a098478094ab0486478c3f08799003a129c8c586950ee509860008677015200bc90182e112ce090c23f826121ee04dc2318c1280030004017873d050e02a4231432384a20bb408489ed000500063c4802f0e7a0a1c121867701521a043b9924b0eb21a3c000871f1d9a42b486d8f1f223e1e1c36a82e5014e0af42288322800326fc35981231d223a6415e84510001178e3b985e30bb214ec26d89ed0f691a3e84c90b521f6160474a847f0d1e478c36b82611d9a1f8c87b86e910ca1c242cd4789805e1cf414380a908c600bc170803b0cee02a460980ad0ee615fc07585d90bc6146426d95388f0f21fc78f473d8cee52aa38ec6810d11099e1338e888d6b0a1c2314689a40621ba193c0a7057a1a22153c32b00021fe43c48327215a436c89b82e5054d0c9e193898e86530bb419487f90f12263415e8990864b0c9474a8f01024a43da359cf1f1dd23bc41188e5e88ff11fc84c4677805e1a0437286f512761dca176c5810d660af417640e39e02225477440a9805e0b5c4138507005f02a4290802e80972514071804a85db424417690da8a432514268c0df009511966c985471b49042e37a804b92e6000a017c0a9005e251428c853b2bc900be054810b128a4b3401780ad289e04244f680ea805f1dcc3ae87590152042c23289450096094441e84cf05de00bc14a80ef287e454c154402f84a2090c148802e899f23bc503410b88ca53840548945182602b43bb87730bc6133c37486f9243e55b44a581fd0215133e23287730bc64e143bb80a9128a304c056804b099e0a5414b8c2b0a42042c26886271de6025c1ed44d1852e134414a452183fa13460f481b307b5133e23287730eba4e14054804b2316133c1488097203240ac4969002899f02a4025824320563f8c7f890031ce61c7c118447fa16a43ec1188e9488cb1bcc0548c1d128900be268847f005e098435a42a981d64cacae6895f289200f40188677052d098638e872521f502a602580a906760cdc606421980d64fcc47340a98096303c19680a902a702cc00140a991820b741a280a9015a09842898519259a1f62054c0a90a32012c12185208153230416e804b048630fc290402f928e133c854907f21ae44d47b5912d22361a3c36b9197009e02a4232802f0ce61f7410c87e710c21e1c1ae82a90e7a054c88583e306ad312e390871d226d310628c8c3fa44230fa290d02b1fc63fc42909026987f1bfc36d84c0937f28fc533878114c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55445bd402780ae000401380370102251404187130d36307c0274083810225140008037004e020c8fe91af016e015c00086d900fa0a54192875926fa52d2041c037004e015c027c04f00f9020601b802700021b6404087150d26129404186fd104d020e668808327e6043a041c04f04a2281a040c681006e000404086fd09e20982040c0010e261a0401b802700ae1b6466880d1043a01f40ce8295064a198c02a9484806f009c02b80010db200dc4a280810b3632342ce87130a5a01f4382808f01061dbc33e871b01a22f4431482950cc6076a01bc02700ae000436c8681006e034428580b500da4b443ba82a912ba01f41288845021e39240fe8628816b00043b780570db21c4c299871b0f3e304a01bc02700ae000437e82d1191a304a013c0010db202d41238945010200dc37d802700da1c5496886930eea129414b809508ba394c342403780021b641238081128a000c91580c32705009e0008713048e251436c808102be02d402b895d056e0a542d4875912061dd40138537184d009e08a82430296025401b8291004e038c2528c2504761e044874247816a015c4ae80010db2091c03687150d261a7425283c9018a1dbc8f7815100f64cfa1e4c6fd05a20f2422e809509ba138430188ac88bb3c246e58ddb0a8e37921e4cc2d21ed091e34080b500ae25740008713048e14dc1e486fd04c10f26000805712ba02d438982470a6e03f408086810db2034410e82950b52198c00c82b1839e18a2123c2ed029609440438cd105a224ac451922a816b000436c82470e2a1a4c05a808128420a5a05ac0010db2091c38a869b0eea196c02b895d0552094405a80c50a161dbc6a491bf11ee07f499340b580021b64123871500ae257434d87750552094434e865b0dfa1654439876f1a9223dc90b81fd016a017408942a98db20b4415891d50edd091e02b895d00021b64389852d0a66094412387750eb2258c14ac6fb0462454a123c05712ba094400086d912c6015c00086d90df6091c124c6630461091e000805712ba1184128423b9bbe37bc11d8dce8103251437e800301861e7a03ec9bf00fa1df4aca407d947a1dfc5324049a1da3a640248f1080af01f402b83e508b202041a182d7048e00aa040c05707ca4ef4a06845924164b3403e8001065a000c12482950afe020414c88b1087610e427d876f055230e490f81df07910aa62678a3b2052409c7f18fd1204a15a4154443b8a3210e62c0886281030a541248057065a000c1f293bd281a00043b8845924164b3403e86932502242c8c591670ede02b4a50853912ae02042848bb5079356dc7f89355055f22641508ce885531c8423b42958492015c1968003277a503405942498a0e015c196882680fb000402b807d06620cdc36c83e50f2e116414a8135027e09245108bc0852b015c000807d06620a4e00186d90f2e02ca03ec331066e46d202bc05700fa000436c86fd0af2000c4b986fd23690896070894482bf0a54149869329a1015e03e80010db21bf42bc800312e6015c966815f00fa000436c85790df21bf4283819d021e14dc130415f80fa1bf400180010db215e44b9805702bd009e0138f0080fb015c000822511ae129403e92cd2416065c15482451782278c5fd8bf717ea2c442fb88008553015c03e92cd044a1a049018cd1187a0672112c24300fa112400092cd277a482c11282af18320a5c07785a517a22514458943f08d60aa2157c00100ae01f496683c90db21a4c8c5846301de240c35f42258002015c03e92cd07921a046688507033a043c9d48223920603bc231419d84a2013c267407d80ae000403e88d7094a1c7412283e517822fec21e843908762c445f28197033a03b493a8bd4833b0944058814c81c7094405880e280fb01f4000805702be0a5407785a5052e090c22492cd277a1dbc5e8867d128a0344458846a82bf141c231828502a101f602b80010db21a4c8c592810e2a0254a0592cd07ca482c3b886b5052603bc2d2947b0c4201f40ce815f2ba1015e000822508ba015c1f2851909ae1b6421e92df044609142bc850484471a0437e85790446094401a801d1781015e22e82250002135c22486d9191a015c12283e5178210e412882af08d70adc23540578002015c3b883e488c3454c2d48c2680af0004112859b0a621c4c646859d08ba1a049018cd101a2094426788090e0a454c01a805709aa57a222ec22500021b6422e85190a16118426689450af31bf43cb44cd81de169414292cd07ca309c96f82ef04a2133a230c45d0002135c14d8295006a15e222ec2250002135c2cd859d191a14b422e80ef0c06118414b84cd0b4a0f9447b8c270b7e077c4a24461850a19a222ec59b0a5a1c4c2ce86d908ba0a6c14a843d0ee210ec01a84d50106025c34089f10cca45b495d42258002135c36c82250ae6146438a869b24aa11842f182450a0a4584a2282ae8bc7118400086d9044a15cc38a86510ccd118600086d9044a15cc38a869b24aa146423180ef0b4a11845e88945087a0a140a393270af31bf48df42258002135c36c8225018a1c542ca940b0d3a1a6c92a85790cee09142f1800109ae08942ca80c528161b6438a869d0d3615e433b824517824954128916101763a5a33bc00109ae08942ca80c528161b6438a869d0d3615e432886888af3482c9668095150e) (ReplayFast.packedGroup 6 0x44013806526561464619406585c208ec8a940278db21a7c3b887150cea462c138827b122a459c26489610dfe24cc15b84cf004e5012024c02301c60004024826b065a0a4c001800124164ef44f480b28093008c38284cf00fa4ef4024883d04c627b491640498002008c382807d24164ef412483a307ca133c36c869f0e2a1dc43f48925000a004403289450d0209b49d485a9120617a408880b5237e1bf4024935f094a1374a029353149101262a2870500fa482c9de8243056e1bf42ce9211094e182c8b1874700921da45328a1d2b1626e205ac0b521f1092634c827104822514006917c848f1a7c0a942458002091411e869f029d091637a8005001a3b848e9894481031bd4040423b920603bc14e4219850e3b2a105c7052406096a0fec0a514c5053e41e8c4681e324cc4f68c40808f14642ce402381e2008c396804702860bb462340238002008c02380f105ba0d04089c11302a503c60a780f103f9053e0fe802300021a7c3959239029d07f6011800102a6008c023920300021a7c91c88d704b6076e0898be8808f011c011800102a7245c3b940478046000434f80470e5a1cac91c814a808f000401180470226054c937875f07321dd20a9c00106820b5c13286fb0d96097c5f44113a41649ba023c00100461b64023869f0e2a48e4ac240479222251434080d10d3e08f4002958880470004121802304ee09cc13a833b066e011c0a180b102a6257461a887515161da40ed81fd09f6146c3c2811283fb008c023814302a60cec19b82ed065e53843bb80d901a64e0c61188e683b7312c38c91348227044c89841538046011c19780e102a5044e7b482f521a9011e0118337008e08643bb404780460cbc001833b000209d4139827704d61b6434f871518422ec435e8769008e15cc8b38df9231e11b472f404780460cbc0a940238046011c078c8c9188d023e232855b0a92363a011c04700021cac0478279029d00863e9882511da082c010907d004611e2047c0470e5200040478c1901e2000c610897281e3498c000869f119218e42d480df17a22512047c001008e1cac04740b59eda0b9c86c408f84de0c9a023c047107a00043b989ed270a1a8404780a992ba0904131800d23a5023e0008047107a27b49c29479259a48b4131846304f601340548b3b032e33245748c98808f1b64000869f011e1c5402580470162308437d829525a216a43ba8c2717a214b4931814b00b21fa2025c6570491011e02386d900021a7c38a80b500964b3a05ac6d90d0209bc28395850dfd011e00080df0169009e49f869f04861fa460c804700b2462c2538026816b25141378146811f000434f86d907ca482c38a87710fd2004423180ef12064ea433e84ea804f1f5c603401d85624c9200ac00104da118a000c001004e1c3c00a801d011e4cd405680050c75007600080270e521cb400e8245002a02c4047870f0e561c5c12880b513ae2efc5de855721ee3dac899907f047e42a4078866d05d61e0460d40b58002009c3968015016200740478729052e00c40ed8081800630ec379936e803b141c00ac001004e1cb400e801480af15342b18da4803b009c340801d006a1bd4113401d811e009c000872b10ba1c3c394872d0db20c9400e8081052e251402b8c1f235e1bc496840578002009c04789d70e1e277c4f0872b0e521cb436c80572456200c3cb89db27fe26ea02bc717056e1bdc819805681030004013872d0e560c94047885d0e1e1b6434092d1095202d460f810f087a020408540b58d020004013872d0e5200743958325011e1b6405a89d704a20b444f940b58002009c395872d064a023c05a86f502164824128410b940a27f43c08a08816b000401387290e5a0a6c395885d08f603ba047c001004e1cb404780b5240602c408540b5804e000439680b5002b25140ed8015000502d605a808f097d02d605a8001004e02c404792030e5a1342047c001004e1cb404780b109a2141c047c001004e1c3c394872d011e07f414b894500f647f405b85f5022507f605a8087237e076e37a8026816b0004013872b0e5a0542047c02700021cac42e870d0e1e1cb436c814b00f6021c04789450dda1bcc37a9269017a16a4163408f8002009c396872b0296021c7704057a1ee3dac8998fe52151009e02b8027011e02d4a55824b17d102d616b8340811f009c02b94ab05122fa2013c057004e02d416e808f026a0d12047c057004e02d416e808f027e0d12047c001004e02d457a81fd09f6146c0ed8027016a07f40008693011e242a0fec00105ba054a0cec143068902d6013824300ae000405a819d03fa0d1415b82d70dfa1cc40af828b204e40a47f187210d1907f6013832f00060674805852f004e0cbc0ce8139016a209c14c419d804e015c0ce8345059e28844ae419d804e000436c832f0006067449e8963016506760a48001004e06747128bfc833b02d4013814500020cbc0ce80c509f614540edcf3720523fc47f18e73204a0bc4411419d804e0cbc2b980270002054e9108862816b009c02b8001051e1a4c48580b50a66054c0afcbeb00f9054e01380b520160a0c1978152816b009c000869312160a3c02b80b501c721f403e40b58d260cbc940808fa2ce462a041c13329b5009e013805712ba02c4040cfe320060b947f8404fa04e0c8c80140379b6a)) (q (ReplayFast.packedGroup 6 0x33ba130c0f526b61e8c0639574849717f43c99142842f17f410b40cb81961f1a124c06f092603d429385b11ab5091e51589c90b6e284a122cd0b172216dc6ba4241895a36a2111c4931139085e317816908e2460410b421d8b9e2e9a103cb8d0f4e04c603781308407107c22940718c1201c2085d2492b3103f624985fb0c6a061c3ab820726cd01c623a841b00e203f44238415119a289c51c93e7147e54e44238a3514821aac08589ab040627140c0892113f9080e97083db204103f603880fd13721dfc37989b681fb01c411d84152616044407e930b022210543bf86f302a728c450d85b713a103f651989d30b6e2872038c84701fa054c56d8ae704061c5c355821d14da233456f80f5082a1074a9c8acb155a01c493a8abd153e043c45b82a11ea1087642380fd02a62b6c57382030d561c5c9708a9f06261074a9c811307b60d14878420382a603f43798ae482a7054c42380fd119a1054190840304761dfc5788ad915fe29e40e5842501ea0bf4354875f2b45054e20e8003062e233420a80fd080608ec3798afd14ee2b5c55c80f50396109447486a8826f2bac5668a89106103f6122815304761054466930b040615ac03785fd01fa02346ac813716620e7207ec5fd16fa2dd407e8b4316ee1aac3a481690439080e4238d910be609020a9c153048a080c3bf88cd082a4c2c111808d1bc635fc2db8d1284472e6c1118b3c8407054c12288470efe2e2420a8d6d1a064c2c2db8dc882a7054c12283210e2e080c03788b31cdd080e32185db039a080c20f820101da180432285710a8a0c8442384031512114c40c87a9025a03040f38bb526660432122c84704761bcc1228d9516f623346d383b51b690916379823b108e100c20a841d00060c5c1238249030209140cb923d083e19bc1de83cb1a3d092620e8003062e10542018b6d0432065c9c28b3b068a48ac1508fea848f34045c38d6b0467072c1194245830210a448c423d847a2e1a120cb711b2e363c6c88ceb03021d2435383c502d2184c9789159291508f66808dc70b6e35aa11dc6450c8607348b9422386261c0c48d421d905e1e3c2e8876a84330ec40c184210cdd082e07b856e82a7211c0a94077a30a01da0edc28511020e92075c0eb26de02b42f0903c82bf46fc2e34153839a054c00884ee82a7073427782a7000a0154611414f8ab2493a040c081172504ee67683c51b4104de6d483c519dd042e08589aa81e303c45724113a9ba4512085ca0f078a290207ecb7d078a2d0a078cdb5078a33d2071cfe9202e0e047e640b5948204443a48a0e81531d5c92840819736285c92340658bfe51c202fcd0d1a064e7468940598242049c72b404f824a3aba025c42b22b9008e5208d970abe368200ec561146d005633a88630d2655ac48540018002008c00a801d027209d4027833f004f1bd41a3401d803a230400a401d8002008c00e804f004e008c00a900b0002012c9c2900500b2000c1a281350165016619782dd02bd013e905804b8002008c02f804a804f00048ec801580020054011801da062054a00ac00100460054137805f003a009c4a280651161009e02c917e803b009c09d878b180214ec4f640158002008c00a801d0102013c02f8945266a1bcc37a95cd2769020600e801500461484027c6f50f150076000802300be013c00e94a100cb4b84025401d8002008c02f801d0042012e9078c0a80431d7ca91401d80020084011804f002a017c14e920d0d324e1436c8715122a14dc025801c8043008c0278137022a02c400a82430002017c224846304f60f3c07784a5048216b435180dd12e600843fc832b20b62d542e590f480b330446008300809f008c00a894522fe00043c5805f0df6498c60089b30651005628380150dea209a00ac04f0002008c02f801500fa0c948028058809f0004011805f009e01663b993851811013e00a80010d02008c36c869f200a1c5490785370096199407e85a904c208741588066809312d427e4027826609bc4a240238002009c011827504ca054a011c001004e008c1239238804701240a780490dea009c000826f004630844a28031010101260008049107a013c4f68773270a1a84054404f8092009c000827904de09f43b995590d425332024c027000209e4137827d00b2008c34f8c192416498c970807d12ba012405880b5009e000c42289051eae42d43b480f305422dba027c0310db2012c03e86fd052a16a4057801922da0ac4311804e809309f413782791832482c10c807c804f009c4608049004e1b9437a86f30dda008c00080652b9a4cac11e869f2bad01960248245004d012601388c10046009c37a86f3009257346238023004e1bcc37a804926565734000869f0e5249a42838241053a1d6ca914049804e2304013814f0e0a008c0248243004e1bd4001871700021ca43958c211db2042c13687b5016a1374324940506064d4c51a4049804e2f0c01380010d3e1cac176822324d1009e0118001004e012443e87fb0046009c00082e9009221f4032820b03b50126089807c804f008c0008049004e0b741a280e3107a482c3b986a10eb209048aa932a81c70b741a286d90d3e1c54905843b087230cc3f440278092008c032802705de01f2032c0b1004620f413180f1099d009e02480b10046000436c869f0e2a482c1f283a30fd2) (ReplayFast.packedGroup 6 0x2db43be8b6e8513274c3be89d0850f0ddc7ba427d81ee3d7213dc06d10ba279441e42798efa33da139c4a10bd21dc42a1401d8ada0072138cbe72a423652136d5c5010109a63178a0282c7151c0b142658a9a0982131c2430781095e25b8896834303840d0425385da2ad2124c2ed0bc9088e2a3822281530ee4054424795525372089d5a30225091623f845c84830454129423d8b560ac2119c36f04d1085e0118fd28417146c557420780461dba101c62d145906869f68482832b095c39741719df60e2209dc76d0dda1b9419e4137916e111c13841318aae3662096cac701e6545a063c2a11fdd02d65d69350813f03e417d4081a456117c2f3877280e309c47f94037806e065a011c41b0045017e2ea91890385008e985805f083a000c20a8071010227ec304802315ba2ab45368ae715ca2b843a4809f135645e48c1829f15b62ffc56f409f8c12031c2b28ee515b645a40968ade804727ec011809f0262060409b813b016a29046d78d971b6a460c0b48240816b060409b813b0c6a05c405a91830c8a15140ca8da31b22356c4908ca2832b0f142ff81810c6a05a43a4806510a6215c0d5917b032a11c435592e309550656a288d8e816b0f1451a8111016a1574355862f02d21ef42e6861482e30f143048a3f1b5a09946ca91830e9212ac6d38763092d04ee5078ceb19e233d48c1855d053e33bc3808222826f45e4507811110aa2902098c9c516862dec5be8b7722f2460c3a48b7116ea1aac24b409f93f6367c51b8b731aae45e48c181811b1a36644908c9e804727ec08a809f018e04dc9a1813119ee36bc6cb80231b6a05a4238831b040d04c60c080c702760c6c0b883c52a922e9c962813082e315946758cf1175e3b943b38436827736b442a8cf4825b0c6c06380f509ce04b436787a30c26313a09bc0c716862dec5be8b770aca17fc0b487491a6a3b942738bd8813f33b45b98da1041e04ec6ab85ff02d2072c57485c5261234aa040c05f083a000c20a807113f6182495e857b2596020456e8aad13562b9c56d8adf15c2031c2f8855f08e20652040c081146a28dc51c89c5022202d45208181013e125a040c08104c6031c09b81711b5209246cb417183020f14aa4885502e2368a09bc08116ea2dc45be8b77178a15342fe819481032dcc6d08d8d076a366202fd30b00e2017c04081370c12068410191792306191414f85450e02082c3bf8b0515e2088c57f420b96162bbc581816315f9080e4db81538efe26e209bc609257a15ec9658111135a22bc4d289af136226e43a4939b01331c04623408180be026420e8003082a01c44fd860901020684063813702a6072c10185650efe2f6c553420395de157c5ed8aa483432be43bf8af6810310740018317082a01c44fd86090806181c8b4863f0102151409b8153084a098457f877f15f9054e58c8ad8826f2c7453c409980be1074001841500e227ec30484030af64b2c18b8081018e02640a981370abe068457d84b315a506862af80c70bde11c40d08425039609845ed8aa083432b6456881958e92465209bcacd084a04da0a9cab30a4a2aaa04cca7914e629d45378bcb14d61d240ca408195f22ac45388af3159e0efc438405f80be054c2018071082a107400181a1048a27ec04080990406460c14f87010416085c18c877f0466361210bc23d1b0609cc6f0420b830221542db82171ad9080e1368110813309144fd820324f61f24426809923060a7c380820b0efe340c96a8d12841708f496a8d108133082c50d4081834201c44fd8081173e1dfc5ce408180e227ec20e80030342100c20a8245048e05a42f9860914d202648c1864528d20a7c2a2841f0e02020440a87b91092114c0d283190b9e49b45cc40818c5e204435c80650101026604c89d0848f2d443bf8b4e848b27ec1078245063209f20d0c41500e227ec95e857b0222091c13c81a104db085c13641a1942a284450681cb034227e213cc59f13a6272c4e389c10e92019431984932736214c2398701270a270a0a9c05f083a000c20a807113f6100c8bc92cb0222054c105c3190222054c04c877f143a08cc51940998efe274a02fc41d00061054038840326860c5c4fd860900be09f406380990302082c10182791b061dfc6c2420b884a49ec3e491a10f52204c0988a8908a5080e5408ce8813329a413d828704060a2202fc3170af60264063820b0302017c1de823304f2359c0b88d7884f30d3c42a8d6c80bf09e4212927b0f924684426881300be0f2c229427999d233841da8cdc841715ec04c8a6904f2080c4258b8316d2082c10c8b5a84070d3c5c4885500ca060c42d8b57103a080c91e427996a22d2c5a48b4514be17fc317806f2635026608a820f051e09e411981691ac602646b7427984f23432147cb8b16ce2dfc10c8b59270a2cd4380891a851717cc93b42898efe2e7a143c77f16a109f6107824504fa0a1c119877f1aed0a1e3bf8d0c84fb1dfc5c9427b970e2e741a78b4e841701bc2bd8b95077a498c5b4827b166e108c105409f8ec6027a13dc34f061e2cda13cccf9168e284c55883b51a09098e1318a0e84ef19449a4410b8216333a13ac4251445058e23885ef0926058a111c4710c5e088a139ca8f24f509c6915877684df1d5c04f426d938e16dc514426599ea36b40b48ae484c72ab45a18ceb0492))) (q (q (ReplayFast.packedGroup 6 0x4ef49058797101225ac4678359083656ca065c6630b4e195c38589cd04f62162036c1cd05c5004620f923d0c2d002ea018859001600444c493d70dfa25ac001806d0462106c0008409129d01b6466806c8023197433186570cc23b340368011119a262c3bf8970802301b43308657005619142b886fe801701b433086630cba195c27d821d1d9a45a436491830c12002c17482f48017197433186570cc23b3403691690c12002c008918301364f5c01184690efe2614463896d11c6265c2ae847100de500c74e88fd089a032c93d42f58016004404d846912f625d44b788d511721aac23888da843b13ec17a806d133226548b4898308e2195c32e86c9133a17c40368469001600448c18609118a026c470855f00de3a943b2876929f6215c42d917b0f1a087426c42f58cc2195c31b823105d300ac37f42e7880e0002171c02303d50b5e227800085a30c0c15ac41d00050ac688c9071057e432a155d05720c20db47c342318cc2198c32e865704610a567f88b2f200509369fd8c16846b1a0c0f741c78fb64c5a0dfc0231005056e070815a82f3240c414415d82ee3ec205dc5590aa63652013c1910c0a169499c95b102ba071c05d8179004e0d246228926804f02ecad8815d038e009a0aec7610cb606441e9823511ca0e940df815d13a906fe0bc824d037e01fc20e8294837f0f4c0c881be849b02ec0e383450c0a05e40bb8c450b7d071e0c8865d2ba502ee05d876d284902ee3b0865b0cb205e40c886050b4a071c33880bb247e0e9c1d293390d2e17a412684a305560fe48ef42ab8cba18142d282ab1db102ee0c886050b4a48fc0bc85a50c0a064499c87610bd2128c32e80bb0557082c0578bab0b7d02ee0bc81c707a20f4c2d2860503224ce434b87610bd2128c33882ab017614044fa42ab8ce2197437991bb036618244338be8852b19740bb943b22da3b7208cc2950232048478942959ec6049c75841c78dfa05e40c886050b4a4ce4a1d40bb8c0a16940c88a99017a1d8432e93390bd218a47c084a301762eaa0bcc1910c0a169400581c702f21d842f4869d13d905e60bc85c10e9e002c8a981c780060aac24286052802064400595d3052a0f4c1e881c708f60d245d442ab82f21db42e04287850e3df214ecec71d960b1476142958c0a0a52059c879177202ca14ac17929ed07760ee82ab08010a4e0b481cb106e0dcc9e4415b863a056a0dec1bd11f6291c5f78a6284673eac119837106b63e22144c0f326390a16876876921f109063228053a6861662015c6f5083200ac905885f083252ac029824108c500ae121802a84830b5c12a802a845f1fbc11741bd8c3e06f2084c109130d086ea889580837b09046e5855f1bb506de47f8cce8363140c22093d083530bf493240efa55202ac0fc40e591ba49fc1c740df99aa2d342198c8280bb495c0d4402b80560172055cc97145e03cc5b5405d88c6014e0558e97082e1baca3b80e501de508c2dc875100a6107c48186fd27f6086c1ea804d079e18940b2833101be05b4ad093bd07522f441718285028e0544076805d0cba06c4766929c8363160c46888e324ea234a02ed16d25a2017459440e581563a5c312947701be0cc420b93bd28463eec5e882e281574b3437a8417288a4ef437582b50df60f9422c841f0dfa482c07283a907ba252455f92d70156240c0d881b7037a065c5ae8ac512b234f464781cb030227b4a6493a91a8906f61a681bd05122ba46f882b1198d0a2637d8ba1171e23e459c856513da0c4c87393a90b3506f637d8a63139e230c5278a050396061c4f694c92752295a0dbc1b7032e1df456481bd16c235049df8c92836f0d340db8fdf00023ffc7f683e9037a0a240fa8ba506262cf2144c7c723424a8c4368391071a17241728b1b197106f64dc8a5314ce274c17a8a08836f06dc5748293052a24bc9fe41b795d20a220d8c6fb0f2a06c46c38a2f1ae625a464b89ed0aca0c4c9d4859b201106c60d88b6f14662b642fc829c836317dc0d8877d193235d4400828e81cb1bd407241b194621df451940e581ca105ca2293bd07a24b5c30483d507ca1bf49d7885f2956116437582b52b120b9c16881e905d206c468d8c8312ca523440f41b187a206c40cb877d19b106c61ea831f03622f5c58785f7061506c61ea83d108b20c7c3138625038a51fc20f83a910ce06c40db94b5064606f44a8827322d90c8e3ab877d190a1a2c5a7431f94361df450e42e987aa4ebca3f83d125ae4d52168c6eb0df6077c0b781b502ee06bc8f087530cb616a43a089ed00320b442f442e787ca11641ea83d110be4ef41738a0d178e31dc9828cca85cf105ca2293bd0dd60ad407283d5275e51fc1f2845929560f4442f86fd25ae182418f8be31a4a325c174800104560b9a072c41701ca05d40f7431f8e8e5624a3f80c126aa06d40d9817722e2219c5f0852317be237c7728bdc86172eec5008bcc85fb05dc9ed82fc82b716140ad42fda84e45b217ac62d05e906f65a88cd91a3e343468981bd190d0bd62b0887a8553090c15442ed8aba3732174c2e9140a0c7c66242eb8936127c2cc40fd81ea03f2174c30b061a298a173cf95207d0b462508714858f39d45eb8d1f0d5e340a158c3131ffd0aa635894fc853b326c6bb88011a510a56ae38b92852729dc3be8a78852345ac35d88f2851f) (ReplayFast.packedGroup 6 0x74c20a929f00021d44205800312b655dc37e83dd078a0f5490a87130d0a10021acc62923d213e204ec0e70139075e0c681cd0da6075c24a83a306b2301428880188833387420c82bb057238fa20cce49057e38e2207c40f06ca3e5c1618eba882f460c95e89f6882700e40ef921f26dd0c7e965831e881f103c77e82bb1dd9103e16482c321610fde1fb82c90576396a206cf07058642ea1fbc3f71cb90fe6368884728790fde1618e8c863f211c37f42fd85fa412482a83612095071e160831e8017002c0e3424d801609321fac00b25d50fc600586908353002c0d44179801605e21eec00b298d072600581c887ab002c560413b801604ea03bc00b00ed0f4600584ba879f002c623409d801602721e4c00b18450f1e0058b22878b002c4f6433d80160cf20dcc00b03710f0e00584a88783002c23d43a780164e62044c00b01110e8e005925c873b002c46c4399801657621c7c00b2ba50e3600587108713002c992437d801655721bcc00b2a850dd600593ac80cf002c033437380164ed2102c00b0409028600580a086e3002ca24436f8016388a1b3c00b26590d6e00588aa86b3002c9764355801627aa1a4c00b27510d1e00592fa8667002c930433180164b42197c00b23250cb6005916c8657002c8aa43298016199200cc00b003106c640886b903610c9e005809924c10aa61b3837d242a23aa124c02b236906b61548d6d0d5e362a0acc2bb1cfd039601593c2819b039420e800b035a0584271815901ca179c1d187750ee617840018c89117e0794066844711660d040ff801505320514019934b049213cc06241ad81ca179c1d187750ee6104c9be88f507e60fd41fb8003035a0ca40f29281064d0ca600585e70e8a000c2f09155243e1a4c193c0cd05320d02072d29f01c90c96a9d8d931b4a15446d84287850e0c941ba88ca864b408c1c08fce850f0a1c7c1432387860f1c5f6430b861638f4728836b1c990c2e18583331c850c2e1ae83771c9d07f61fe81fd06250ba62e38171019a0de41bb913f06160ba47c3431f863e3c5c1b58f0a863f0d741bb8f0e863b002c46c914683fb0de41b681fc8627115c1e6430ba27e0d547cd8fa100120ddc8df8f8485fb0bf4868835d218d0bf61bb836b217d0bd67c282e9857a3ae2166c02b23f109ee25c819484c324c49b7424185be30c48df41fd92724392066c0cd0729029612080a503fa15342ab8dda83fb07f4120d42b048215542ac8a4e848350ac525856d1ba102966f280a50ac6374a119c6430bae09020b8c17127d64182118c00b0da6075ca24415dab42000a099cc03039a06342d28605124e05dc0ae81e703761074099874a845b38745d9422b877a101413a41c3880a00020d1c233186d055e0ab8d1b034633d4015822b169e070c50d8d1f00461824321930b26861914a4c8ab91a2e34041da8d110ae2017c99d8d0b296229820d1c22b03462d3a115c00b0386055c68d80230f5e33d4304806d02b64b840b282052b460f6c221901912a6339ca25840720020f9c00182cd1fdd070e0e18d1e843f0604ac0821b0f8e114498741a38016055c68d8609157206040d1841f1a3e070c50d821f00de34043039169108e18fc6888d0b0a8a03d413084e700064dec3b889ec843f055c68d86091572107c8ae80f31909070e0ab8d1b22f211d49859183053e34046858d171a221c040b141a38016055c68d92f9040d056e0118fb082af056c0ab81a314364ef40148b4f0056000c642933b060a03cc31e83432416087a0d1c01702af055c9668b4f038600ac0018ce71572321499d947508621f1c20d87bb0ffa48b40d18627039e1dbc33e822b03de4704059422b8016070c6739475234221b42fc80d901c2342c068862d106621ec688854508f9068e0c085f903d64cf40f491e90a0e059437f8fc9106e068c33a867f0cfa0ea47fc8ff51ffa0554325415782ae4b345a741579572482c50d81c319ce065c54687c70f76055c5ea821f809a339c0cb8a8d0f921fbc217802b08364b5c23182ff190a48b499d80f31fde08b47f641c3a77a056e67a87811a3d037e8af80028197128408092e6802f00ac20d80cb07a2037c81b83d5043e20b4005809902da00ac0018edb01c2005a06fc16d00564d740e9806b081a516420740cb8016106c04c9037049a032c005860b01264ada065c00b005605b49d793c70cfa4e7c96887530dfe4a2c95c87728133074495a40638c1234740318d1b02da33cc0148b4d0dea312453f800319ca343c0e58425080e032c67f84930132183ca7a877325e61c046418841061203e417d87ed0fe2202c42783f08133002c3048cff14fe343c0bb8d150de6342404c8162819718240318d1b0b220684460934e80c7002c3048d1d0efe33cc0658cff0056106c38b824d268e002c014895519aa024c305802b0006056c070840d267a0cdca8e862503a22f4c0318c830386210406f95730456116484940cb8196182468e86ab094e1c5c015800308361824a9c93bd108248b4070903721b23be48df82cb20a5032e00587170c1234743bf8cf30056106c00bd3af049a3e72005c00b002e4f5c4b68951019600ac001841b043b102400040cb802e4f5c32e86630cae19840058ecd133a1c2c4e6940311cd005e00b800ba616002a00bc6610cc6005c32e86571d9a032c118802b0006)) (q (ReplayFast.packedGroup 6 0x168c034841b070e067c1ed807305fe002c14d86c319220f0a039c0bd0046106c679800b169a100c10680fa8017008c05e841b19e6100c0148ab70016286403980811a1e04140838c83061e4b8466a84770306109c2298813102e1ffc3dd8ba719fe34741ed875711764904054839102ca01a411489650696075400c80c70aee1b1c26e8043053105363bf8156810302f4011841b19e60b6420a92e10a3e01cc00595c906a204ea039c0bd004602040398cd481030ad41c380bd0046105420d8029039a40f42f0846b108234741ed858680e7066422282088017008c05e841b19e60b6420d8023017a00a4040903d033211dc99883f102fe2adc379800b25fe342468a8d0f029a164467f8471049601a4039814706762f4a0a6c41b017a11dc011814d02920cec0348c8307ae25941c940fb882a3392040c0c7020603ec040416b8b225432040c5f5004602f40e682b50102210411640c7817a008c20d82d919e502f620a841b017a031c1298cdb056a00a467b877d02ae4b84123894918f20a840b58a0f08d231e424188c1216505aeada8fee818f02f466d8cf7039607c43be815718f2004498387010e1e33bc07c81f709861bcc2a48cec817b02f420a80c704a61e043798355254205aa101c78102d733a46898d0d190e072c10140c78052031c22492e10225031e201802906de1e040638a1d0f06055c55d8d19082a0ad49708ce913de0c5c66c821902d6340c2b185571a1a21a468940c78f0200a422492e119b2044c4a48c87084e406c2218ce9056a56d4063436f8f0200a42248c8706de4b8466c81131292109c80d8fef088633a415082b486df16940e686e7293a23da19ec2530856109420a8c7684a7008c5a6841b168608c63c08b5083ff0ee45a8415f85463ad408b8f04817b1e0c0ab400b801607943b695dc801707341b787db0de64bfc0f382310332002c47b80bd056a05b408983db0e6e057a005c00b039a079c11881ff0da60dc41b7825302920cec71388f709ee002c1188199150a179c240833d068e1dca23bc02313b233ca085c10b14ee11dc11dc23b13f511de099810b14ee4b3426b8ae482f305e4201810b14ee4b34572840715ae0e8e23b83fe82f300ac572810b14ee04bc0ec83a315ad042e0ab84d1032e042c572802b277a0f9456b8aa5083e10241a688bc82172a94268819716161d5c26b81330046081c33e874702ae0eac5748ad709b22bf48b4918315de26dc8bb8ccf02161f1420584cd0d720f1457b871311e605e458144d983a6008c21481872af21f1c95183910696100405882e289af1e0458544d1954a055c585920b15ca4e149318ad7080a13443b7867d0f0204cc98586450ea625348c18533150626da268c0230f0204ca267c40b0812357a266c40b025d13266cf82911b290ade15b94e2800754940014417856e105a209c2b708250c7e15b831e87f30adc1fc42e9856e0ba20cec2b7033903ae15b80ea84c30adc13044bf856e209a120c2b7048107760ee800289770adc76d43dd87ba000a0dfc2b7037d00ae0158002896f0adc9c64137856e04da040c2b70101017e15b805e80e30adc038426d856e09b200ac2b70029057e15b815e84430adc11044b5856e4caa133c2b704cd08e615b823889670adc4b144ad856e4a02255c2b7152112a615b8a42878f0f1c00143c5878a000a252c2b712bd128e15b8796893f0adc4914495aa0e000a22fc2b708bd0be615b82f889130adc6444485856e48ba241c2b7108911fe15b952c818b0adc06240d1856e034223ec2b710c510d615b843488f70adc8e74479856e22da23bc2b72b890c2615b830888e70adc37144118822000a236c2b7299d085e10b800288d70adc8c34469856e48b2232c2b71a451186a29800288bb3a5c0014457856e48aa225c2b7128110ee15b91ae88730adc8e94437856e47ba217c2b726c5108e15b9382883b0adc8d643a7856e47721a2c6eb00050b861708002844f0adc11342d585aa000a16ec2dd00050b4e1698002859f0b3c00140d581aa000a19fc2b7067d0d0615b834086870adc1a142ad856e0ab2159c2b706890a2615b82b2843b1bec00141c3874e1502032c06524b61362099c157026600ac001841b038608746c341c3a77a04ce09980030dfa0a245d081c303b2361a144c41d1b620a246c383a3880a055a0e1c1570746070c6d8441d80020e8e09982b48217109c08541339b6204cc2058156826710740ab83a317424b840994421856e48b485a43a383e20adc09b8db1299e361c2178b07198a0a841d1842108460d02217c22b02ad108e6d88d87198a0a840488157026637c41e993df25e629ec1df8e8f2a72372c0ba90cf091212e49cf90cc884307c415b81371b62361c66282a1056e533c7f543a39b62533c1d141339be236c415b94cf198a102c0cb8757084e10846c382a1069a01441f68ba1101a4a8c8a6850d02fe2c1c22f813303ae37ac1a28749216256dc85e44219b62102c20e412d839604b220ec41500010e8e1a28fea85af10943e5925e8513074c20a929f000219f40ab840b05ae000c48186fd07ba498c3ae83c5032e0e8c47b8349030e298c2728de5051202949bd42d7882a0004205800328a61054000840b0006112c94f867d05ae074c5318cc501e6498c3a983c5032e1d0c3808ccf080208bc3e443a38b4a) (q (ReplayFast.packedGroup 6 0x431202fc76d056a1054224800b00460184038807307b6017c0e6846900c653843b991e90eb20cc41a9868105fa0a844ae407380c21124041805e80e3018420a80250892008c039807101070ad420a9341031a07340eb8c0308be0acc29a808b0db21dc4031920f07b2020c38a80910a6e4aea041d24b094a1c4c04185e9243e06d40f340838baa020c48982df052d020e0dd808303cd02469a087710db2300c0e6871506520cac0828c8b126e5744199890703cd022e0eb81cd180614d40c6934129c21dcc31491e90bb21d643ae80b906620d4c19584f91916279419994d9031606ec2cb808b003101ce03082b5082a112400583db00e60734234806329c21dcc31491e90bb2179c3ac875d06620d4c19584670d02138c0f29333207a0ba427c81030565018e0e680912b0e0d4c32d806281230734048873f0a0e079a048d163039a002c18580cd09c618a40f2903d05d2483c29b82b30682242c09c924b053101ce012802300e30a3c5b54063816a1192030d2e100bf0094011805f0f061dfc5d1405f804a008c099878117490096224800b004601cc21281cb004a01843af8783056a1dcc23c87750e02018c950895d05420c0caaf822b01da03cc085807d1fd61db41a0801500be0f4c048839f04820a62031c0610ebe1dcc38082b5004a1e0403981cb084a1124011806312ba29346f44063918201843af8775056a11e403182b50eda04ec1cb82410125018e030875f0ee61c0415a80250f0201cc0e584250016018c1158aa7164e2bfa031c2b5004a1e040398303197e2a9c2fc927b234221b441986f3197101860128061126a07c4224807307c602a2012c2b500e6002c04f802508920f8c1df842503e2008c3bf8133026e01c47f78447072e04ea012c09f0046018c03982a1013e009438b844900e60f8c00583bf039610940f880230806281418b86a916a64c1a012c073054211241f1800b013e0efc03081f1080602ac13a87170046323c551875f260e06443808cbb071e33043798cb502c632bc9ef860b0b2212bc0d087c325b6078401240ab80e60a8401182ff06121bcc0118cb5015632bc775816b0cfe1db40f2889281571c5c01181f100e60f8c224930719761c0411192d5198221441a387cd284a49ec551409f80e6008c20180bd013e2c240638274813f027c15a405f83220d041e99429074a017c13582fc813f008c04f8133089201cc1f18cc7054203bc0308d51032202fc1c78ded017a07c43af8773026e1c0470e810706820f4c83192f31b9a54e40b281e103ca22fc07d90cf09ca213439080ab0d5a377207dc02300c2354405f92f307a6331c03982a101de072c21284030f92203c1db83ed0c360d2c07d8de7033652e2083c2a10016008c85983d317f247cc453409f8046331c03982a101de02fc0308d51039610941f18449013e1f2440783b70c364e1444387011bce03ee07c81fb05f6173c3f8884f0a55027e0118cc703e21fbc9838a7f0e02027c6f340ef8046031e1688cc6817f008c2018073084a072c05e8a651536331a05ec4510046002c1dd8bf9077a2c240308d51198e1d7c0c883a900e6072c21283e303e2112420182b50ee612ac09b8701025a557c53280ed01f24bcc6f381e502de05d405f806681572eb405e8de70fa204ca049c00b107207941434073882a018404980730f0234a2039c09300e61d7c0f884490f021e0c5198d8b0ee64a843808011116a35fa039c75f00e6064404987810f06362c1c792a11b0a326c6bf85ed01f23a9c2a486f31aed024e011807300c234940c88093145e0e3c6c0875f270a3624380877f02664a846bd80ab02ca1bcc4ee88c1095d02ae0118d8903220e3c6c08b011ad2058c3798d728127008c15a8317022a018469281f10016100c3af93851b1252fc0558701077e1dfc35484530266187440992a1234206ac6bd948103f101ce0058023082a024c56a83bd030207c42248403056a52fc64b830308a6204c8d080ef2af235ec44380730265024e3c18781082a362c20a81f108924c1c008870f0f021054005840315b2326c6bf8181077a0ad418187cb2af1018603082b48103024c0d0814880c30184224838703e210540544061882a100c040878100160eac0c387831992362c18182d6804b06bc0d98149004a1774030862926c213cc19940bd8b16547a040c38703e2112420a808101530d54a7a408180160eac0c38023080604cc23682d700e71dfc6c440638efe04ca005c0bd0046106c6798d1d029a02f40118d1d00c62adc64180fb017a008c20d8cf30796002c5a6840305a209d2031c0731026468405e8023190602f4011800b169a10540318ce50d8a2862039c0bd004601cc66a819100162d3420d8cf3080602041d480a9082a0ad40318ce514320c5c3af8c83108204b2054c0bd0046002c5a6841b19e610ac64140818016008c05e841b19e6100c15a8063067a1ce450c4073817a008c68e800b169a106c679840308520ecc0398ab70102114c15a8063062e2862040c0bd0046106c679800b169a061c0404073817a008c20d8cf300162d340c380730103204c8d0808080e702f40118d1d00162d3420d8cf30852031c05482290766100c2298415056a339418a927b17a61f1c3dd8072818f02f4011841b19e6002c5a68187100e4934040d25f01f501ce05e80231a3a) (ReplayFast.packedGroup 6 0x2f41628158833302c420d8203005505660ac8e8082db4ebc20d84630cfa00ac20d816d03324034a04824911d6005a0ccc41b02da07a431386251f7a02c433e802b08fa1b940cc84b529f252840f08233098207ec0fb41998dca106c0b681e9039e074431380b10cfa00ac23e8337027e050c09a80d9082e092429f82050dca19640cc8603091e529c26e41998f9e1c1a0b6c41b016219f4015847d0072077c21b917102da1b6c37291e908de22842ee80011c3a0afc0cc813f028637d426d82451c81066625b81fb098239020b6c02b086e00e420d80b10cfa40340b6873729f219140cc8000840b09140fb4203809a0a520eec1dd2051029605281f683ff02cc01541fb8a8a02948b281bc83f307e42a885671a1d07e667f855519f507de7fb9027057e3f5a0f0c03f27e1066670e82bf1c2d027604e819883bb16bc7fc8ed3057e480c7ec41d58cfa03420d9c20502b5066619681ea823711cc1fd848880b31cdc4a2401f80b2007c16482c3081a1da48594059850a116c15e899321b1007e00f8eff05763bba00fc01f0ed200a615d8f06803f1da477c4017803e005c014800b0c1219144a4873708c5013e28384be809b013416482c505763f242838ec4809b3fac16182bf1d8e141c7e54017809e013408d801f0056005c08a800b079e2304395870f128a06bca3e810f00620162027c11b003e00ac00b811523e6141c3f58339006a513c02781038e560f3a072c0fb12862d042198cca809b007c1f2801f0206013401591f30dba1164072801f0056002c09641038162007c015819906720884014823908e6402c00f83390056005c00587370e5a1cd429f825502060e0c5e9419ba3e210e20ccc01f0016118a0c9cfb70e7e001c0c5d4f1055905fe59f81ff14d5046e005811a82e709a43a382068053482c00fc017003e33dc0148cf302fe33bc0b98b430c124b2c55683b519d505fe00f80290af633ca0b9c01f005233cc00b8115023100a600f8029199a33dc2fb80fb002e498c37992e119b633b45008b428053007c67b85f701f6005c00586f319da200408d8b42802f05cc014801f001605fc67986f3078233b400b8cf082ff4af4014417382da00a6005801f141e05cc4e08029039a4a5c21e819307ea4fa20b9c01f141e00ac0f893bd0de603ec5068a13054205cc50c837308d20f3c50a810f0e56152407c8f4e82e7007c507920b1416061c00583c102221bcc50992cb0af6081c50e8a11142a1d1c1374163816e10e209bc303080e0a84210401f82c6007c00580010c9e31242038ce4803f4af408c86f30892193c6248137003d058e0058173023700a40e686f307821b941b98cfd27d1005e00b811b09f6002c0b981cd25fe1ff404c83588237002c000816d01f6002c3278c4914fe11a43b78cdb19de23041aa94af0542152411f90b904ba0b2477b401782fe046c014801709f6312453f8cf7260e33bc4608701095e058c675417f823600a40b9411b82ae1e0c00b827881f703ec08d8c8281f703ec3048a9c81f7046c64180fb13f24c2c640847518fa18bc8bc8c7b08e217cc95e918302ae32b4643883518fd046e0c58c790f02321a07dc0fb0236193c0ab411b81f600ac63c877f190d03ee07d8b2b033231dc0bf81b303360454005811902b6046c0ab820500720c6c21e82610566334a08dc17f01f62cac0cc8c7703660454005802901ce035c54e83c9108e4b349c08c7b18f2101c54a40fb83aa055c18d817f0236211c3048c7b153a01bc0c080fb119a31fa08dc17f036604540058c7d0c124d0c9858a9d18f610bc08d8c8083ab05fc30493430af62a7463d8c87076a31fa0d7c507083105fe641818b18f205fc641818b18f2002c0cc81ae8367066c00584bf016506be1738c768337002c23481d3016207aa0ccc00b074506360e6933c831725dc01593bd02da4ebc37982f9003f230400f417f8f06055c0b9cc490de60dcc1018230819f0b0406740fd8aa603f2065c0170c1d01e603c80ca82d72a5c0ee415f894600aa042c08500f20cb40f481eb02de0e220a7c743065100563968014829b03e452a958082932b0c52d89d301f2282209cc06f079620ea08dc06f162904660ad806d00721bcc32185db207a12dc32740f78de627ea05fcc9501ee356205ec2371d0101d608c8eff1eaa046c877405980ea402479e811d1cf1013e0278e7900b202fc732404f817a013a083c10702e504b6096829d05922eda096c29d20060b2c7e5405980b20a8c73c4121899236b202cc2a300b1047e29685b4820f098c1914105820e04147ed810786ee0d7480b410586c23f32081d0271da20b2c7eb40fb829e1e8c8d081ab111d03be1cc8cfc81c7044451a8471146d03361988772818f3fb41b58ffc817f048408d8e5c817b047c0af404f9d6a04a402740b98e520f42041c4470c2e020a045c2ab01163e8c1b58fa881170da435240838116020a055c0e321063e0a04fc55d1b25024e0e681e6812324c4185408b8116421c1b6906681170e041b4911081073ebc7c7836b1f8501ce039908b20d20db47c8407380e6445c1b48fc480e70dac1c08fb280c7018c51e85650265018e2b18561147d00960118325004a018c0998b870a9e2e62031c02300e6018c2a88b8480e7159c2aa8b8080e30b6c23e877280c7008c5cb80251b4901868298f9f06d2))))) (q (q (q (ReplayFast.packedGroup 6 0x458c1cd83d30ee6009400585190656022c34e88b30bd2161430640838122021c008806100be105409f80730eea090c3b682330016020c27d85190a1608f404a82350c52387406785bc812b07342234083894a02d2039c0230eb21d7c3ae832b07b601cc065859c80e71d7c2f3942e80c31db40488011010e002c01180610bce1d643af875d06aa0cac1ed841506a601cc04181d7285e06f2030c41501221dcc043877501560254389802300be1db40128011075208cc005813f033202d41e992e1072e458c03983490cea0184390810b026636d46d68b7b020a2c3205ac23300be066470e87730eea0f6c22381cd180602d4ae840ab8de604ec1cb83f301dd025620a80950156017c04887730eea004411980c50332111c70e81cd243e079a055c05f0122021c1e99263027d025604887750eda0044043800b07b60e5c055402581220044043800b0eda170494785c307b6521c2ec860325c24e143ba839722c60de41a480d1004a14540394091810e11541f24011810e079420a841b018e05bc11a876d0276017c09f83d3012a0244119800b0332004422390c321ba0dac827413f8466002c0118be9042625741a081990f61031e043841b07b61d7c3ba8397082a08cc005876d0276017c0cc80c6820b08cc005876520a60dac86240ef86a60d4432a865f01dd021e15a8087001607943b68286812b08cc41c40878466021c41c4091a5c2075c1594087883623043b6800b02aa105404387750eb21d7c1a98104810f1db420a809100be08dc119800b0566066417e81612426021c14c9539012a1d643af8352812b02543b94087827e0dd4043807b115218a419784f308c9025636c80950532005492584ad098a04d4944871482ab0acc02f876d0466002c0aa86f90dd20cc43ba877302ae071c70e90d105fa0e041f98f9b02e222fc278894c838f002c0cc83f3061622140e3415780be08cc0fc415580be1db4119815502ae07e682584150333008c0cc895c82af1194011895d02ae498c0b88199854207e46b0877d1ab905c6119800b21a20bf41c0949f1f35055e119800b02ae2a140f281c705f90556252846500be1db43bb87750db21c54256847d0bb21d7c33f84671c3e06640aa82330016008c6d98db51b4236bc6cb953f08e2449c8918171219a0e040a1913f05823afa0ccc199179241ca11bc41b11820d02119c233056908d69fb87c10ee908ce3b6929f08d108c637083d4844355f46864045808a0cb210ac1ef0fea07aa106c7370c81031e0638fc883f3357c1508ca6813b1014086407f80fe02720ddc74f0ea20ca2014c02912fa26820d6c1ad03760b241618fea8377208480141ad8fe63b1a0d4cf2905923aa20c8c1f9021905de01a87ea819f085406781a880af015c6ce405b832216940bb892714f618141c793c128aa0f4c0dd805b098d027e2b0809e8353382c1b58e0e812302440054161874205820b8d12706d6440a0abc00b11ea0d4c271410d802e055a083c1071f660dec834410786ca0d8c7c8408b82e2022c1ca836b06da0bd205dc5d300f9029e9e3900c800b008c617846103d61894002801b03c202ea00dcbd11219001605d8023185e118410b91790c12001400d81e10066010419a8a9307c21b44053837f058d0326368825f035a10141388b2c814f2a4c08383e11e2a449405382cf219d029e83b86731d362a4c08a80a70192095c3d0879d22521f4c3f2813d1ff63d9448f922923ae44aa05dcc2f0442085a054c0bb1b4e15ac6c74013941e003e520810d001e10540e9801326b9003e0078a41021a02a403e400f9482287c08681a92682110c0078a2713fa0d4403e834d0c9e09b43cd41a980a201f4624864f144e10241a689fd085a0a843aa93fc821b287c3048051021a28fc624835501ee53d20bdc00502f608320d2d42502ee249c0d48234821b081c3a3810d02ca008c0f793430c8a4c2c0608519146a15140888ee5146d043610387470772060c2ff81a50f1a22948ab86ab268628d2009c1eb007201f43b783cf28fa1c3438d400fa662004c007810d06e601f2106c1ef03d250041964205841a0812116c03b096d009e01387528453366407a8b72844f19f41034221854a073c17141a383463eaa10cc0510302060c4e141fb83f6030c16482cb1c7106ce27380f90a964dea0a9c1b300d9014602889ab1372054c3c089b482a7008c02889ab02a626e44d182191892230409b89a884331dfc08540519372054c9de89a913460a84966899f2416269c02889a482a7193c085802b02a626aa104c64502da00ac20d85190dd20824259876f086e02ca104c02303dd05f631281e6812f1adc16a403f812e00fc2d2812f1159025e35b803f812e00d43f5803e812f17542ee84df0bbe24543b9403f8a0e189401f82b503d900fe2d485dd0baa00fc04b84df0fbe19ec11383c6812f16ac2d2803f02fa141c312809708fe0ad40f5417f9fde557c0bf415f82da1ba4015815f016507ee0fd80c282db05b436e815e83ff102400b41fd83fa0ff418981ff057a43ac1af90f283ff07f41048f1682db106c0b6802b03de07fc21b876e83ff05b40ff420d93360af416490d4841307f41e6835f1e1d08164cd82bb1de900a677c80291e3907ee70482c51c09066612c87670ed2423206ec4dd091e037424e836682db05b4416819882b3) (ReplayFast.packedGroup 6 0x18620c6c0090319078600481e0809f002402741e5801210620d8c0090361078e004951c83bf002425d41dd80124b5a0edc00907b9030e00480c283af002412d41d580121c120e4c00927e5071e00484b2838b002417741c38012240a0e0c00906fd06f600483ac8373002412841b5801221e20d7c009078106a600483fe834700246fc41a180124fea0ccc0091289064600493ee82ff0024706417580123c720b8c0090edd05be0048f1882db00247b44161801243d20afc0092049055e004912e82ab00247b7414380123a0a09fc0091f4d04ee0048e48825b00246fe4113801207aa087c00903d9041e00481e8820b00240f74103801244ca080c00921f103ee00490fc81df002482d40e7801243da072c0091e3503760048e5e81b7002476540cf80123a7a066c0091e8d032e0048fe28193002473940c780123c0205dc0091d2902e60048f6c816b002420040b38012436a055c0091e99029600490b481470024748403b80761faa015c009005647fc166815e8057028c004804f0055028e00a816c81331024005409780124a7c0e98b5e80ff14643224015801204bc101800901320f943798015025e0d0c22c920b277a4b5c0af8513047a01fc3fe80970826068a03fc00901ce035c0dc807f0382104a04bc00901320f9407d93bd0de611640af80d701ce144c11e80190a320bfc00a86e90df20cc43b98701083e1dbc21e920b041204bc3fe8629082607dc0e28097129a128429e80ed055e05fa04bc3490ea6036c0c84015801202641f280a308b204bc19b86e90df20cc43b9920b012e04340598519026a07dc390801503b9028e00482248133002409780990405028600482028133002409780a30131000600480a10001028e07080b281431df46ae840919e501ce039829e81331bcc8d440278ca2196c013409780120aa204ac009039a1252023c209008d024e0e9808ba3d20332023c0090c9e4b2c62483cf0e5a011c51a89ff026e28a2023c0090af6024c1038c490dda1b9432792cb0c12014408c86f30e5a1cac386834708ae008c31f94ad008e043c0a785d90bb62514a7a808b002e47cc0ed804908162cc40d440938e520f3a048d3792af1022e0dd811102d2005a044c6090215021e08583bd0219021600486410001020e00485930001020600492bd000101ce23a8207257a0752011c009086e008c0964061807a4032011c0b1086e008a02fcd5d2a36355a023d1ff0dda193c983872d08f6008a01ec00900c218941a286e900e253e401e81df00be1b94040804727b601ca040c0090b4201ce9e3876e80e31b741a2805f0286141c0114061a3d2002402f806102860d1436e81ae80c300240f480390db6228402f86e9068a1b6437284b70c86130202fc64500121ba436d83450db21b74372865300be310c23d80610149019e00481071851018600483450ca611ec36e898100120d14374805f0ca611ec03081cf03be022406e80d9065a197c8cc81d3039a06840b686dd026a019c146864d0346044c07284470561019e00486e500be01840e781df0112529c06e40618012017c0d087fd23d1017e28386e90ca6197c37286d9068a1b6c36e823d00be0184320806680c3018406c81bc80cf1d4c1034061848a070c0de405f801207da022c009205100d60048099010a05d40508701064e05bc806845d185e11843138447030a019c0808273120253045f49205036a0bfc0648726803b00246d9803515ce17e43b787470cfa0004ab18cf7003a2df40c080450662017c3ba8daf083e0a4cac68d6124c634c2022c0450689017e6da833103761dd43b98713083e32a4aa38de8803b002467b876f0cfa558c5738db30c6236d400081cd25c247a43148d3107b6044c19884e50ee64df44158d612b6e10241a6812f02ba392c85f8da1003a0fa41f5862d107e4d1201ac0090ede19f4ab1803516fa07347d88c0303d618a40ba80af02de0724258403580121dbc33e80012ac633dc01a8773078a0cc4022c40912b6358201ac0090ede19f436c83310eea107c3808db51b661d1c01a807d0ada22d46f48713195206ec0798daf0a5216ec2209492806b002433e95631b6a1d1c04c824d1b5e1d4c66b8165066616ec2a285671b2e020430580a2804b19f49c2894d0ea5008e00489808023002406c80d3185e0d6c0e6839d148a10e4283823e80170004004c41b056a0044004877708961dd2004c2b500221cfc2838093056a1054022876d00221fac004800b00c2458c8f986b70e7e170c01a86810a0e0094119802319221d7c9c283d30736017c0cc80d10692387419593270d3a17a430693dd017501869fb823507e61dd2005c011056a1adc39f80450eda1fac01a800923e61a0428380250466002c0fe93f70eea1dcc1f9841d02c2242406883570536196c4a684f1164a1472022c02500220ad43f5868123e600d4372813b078602e420e80ab0535009620d802500220b5420a91f3067609fc04b823300161cfc3f586810eda002402f819907fa4fdc1ab877300e2196c945890a804b004416a88c10565004615a80610206008c02f8061004a024400880870466105409f80730eea1dcc04183d30736066470e808b01a2031433f95050a5a14cc30688a10c9a13540f18044811708cc048802300be105404181991c3a1db4043801100c204fc0398775072e)) (q (ReplayFast.packedGroup 6 0x15c132405b81a2016c0e9801f002211843278b87149206046588dcf085601241e587c724c61eec951819707de1d5c0b2839129e20d2c06a819081a3007c04786090c9e042a02dc4430022054c03c401f81a2016c11d8011003e21aa054c4050379007e00f801101521dfc69c40a980221e0c008842900b618243bf8af12616081c6e4874710ee340a024c42b2765007e008807900564b84931801f002221ac01586090e2e00440548af10cd60122068c783002102a63bf8010813f08ac086408f80f20042026c3bd26ed01266b6822b1a05004602481cd020e044c01c809f00221bcc075864e80930124624809e809300ac024800b00024c1c32784570e5a0132008c02b039201240c680111b1a4bfc047409f80920002049d37b0bb20d543d640498056182456d80491b1a08ec5b88d9703024c2c4784049919a00ac11d8b710c122b6c23a8a350de636540c08037015203d46cb85ff025e0c6c37c86e906621dd43b9877926f6107c38088890c3a07d402487270f921da43f785c502ca53c46aa959719390126060804901d101e602d87810002002c00e864f080e35b202dc05b003a35a2031c64f0001016e0158d930016101467f4057884a10a44bf8d6a806f371401580371b8218245758d8f00ae2e040c0877f1b861bcc0d78db719f621546df4057805600dc6e08d8f00b6046402b405b805600dc6e08d8f257a371402bc77f1b8500de67d802b1b1e00dc6b28637080a002a01bc637003900d60a780b4804f33f488640218056015c2b18130803f01cc002401d98920002007c181174d0006000812f000205c400e81d324c6003c00a83a701690076234804f0029003e05881128003000400781330efe002c6ee81710cfa00745d18021003e1d0c1018d1d0c4e10146c480b505a6078a010c001001e04cc3bf800b056e101c6c4401f878a0d141a48331198e379c2a5891d09ce03e40e5937b1b12061c52e401d8002003c099877f001607646c484051a39003e00087810f06002c007810d080a07e2007c2b7080e362a000c02b000205c433e800b2ac600743be8d9f021a00840fe800f078a357c00f92e1039a05740cb94ff03ba18a4031834d28d6441200fc02b003e00040b8867d003a1df4005810d004207f41a283310eea107c6cf800f1abe17dc5bd8037038225749ef8a01021603c451f883702ca037a00ec02b00390006015800116f201e402d8d9d1b4a05c433e80d1012604cc2a586d90662009c6968187000613e40d28775083e36cc679956304ee4f3c6ae914d24ea201407a888d147a00d406f402782e2009c0c24093805605c433e86d90662139c099854b16f22b8c0c0937b01f2329202dc02b1b6604cca70805a80f300ac0008db302e219f400f80790eee538404988e680f300ac24c8b7902e21d1c33e8d9d0db21c4c0dd83310e36053c6d5877519e618bc04f81d3088e18ac03c409f80561dd424c81710e8e18a427a809f0c1618ac9918447031e064419994f0813f00ac5bc80798d822b8a000c02b1b6605c433e8d9d25c2073403c8d2d1aba000404586d901a21c4c198815d0e36053cae8806319e618a460183af069a14b41ed9104811753840454001805636740998da50a9605c433e8ca500f235749708d2d039a36cc679956303ba00041a6862900b60574439807d0b3609f203cc301088608c40d4401f8056043c00e802b02e21d1c00f8079021e1df40904079821e007c005809f0efa04340fe81db078a1c043898078813f00ac087801c80f300ac6ca8d9f07be369a00fc02b0266043c6d98d930d56367404f81712a7219f400f8dab0b4a070c02d87010db20d2419881bb0b2a369465287750d3e4b5434290af0356438c44482e50e4d016e01581710cfa024c00083c4803f00ac0b8867d0e8e364c35585fb1b3a027c2d6862f08e2125c4798ee5295a44e472a8da510ae1ae4060859d22f6210c446889b022a12f427f84910b9a1394274876b0c524f3c1d48179078a01e402d801e82f300ac72a91390e020344299882b0e4e3dcc65290e1061a1fda087c02b021e1e043c1800b1bbe373c0b887470cfa0a446f781c3021a102c1e2870106920f7c6f4410f801604cc3bf8205021e16940e18d1d02e2102c2028751078a0d146c4834907aa33f493181d30faa05e2102c13305da3772087c1330efe002c1028165041205c43a3867d1bba37b477280c1021e189c101420982ca002c67f840526ba35a2102c1330efe37340b8867d02661dfc0058ded1bba1ab42728203aac634749e784051b1105e68fa80b480f304f40f1854280b718945e84025a602215a010c02b02e219f40fe834506621dd41e28d9f2ac6008422281cd07b64d846014021805636d40078d5f0bee05c433e834506621dd420f83a916f6000c1018021194e280451f80df02ca20dc0bc805b066601e40124203805600da007c02b0bee05c433e834506621dd49318443032e2dec653880108c2003a0fec02b056e133a0fdc02b088d07e66c5929f26ba01ac93181d305a6485405a41f783a6043c011929e80574ef4015404986361efa004c009009107be00494ca80b3002402c41ad801206b20f6c009042905ee004817a80530024014401b8012006a05ec00901790566004815883d700240fd41e9801208120d2c0090349007e004801e826f002409b41e78012) (q (ReplayFast.packedGroup 6 0x52c33f80b7201a0ab428793cf007e030a06ec0830dba00bc0058589044e4032041c0a3005e020c0a5843b0e75033e8bc800a818f162400540a3805e054401786750dba1ccc8068589000100be00980c703aa028c06e802f0a1606b436e80b701c900be00980a301ba075406380cf03321b7405b802f01cb4f3c14440dd8276048c0bf40cf8d02004c06780dd00161adc103849f014d037605180c70e6600a4005858d0022472c03e84b9024605ba067c01302c60752051c1d5018e02ec09680dd057a028c36e80b70512093c28593ce80b3002407280cf0a3204b401e8423201a47fc340805881cb045400586f30af6046425a90750389033e18d80cf001607140728847002201bc04440e5822a12d425b86090072042c0ad806f20ea038e8b48010819f047418b811500121bcc25a800b0af61634304811900224c2c83a806f046205b4238815c808b032402284b902bd01f605d807d0201031e06780e301ce049406340e38252048c07240cf8176033c09380dc81b34b2c00540d380164b2c05486f3041a52b2054c7350e6e0022050c0b9097205b204cc00b0002005c205864e81170264089808b00c5027e0a3809e8133026417181050066073c152409985c6074c04c8199015202840a340a98332004c2e980a1a3fa0a7a04fc5d3002502660828fbb294a07843048687282e07b2045c1d303a2041423f81de80e330bc038900c80fb12e40b0400989ba0024008405181a6036461783c9063a0fc409a85ab02360282026c2170219011e25c8010803f06640f58266803b18bc026401380260074009801f00fa1c5c32780990219007e00f81a900261e045174013802651a2012c6070021004e30480510476022c0d18181008e063c01282070cfa107c05480eb060e04bc3918013035206440bc9169069254e42d4874f0e862f44a5680e302ae43841f3911281170094103867d04761824023801f013e074c931808b04321dc444f877f140e054c0a4409f803e08ec0238b21004a081c33e823b0152007c023877f140e113c36c809f05fe081c33e823b0c120144ab1895317a216dc088874f0376042434f81b8813f011c58f4025840e19f43a3823b083e18240288047003e02a4380809f031e068c0758181002606a40c8817922d20d2446680110e9e069435581110aba009447941918396011c0c789212992004442381a48027498c00940a98ee65384109895b0661027e30480510476011c05489d10302281c3b8809f02a7181c8b488470c7e2964528854527a9027e02380a9140e08ec4e8860900a2007c0a4809f1461052600887010c12014411d804713a20604103867d0bfe498c0cb8757029229641a488cd0e9e2944112811082930844abc40a98efe007a052d2c90021007e0d58233008e1824028801f014a28cc054844513a608241158a1c815351a411940a5a4c6007e119860900a2011c53381ab144a0ec400f80a503a60824054812f28d2081c529821d068a0f1419880d50822485405a92e5029245a41a480110b521d3c2ae9321157e43ba0a4cc1f029238443ea40d5878a0d1410e820728d204bc0e9860901aa02c416e8191006a08143898e47045102a62218152814b28cc51282330c1201440d58207143a07e4adb80a8803f08cc304805103560ec40238a670632007c519840704ea274c0368a0903fa1214052401f846618240288183008e299c0d581d3037e274c103867d056e211c504808b071a004400f8a5a846708d4119864f14cd08d6005823314ce06ac2038c49146508ce5328783035508c60d2806f02b108a627c93ce814b101c15083030149089642a810c80bf4b2c008402b8056017a10bc02b099d00160158004842b00ac114407d805601f2009c02b0025038e01580e2817f00ac05f419d80560672078c02b01e1084e01588e6841300ac33542058056466a101c02b067d07f601582b283f300ac1ed41f5805636620eec02b19d907660158b72838300ac6d041bd8056367a0d5c02b148106a60158a26834b00ac51b41a3805627120c7c02b147d06360158da682f300ac51c41678056356a0aec02b15c105660158adc828700ac573413780563582099c02b19b504c60158d56824300ac565410f80563252083c02b193d03e60158ca281ef00ac65340eb805627f2074c02b153d037e0158ca881a300ac5be40c580562dea05ec02b16ed025e0158b62812700ac5364091805634c2047c02b1b6901e60158dac80b700ac6af4059817a05640a182b9014500fe2d2803f2391015e02c81a2806f211c008401f81221f42008c01f002200dc07b8078806f00ac00f803700ae00445b2864f260e2ccc3968136803f007c01b8b870476023a01bc01f00ae00dc6b58011011e18246e7810b24f61f1c951805b032e059c086405b803e015c01b8d6b0022023c304810b084a072c6e7881b02ca4e14658805b14920c3c04f405b88ea460c0628216806f004403c92bd0af600dc3798057008e03d402d8d630c12139c2a68acd0302024a02dc011008e15ec01b80f52b361f243f784250de60f3c327870104ca565c6554057802201e4a758057006e312402d88cd056d015e0088c49003e1824085805b037e2e1c6e78a4901ea03446de80572b021f1c3dd83ef02ca53c428b80b1012e005202bcc49003e004402d81bf00ae2e1a068c01f0022) (ReplayFast.packedGroup 6 0xf8c8fb404383a60012020c3e303f500e63498184804f53c40024021804e00040108642804f000433f85150916009c300817a803f007c389803a805b492c73e401da4c6001601c80310002001411d8b6e800b00140f88042800b010464d8039005a4b840208b6f030200a46bb875f0002012c0028207270a1d1c0d98d7f0e26007c6c2801d19d1012e970804116de00e4215802d005235dc2bd805f029a35fa020c0190efe00e609b8039005204c401f8167005a4b8404b818110aa04ca01fd30b000100e6000823b008100de0098104801300940044031807e00c2016c02b005900c63bf8004805b0064090877f15b1006601f8004802b00cc0258018801b17ac2fe80098062191a002c0010112002402d8005039a056c03686430c8a4c2c0b280c10bb600942a2820100de03b409581390f4a37bc35c93d10a32377a004c001001206f4002815b02ca1824085810d00b600b4037930b011e005403c800d0b9e069a016c0250c850026002806d02b600e4304802d00b6025406b804d0792002402a8057006d00b602d8005087e00b202dc02f000900b60028029037a0004304864302b64c2c085802d004a0594671807880af04543a64013985e004a029c57d002501460a28012809f0504009404b80f6004a017c02f002500362af800c809308840ee4003800e000a01ec0070689009e253848680231384008402189960042007c49b002100362fe8064800b00340038013000a0002006c02b004e0004a34841f001a042c010803d0f92213401d8701000e087409781bd01ee003c0798349031a1534576403dab0203cc07b402180561edc8d08027001a042c01e8021032d00f63af877524c6107c954805a804f00f40138043800201060fd9468807b000400686090216009c0039385000a1c04009803d000e04bc6ba8d8b193203cc025804900de1f24008884d0c0e45a431f8d7d0a8a2bb201ec001000e00140099385043a0034304810b24f61f1c3dd800f069219140008007000a04bc029400f8216253400a9169001d009e0038001068a0874103812f0c12074c230801324c600ec198802d03f2558c9e795d1004e00f40b580b1059e047c03a4027800e08743a192150081003e0078010801b00049858b9d0c12042c006816902190036062800d16da18240858007000a004c4de8ba5079617fca34841f040e1d1c0978b9109a6216c40e809d08a500365d2810d000200345ce9263032e001c304812f02162e440c18854801b498c00381d30b4a087447b80010c1204bca3494eb0c0200ec32081db0386256c3b88349023e0bac00680268083220ca78403b800e0f12018c0110b1e004a014c007025d008666780f6803f001c0ed4015810e03c2003c001009e007c01480150dba0a24003800d0c12026c011831e802b005401081ac805b065c08583b10772023a014c015004207da00ac0b1003e00a40bb8014805718240004029809e007c0188bf3004200a40f280ae8053007c018804f17e600ac000860925960a9a00fc001003e00fc0b8867d0081007e0108029003d00ae3408060805300ec0c9802900021fac021849f0d0200fc03e4029804200ec000800907ee00fc3748847002200b401581e9097254e4014402d8002211c32091c90059010603f8060807f1e44000402b8cfe14548064021800200fc020802b0042015c03981fc8043010401f802b0002013c10181fd05060a0496586f30022472c39b8020809f01cc0004041807e0102023c645000100fe000864500021cdc28c822700c10086004803f00420b0c749403f82063c9416190e280570e1400040238cfa05c2010cf231cc23c9426e8046802f15d4008400b8bfa01742d9400180023124005800100c607fc00086e502e219f40158013035e1bcc031800b11820dcc1aa8023002e026417c8277021e008405f94af029e0c14033840f045a3d62015c001162e2304379806302e21b940118cfd007e0d5400b8099236e52bc015804f00cd00fe00081ff001500f60e980b4805f01440e4402d8e7e07ba004c071005a02040fe802f001219d4038803d007d0206038803f033a00b201fc03f00831b740e3403f81b606d4017802d015200bc0168081007e0214004403f80820324017816f007e05d425c80830021010601680c90082028c21a802f005a00240538081027a0282053c681002207f408a813d0b0a05b405c80cd25ca12a413d80ab05e60552051c0c90d02010401781170026066c0518009014e00442c284a9019602b417b82f1016502b608b819503cd029e0178044807f00b434082830106031c01f40a3805a021614183f900150106016826b23e500be0178041010a068406793a6810b1454042802e808300b403881fc805f00bc33f80a32392123424380070082062c00a40a380e2033c040c1fd005901f6053817080e3034c016402f891e146c33f802d00c20834005402d805e00b428d867f00c20364105405989be0042016c00b005e00b402c822700790166040802c807b0384038402d805a1914005402d802600bc05b80c300b201f40b08011014600bc061810101de02ec0eb8519007a403433e80fb015a2fcc01c802d027d02b60178013015a0712061c5190cea1ccc03040b78a0e00ba051c58d0015020e2c7800a805f00bc0d6403f894a1b32017c02f0dba028c04180dd0012)))) (q (q (ReplayFast.packedGroup 5 0xce044800280631094001402f889a000a010c0790009006e21580028027019c001400d8062000e001804300420004103803b004600f4389803501620132001c005000e000c00980c1007201e4015802f0002081c3a38ee52616057403580f880070014006803900e201e4003802b005e000c000803700360bfca34803b083e00fa00dc17d000e019400d4003800a003401c807100f200ac01781f100420004103804b0c8a000ca34829f03c64c2c02985330e021dc411e8041009201cc17f809f00661dec03b4049800a222c44880a10f56057404a80f8807f1c04039888923421b1495480e8807300840718000801b00e401780210002007430480e301be050c035800c80730014010800101c601e43048143005e0244006806f013a037a017c0010042007c010802f04760342017c0e3001a00e4037802f047602f201cc6090476024a017c00500e201e40b94029800a139c03a81cb03e6173ca3640218002081c14f80232616015c3a9401180d200440108058801b014c023400580020014006802f0102001c304800900c201b40c0864500a6021c04d8062801b003400bc23b000100360008005005601b40409469001a01ec20f863f00520092006c005005601b4040946900f6107c0068017005301bc038809700c50036002946900761dc41038747083e00ac036803f0106020402f81810146021c9ad937b10a618441458084800b00040068005005d0036024803900aa013c000842500aa067c0068007006e05943d983bd0051013e0038060802b013c02882e3020a022c0e881cf002901ae0e584310131019600382e102090186009804c80ab0004002c00504760126018807e800b0124304806108520e1c0448007040e00c401d870100d6010c0028065004e333c07992150f9208bc02a406b8c1201f4115806a80c30ec41d9807c8093018401cc02b006201f200cc039003100b60168018805300a402440a38052085202dc05b0031015e02b8018814306c400c409d836e0062046c08d0031026e4908018813303fc00c40978716006204acb130031023e014917081130c8400c4087805207d2042c02903b9020e014820e810300a40ec407f80522e4a03ec02915f101ee01481c080f3157400c40758aca0062039c727003101c6355801880db00a40ac406b80523432033c311003101960148cb880c700a40834061805200c46a0801d0052006419092e1172608ac686405f800200642b5854501490176014849301fa10a40c394e515f100e638b8038805b1c5c016400581aa001201ac0350009006e1f1801a80b71c5c0c240578e2e253202ac0b50009013603580048097) (ReplayFast.packedGroup 3 0x11c021803b004600f4296871306f9000e00b802b0006003453c40038002001c304800d040e1d1c011803d00760cc4380801b0006007401b8645261605940298b05009e2bfa00ec70100522bfc00f8aa7160a1b1492980548007001c00d8609001a081c3a38061003a2a9c5648ccf00061f1457f86b9003e0154582401b8c12003401d8701007a008c19881f10012038c02f8aff007e03d49bd80291fbe00745644013802603cc00d821a800701740014057843e000a002c22300090156479800480a3000c1a78004809f13b4002404da4f6000a025cee5000901265768004808311c4002403f89ce001201ac62f0009)) (q (ReplayFast.packedGroup 2 0x3c0084007800e000400185fd040e1d1c011802d0016004c018801b006e19140b2808f002a1ecc01780448037000c01885fd004201bc0358057001a564c00f8cc28027001c0018021001a018400d808d00de004c65f400b800e000c0108181006a010402580550182214c8d0804d00c2009c0b2800a8037) (q (ReplayFast.packedGroup 1 0x40048007001a00ec3808b9b000a4c2c5cf40098002001c006803b0e02038c012800917360064561805b001600cc02f81890091001e00380388017) (ReplayFast.packedGroup 0 0x170002000c003800d00120014023801f00a62e7c0288b50800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32108 : (runProg 6 (evenMask 217) (s32108,get4 s32108 0) p32108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h81 h87 h90 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32108 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R (R Z7333 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4818 u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1517 u125 125),(R Z5420 u87 87),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u107 Z2269 107),Z6022,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z176,Z3799,Z7456,Z176⟩,⟨Z1027,Z4943,Z1027,Z1027⟩,⟨Z1771,(R (R Z5515 u87 87) u90 90),Z1771,Z1771⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6781,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z333,(R Z4261 u90 90),Z7688,Z333⟩,⟨Z1202,Z5042,Z1202,Z1202⟩,⟨Z1965,(R Z5621 u90 90),Z1965,Z1965⟩,⟨Z2787,Z6973,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),Z4604,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,Z5278,Z1327,Z1327⟩,⟨Z2086,Z5738,Z2086,Z2086⟩,⟨(R u64 Z3283 64),(R (R Z7182 u16 16) u80 80),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7357 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z931 u81 81) u90 90),Z4843,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1573,(R (R Z5440 u90 90) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z192,Z3862,Z7522,Z192⟩,⟨Z1044,(R Z4972 u87 87),Z1044,Z1044⟩,⟨(R u107 Z1828 107),(R Z5544 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,(R Z4357 u124 124),Z7739,Z363⟩,⟨Z1221,Z5215,Z1221,Z1221⟩,⟨Z2006,Z5653,Z2006,Z2006⟩,⟨(R u64 Z2857 64),Z7007,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4736,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1398,Z5303,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5765 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3375,Z7225,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,Z7401,(R u65 Z70 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z4865 u124 124),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u127 Z1611 127),(R Z5461 u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6326,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z247,Z4028,Z7579,Z247⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z1862,(R Z5572 u87 87),Z1862,Z1862⟩,⟨Z2666,Z6915,Z2666,Z2666⟩⟩,⟨⟨Z392,(R Z4435 u90 90),Z392,Z392⟩,⟨(R Z1249 u87 87),(R Z5236 u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2047 u111 111),(R Z5684 u124 124),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2921 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4771 u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,(R Z5336 u87 87),Z1427,Z1427⟩,⟨(R Z2204 u110 110),Z5797,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3439,Z7263,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z7432,(R u65 Z127 65)⟩,⟨Z1004,(R Z4891 u124 124),Z1004,Z1004⟩,⟨(R (R Z1675 u80 80) u128 128),Z5488,(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z6725,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4108,Z7613,(R u78 Z288 78)⟩,⟨(R u118 Z1140 118),Z5015,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1888,(R Z5601 u90 90),Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z6937,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,(R Z5255 u124 124),Z1311,Z1311⟩,⟨Z2063,(R Z5714 u124 124),Z2063,Z2063⟩,⟨(R u107 Z3045 107),Z7128,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4794,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5367,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z5839,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3505,(R (R Z7310 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7337 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z776 u111 111),(R (R Z4823 u87 87) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1524,(R Z5424 u87 87),Z1524,Z1524⟩,⟨(R u107 Z2275 107),Z6054,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z180,Z3826,Z7474,Z180⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨Z1779,(R Z5521 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z6797,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4280,Z7695,(R Z347 u87 87)⟩,⟨Z1206,(R Z5048 u124 124),Z1206,Z1206⟩,⟨(R Z1969 u54 54),(R Z5627 u90 90),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z2813 u63 63),Z6980,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u43 Z532 43),Z4636,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1362,(R Z5282 u124 124),Z1362,Z1362⟩,⟨Z2090,(R Z5744 u124 124),Z2090,Z2090⟩,⟨Z3322,Z7191,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7365 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨Z1578,Z5446,Z1578,Z1578⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z6263 u16 16) u80 80),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,Z7533,(R u1 Z206 1)⟩,⟨Z1068,(R Z4979 u90 90),Z1068,Z1068⟩,⟨Z1838,(R (R Z5548 u87 87) u124 124),Z1838,Z1838⟩,⟨Z2642,Z6884,Z2642,Z2642⟩⟩,⟨⟨Z372,(R Z4380 u87 87),Z7754,Z372⟩,⟨Z1226,(R Z5219 u124 124),Z1226,Z1226⟩,⟨Z2021,(R Z5660 u124 124),Z2021,Z2021⟩,⟨(R u118 Z2867 118),Z7041,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z590 u16 16),Z4740,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z5315,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3395,Z7236,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7412,(R u1 Z89 1)⟩,⟨Z992,Z4872,Z992,Z992⟩,⟨Z1625,Z5467,Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z6458,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4056,Z7588,(R Z268 u14 14)⟩,⟨Z1109,(R Z4999 u124 124),Z1109,Z1109⟩,⟨Z1869,(R (R Z5581 u87 87) u124 124),Z1869,Z1869⟩,⟨(R Z2675 u124 124),(R (R Z6922 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4449 u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1253,(R Z5240 u90 90),Z1253,Z1253⟩,⟨Z2051,Z5693,Z2051,Z2051⟩,⟨Z2962,Z7087,Z2962,Z2962⟩⟩,⟨⟨(R u45 Z633 45),Z4776,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1431,(R Z5342 u90 90),Z1431,Z1431⟩,⟨(R u43 Z2213 43),(R Z5804 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3464,(R (R Z7294 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7438,Z141⟩,⟨Z1009,Z4922,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5494,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z6743,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4200 u87 87),Z7638,(R u78 Z293 78)⟩,⟨Z1152,Z5021,Z1152,Z1152⟩,⟨(R u45 Z1898 45),(R (R Z5605 u90 90) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6950,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z475,Z4536,Z475,Z475⟩,⟨Z1315,Z5262,Z1315,Z1315⟩,⟨Z2067,Z5720,Z2067,Z2067⟩,⟨(R u64 Z3070 64),Z7138,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4802,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1474,Z5377,Z1474,Z1474⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5847 u124 124),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3525,(R (R Z7317 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7343 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4829 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1553 78),(R (R Z5428 u87 87) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),Z6122,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z184,Z3831,Z7492,Z184⟩,⟨Z1035,Z4958,Z1035,Z1035⟩,⟨Z1784,(R Z5528 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2591 49),Z6809,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u87 87),Z4324,Z7710,(R Z351 u87 87)⟩,⟨Z1210,Z5204,Z1210,Z1210⟩,⟨Z1976,(R Z5634 u90 90),Z1976,Z1976⟩,⟨(R u127 Z2827 127),Z6992,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4664 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,Z5288,Z1383,Z1383⟩,⟨Z2094,Z5755,Z2094,Z2094⟩,⟨Z3337,Z7196,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7372 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z959,Z4855,Z959,Z959⟩,⟨Z1586,Z5450,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6270 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3984,Z7567,(R u65 Z226 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z4983 u90 90),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1844,(R Z5555 u87 87),Z1844,Z1844⟩,⟨Z2648,Z6891,Z2648,Z2648⟩⟩,⟨⟨(R Z379 u16 16),(R Z4400 u87 87),Z7779,(R Z379 u16 16)⟩,⟨Z1241,(R Z5225 u87 87),Z1241,Z1241⟩,⟨Z2028,(R Z5669 u124 124),Z2028,Z2028⟩,⟨Z2876,(R (R Z7056 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z599,Z4744,Z599,Z599⟩,⟨Z1419,Z5319,Z1419,Z1419⟩,⟨Z2176,Z5779,Z2176,Z2176⟩,⟨Z3412,Z7241,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7417,(R u1 Z101 1)⟩,⟨Z996,Z4879,Z996,Z996⟩,⟨(R u64 Z1643 64),Z5474,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4076,Z7595,(R Z273 u14 14)⟩,⟨(R u118 Z1128 118),Z5005,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1879,(R Z5590 u90 90),Z1879,Z1879⟩,⟨(R Z2679 u124 124),(R (R Z6926 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4460 u90 90) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5244 u90 90) u124 124),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2055,(R Z5699 u124 124),Z2055,Z2055⟩,⟨(R u126 Z2989 126),Z7102,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4780,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,(R Z5346 u90 90),Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z5818,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3489,(R (R Z7298 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z7445,Z160⟩,⟨Z1019,Z4929,Z1019,Z1019⟩,⟨Z1742,(R Z5500 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2531 49),(R (R Z6769 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z307,Z4216,Z7647,Z307⟩,⟨Z1160,(R Z5026 u124 124),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5611 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 Z2773 118),Z6962,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z489,Z4560,Z489,Z489⟩,⟨Z1319,Z5268,Z1319,Z1319⟩,⟨Z2077,Z5726,Z2077,Z2077⟩,⟨(R u127 Z3255 127),Z7149,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z724,Z4807,Z724,Z724⟩,⟨Z1490,Z5383,Z1490,Z1490⟩,⟨(R u43 Z2245 43),(R Z5863 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3542,(R (R Z7323 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3617,(R (R Z7353 u16 16) u80 80),(R (R u65 Z34 65) u81 81)⟩,⟨Z907,(R Z4833 u90 90),Z907,Z907⟩,⟨(R u126 Z1560 126),(R Z5434 u90 90),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2308 45),(R (R Z6238 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z188,Z3858,Z7503,Z188⟩,⟨Z1039,Z4962,Z1039,Z1039⟩,⟨(R u107 Z1815 107),(R Z5538 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z4349,Z7733,Z356⟩,⟨Z1216,Z5211,Z1216,Z1216⟩,⟨(R u118 Z1985 118),(R (R Z5640 u90 90) u124 124),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 Z2845 64),Z7002,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4696,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,Z5294,Z1391,Z1391⟩,⟨Z2098,Z5761,Z2098,Z2098⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7389 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z983 u81 81) u87 87),Z4861,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u127 Z1602 127),Z5457,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u64 Z2447 64),Z6302,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,Z7572,(R u65 Z233 65)⟩,⟨Z1096,(R Z4987 u90 90),Z1096,Z1096⟩,⟨Z1853,(R (R Z5563 u87 87) u124 124),Z1853,Z1853⟩,⟨Z2653,Z6902,Z2653,Z2653⟩⟩,⟨⟨Z385,(R Z4424 u90 90),Z7818,Z385⟩,⟨Z1245,(R Z5230 u87 87),Z1245,Z1245⟩,⟨Z2041,(R Z5677 u124 124),Z2041,Z2041⟩,⟨Z2885,(R (R Z7060 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u80 80),(R Z4748 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R Z5324 u124 124),Z1423,Z1423⟩,⟨Z2197,Z5790,Z2197,Z2197⟩,⟨Z3433,Z7251,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,Z7424,(R u65 Z117 65)⟩,⟨Z1000,Z4885,Z1000,Z1000⟩,⟨Z1656,(R Z5478 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R (R Z6715 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4087,Z7600,(R u78 Z284 78)⟩,⟨Z1135,(R Z5009 u124 124),Z1135,Z1135⟩,⟨Z1884,(R (R Z5595 u90 90) u124 124),Z1884,Z1884⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6933,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1306 u81 81),Z5250,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2059,Z5710,Z2059,Z2059⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7112,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4786 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5354,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R Z5825 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3496,(R (R Z7302 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,Z3764,Z7450,Z172⟩,⟨Z1023,(R Z4934 u124 124),Z1023,Z1023⟩,⟨Z1755,(R (R Z5511 u87 87) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z4236,Z7655,Z320⟩,⟨Z1169,(R Z5033 u124 124),Z1169,Z1169⟩,⟨Z1939,(R Z5617 u90 90),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2777 118) 126),Z6966,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z500,Z4576,Z500,Z500⟩,⟨Z1323,Z5272,Z1323,Z1323⟩,⟨Z2082,Z5732,Z2082,Z2082⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7176 u16 16) u80 80),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4813 u87 87) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(R Z5409 u124 124),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R (R Z5967 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3547,(R (R Z7327 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7334 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4820 u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1519,(R Z5421 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R (R Z6038 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z177,Z3800,Z7458,Z177⟩,⟨Z1028,(R Z4949 u124 124),Z1028,Z1028⟩,⟨Z1772,(R (R Z5516 u87 87) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6784,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,(R Z4263 u90 90),Z7690,Z335⟩,⟨Z1203,Z5043,Z1203,Z1203⟩,⟨(R Z1966 u54 54),(R (R Z5622 u90 90) u124 124),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2797,Z6975,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z522 43),Z4608,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1329,Z5279,Z1329,Z1329⟩,⟨Z2087,Z5739,Z2087,Z2087⟩,⟨(R u64 Z3284 64),(R (R Z7186 u16 16) u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7360 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z932 u81 81),Z4845,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1574,Z5443,Z1574,Z1574⟩,⟨(R u109 Z2322 109),(R (R Z6247 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z193,Z3863,Z7525,Z193⟩,⟨Z1056,(R Z4974 u87 87),Z1056,Z1056⟩,⟨(R u107 Z1830 107),(R Z5545 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,(R Z4359 u124 124),Z7748,Z365⟩,⟨Z1222,Z5216,Z1222,Z1222⟩,⟨Z2017,Z5657,Z2017,Z2017⟩,⟨(R u64 Z2858 64),Z7016,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4737 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R Z5304 u124 124),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5768,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3392,Z7227,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7402,(R u65 Z71 65)⟩,⟨Z989,Z4868,Z989,Z989⟩,⟨(R u127 Z1614 127),Z5464,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z6342,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z251,Z4032,Z7580,Z251⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨Z1863,(R (R Z5574 u87 87) u124 124),Z1863,Z1863⟩,⟨Z2667,(R (R Z6917 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z395,(R Z4440 u90 90),Z395,Z395⟩,⟨(R Z1250 u87 87),(R Z5237 u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2048 u111 111),Z5687,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2928 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4772,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1428,(R (R Z5337 u87 87) u124 124),Z1428,Z1428⟩,⟨(R Z2206 u110 110),Z5798,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3460,Z7270,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7434,(R u65 Z128 65)⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨(R (R Z1677 u80 80) u128 128),Z5489,(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,(R Z4112 u124 124),Z7618,Z289⟩,⟨Z1142,Z5016,Z1142,Z1142⟩,⟨Z1889,(R Z5602 u90 90),Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z6940,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨Z1312,Z5258,Z1312,Z1312⟩,⟨Z2064,Z5717,Z2064,Z2064⟩,⟨(R u64 Z3057 64),Z7131,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 Z705 78),Z4795,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z5840 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3506,(R (R Z7311 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7338 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4826 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1530,(R Z5425 u87 87),Z1530,Z1530⟩,⟨(R u107 Z2277 107),Z6058,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z181,Z3827,Z7477,Z181⟩,⟨Z1032,Z4955,Z1032,Z1032⟩,⟨Z1780,(R Z5522 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2578 49),Z6801,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z348,Z4296,Z7699,Z348⟩,⟨Z1207,(R Z5051 u124 124),Z1207,Z1207⟩,⟨(R u118 Z1972 118),(R Z5628 u90 90),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u127 Z2815 127),Z6982,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4640 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1374,Z5285,Z1374,Z1374⟩,⟨Z2091,(R Z5747 u124 124),Z2091,Z2091⟩,⟨Z3325,Z7192,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7367 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z941,Z4851,Z941,Z941⟩,⟨Z1580,Z5447,Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R (R Z6265 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z218,Z3875,Z7534,Z218⟩,⟨Z1076,(R Z4980 u90 90),Z1076,Z1076⟩,⟨Z1840,(R Z5551 u87 87),Z1840,Z1840⟩,⟨Z2645,(R (R Z6885 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z375 u16 16),(R Z4384 u87 87),Z7760,(R Z375 u16 16)⟩,⟨Z1227,(R (R Z5222 u87 87) u90 90),Z1227,Z1227⟩,⟨Z2022,Z5664,Z2022,Z2022⟩,⟨(R u118 Z2869 118),(R (R Z7053 u16 16) u80 80),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z591 u16 16),Z4741,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1414,Z5316,Z1414,Z1414⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5774,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3397,Z7238,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7413,(R u1 Z91 1)⟩,⟨Z993,Z4876,Z993,Z993⟩,⟨(R u64 Z1629 64),Z5468,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2496 49),Z6493,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z269 u14 14),Z4064,Z7589,(R Z269 u14 14)⟩,⟨Z1112,Z5002,Z1112,Z1112⟩,⟨Z1874,(R Z5587 u90 90),Z1874,Z1874⟩,⟨(R Z2676 u124 124),(R (R Z6923 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z402,(R Z4451 u90 90),Z402,Z402⟩,⟨Z1254,(R Z5241 u90 90),Z1254,Z1254⟩,⟨Z2052,Z5694,Z2052,Z2052⟩,⟨(R Z2968 u62 62),Z7092,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u45 Z634 45),Z4777,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1432,(R Z5343 u90 90),Z1432,Z1432⟩,⟨(R u43 Z2214 43),Z5807,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3465,(R (R Z7295 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3756,Z7441,Z152⟩,⟨Z1016,(R Z4924 u90 90),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5495,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,(R Z4204 u90 90),Z7641,Z296⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨(R u45 Z1899 45),(R Z5608 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6959,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z479,Z4540,Z479,Z479⟩,⟨Z1316,Z5263,Z1316,Z1316⟩,⟨Z2068,Z5721,Z2068,Z2068⟩,⟨Z3076,Z7139,Z3076,Z3076⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z4803,(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1475,Z5378,Z1475,Z1475⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨Z3536,(R (R Z7320 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7344 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z894,(R Z4830 u90 90),Z894,Z894⟩,⟨(R u126 Z1554 126),(R Z5431 u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2301 45),Z6134,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z185,Z3847,Z7493,Z185⟩,⟨Z1036,Z4959,Z1036,Z1036⟩,⟨(R u43 Z1789 43),(R (R Z5529 u87 87) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4328,Z7713,(R Z352 u87 87)⟩,⟨Z1211,(R Z5208 u87 87),Z1211,Z1211⟩,⟨(R u118 Z1979 118),(R (R Z5635 u90 90) u124 124),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u127 Z2830 127),Z6995,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4676,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1384,(R Z5289 u124 124),Z1384,Z1384⟩,⟨Z2095,Z5756,Z2095,Z2095⟩,⟨Z3339,Z7200,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R (R Z7374 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z970,(R Z4856 u124 124),Z970,Z970⟩,⟨Z1589,(R Z5451 u124 124),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6274 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3996 u87 87),Z7568,(R u65 Z227 65)⟩,⟨(R Z1093 u81 81),(R Z4984 u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1847,(R Z5560 u87 87),Z1847,Z1847⟩,⟨Z2650,Z6892,Z2650,Z2650⟩⟩,⟨⟨Z380,(R Z4404 u87 87),Z7782,Z380⟩,⟨Z1242,(R Z5226 u87 87),Z1242,Z1242⟩,⟨Z2032,Z5674,Z2032,Z2032⟩,⟨(R u118 Z2878 118),(R (R Z7057 u16 16) u80 80),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z605,Z4745,Z605,Z605⟩,⟨Z1420,Z5321,Z1420,Z1420⟩,⟨Z2177,(R Z5780 u124 124),Z2177,Z2177⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7418,(R u1 Z104 1)⟩,⟨Z997,(R Z4880 u124 124),Z997,Z997⟩,⟨(R Z1646 u16 16),Z5475,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4080,Z7597,(R u78 Z275 78)⟩,⟨(R u118 Z1131 118),Z5006,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1880,(R Z5592 u90 90),Z1880,Z1880⟩,⟨(R Z2680 u124 124),(R (R Z6927 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z406,Z4472,Z406,Z406⟩,⟨(R (R Z1302 u81 81) u90 90),Z5247,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2056,(R Z5702 u124 124),Z2056,Z2056⟩,⟨(R (R Z2996 u90 90) u124 124),Z7104,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4781 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R Z5347 u90 90),Z1447,Z1447⟩,⟨(R u43 Z2225 43),Z5819,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3491,(R (R Z7299 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z7446,Z161⟩,⟨Z1020,Z4930,Z1020,Z1020⟩,⟨Z1748,(R Z5503 u124 124),Z1748,Z1748⟩,⟨(R u49 Z2532 49),(R (R Z6770 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z4220,Z7650,Z308⟩,⟨Z1161,Z5029,Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R Z5612 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6963,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4564,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,Z5269,Z1320,Z1320⟩,⟨Z2079,Z5727,Z2079,Z2079⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7153,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4808,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1493,Z5385,Z1493,Z1493⟩,⟨(R u43 Z2246 43),Z5962,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3543,(R (R Z7324 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3618,(R (R Z7354 u16 16) u80 80),Z35⟩,⟨Z908,(R Z4834 u90 90),Z908,Z908⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5436 u90 90),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u45 Z2309 45),(R (R Z6241 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z189,Z3859,Z7507,Z189⟩,⟨Z1040,(R Z4963 u124 124),Z1040,Z1040⟩,⟨(R u107 Z1818 107),(R (R Z5539 u87 87) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z6843,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z4351,Z7735,Z357⟩,⟨Z1217,Z5212,Z1217,Z1217⟩,⟨(R u118 Z1988 118),(R Z5643 u90 90),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2847,Z7003,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z558 107),(R Z4700 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1392,(R Z5295 u124 124),Z1392,Z1392⟩,⟨Z2099,Z5762,Z2099,Z2099⟩,⟨Z3363,Z7217,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R (R Z7390 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z4862,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u127 Z1605 127),Z5458,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u64 Z2449 64),Z6306,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4016,Z7573,(R u65 Z237 65)⟩,⟨Z1097,(R (R Z4988 u90 90) u124 124),Z1097,Z1097⟩,⟨Z1856,(R Z5567 u87 87),Z1856,Z1856⟩,⟨Z2654,Z6905,Z2654,Z2654⟩⟩,⟨⟨Z386,(R Z4428 u90 90),Z7835,Z386⟩,⟨Z1246,(R Z5231 u87 87),Z1246,Z1246⟩,⟨(R Z2043 u111 111),Z5681,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2891 u128 128),(R (R Z7061 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4768,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,(R (R Z5327 u87 87) u90 90),Z1424,Z1424⟩,⟨Z2201,Z5791,Z2201,Z2201⟩,⟨Z3434,Z7255,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,Z7425,(R u65 Z118 65)⟩,⟨Z1001,(R Z4886 u124 124),Z1001,Z1001⟩,⟨Z1662,Z5483,Z1662,Z1662⟩,⟨(R u113 Z2512 113),Z6718,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z4092,Z7602,Z285⟩,⟨(R u118 Z1136 118),Z5012,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1885,(R Z5598 u90 90),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6934,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4500,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,Z5252,Z1308,Z1308⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨(R u107 Z3041 107),Z7115,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4789,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5359,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),Z5828,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,(R (R Z7305 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,Z3767,Z7451,Z173⟩,⟨Z1024,Z4937,Z1024,Z1024⟩,⟨Z1756,(R (R Z5512 u87 87) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z4240,Z7657,Z328⟩,⟨Z1172,Z5036,Z1172,Z1172⟩,⟨Z1943,(R Z5618 u90 90),Z1943,Z1943⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6969,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4580 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,Z5273,Z1324,Z1324⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7177 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z750,(R Z4814 u87 87),Z750,Z750⟩,⟨Z1506,(R Z5412 u124 124),Z1506,Z1506⟩,⟨(R u43 Z2250 43),Z5970,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3564,(R (R Z7329 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R (R Z7335 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4821 u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1520,(R Z5422 u87 87),Z1520,Z1520⟩,⟨(R u107 Z2272 107),Z6042,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z178,Z3823,Z7459,Z178⟩,⟨Z1029,(R Z4952 u87 87),Z1029,Z1029⟩,⟨Z1775,(R (R Z5517 u87 87) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6788,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,(R Z4264 u90 90),Z7691,Z341⟩,⟨Z1204,(R Z5044 u124 124),Z1204,Z1204⟩,⟨(R Z1967 u54 54),(R Z5625 u90 90),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2809 u63 63),Z6976,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4612 u124 124),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1330,Z5280,Z1330,Z1330⟩,⟨Z2088,(R Z5740 u124 124),Z2088,Z2088⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7363 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z933 u81 81) u90 90),(R Z4846 u124 124),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1575,Z5444,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R (R Z6258 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,Z7526,(R u1 Z195 1)⟩,⟨Z1057,(R Z4975 u87 87),Z1057,Z1057⟩,⟨Z1833,(R Z5546 u87 87),Z1833,Z1833⟩,⟨Z2626,Z6864,Z2626,Z2626⟩⟩,⟨⟨Z366,(R Z4360 u124 124),Z7749,Z366⟩,⟨Z1223,Z5217,Z1223,Z1223⟩,⟨Z2018,Z5658,Z2018,Z2018⟩,⟨(R u64 Z2860 64),Z7022,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4738 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,(R Z5307 u124 124),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5769,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3393,Z7228,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3679,Z7406,Z87⟩,⟨Z990,Z4870,Z990,Z990⟩,⟨(R u127 Z1617 127),Z5465,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z6366,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z260,Z4036,Z7583,Z260⟩,⟨Z1106,Z4997,Z1106,Z1106⟩,⟨Z1866,(R Z5577 u87 87),Z1866,Z1866⟩,⟨Z2670,(R (R Z6919 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z398,(R Z4444 u90 90),Z398,Z398⟩,⟨(R Z1251 u87 87),(R Z5238 u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2049,Z5688,Z2049,Z2049⟩,⟨(R Z2942 u125 125),Z7073,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z618,Z4774,Z618,Z618⟩,⟨Z1429,(R Z5340 u90 90),Z1429,Z1429⟩,⟨(R u43 Z2211 43),(R Z5799 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3462,Z7281,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7435,(R u65 Z130 65)⟩,⟨Z1007,(R Z4895 u124 124),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5490,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6736,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4192,Z7633,(R u78 Z290 78)⟩,⟨Z1149,Z5017,Z1149,Z1149⟩,⟨Z1890,(R Z5603 u90 90),Z1890,Z1890⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6941,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1313,Z5259,Z1313,Z1313⟩,⟨Z2065,Z5718,Z2065,Z2065⟩,⟨(R u64 Z3063 64),Z7132,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4799 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1467,Z5369,Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z5843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3517,(R (R Z7312 u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z7340 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4827 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1548 78),(R Z5426 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R Z2294 u124 124),Z6066,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z182,Z3829,Z7481,Z182⟩,⟨Z1033,Z4956,Z1033,Z1033⟩,⟨Z1781,(R Z5526 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z6806,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4300,Z7702,(R Z349 u87 87)⟩,⟨Z1208,Z5193,Z1208,Z1208⟩,⟨Z1973,(R (R Z5629 u90 90) u124 124),Z1973,Z1973⟩,⟨(R u127 Z2818 127),Z6983,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4656,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1381,Z5286,Z1381,Z1381⟩,⟨Z2092,Z5753,Z2092,Z2092⟩,⟨Z3326,Z7193,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R Z7368 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z953,Z4853,Z953,Z953⟩,⟨Z1583,Z5448,Z1583,Z1583⟩,⟨(R u45 Z2331 45),(R (R Z6266 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7536,(R u65 Z221 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R Z4981 u90 90),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1841,(R Z5552 u87 87),Z1841,Z1841⟩,⟨Z2646,Z6888,Z2646,Z2646⟩⟩,⟨⟨(R Z377 u16 16),(R Z4388 u87 87),Z7776,(R Z377 u16 16)⟩,⟨Z1238,(R Z5223 u87 87),Z1238,Z1238⟩,⟨Z2025,Z5667,Z2025,Z2025⟩,⟨(R u118 Z2870 118),(R (R Z7054 u16 16) u80 80),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z593,Z4742,Z593,Z593⟩,⟨Z1416,Z5317,Z1416,Z1416⟩,⟨Z2155,Z5775,Z2155,Z2155⟩,⟨Z3399,Z7239,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7414,(R u1 Z92 1)⟩,⟨Z994,Z4877,Z994,Z994⟩,⟨(R u64 Z1638 64),Z5469,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2503 49),Z6494,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z270,(R Z4068 u87 87),Z7590,Z270⟩,⟨Z1124,Z5003,Z1124,Z1124⟩,⟨Z1876,(R Z5588 u90 90),Z1876,Z1876⟩,⟨Z2677,(R (R Z6924 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z403 u80 80),(R Z4452 u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1255,(R Z5242 u90 90),Z1255,Z1255⟩,⟨Z2053,(R Z5695 u124 124),Z2053,Z2053⟩,⟨(R Z2971 u62 62),Z7098,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4778,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1433,(R Z5344 u90 90),Z1433,Z1433⟩,⟨(R u43 Z2222 43),(R Z5808 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3467,(R (R Z7296 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z7442,Z158⟩,⟨Z1017,Z4927,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5496 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z4208,Z7643,Z300⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨(R u45 Z1904 45),(R Z5609 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6960,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4544 u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1317,Z5264,Z1317,Z1317⟩,⟨Z2069,(R Z5722 u124 124),Z2069,Z2069⟩,⟨(R u126 (R u118 Z3202 118) 126),Z7140,(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4805,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1487,(R Z5379 u124 124),Z1487,Z1487⟩,⟨(R u43 Z2243 43),(R Z5854 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3538,(R (R Z7321 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7347 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z901,(R Z4831 u90 90),Z901,Z901⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5432 u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u45 Z2303 45),Z6174,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z186,Z3848,Z7501,Z186⟩,⟨Z1037,Z4960,Z1037,Z1037⟩,⟨(R u43 Z1802 43),(R Z5532 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),Z6820,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4332,Z7718,Z353⟩,⟨Z1212,(R Z5209 u90 90),Z1212,Z1212⟩,⟨(R u118 Z1981 118),(R Z5638 u90 90),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z2836 u87 87),Z6996,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4680,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨Z2096,Z5757,Z2096,Z2096⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R (R Z7378 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z971,Z4859,Z971,Z971⟩,⟨Z1599,Z5454,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6282 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4000 u90 90),Z7569,(R u65 Z231 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z4985 u90 90),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1849,(R Z5561 u87 87),Z1849,Z1849⟩,⟨Z2651,Z6895,Z2651,Z2651⟩⟩,⟨⟨Z382,(R Z4408 u87 87),Z7784,Z382⟩,⟨Z1243,(R Z5227 u87 87),Z1243,Z1243⟩,⟨Z2035,Z5675,Z2035,Z2035⟩,⟨(R u118 Z2879 118),(R (R Z7058 u16 16) u80 80),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z607,Z4746,Z607,Z607⟩,⟨Z1421,Z5322,Z1421,Z1421⟩,⟨Z2178,(R Z5783 u124 124),Z2178,Z2178⟩,⟨Z3418,Z7246,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7421,(R u65 Z115 65)⟩,⟨Z998,Z4883,Z998,Z998⟩,⟨Z1652,Z5476,Z1652,Z1652⟩,⟨(R u113 Z2508 113),Z6634,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4084,Z7598,(R u78 Z281 78)⟩,⟨Z1132,Z5007,Z1132,Z1132⟩,⟨Z1881,(R Z5593 u90 90),Z1881,Z1881⟩,⟨Z2681,(R (R Z6929 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5248,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2057,Z5708,Z2057,Z2057⟩,⟨Z2999,Z7108,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4784,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1456,(R Z5348 u90 90),Z1456,Z1456⟩,⟨(R u107 Z2226 107),Z5823,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3493,(R (R Z7300 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z7447,Z163⟩,⟨Z1021,Z4931,Z1021,Z1021⟩,⟨Z1749,(R (R Z5509 u87 87) u90 90),Z1749,Z1749⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6771 u16 16) u80 80),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z309,Z4224,Z7653,Z309⟩,⟨Z1164,Z5030,Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R Z5613 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u118 Z2775 118) 126),Z6964,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4568,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1321,Z5270,Z1321,Z1321⟩,⟨Z2080,Z5728,Z2080,Z2080⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7173 u16 16) u80 80),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4809,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1494,Z5393,Z1494,Z1494⟩,⟨(R u43 Z2247 43),(R (R Z5965 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3545,(R (R Z7325 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7355 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z921,(R (R Z4835 u90 90) u124 124),Z921,Z921⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5438 u90 90),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u45 Z2310 45),(R (R Z6242 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z190,Z3860,Z7510,Z190⟩,⟨Z1041,(R (R Z4966 u87 87) u90 90),Z1041,Z1041⟩,⟨(R u107 Z1819 107),(R Z5542 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z4352,Z7736,Z359⟩,⟨Z1218,Z5213,Z1218,Z1218⟩,⟨(R Z1991 u110 110),(R (R Z5644 u90 90) u124 124),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u64 Z2848 64),Z7004,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z559,(R Z4712 u124 124),Z559,Z559⟩,⟨Z1393,Z5299,Z1393,Z1393⟩,⟨Z2101,Z5763,Z2101,Z2101⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,Z7398,(R u65 Z68 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z4863,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u127 Z1608 127),Z5459,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R Z2457 u16 16),Z6310,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,Z7576,(R u65 Z239 65)⟩,⟨Z1098,Z4992,Z1098,Z1098⟩,⟨Z1858,(R Z5568 u87 87),Z1858,Z1858⟩,⟨Z2660,Z6906,Z2660,Z2660⟩⟩,⟨⟨Z389,(R Z4432 u90 90),Z389,Z389⟩,⟨Z1247,(R (R Z5232 u87 87) u124 124),Z1247,Z1247⟩,⟨(R Z2044 u111 111),Z5682,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2893,(R (R Z7062 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z614 u80 80),Z4769,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,(R Z5333 u87 87),Z1425,Z1425⟩,⟨(R Z2202 u110 110),Z5792,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3436,Z7258,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7428,(R u65 Z125 65)⟩,⟨Z1002,Z4889,Z1002,Z1002⟩,⟨(R Z1673 u128 128),Z5484,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2513 113),Z6719,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z4096,Z7610,Z286⟩,⟨(R u118 Z1137 118),Z5013,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1886,(R Z5599 u90 90),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6935,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4504 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z5253,Z1309,Z1309⟩,⟨Z2061,Z5712,Z2061,Z2061⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7122,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u109 Z664 109),Z4791,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5364,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),(R Z5829 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3500,(R (R Z7308 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3773,Z7454,Z174⟩,⟨Z1025,(R Z4939 u90 90),Z1025,Z1025⟩,⟨Z1768,(R (R Z5513 u87 87) u90 90),Z1768,Z1768⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6779,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z330,(R Z4244 u124 124),Z7658,Z330⟩,⟨Z1173,Z5038,Z1173,Z1173⟩,⟨Z1956,(R Z5619 u90 90),Z1956,Z1956⟩,⟨(R u126 (R u118 Z2780 118) 126),Z6971,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4592,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,(R Z5274 u124 124),Z1325,Z1325⟩,⟨Z2084,Z5734,Z2084,Z2084⟩,⟨(R u64 Z3281 64),(R (R Z7178 u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z764,(R Z4816 u87 87),Z764,Z764⟩,⟨(R Z1514 u125 125),(R (R Z5418 u87 87) u90 90),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u43 Z2251 43),Z5994,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3569,(R (R Z7330 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R Z7336 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4822 u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1521,(R Z5423 u87 87),Z1521,Z1521⟩,⟨(R u107 Z2273 107),Z6050,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z179,Z3825,Z7466,Z179⟩,⟨Z1030,(R Z4953 u90 90),Z1030,Z1030⟩,⟨Z1778,(R (R (R Z5518 u87 87) u90 90) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z4276,Z7694,Z344⟩,⟨Z1205,Z5047,Z1205,Z1205⟩,⟨(R Z1968 u54 54),(R Z5626 u90 90),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2810,Z6977,Z2810,Z2810⟩⟩,⟨⟨(R u43 Z531 43),Z4632,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5281,Z1360,Z1360⟩,⟨Z2089,Z5743,Z2089,Z2089⟩,⟨Z3319,Z7190,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7364 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z934 u81 81) u90 90),Z4849,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1577,Z5445,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R (R Z6261 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z7532,(R u1 Z200 1)⟩,⟨Z1065,(R (R Z4976 u87 87) u124 124),Z1065,Z1065⟩,⟨Z1837,(R Z5547 u87 87),Z1837,Z1837⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨Z369,(R (R Z4372 u87 87) u90 90),Z7752,Z369⟩,⟨Z1224,Z5218,Z1224,Z1224⟩,⟨Z2020,Z5659,Z2020,Z2020⟩,⟨(R Z2863 u54 54),(R (R Z7037 u16 16) u80 80),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨Z589,Z4739,Z589,Z589⟩,⟨Z1411,(R Z5314 u90 90),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5770,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3394,Z7229,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7411,Z88⟩,⟨Z991,Z4871,Z991,Z991⟩,⟨(R Z1619 u87 87),Z5466,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z6454,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z263,(R Z4040 u124 124),Z7586,Z263⟩,⟨Z1107,Z4998,Z1107,Z1107⟩,⟨Z1867,(R (R Z5578 u87 87) u124 124),Z1867,Z1867⟩,⟨Z2673,(R (R Z6920 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z400 u80 80),(R Z4448 u90 90),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u87 87),(R Z5239 u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),Z4775,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1430,(R Z5341 u90 90),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z5803,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3463,(R (R Z7293 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z7436,Z139⟩,⟨Z1008,(R Z4898 u124 124),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5491 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z6739,Z2522,Z2522⟩⟩,⟨⟨(R u78 Z291 78),Z4196,Z7637,(R u78 Z291 78)⟩,⟨Z1151,(R Z5018 u124 124),Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R Z5604 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 Z2764 118),Z6944,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z469,Z4532,Z469,Z469⟩,⟨Z1314,Z5260,Z1314,Z1314⟩,⟨Z2066,Z5719,Z2066,Z2066⟩,⟨(R u64 Z3065 64),Z7134,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4800 u90 90),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1471,Z5373,Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R Z5844 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3519,(R (R Z7315 u16 16) u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R (R Z7341 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4828 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 Z1549 126),(R Z5427 u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2297 45),Z6094,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z183,Z3830,Z7489,Z183⟩,⟨Z1034,Z4957,Z1034,Z1034⟩,⟨Z1782,(R Z5527 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6808,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4320 u90 90),Z7703,(R Z350 u87 87)⟩,⟨Z1209,(R Z5195 u90 90),Z1209,Z1209⟩,⟨(R u118 Z1975 118),(R Z5633 u90 90),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u127 Z2821 127),Z6990,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4660,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1382,Z5287,Z1382,Z1382⟩,⟨Z2093,Z5754,Z2093,Z2093⟩,⟨Z3335,Z7194,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R (R Z7371 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z954,Z4854,Z954,Z954⟩,⟨Z1584,Z5449,Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R (R Z6267 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,Z7552,(R u65 Z225 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z4982 u90 90),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1843,(R Z5554 u87 87),Z1843,Z1843⟩,⟨Z2647,Z6889,Z2647,Z2647⟩⟩,⟨⟨(R Z378 u16 16),(R Z4392 u87 87),Z7777,(R Z378 u16 16)⟩,⟨Z1239,(R Z5224 u87 87),Z1239,Z1239⟩,⟨Z2026,Z5668,Z2026,Z2026⟩,⟨Z2873,(R (R Z7055 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨Z1417,Z5318,Z1417,Z1417⟩,⟨Z2175,(R Z5776 u124 124),Z2175,Z2175⟩,⟨Z3403,Z7240,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,Z7415,(R u1 Z100 1)⟩,⟨Z995,Z4878,Z995,Z995⟩,⟨(R u64 Z1640 64),(R Z5470 u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2505 49),Z6526,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4072 u90 90),Z7592,(R Z272 u14 14)⟩,⟨(R u118 Z1125 118),Z5004,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1877,(R Z5589 u90 90),Z1877,Z1877⟩,⟨(R Z2678 u124 124),(R (R Z6925 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4456 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1266,(R Z5243 u90 90),Z1266,Z1266⟩,⟨Z2054,Z5698,Z2054,Z2054⟩,⟨(R u126 Z2978 126),Z7101,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4779,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R Z5345 u90 90),Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R Z5811 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3488,(R (R Z7297 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3759,Z7444,Z159⟩,⟨Z1018,Z4928,Z1018,Z1018⟩,⟨Z1731,Z5499,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z305,Z4212,Z7646,Z305⟩,⟨Z1158,Z5025,Z1158,Z1158⟩,⟨(R u45 Z1905 45),(R Z5610 u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u118 Z2772 118),Z6961,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u78 Z486 78),Z4556,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1318,(R Z5265 u124 124),Z1318,Z1318⟩,⟨Z2076,Z5725,Z2076,Z2076⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z7142,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4806,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1488,Z5382,Z1488,Z1488⟩,⟨(R u43 Z2244 43),(R Z5857 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3540,(R (R Z7322 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7351 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z906,(R Z4832 u90 90),Z906,Z906⟩,⟨(R u78 Z1559 78),(R Z5433 u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2306 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z187,Z3854,Z7502,Z187⟩,⟨Z1038,Z4961,Z1038,Z1038⟩,⟨Z1807,(R Z5537 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2604 113),Z6824,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4348,Z7721,Z354⟩,⟨Z1215,Z5210,Z1215,Z1215⟩,⟨Z1982,(R Z5639 u90 90),Z1982,Z1982⟩,⟨Z2840,Z6999,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),(R Z4684 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1387,Z5293,Z1387,Z1387⟩,⟨Z2097,(R Z5758 u124 124),Z2097,Z2097⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7383 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z972,Z4860,Z972,Z972⟩,⟨Z1601,Z5455,Z1601,Z1601⟩,⟨Z2435,Z6294,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z4008,Z7571,(R u65 Z232 65)⟩,⟨Z1095,(R Z4986 u90 90),Z1095,Z1095⟩,⟨Z1850,(R Z5562 u87 87),Z1850,Z1850⟩,⟨Z2652,(R (R Z6901 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z383,(R (R Z4412 u87 87) u124 124),Z7788,Z383⟩,⟨Z1244,(R Z5229 u87 87),Z1244,Z1244⟩,⟨Z2038,Z5676,Z2038,Z2038⟩,⟨(R u118 Z2882 118),(R (R Z7059 u16 16) u80 80),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z611,Z4747,Z611,Z611⟩,⟨Z1422,Z5323,Z1422,Z1422⟩,⟨Z2179,Z5789,Z2179,Z2179⟩,⟨Z3432,Z7248,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,Z7423,(R u65 Z116 65)⟩,⟨Z999,Z4884,Z999,Z999⟩,⟨Z1653,Z5477,Z1653,Z1653⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4085,Z7599,(R u78 Z282 78)⟩,⟨(R u118 Z1134 118),Z5008,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1882,(R Z5594 u90 90),Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R (R Z6930 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z429,Z4488,Z429,Z429⟩,⟨(R (R Z1305 u81 81) u90 90),Z5249,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2058,Z5709,Z2058,Z2058⟩,⟨(R u43 Z3009 43),Z7109,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4785 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1460 u90 90),(R (R Z5349 u90 90) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2228 107),Z5824,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3495,(R (R Z7301 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z7448,Z164⟩,⟨Z1022,Z4933,Z1022,Z1022⟩,⟨Z1754,(R (R Z5510 u87 87) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z4228,Z7654,Z310⟩,⟨Z1167,Z5032,Z1167,Z1167⟩,⟨(R u109 Z1936 109),(R (R Z5614 u90 90) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u118 Z2776 118),Z6965,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u78 Z498 78),Z4572,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1322,Z5271,Z1322,Z1322⟩,⟨Z2081,(R Z5729 u124 124),Z2081,Z2081⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z7175 u16 16) u80 80),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4810 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1495,Z5408,Z1495,Z1495⟩,⟨(R u43 Z2248 43),(R (R Z5966 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3546,(R (R Z7326 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7356 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z930 u81 81) u90 90),Z4839,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1572,(R Z5439 u90 90),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R (R Z6245 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z191,Z3861,Z7516,Z191⟩,⟨Z1042,(R Z4969 u87 87),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z5543 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z6850,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4356,Z7738,Z360⟩,⟨Z1220,Z5214,Z1220,Z1220⟩,⟨Z1996,(R (R Z5647 u90 90) u124 124),Z1996,Z1996⟩,⟨(R u64 Z2849 64),Z7006,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z565,Z4734,Z565,Z565⟩,⟨Z1397,(R Z5300 u124 124),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5764,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7399,(R u65 Z69 65)⟩,⟨(R Z986 u81 81),Z4864,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1610,Z5460,Z1610,Z1610⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z6314,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z244,Z4024,Z7578,Z244⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨Z1859,(R (R Z5569 u87 87) u124 124),Z1859,Z1859⟩,⟨Z2664,Z6907,Z2664,Z2664⟩⟩,⟨⟨Z391,(R Z4433 u90 90),Z391,Z391⟩,⟨(R Z1248 u87 87),(R Z5235 u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2046 u111 111),Z5683,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u49 Z2902 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z615,(R Z4770 u87 87),Z615,Z615⟩,⟨Z1426,(R Z5335 u87 87),Z1426,Z1426⟩,⟨(R Z2203 u110 110),Z5796,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3437,Z7259,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7429,(R u65 Z126 65)⟩,⟨Z1003,Z4890,Z1003,Z1003⟩,⟨(R (R Z1674 u80 80) u128 128),(R Z5485 u124 124),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4104,Z7612,(R u78 Z287 78)⟩,⟨(R u118 Z1139 118),Z5014,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1887,(R Z5600 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2719 113),Z6936,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4516,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1310,Z5254,Z1310,Z1310⟩,⟨Z2062,Z5713,Z2062,Z2062⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7125,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4792,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1464 u124 124),Z5365,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2233 107),(R Z5832 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,(R (R Z7309 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3794,Z7455,Z175⟩,⟨Z1026,Z4942,Z1026,Z1026⟩,⟨Z1769,(R (R Z5514 u87 87) u90 90),Z1769,Z1769⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6780,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z331,Z4256,Z7667,Z331⟩,⟨Z1201,(R Z5039 u124 124),Z1201,Z1201⟩,⟨(R Z1964 u54 54),(R Z5620 u90 90),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2783 118),Z6972,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨Z1326,Z5277,Z1326,Z1326⟩,⟨Z2085,(R Z5735 u124 124),Z2085,Z2085⟩,⟨(R u64 Z3282 64),(R (R Z7179 u16 16) u80 80),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z767,(R Z4817 u87 87),Z767,Z767⟩,⟨(R Z1516 u125 125),(R Z5419 u87 87),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u43 Z2252 43),Z6010,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3572,(R (R Z7332 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32108 ok32108)
