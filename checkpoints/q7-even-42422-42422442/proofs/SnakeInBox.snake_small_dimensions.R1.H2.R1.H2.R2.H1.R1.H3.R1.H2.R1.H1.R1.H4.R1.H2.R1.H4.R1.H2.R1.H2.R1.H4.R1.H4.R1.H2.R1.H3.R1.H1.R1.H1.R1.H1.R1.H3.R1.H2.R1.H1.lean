import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 1098959680723943444) (lf 57349)) (node (lf 29140078370853) (lf 79173158928400) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772262603) (lf 131951999451166) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 918844283468480584) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92919001391241) (lf 3408255) (lf 1062940778772758566) (lf 92919001391241)) (node (lf 15906218149) (lf 1143993478646038544) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192721) (lf 7527172394363048755240) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 116008409301012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080250851340) (lf 878301993499017246) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772813337) (lf 7527136356769936703512) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 12080070708) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 6567671468958578475016) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 900819985864507420) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 139654620758136) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8707601870102859120652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3424599) (lf 11007164452) (lf 1597579)) (node (lf 8486322021408760414342) (lf 94567664025616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 86869740568606) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 1117009264142909524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 1080971122617221136) (lf 129753781469226) (lf 13624254603)) (node (lf 131954281611408) (lf 86871619387416) (lf 131954281611408) (lf 131954281611408)) (node (lf 123709085524113) (lf 98967589650476) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992464) (lf 14966620196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674566190327676371080) (lf 900827139132686376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279021593) (lf 10603446300) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 139650191573046) (lf 16711885001) (lf 16711885001)) (node (lf 66528440295481) (lf 10738532360) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378259) (lf 954868685058244672) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 900825483422728220) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 927840487606960180) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 936825693676175372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 1098976176351641650) (lf 11074117765)) (node (lf 15637749927) (lf 9664692240) (lf 15637749927) (lf 15637749927)) (node (lf 100948774286038799349235726) (lf 1116979577328959518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1062965519663857672) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835723) (lf 107212585271320) (lf 15972810808) (lf 112711552835723)) (node (lf 64325255864371) (lf 100065759117336) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 7379517379178834346028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 127558314950712) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 13087719478) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389091373) (lf 927833887449874460) (lf 8389091373) (lf 8389091373)) (node (lf 1810587) (lf 112163608428616) (lf 1810587) (lf 1810587)) (node (lf 8255266875) (lf 8707908112678497615880) (lf 8255266875) (lf 8255266875))) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 1144026463994478620) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 9371954895824997842998) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 129751768203276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 15839002732) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 864770301614358544) (lf 3020251173) (lf 3020251173)) (node (lf 44535523155985) (lf 8855247895680004816936) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 1062972117002059788) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365063) (lf 116559171977244) (lf 8781713156148537688168) (lf 87420906365063)) (node (lf 134152566751396) (lf 819738698957897752) (lf 134152566751396) (lf 134152566751396)) (node (lf 103367511432038938879508502) (lf 900814491796176940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676557187076642734132) (lf 1071979320820219984) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677910023) (lf 16644333688) (lf 1677910023) (lf 1677910023)) (node (lf 34638576148511) (lf 13690830876) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 136353267253326) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 666609714423037964) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 106113677861009) (lf 7084234350616960499728) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595131529) (lf 94568603549726) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1117024657037197370) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 765699907515662356) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 8707800032884510294036) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 711647909854298128) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 810734798238023710) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1080973870054113352) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 8781713119864653971494) (lf 6198790635083801870468)) (node (lf 11611218065) (lf 810731499300290584) (lf 11611218065) (lf 11611218065)) (node (lf 114912858316945) (lf 8265060171711282511912) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 14161182740) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956877) (lf 878307491057238046) (lf 9731956877) (lf 9731956877)) (node (lf 31339772715033) (lf 9150485864056349065240) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967257) (lf 136351522422836) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 8707493781512778776584) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832560988168) (lf 105564055535674) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 1116992771199516700) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 864790088797077556) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 7674593209172499939340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1062940782262845478) (lf 1089541)) (node (lf 22542605918217) (lf 8855211853688846254096) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 864777998195752990) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 1144046255204171888) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 107212584484888) (lf 8707718984583891894322) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 6641584554839210524696) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855446076609906933904) (lf 112161729380396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792527921232) (lf 1044957720505810986) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10403094675) (lf 918841537910636588) (lf 10403094675) (lf 10403094675)) (node (lf 3959840811) (lf 918821190502694940) (lf 3959840811) (lf 3959840811)) (node (lf 1007709) (lf 13825065018) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 91268592222216) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10671579283) (lf 107215269625920) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 105561438289948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1144013269855338548) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 7674701295563557027852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 129753110380600) (lf 13221798021)) (node (lf 128104447385737) (lf 810727106085814288) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858267791) (lf 100066832859176) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 116009215295500) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 286748) (lf 8707800059272789360708) (lf 918813498284261508)) (node (lf 3825639461) (lf 112160387203096) (lf 3825639461) (lf 3825639461)) (node (lf 9003002018649834406036) (lf 8855256905078282829868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1004417078864248894) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 1597498) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389140525) (lf 1116985074618007580) (lf 8389140525) (lf 8389140525)) (node (lf 1728667) (lf 131954818023496) (lf 1728667) (lf 1728667)) (node (lf 8389615733) (lf 720654015100207116) (lf 8389615733) (lf 8389615733))) (node (node (lf 105014166282383) (lf 1080987068958376032) (lf 105014166282383) (lf 105014166282383)) (node (lf 40136939708425) (lf 1117015860944044060) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 900825483422728250) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 87970460139534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 91270471270436) (lf 40133852209157)) (node (lf 59926403964941) (lf 8855337954478412857360) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 7527091329569755938856) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 122606285078542) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 711647915559436422) (lf 131952334995484) (lf 134156257230956) (lf 711647915559436422)) (node (lf 31339772796967) (lf 9371765728147973521432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 9371864818334892130348) (lf 1777815) (lf 1777815)) (node (lf 136905641205941) (lf 1071986468652433516) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671562903) (lf 1015875) (lf 10671562903) (lf 10671562903)) (node (lf 11732417495893935570974) (lf 16107044892) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101305045) (lf 131955623329876) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 738678309214519308) (lf 3162371) (lf 3162371))) (node (node (lf 864779649745617040) (lf 711647907975233552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7969930299079227113608) (lf 7379472335485979164702) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 139646433460282) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 1062937482922655764) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 134150351650836) (lf 1335429)) (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 8264961087021922041886) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 8855365009061525962828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767399556) (lf 878296495001272336) (lf 11408965674) (lf 7379454317793767399556)) (node (lf 16174653585) (lf 900803493189877784) (lf 16174653585) (lf 16174653585)) (node (lf 123709085573265) (lf 9371864816135868874792) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080995317913796814) (lf 129756533358700) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805715087) (lf 86869740380190) (lf 10805715087) (lf 10805715087)) (node (lf 35737953542169) (lf 9371864807339775852568) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 109963377180726) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 7231763262812585050120) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954912905) (lf 10939760698) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 109955995090972) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 9150449850652492824628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408145) (lf 7010528436916257636364) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 882798996190953514) (lf 1409392645)) (node (lf 57727112241161) (lf 9664151568) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 8855355976573503766558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 1004379691844468744) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 878301993096364056) (lf 134152364916786) (lf 15944059559941)) (node (lf 819754100241744018) (lf 7527028270378879615000) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1745107) (lf 131952938975276) (lf 1745107) (lf 1745107)) (node (lf 16175194345) (lf 14966669354) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 1116987273641484332) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362559541) (lf 1116979577059786780) (lf 4362559541) (lf 4362559541)) (node (lf 1007691) (lf 16643981370) (lf 1007691) (lf 1007691)) (node (lf 136905708437720) (lf 1044909887320424456) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378253) (lf 109964250021960) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 1080973869248479260) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 100063880101942) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 107761535320076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 1062957274937262148) (lf 4765048839)) (node (lf 10994736873683535806474) (lf 900799095143612432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 123156577386536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722712141) (lf 116007872430092) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891648401540) (lf 107214597963804) (lf 130855037943876) (lf 918828891648401540)) (node (lf 3557072917) (lf 136349643374616) (lf 3557072917) (lf 3557072917)) (node (lf 729159) (lf 900814488306401324) (lf 729159) (lf 729159)) (node (lf 68727597867109) (lf 14966833214) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 954846693886673028) (lf 13423370312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389042205) (lf 94561892663324) (lf 8389042205) (lf 8389042205)) (node (lf 9224371956932425629850) (lf 113263388508236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 639588116658765836) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874249) (lf 1144046255204073500) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1080973869248479290) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 97866064740366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 1062939679261130788) (lf 40134926082057)) (node (lf 7315234829) (lf 8265060158517142978576) (lf 7315234829) (lf 7315234829)) (node (lf 62127843418185) (lf 1008898681950650408) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218401956012) (lf 1004407180038225934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 927828394321764486) (lf 10939760668) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104730989123407757334) (lf 927825091356999704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 9150593961442522431532) (lf 2023647) (lf 2023647)) (node (lf 1117027414004498612) (lf 15973736558) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 954870335466537012) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 819754091852234780) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 131956428636256) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 882793497290637324) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 9150359766565317345310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 927847084676726848) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 738671706507608084) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 90170691354660) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7527028265980833103888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 927828389891883038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 1117004866096398412) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 878307490117713936) (lf 8707908131370195288106) (lf 5033271307)) (node (lf 105564660367504) (lf 1080947480969052184) (lf 105564660367504) (lf 105564660367504)) (node (lf 132506252353741) (lf 1080956277868068904) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 122606552809508) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1144021518340046878) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119897) (lf 1080947481775046680) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 123157516910646) (lf 14564368537) (lf 14564368537)) (node (lf 16577781943) (lf 765699906710355976) (lf 16577781943) (lf 16577781943))) (node (node (lf 972861642219094152) (lf 900827140743299136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 131948912001052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 900818889842688052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3358995) (lf 8707628891700623392780) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 1098971778305130538) (lf 10000343173)) (node (lf 57728185999369) (lf 113259361976336) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 8855392005370522796062) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 116007603994632) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 918841536568459288) (lf 13959299128) (lf 42334217805837)) (node (lf 1089971177395601554) (lf 774702702684110872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 7527082324569524437036) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 1098994319501459506) (lf 16175177937) (lf 16175177937))) (node (node (lf 46731190509573) (lf 1144021519279570988) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959857197) (lf 810740295393411100) (lf 3959857197) (lf 3959857197)) (node (lf 1827037) (lf 131954281152576) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 7231979435594699227144) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 1008918473160097820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 900819989354315830) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 114358605185036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 1071971071261786192) (lf 11208351879)) (node (lf 1053936882281627786) (lf 79173159174160) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 139649252048936) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 950373879980359692) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961376916589078724614) (lf 107215269134364) (lf 8781713142954398154832) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 7084360455804573614104) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 1080958476085575724) (lf 974931) (lf 974931)) (node (lf 66528305913909) (lf 1098994320709419076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813060) (lf 14228676692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 12214255644) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 13691224140) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 720657313635139596) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 139651063988348) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 756691602709479454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 113258019799098) (lf 15906676901) (lf 15906676901)) (node (lf 3195197) (lf 104463134605326) (lf 3195197) (lf 3195197)))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 127554355527716) (lf 92919001325703)) (node (lf 95119232770189) (lf 8855364976076177129488) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 7379562412976084877352) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574827) (lf 14966439950) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 1116976278525132824) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 9372026947921477763116) (lf 2023575) (lf 2023575)) (node (lf 1117027413064843444) (lf 720652915320127496) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6715326495144419672198) (lf 107214597996598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650863194294) (lf 98964368424988) (lf 139650863194294) (lf 139650863194294)) (node (lf 1843423) (lf 136355548954736) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 10738565132) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 918813493921284112) (lf 1368227) (lf 1368227)) (node (lf 5167996939) (lf 10603675678) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 1116998269026631744) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 91269397528596) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 9932570644) (lf 155653)) (node (lf 99517413531813) (lf 1143993478645252112) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 136350046027806) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 8855365006862502707272) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 3441023) (lf 11140530214) (lf 110511187435657)) (node (lf 130303739076749) (lf 711652306021744664) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 8265042157312772997160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 950367283447365652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023080250851336) (lf 89620801339422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524279136309) (lf 7822284261949826400280) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 113261777895476) (lf 8120901717) (lf 8120901717)) (node (lf 8523800691) (lf 630578718380752904) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575585) (lf 918834384642424860) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 17046683772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 90169349013516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3490135) (lf 765703206855852070) (lf 1335443)) (node (lf 1035927981061849222) (lf 6715389541134645952528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1144001175226892318) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 9150666047623862812768) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403045515) (lf 89619862355984) (lf 134151828045866) (lf 10403045515)) (node (lf 1080969475229286544) (lf 711652307900809240) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 132506252353681) (lf 11543199788) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 950367284655325222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 107213659013160) (lf 3422724115) (lf 3422724115)) (node (lf 4228341811) (lf 819741997224149020) (lf 4228341811) (lf 4228341811)) (node (lf 14564270233) (lf 12885426234) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 8707601867903835865096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378251) (lf 1008913531800387648) (lf 1946378251) (lf 1946378251)) (node (lf 117111478853765) (lf 918839882200645660) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 9150666023434607001652) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1062926485121597452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 11946688562) (lf 13221601413)) (node (lf 128104447402121) (lf 139647641436176) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 9372062969021915398174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1098994316682887176) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 1144021517937393688) (lf 16375513144) (lf 112711552868493)) (node (lf 3557187621) (lf 10201022488) (lf 3557187621) (lf 3557187621)) (node (lf 134704470204565) (lf 7527091331768779194412) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 129756532932664) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235091) (lf 475171) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389091357) (lf 954855485616750620) (lf 8389091357) (lf 8389091357)) (node (lf 2056415) (lf 113263120072776) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 127552476479496) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615247) (lf 1117009268907638868) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 113258019799068) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 1080963974449463350) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 134149814779916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3252619) (lf 15973220462) (lf 1122313)) (node (lf 59926403964965) (lf 9371810759746200797200) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 9150395800859894513704) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 1098994316951322636) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431687) (lf 116561319460892) (lf 129757942218856) (lf 113809185431687)) (node (lf 134152566751380) (lf 7379517368183718068248) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777875) (lf 9371846803936382615596) (lf 1777875) (lf 1777875)) (node (lf 136905641320661) (lf 13959323728) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691192343) (lf 16644595832) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705591) (lf 13825064988) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 13825441870) (lf 8389369933) (lf 8389369933)) (node (lf 1148555359906676926) (lf 7010429357724455305228) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123705863905425) (lf 7526956208386795044880) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107668971721) (lf 6641602572536254922782) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 131949717749818) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 801728704534691860) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 8781587009179482718228) (lf 1106053)) (node (lf 125906229502117) (lf 9150296708473952649232) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 9150395795362336374814) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 1117002667073142856) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379382255801213173892) (lf 107212047613968) (lf 129753513033766) (lf 7379382255801213173892)) (node (lf 16174653609) (lf 819738698689249304) (lf 16174653609) (lf 16174653609)) (node (lf 123709085573321) (lf 8855355982071061905448) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 104464342736958) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992841) (lf 900827138461597726) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524279136297) (lf 900803496679899160) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 12080611380) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 76974940848136) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560971784) (lf 116561319460922) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 100063880069148) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1144013269854797876) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 8560036924712169029644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3318163) (lf 11141382182) (lf 872488965)) (node (lf 57727112241189) (lf 9150359758868735950864) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 9371810767442782191646) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579047833768) (lf 1144050653250683000) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 114361155321906) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 756688304174596120) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 113261241024556) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062972119015325738) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 927828389891653660) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 14227767354) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 765686707202113544) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579275) (lf 1144021520621748288) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1144019866924613660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 900819985864540214) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 8707718963693170966540) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 134151156957240) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 819734300911386640) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967695) (lf 11274764328) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1004392886252634124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 1335324) (lf 114362363281476) (lf 7527046280383705464964)) (node (lf 3825639445) (lf 113259898847256) (lf 3825639445) (lf 3825639445)) (node (lf 9002984002601856041108) (lf 9150404810258172526636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867123) (lf 1062972120357503038) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117110136316053) (lf 12886237248) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140509) (lf 92367298560028) (lf 8389140509) (lf 8389140509)) (node (lf 2056395) (lf 136352864600136) (lf 2056395) (lf 2056395)) (node (lf 8389615725) (lf 6124958620587021942796) (lf 8389615725) (lf 8389615725))) (node (node (lf 8191075032088930599054) (lf 123158389555296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874309) (lf 123153624596508) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 918839882200645690) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 7010510423617259749390) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 8707628904894762926116) (lf 22541666230281)) (node (lf 3020201997) (lf 9150485859658302554128) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412305) (lf 9150404808059149271080) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080994218402152652) (lf 1004392886386851854) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600770206283894702214) (lf 131954482479132) (lf 134156391448686) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 864774695634288664) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 927836089560449068) (lf 1728711) (lf 1728711)) (node (lf 136905641074869) (lf 1099008065611399276) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10268893319) (lf 1597564) (lf 10268893319) (lf 10268893319)) (node (lf 11732696719620923932726) (lf 16643981340) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101305037) (lf 136353669906516) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 747685508469276684) (lf 3227907) (lf 3227907))) (node (node (lf 1008894837821472912) (lf 756683904920027152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560226109437932765320) (lf 7527046288075924013086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 900825486912454720) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 1071944682177413140) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 747687708834709540) (lf 1597573)) (node (lf 8412526037914533249156) (lf 756683906128085008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162573) (lf 819742001921966110) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 927853681746493516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 13087408144) (lf 8707718980185845383210) (lf 1138699)) (node (lf 12953395345) (lf 918817891967795224) (lf 12953395345) (lf 12953395345)) (node (lf 123709085556937) (lf 8855446054063609479208) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374734) (lf 1728672) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14026940559) (lf 89620801880094) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023605) (lf 927825094444171288) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272277) (lf 112162400469046) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 9002650693891923230728) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 8322048058) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 112155286781980) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 864790092823658548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440913) (lf 7231889365801174908940) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 936842191719497770) (lf 4630618117)) (node (lf 31338833158153) (lf 105562780467216) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 918821193724297246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 1004380791356112904) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 1044939574134423608) (lf 24740957921293)) (node (lf 1089971177462849698) (lf 9150341748868272947224) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728707) (lf 136350985551916) (lf 1728707) (lf 1728707)) (node (lf 16175194321) (lf 116010422566962) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 94566321848355) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362559533) (lf 86869740339228) (lf 4362559533) (lf 4362559533)) (node (lf 614427) (lf 1015866) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 1062924286098341896) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946329101) (lf 1144024269602144328) (lf 1946329101) (lf 1946329101)) (node (lf 5302198343) (lf 1117002666804314140) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1144014369366425654) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 8560226075896518934540) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 13154648132) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 918813493921529872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 131952670539816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 122604942196748) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 10939219996) (lf 134153572876356) (lf 1171471)) (node (lf 7852171301) (lf 10201563160) (lf 7852171301) (lf 7852171301)) (node (lf 974937) (lf 918828887084318764) (lf 974937) (lf 974937)) (node (lf 68727597867093) (lf 950373883738456132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087250813074) (lf 13691805772) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8388976669) (lf 918828887084204060) (lf 8388976669) (lf 8388976669)) (node (lf 1810525) (lf 116561923440716) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 7674485122781442850828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 136352529088632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 136347764326428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 109959484866618) (lf 15638241445) (lf 15638241445)) (node (lf 3506487) (lf 855761998687174670) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 1098968476816965668) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 8855355968876922372112) (lf 11611234469) (lf 11611234469)) (node (lf 44535388905489) (lf 1080956277062320168) (lf 44535388905489) (lf 44535388905489)) (node (lf 1067481769849749676) (lf 1004417075643023374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394254614662) (lf 13087244316) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 954846689523875864) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826967) (lf 1008900882853265452) (lf 1826967) (lf 1826967)) (node (lf 1117027414004367540) (lf 16376291444) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 864790088797028380) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 136354475212896) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 936836692819181580) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 79168729743376) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 774706005648179230) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9150539929242110165056) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 9002749779680795328532) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1044925284241702948) (lf 1597575)) (node (lf 819747502366670982) (lf 8264898028930557345808) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827885064449117683724) (lf 1008893184392511518) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 9372062994310682837068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 900827137522073616) (lf 8781695107665167712298) (lf 9597722763)) (node (lf 131954281644200) (lf 1116976278524887064) (lf 131954281644200) (lf 131954281644200)) (node (lf 123709085556881) (lf 1116985074887098408) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 1044957720103157796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 11275624488) (lf 10805715081) (lf 10805715081)) (node (lf 35737953443865) (lf 1116976278794076184) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 131953610063926) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 87970057486344) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972865490711134344) (lf 918839888039215168) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115941660810297348) (lf 136347495383068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 9150503893848021368884) (lf 942183) (lf 942183)) (node (lf 3391763) (lf 93467883945996) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11409817642) (lf 11074084997)) (node (lf 11342766245) (lf 116557896908816) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806735) (lf 9371954882630858309662) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 122604673761288) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017446539126980612) (lf 954870333587488792) (lf 15570108472) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 810742499248603180) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 14161428530) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857181) (lf 92362869375004) (lf 3959857181) (lf 3959857181)) (node (lf 1810643) (lf 136352327729216) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 104462731952136) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 112163273277516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 1080976068271767580) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 9150503894947532996662) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 8707908114877520871436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 1062977066146562152) (lf 13355835527)) (node (lf 1053936882281627786) (lf 1143993478645497872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 7084360464600666636328) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 1044951121422778380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593089371192508422) (lf 109964249595932) (lf 9003074071839315427408) (lf 9961593089371192508422)) (node (lf 134702322573461) (lf 9150395792063801491480) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 1116987273641410604) (lf 974919) (lf 974919)) (node (lf 68727329300565) (lf 14161576004) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 475164) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321693) (lf 139651667968076) (lf 6510321693) (lf 6510321693)) (node (lf 140204578824383) (lf 6124985642184786214924) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 106113677910161) (lf 684626310076760080) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035271) (lf 7084306415907579953182) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1144027563506122810) (lf 16443547845) (lf 16443547845)) (node (lf 3162431) (lf 8560226076996030562318) (lf 3162431) (lf 3162431)))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 129753378816036) (lf 110511187370119)) (node (lf 130303739125925) (lf 9150539902853831098384) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 7527136365566029725736) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 116009215361044) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220062870) (lf 83571205685272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002143725928598) (lf 1116987273910353964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147507) (lf 6051162634893771505672) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 139650863194270) (lf 1144013269854748700) (lf 139650863194270) (lf 139650863194270)) (node (lf 1827023) (lf 16107143280) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 6125057699778824273932) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 1008885487810871312) (lf 1400995) (lf 1400995)) (node (lf 7181295691) (lf 105563719991326) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642343) (lf 1144019866925105216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342667) (lf 765693304271880212) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 107762072190996) (lf 155655)) (node (lf 99517145063557) (lf 6346391609265000529936) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 10604216350) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 8855446071655795523656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261177481) (lf 3473791) (lf 8707800042780114944038) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 756688302966538264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 9150485872852442087464) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1062965520469164052) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080250834952) (lf 107212987383838) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558569) (lf 9150449835259330035736) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 123157382692916) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 7010393326728413020168) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988180) (lf 107214598537270) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953567392) (lf 927841584031383580) (lf 12953567392) (lf 12953567392)) (node (lf 12986944728738600517712) (lf 819754092120686644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 747674507715854348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3359067) (lf 91270202982438) (lf 1597587)) (node (lf 1384489) (lf 774698304637599760) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 7527136360068471586846) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 1080987064193646688) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 107212048400400) (lf 936846584397103154) (lf 11476787339)) (node (lf 1466419) (lf 711652312329994264) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 105564659515436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662171728) (lf 1062965521677123622) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 82814444134824463330082835) (lf 1144021519011135528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228341803) (lf 86865311154204) (lf 4228341803) (lf 4228341803)) (node (lf 16711884953) (lf 13422362682) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 90169080578056) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 3959660571) (lf 3959660571)) (node (lf 125908377247941) (lf 954868679756480540) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1116991671956865076) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1071933684510556172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 114359947362360) (lf 11074183301)) (node (lf 11342749833) (lf 810727101656629264) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 1144001175227432990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 14161084424) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 107212987154460) (lf 107764890763326) (lf 112711552835717)) (node (lf 3557187605) (lf 105563317338136) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 7600878308063751618604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 134154579509304) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 1335354) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510365) (lf 1008898681950502940) (lf 4362510365) (lf 4362510365)) (node (lf 1728715) (lf 116561655005256) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 129751499767816) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282395) (lf 116561319788628) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 1117009263874179100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1116992771468492854) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 8707529813608332689422) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 16375873652) (lf 13745036271623)) (node (lf 3020251149) (lf 7527172381168909221904) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434569) (lf 810740300225347624) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 14161117196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124972175) (lf 123156241842204) (lf 134155988795496) (lf 113810124972175)) (node (lf 134152566636692) (lf 7527091320773662916632) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777863) (lf 8265060173910305767468) (lf 1777863) (lf 1777863)) (node (lf 136905641320629) (lf 1062977069569114216) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691241495) (lf 1015843) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 14227767324) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 139651802185806) (lf 6241755165) (lf 6241755165)) (node (lf 1148553160883421374) (lf 9002677717688710758412) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454617) (lf 9150269686876188377104) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 6715389548831227346974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 136347764326458) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 87970862792724) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 129752305074196) (lf 1138821)) (node (lf 6641602578041397330052) (lf 711647914283483152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 810734802667208734) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 9372062992111659581512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454313395251101828) (lf 878288798419763216) (lf 8707664936990316838954) (lf 7379454313395251101828)) (node (lf 12953428113) (lf 83566776254488) (lf 12953428113) (lf 12953428113)) (node (lf 114912858284177) (lf 9150503887250951602216) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 122608298491966) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731956873) (lf 954870333990141982) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 8855355973274968883224) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 139650057355316) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 5460875831733246869512) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 131954482479162) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 1144014369366392860) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 7527136372163099492404) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 91268860657676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 801734202898137130) (lf 1409359877)) (node (lf 31338833174537) (lf 774698309066784784) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 900806795214782494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 116007872749580) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 878294296514854936) (lf 127555295051826) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 7084306412609045069848) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 696403) (lf 116559775957036) (lf 696403) (lf 696403)) (node (lf 16175194349) (lf 1071979318270083114) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1008893184392282140) (lf 32439015923739) (lf 32439015923739)) (node (lf 680011) (lf 15033172026) (lf 680011) (lf 680011)) (node (lf 1121531563521933528) (lf 8560054936911655288840) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86871821664394) (lf 954873085252239432) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 918844280247222300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 918834384642457654) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 104463000387596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1310776) (lf 1006706695)) (node (lf 1044928033423917192) (lf 819734305340571664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 109962437656616) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 950350790235832332) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 1597468) (lf 127556503011396) (lf 918828891648401546)) (node (lf 7852204085) (lf 123155503644696) (lf 7852204085) (lf 7852204085)) (node (lf 9003002017000365523092) (lf 819749698503360556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 1071979319612260414) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557138461) (lf 1144006672784883740) (lf 3557138461) (lf 3557138461)) (node (lf 1663131) (lf 13422788680) (lf 1663131) (lf 1663131)) (node (lf 8389566573) (lf 6272532573176966791180) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 1117024657037197340) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 954868679756480570) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 8707610878401625505806) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 93469494558756) (lf 40133852274697)) (node (lf 7315234853) (lf 900799098633388048) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434513) (lf 819747499480105000) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080994218402152620) (lf 1004396184921784334) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927820697673220230) (lf 136350381572124) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680295) (lf 900803493190123544) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 8265096202707324796972) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 15839420524) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175639) (lf 17046986878) (lf 12282175639) (lf 12282175639)) (node (lf 11732696719620923899934) (lf 1015836) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832804045) (lf 14228095060) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 765699906978791436) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079184) (lf 9663905808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262138234951729288) (lf 7600833264370896437278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 918839885421969472) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 1098966279941685268) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 765702107344224292) (lf 1138823)) (node (lf 8412526040113556504708) (lf 7084306408210998558736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 900806791725006878) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 8855446073854818779212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 878301992559493136) (lf 107763548586026) (lf 1006739467)) (node (lf 16174817449) (lf 927825091356753944) (lf 16174817449) (lf 16174817449)) (node (lf 132505178579145) (lf 9150593959243499175976) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341966) (lf 1826976) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9731940489) (lf 86869740642334) (lf 9731940489) (lf 9731940489)) (node (lf 31339638497305) (lf 954846692208443416) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 113261912113206) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 78074452492296) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969714099905612644488) (lf 13087244346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 116553870163996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 8855337974269622157364) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457297) (lf 7674611223571009454092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1044928582776586282) (lf 4630683653)) (node (lf 57728185999397) (lf 109960827043856) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 9371864810638310735902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7181262891) (lf 1004392885984198664) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 878307490654584856) (lf 13153894456) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 756688308603781144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 11543740460) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 950367285460631602) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074117) (lf 94566322036780) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362559517) (lf 1144001175226662940) (lf 4362559517) (lf 4362559517)) (node (lf 1007643) (lf 17046683706) (lf 1007643) (lf 1007643)) (node (lf 136905708339416) (lf 1098953083654176776) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10478164980977407000588) (lf 954875282128011340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912811079) (lf 109959484866588) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 7527136373262611120182) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8707800028486463782924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 1044949473497514064) (lf 11208302727)) (node (lf 94569476931722) (lf 1080943082922786832) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125265038) (lf 136350717116456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722662989) (lf 1004407179904008204) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 43432789811215) (lf 13086703644) (lf 8707908152260916215888) (lf 43432789811215)) (node (lf 7852171285) (lf 139648178307096) (lf 7852171285) (lf 7852171285)) (node (lf 729111) (lf 927836086473277484) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 1044951125180874820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230218758660702340) (lf 13826023502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11658900736126495391788) (lf 1080958476085461020) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6510321749) (lf 131955086458956) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 8707502790911056789516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357598865) (lf 139646433460259) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135164195684672269221896) (lf 139646433460252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 112158508154938) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 1062927584633225230) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 11006312484) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 9150503874056812068880) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 92367298707496) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 1044957718626762766) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187857) (lf 139648916504604) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 1008889885857628184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 9150666019036560490540) (lf 2023623) (lf 2023623)) (node (lf 9150688575524852891828) (lf 16376389748) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282224791) (lf 107214464319540) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 918833285130780700) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 15033401440) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 1044923083876270092) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 864770297587531792) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 9371720695450234617886) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 954868682440998976) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 90169885884436) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1062939682751217700) (lf 1204363)) (node (lf 1035927981128999074) (lf 9150341744470226436112) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947084) (lf 1080950779504181278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 1144026463994871884) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 918841536031588368) (lf 127554758180906) (lf 10403029131)) (node (lf 131952939434128) (lf 83571205439512) (lf 131952939434128) (lf 131952939434128)) (node (lf 132505178579089) (lf 9372062974519473537064) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 1062972118612672548) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940553) (lf 13087604776) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023593) (lf 9372062965723380514840) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 136351656640566) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1062937482117349384) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711117960) (lf 918841539252813888) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115943859833552900) (lf 8321974300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 918833288352202804) (lf 942187) (lf 942187)) (node (lf 3424531) (lf 7674647252368028483596) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 97867272749106) (lf 13221568645)) (node (lf 92919941079177) (lf 131951059927056) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 1080950780309930014) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 950367282642059272) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136196747268) (lf 1008913529116033048) (lf 1071986461069115448) (lf 81000834017453136196747268)) (node (lf 3825639475) (lf 8264916047727113371672) (lf 3825639475) (lf 3825639475)) (node (lf 102762974726248130400632900) (lf 9371756731943835041836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 116011630624824) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389091381) (lf 900812289282998300) (lf 8389091381) (lf 8389091381)) (node (lf 1810635) (lf 12885917760) (lf 1810635) (lf 1810635)) (node (lf 8389615675) (lf 107761266884616) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399822) (lf 1008919579315667022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 1117004865827602460) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 918834387863830582) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 127552744914956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 15570567272) (lf 11208417415)) (node (lf 128654337392778) (lf 7379562399781945344016) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412365) (lf 7379508369780556333096) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 1044957718492545036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 112161125400604) (lf 129756331606096) (lf 87420906365067)) (node (lf 134702322458773) (lf 810731504132325400) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 94566321963052) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 1062965524495695952) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910035) (lf 15033983072) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956091) (lf 12885426204) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 116562057658446) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 6272559594774731063308) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123705863954577) (lf 83572547584016) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035269) (lf 756691607138664478) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 116556554731578) (lf 16443547813) (lf 16443547813)) (node (lf 3211583) (lf 114358739402766) (lf 3211583) (lf 3211583)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 134151425392676) (lf 84122371432581)) (node (lf 130303739125901) (lf 954842294161932304) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 9150449844055423057960) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 950350790772703252) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 1143997876692008984) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1144008871808827436) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 6124949611188743929864) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 1144019871287656606) (lf 100059450884124) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 139654083887216) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 1080943082922541072) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 112160789856286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 7600977402648716738632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375437) (lf 93468420816916) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 8560226080294565445652) (lf 155659)) (node (lf 125906229469349) (lf 86871082516496) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 139648580960286) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 9150593976835685220424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3506559) (lf 127554489745446) (lf 110512261243017)) (node (lf 12953428137) (lf 10200776728) (lf 12953428137) (lf 12953428137)) (node (lf 123709085573325) (lf 900812292772921384) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 1098994317488193556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 864780749256523806) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737953558553) (lf 864774699660869656) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 131953475846196) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 8559919828922833928200) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252196339615170568) (lf 1144021519950659638) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 1008906378532012060) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 819754096549871668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 7010510422517748121612) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 1044926383753330726) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 7379472327789397770256) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 7822284265248361283614) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 1117024657305698416) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 1144021517400522768) (lf 11945836594) (lf 11476885643)) (node (lf 32439284441139) (lf 92369177608216) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855446076609906966672) (lf 109962706092076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138960) (lf 122606955462698) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 94561892663331) (lf 10134659219) (lf 10134659219)) (node (lf 8254906427) (lf 864777994168942620) (lf 8254906427) (lf 8254906427)) (node (lf 761931) (lf 13690830906) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 8707610875103090622472) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959676955) (lf 105564056027200) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 1116998268757737500) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 9372062981116543303732) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 9395699724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 127554087092280) (lf 13221666949)) (node (lf 15637749925) (lf 9150395787665754980368) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 94569274638376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 950340894631034892) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 107213926793244) (lf 114361960628286) (lf 774698310208405636)) (node (lf 7852171315) (lf 109961363914776) (lf 7852171315) (lf 7852171315)) (node (lf 8117540287063797563540) (lf 8264961094718503436332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1728568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 548922) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389140533) (lf 1080956277062172700) (lf 8389140533) (lf 8389140533)) (node (lf 2056403) (lf 123158724870216) (lf 2056403) (lf 2056403)) (node (lf 139654823035114) (lf 134149546344456) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 105014166282391) (lf 1144030866671910996) (lf 105014166282391) (lf 105014166282391)) (node (lf 1646665) (lf 116556554731548) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1144014369366966326) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 81373390077966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 8707610890496253411364) (lf 13745036271621)) (node (lf 7315234859) (lf 7600959357463881646096) (lf 7315234859) (lf 7315234859)) (node (lf 44535523123217) (lf 819747495050919976) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057627309) (lf 14966423564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 130857722298476) (lf 113810124955787)) (node (lf 1499191) (lf 819738703387082776) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 918828890305691692) (lf 2023641) (lf 2023641)) (node (lf 136905641205973) (lf 15570985064) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893331) (lf 1335420) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 15033171996) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369885) (lf 123159530176596) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 81373255860236) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454609) (lf 684626316519211024) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443769540) (lf 774706001218994206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1144050653250650170) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1044923084413141012) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 130851816718356) (lf 1204357)) (node (lf 8412526040113757855906) (lf 9371657637358869921808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928820162629) (lf 819741997492781086) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 1144024264971616328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767399558) (lf 774708755769425936) (lf 1062942977796014122) (lf 7379454317793767399558)) (node (lf 16174817453) (lf 864774695634042904) (lf 16174817453) (lf 16174817453)) (node (lf 132506252353743) (lf 918826691282436136) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374758) (lf 116011631378500) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114908697059465) (lf 1008913529518686238) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542185) (lf 918817895189413912) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 12214288438) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 6272532570977943535624) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929289) (lf 8321974307) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630403) (lf 105557411708956) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 7822284277342989189172) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375377) (lf 6567806579146423091212) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 93469226237994) (lf 4630585349)) (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 9371846796239801221150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 950336496316022792) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 13087473688) (lf 129754318340146) (lf 15944059559947)) (node (lf 133602945179827) (lf 7379454317788934766616) (lf 133602945179827) (lf 133602945179827)) (node (lf 679955) (lf 123156845821996) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 14161362986) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46730922074131) (lf 1116987273641295907) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124557991190806554) (lf 1080950779503951900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 679963) (lf 16107044922) (lf 679963) (lf 679963)) (node (lf 136905708437736) (lf 93467615510536) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946378261) (lf 1008916280780783688) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 954873077803057180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1008906378532044854) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 8707745985290935238668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 936856485370658884) (lf 2617319431)) (node (lf 1400875) (lf 864770297587777552) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 113260972589096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 950357387305697292) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 100066497314844) (lf 129755526299716) (lf 918828891447050372)) (node (lf 31339638464533) (lf 131951596797976) (lf 31339638464533) (lf 31339638464533)) (node (lf 729171) (lf 9371765739143089799212) (lf 729171) (lf 729171)) (node (lf 68727329415253) (lf 14161526846) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810731505810817156) (lf 13423108168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389042221) (lf 11543085084) (lf 8389042221) (lf 8389042221)) (node (lf 2056347) (lf 139651399532616) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 6567680478356856487948) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104910) (lf 131954482577520) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 131949717749788) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 105561438289978) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 7674611224670521081870) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 97867541135396) (lf 40134926016521)) (node (lf 59926403915789) (lf 7600977371862391160848) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 864783491727310888) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 122605076414478) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927828394321764490) (lf 136352529055772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 918817891968040984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 8855446056262632734764) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498644) (lf 15839518828) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 17046683676) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160135106764) (lf 139652204838996) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293443) (lf 87970325921804) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453030032) (lf 810727101253779472) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262142083443769480) (lf 8855211861385427648542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 9371864829330008408128) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 10738630676) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 801730904363253796) (lf 1204359)) (node (lf 10847144904496058220550) (lf 7379454313390888255504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 918821190502924318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 1008918475039309900) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 114360618450986) (lf 2885787659)) (node (lf 16174817425) (lf 954846689523630104) (lf 16174817425) (lf 16174817425)) (node (lf 114912724066449) (lf 1008898683830009896) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 1004396186398179364) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805715085) (lf 107212987924510) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119913) (lf 1008889887736987672) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 116560447045686) (lf 16711885013) (lf 16711885013)) (node (lf 17114783927) (lf 81372987424776) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490711134356) (lf 900825489529700416) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734143692805) (lf 123151745237020) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714698912) (lf 9150485879449511854132) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522833) (lf 8560054939110678544396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1062942981286101034) (lf 9463472261)) (node (lf 57727112224777) (lf 112159850332176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 927828392979054622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261412394) (lf 1004396184519131144) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42334217707533) (lf 900827138058944536) (lf 1062963868517138488) (lf 42334217707533)) (node (lf 1089970077883973778) (lf 94568200896536) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 139649520484396) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 1062965522482430002) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801155093) (lf 107213927448620) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389140539) (lf 11274616860) (lf 8389140539) (lf 8389140539)) (node (lf 104576584825608356753915930) (lf 109964048269376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905574121688) (lf 9127264264) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 1144024264971190300) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 864791192335286326) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8781587004781436207116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 1062963872007028816) (lf 13355786375)) (node (lf 128654404575394) (lf 1116971880478621712) (lf 128654404575394) (lf 128654404575394)) (node (lf 8781650092016033906830) (lf 11275305000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 950367282910494732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 105564055535644) (lf 127557308317776) (lf 43432789794823)) (node (lf 99517816152213) (lf 810731499703140376) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 1008900880973905964) (lf 680007) (lf 680007)) (node (lf 66528306045013) (lf 1062965523690389572) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658900732827557789724) (lf 12080021532) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6510321741) (lf 136353133035596) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 8781289767206029213708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677910169) (lf 139646433460291) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877768) (lf 92369580261406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1080977167783411770) (lf 15906676933) (lf 15906676933)) (node (lf 3178813) (lf 9529917454) (lf 3178813) (lf 3178813)))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 8781695104366632828964) (lf 84122371432583)) (node (lf 15906218155) (lf 918813497142902800) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395921) (lf 1144006672785031208) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 1062972117136277518) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 139651063988252) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 1080947480969297944) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 1080958476891324460) (lf 1630359) (lf 1630359)) (node (lf 1103514964915290292) (lf 5239505895649074839560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 100066497347638) (lf 12282159239) (lf 12282159239)) (node (lf 105565935550622) (lf 1116991671687872540) (lf 105565935550622) (lf 105565935550622)) (node (lf 778271) (lf 139653010145376) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 1062937482385784844) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 900799095143366672) (lf 1351843) (lf 1351843)) (node (lf 7181279307) (lf 100066161770526) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 9371900858127027437632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 6272640663966070390804) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1098968479770247204) (lf 1335435)) (node (lf 1035920284480454790) (lf 756683910557270032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114897932) (lf 1116979577060016158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 1144027563506499662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 9003074050948594499626) (lf 11476770955)) (node (lf 131954281644176) (lf 1143997876691763224) (lf 131954281644176) (lf 131954281644176)) (node (lf 132506252353737) (lf 1144006672785571880) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1071979317867429924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071633) (lf 878301994170105896) (lf 14027071633) (lf 14027071633)) (node (lf 66524816023577) (lf 1143997876692549656) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 12214829110) (lf 15101272217) (lf 15101272217)) (node (lf 66528440393785) (lf 1071944681372106760) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080612379) (lf 927847087293972544) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 139646432919580) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 9150512901047276126260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 882782497342423052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 1062947379332612146) (lf 10000375941)) (node (lf 11342766217) (lf 136349106503696) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 9372026940224896368670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 1080971123154092056) (lf 15838576696) (lf 112709673787531)) (node (lf 31339638579221) (lf 774702707113295896) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 819749694074175532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 127557509644344) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 12215148598) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959791645) (lf 918826688060915740) (lf 3959791645) (lf 3959791645)) (node (lf 2056413) (lf 139650862661696) (lf 2056413) (lf 2056413)) (node (lf 8523833403) (lf 114358336749576) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777367054) (lf 1008922877850550356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 112158508154908) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1008906380411404342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8781713105571002810380) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 1071986464424575084) (lf 13356032135)) (node (lf 1417261) (lf 9150449830861283524624) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 8264952085320225423400) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 1062965519932293132) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113809185431691) (lf 112163272884252) (lf 134154378182736) (lf 113809185431691)) (node (lf 99517749035156) (lf 9371756720948718764056) (lf 99517749035156) (lf 99517749035156)) (node (lf 974871) (lf 1144008871808286764) (lf 974871) (lf 974871)) (node (lf 112434676557187077582389300) (lf 1062972121565462608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2080579607) (lf 16107724912) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 13422362652) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 131955220676686) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 6567707499954620760076) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123708011454623) (lf 684626312090026000) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 9371702681051725103134) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1144037459110920250) (lf 15369543845) (lf 15369543845)) (node (lf 3244351) (lf 130851414065166) (lf 3244351) (lf 3244351)))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 93469628776486) (lf 92919001325701)) (node (lf 11611185293) (lf 1116971880747565072) (lf 11611185293) (lf 11611185293)) (node (lf 62127843385361) (lf 9371810772940340330536) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 950357387842568212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1224988445433233416) (lf 819744752982736926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 7379562404179991855128) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 100067638165556) (lf 6510288981) (lf 6510288981)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 918841538581725238) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650796011678) (lf 864791188308672540) (lf 139650796011678) (lf 139650796011678)) (node (lf 1826975) (lf 16644014200) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 738667308461096972) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1116971880478375952) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 113260301500446) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 8855355999663247949896) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 97866467393556) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p26002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215291ac4e909f21cc2919c16323a148c62be870b0ec147ee28291faa45f05a42bf81d50396066c0cb80dd02824842264c4b1099148b639f922b86ca43f62ba90fc85eb144417a52138a22159c25681330da613049098726a43312b40999218a45313dc27a82f6a44f02d40da522587fe15428f9c5710ab21cec8f952238abe205217ac18522ea1c9a179c2f309f20bd240ac73b0dfa12b428186d3102948868f58724a1fb43f40dd521f82da487628c8196a43712b490cc6d30981485e22580eea42b020c88e51f18af247c240ac4c1102a206c43b883710ce220443d87250ea61a6c3a75213a232219a908c07d00ee009a907c8670e4d48368d58864903f21fc40f84e0a4171c4438a85bea41314d48d352078af2127c28d8590a40b0b0c80c5203910a203642b880ca4031b4c8cb51ff8cae02d420e51fd80da06228fdc133030947e605a8f78833b15dc1b3819ca1f31c0418190f8a3ef14242ad8586a3eb15c4380873f06c647ce3aa91ad0b0d47c625185968993052c26451ef8a1a17fc39445838a0e11ec2c151ed8bd6189a8f5c4db07ad47a63878730a3cf1cec8d351e58ad612642c851e389ba060a8f0c06d0305477e2e9820e833b1cec0ce90f0a3bb141c23e8584a3b7156c8d251d98282009a8b3c4b122cd475e8d2815f107206ec3e0c7e30f8147562b5849b0b25474e169906e8fa321ac3e851d18ab6142c8d28185239f20c48e6c86b0f4d472e32b90e8a3931b748cb419d833a469a8d9c57d06e607342a787608f6f46cc3db51c78e8a1d0c2df51c5803a033a8e1c4b10ada13228e0c4b1099113161cf84c4a37f173433651bd896213123d2c83710690ac609582b081231ec43d2408f811e002c048518f8c26463a39bc5e50b9a1cda8ddc5f90e6946e637286e90b7d46de39a85cf0ded1a0634086850b7d46d62928196a32715d48c951b390fe20b28c9c587105a21fc3db887d232546c6292918ca34715e48d141ab835603740e551978a0a12b48cb51af8a42186c39a5199a33220528d6c82d235721fc43e51a981ee06d28d3c5750e0e0d9c3aa51a58a16161a8d1c5170ad216528d0c3bb07dd21d643b8874a33f0f648cec8150feb21dc3fa481790d6205a8cdc4ad09fe130488d90f2a33321dc4405197898206148cac81510ee1e928c9c1bb09be1d528c8c5e50ebd463e385857d0c1616fc3a286810ebd46360b681968f7f20dc3df47b190ee1ec28c5c835106e21b28c4c16d0e2e0bda33ac5790ce9461e38591858dd6460e28b8730a30306ac0e6517f8ada0e7c26347c380e61f0c4388776a2fb17d42f984faa2f7191434751798e2e1d828bbc5b70b56015410f517590da1eae41b87aaa2e71734312427d8212031a12dc63f013e09f412d40d1814e1542066c0cd001a03428b8c52109f545be31f8256a2db13e40cc516983fa45a28b5c5eb048237f2897c4e509ce44ba8b4c12b05b620fa8b3c5690991459638791638a4218843995161814a09621cec387082a0e723f6c82b0fd9457e01f814ea2bb178c304515b8c62197a13ac27504b50efe1df8026a2b30e1c25d839aa2af173c31347378d56189a397c72f09ce1cda8aac6390cd9454e2d9868e8ed31da400447cf8bb219b23d6c8710f9d1dd63ba87aca2a3152c21943af871a0eba8a7c5e50c4d217e2f28624909f213c42f4dfd80b2087a426c1f71bf91dce3b9884ca29b21c43e1514b83ee01242ef8212a29318ec31e8550a28f07dc2ee86c1042a003c15a513d847607dc8a382110b42168c89e51478016003410f85ab04b1451631f82588faf0fc43eb5143994a450614a8c46a27f0e3402485df07551f2e1c680490bbe0eb21f8c8710f9500160fa822f05d20fc400282aca27b087c00a8258886f13a417d4431886e14f4218478390561e0a89dc7810fd3218c3f4483f8d820ada324c1f70092177c10840a98c9202a412d476d8eda20fc2cf4e118c8a09626fec2b10566003c2d282148ceb15a428985928ce319c42d1867494f31e3c537c87f0f6d03c62f2862281df03bc00a80f094cf299c7088a6f08e2116c53c4a679bfa29bc534845f14cd37f66fe8dff08c2380a6fec47908da37f253dca4714f61b7453f4e1188fe11cc2338e10a27344c41e790d2a26744cc872513788e217fc86a5135948e2b6c0368d9694df29bc539846514c944ce874869b21d544c679b87231e8d44be2bc858f0ebe152c22747f990ae1fe2316c5790a3612842c9462b8c5a1684315512d8af212c428984faa25715e428e8594a25315e424383ff08a1449e3228690a24b0ae42d9825ca247191c12c46c389f6154436185bf0e8a1c6a890c1ab004d0fc62f1821887d70fc427283ea8c87190c3208550a23f148c0cc511d8a46066a88dc82f223321dc40a51178ac212fc88ac1b52227205c43587b2a223156c0da8585221f1ec443b882e88330fd420c51098a3615e424591090a7a1642886c14b0331442e2bd83bb07fe12142285109877615e424584508d2b15e4249856b0b211a4e34a85ab0d25441e0c491058f6e21fc3d151038e2e0dea880c525033543fe2bb81a70e7e06f487ec755033b1efc41b8886832706742748192a1f7173c31150f9854e0bba87bc08707d943d6288830d0e4d43ce2b884ff0aaa161a878c165037543be2b884810a16162a876c50b0b05028604e80a10aa1) (q (ReplayFast.packedGroup 6 0x4af62aa86d321e6446c25e52bb8ab6161c0cf92b9905a4ade53781b8a56b46b42c352b3a23220bc2c352b1872a12fc20b88039006206241ac55d072a20d425f52af8252072a956c6fd25571cec3aa52a98cae1a928fac5210c4247d41f646f987fe113a379c6f90b4a1bca907c5050da6157c26091972232137c90752a78a661102952c81f10254a8e3218690a543133494fd13f05c945be2b2813323f60e548b7476f8ede208294ec7170ec14a6e34d843ea4a347343ff851124a247ea94cc5110266486494bd19503054a4e91483e8a5074a4c39252778ffe49dc94183930d92133294ac0490bbe0852949c4db07a54a0e2ff872aa4ef1f8c3ff85ff07a6136c394525987ea10fa8fbc55b251947d627a8732a3bb46f48e0814d0755474639983930bf20f4a8cdc0470755445e88b80baa2df465425f51258cfe10fa88bc76b0f0144463878732a1db0c24876510d8d921d3a87fc039007a131a43fc17700ae13ea43bc3a5237921ce2b4859090e305c4013486b88be195c20b843f100e1ff2434c5732505218e28c927690bb149443648578ae24742424c4ad222d211e2b891109083069c92c483d8aaa466a41dc50923e920de0fe912490570d9487f48298ae24772413c57123ed162e0fd916e84eb07ec13a439d8b920e72156c519221906f62bb81bc855715c42c541f583ea0ab2154c1f50555085e0fa82a883e307c410b425183e60942129c1f304a50e661c3839887370e1c1cd44418ae61102260c4ad098112f625684bc8b1315c42c447558aea1d520e0c577038106e62bb81b8837f15dc0df47578aea1d5a3a9c5750ea51d662ba8758888f15cc22344458ae6111221fc573087d110e2b984428f3720dc3cd476b90c61daa3d0c8630f411fee43987fa904b21cc42e47e790e61f9a3ecc8730fb118de42b86369007215c401479590ae1e52270c86b09c1049643581248fff21ac434479d90ee1e723b8c8770ee11fc643b87fe8fc321fc3f8479990fe1e623eac87f0fa90ff63f083fc90471f8442347ef8fc21fba1dcc82b07711e2e415878a8ef720ac3bd459f90e2167a3b4c8710ed11f6e43887da8f0f21c43c34637909218da2cfc83b0b3d2086420859e8ff720f42cf4537905214da3f8c8250a6d1e76413853689c32084270479b904613821fec7fb07f90ee63f883b8824b1e7409247998f3204923b8c79b024900263b880088ed71dac004522b8e7e069c91552918bc608660f882188b0715c42c1528f82ca06ee2bb81baa51b142c2c2c5710b09131628a856d09894a2e0b481cca1eb1c0487a51918afa46428eac57923a9496e292925aa30315fc8c051f183ce47c2158c1fd056145860fd91609bfb07e46fe483f83fa20fa8a3c2d9228d448e0fd9122842b07dc10a421383ee084a1d6c38d07591b1e25a86c6841f07dc107421183ee0842106c1f7041908860fc8220844707e4111425583f609522cbc5790b2d16562bc85948b2715e42c945918af2164210fc1f9043d08760fc821c843707e410d44cd89621332263c4b1098d132e25884ca87530e341d443ab871a0eaa228c57b08a116662bc8598878b0e3c1e2425d83f6097212bc1fb04ad09660fd825888a715ec229444f8af6113a22ac57b08a9115e2bd84568ecf15f43b3475f8afa1d7a3b1c57d0ec50ade0fe82b6857307f415c42b583fa0ad2159c1fd05654a260b6910083a315fc0e841cb8afe072a0e6c57f0399073e2bf81ce8ec315f43b047658afa1d92939c51b24e5096e0fd825aa2d707e48b540a983f602a289ec27322791a5628d869483a715fc0e952878cae42fa942c3bd09f54a0e0dc853308814a06338865720c143b60b1850b0ae206248e790eca4ff0ffc219527d8a42186c396527ba41a1c9a8c8c715232149e62bd83bb09f549de0cb819b028648420d5c57f035549d61848163232d49ce2bc856b0926164a919c5790a42127c2cc51e58ae20c249194853833e06723fbc8530fed201641b8804a3b7206c43d51a58af247923fac3b308320f543fa87fea33b05b40cc486d8e161cc439a86e5231d20d68ce83d28f4f15c48d28835106220dc435886d0f4e498a070c57123b5037606e80e1004d486628885672431498e288832100e2181493145878ae2161a938c4f707dd49be18587010e4d49b60c491750e5149ae0ec8196a4d30ffc2b584870859487e0a5921ea4cf15dc0af81baa4cb118c92751df83ee477a3f1c86b0fed1ed63f187b4944f01c45135263a4a20622432c72910ca21f643f857510fa1d52930d18b0e51497e39f857506c61c1c3aa525d8ab61cfc0d283652327464c26a84d321f9496e3878734a4b3142439f83652325495e18592558e021ca28bcc57f06ea45e225fc4ad097d494e2bc85950b22128c0f4525189be1ca23c9c7f710d61e4a927c3b307ad489e2b2922690a721ac429524d8a4a1cc2925c1f705c149263858730a47b0b8491e82e28edf0024415876ea48f156c0cf91d78aee475a708c1fb1c2149160af8184a48701ac0c44cc3944602d466150f18aee0d9c878524184723c9291fc4ad025a130291ec0450421065627b8194903720dc40d47978fc61e5a403c87f100d48ee01c8088a28b15e40ec851f0b29062e0fd91448303062c26a8180a47312b4281813b0db2158426044c5896213128bfc4b122fd48de353885590ae) (ReplayFast.packedGroup 6 0x19e4995432f94460c345154251997a0c0466741a3944a4e0c668916523c504962e6872e80cb2aec5a781250fba32b46528065272e15842568ca50ae243cc416882f106220cc8d591190ffe1f8c8e6885503462afc499893519f62fcc09981db06de05d426084bf145a1b3436b848125b633740d28847016202d405783990fca1fb41f887db04a24e6c37e873f0ea61f84319867d1041094642582e70ea21c5c17b82a504a21ce43a087671042197c33b85fb0d4109463ea87e106da0cbc31a825083471f640d0d1192745019e1a18cda80cb019455e8cf3198e33c409993a080cb43cc41891cd00ca4e7455f40658fb243cc41988551062473441791190fe220b42b88561095a04cc90c84c1097e2fc4497893119961b3c36d81db02c628ac0c1848100ce01b403281a1108e02d43a6874907321a9435487e10fca18cc2f0859e834314cc0d081a300121fbc8ff83988fbb32b455b812515762d3c98b8caf194a4e540ed8cb5194a0384417939502ea15840999119098212fc2e583870d9220e43cb8831239a20b48d5870f05ce0d0c3678927144a12049bf939b0e7645943ee8182a2cb01ac0368c4722ca33429bfd24926fe14846685317824a2aec5a78caf0266158465280e1105e20c488c91cd09821b249d39399199a28b40b191e510ae060c623806d262e33829ccc56102660384417911909821b2441891cd068628949cc816323ca215c0c18c4700da4c5c66847dd89be47cc3a9867d0cf21fec3ee8368a753311c98b8cc0a74f076c9cacbf306862f9a092cabb169e06dc0f59395195a03d409293a5957e1f661a18ab8824b32bc0af81330ac212b40cf8577248e038442b882d105e20c453787b1223247340dc81b5098212fc0c18095059a0e1c017804d274624cc67d83210e3e207c1e480730eee1de43b487d9024a0c8c1aa53a38686486466d47cf8c7e1f3a9d0c30d241d4e76666930f19f54e566568b4f036e07ac55d8ab7194a4e549ce93970ac24e7c67e919319b94e7e1a18ca2a73b4e5c38783710ec2152c39c853f033e15dc65a81330ac212b4070882d105e1f843d89119036a0d0c25f80ad07261034669811f085d4e6e67e834319bd4e569ca9399999a0d0c65f5395a72a4e5e6798cd78686335a9cad37d14de20b407053938602465a9c8c53d0b214e3e36086f4a4870c84921538d90e620b29c5c6b70e5d0ebe01e83aea7131774377538790721e5c08153858aaa16129c1ccd108fa335a9c0c7b721e5186630c872ea36f1c5c9bd91b724914dfe03683730ec2153c0e980d302054df698d8ca2a6f71c3c92483710e6a1d843b286e926f317948e352db89024b6a9bbc06d0bfe45d29bac7610eca492439a87450e8617942e785bea6e7060c0368ce0a6e3471c3af536f86c2069c4168a6f251d464e0d383650e7e464a9b6c04104294dae31c85bea6d320843f68398a6cf1cec37e874f0e4a1a6c3a9472b86421804395531981aa4c6422153658c421cd29b1c0d503714c5e031817f262e47d29b0c371238e1d82984c1a726112d4e32b8b5299db0844005821e95774d8455d850b19d94d8628284ff15794d7e03590eca6bb01ac2ac90eca6b71a2c34485bea6b3067c8785357833e06ea401c4bd1006107a9aac55d0832200c25e4805900a221a98ed31d03714d4e30f849f07dd21be3e0886ea21f443c2c3535182d602329a7c09b018d0c0e1818726a69b05b40cd534b8776113a9a4c53108394d1e3ff87e325054d163d28588a6870fd43f046c78e121b1a9a0c52526764cfe27c8196a67b0ecc92c533b8a4a187439a40e381c6009a99cc61d0e5d4ace95984c08edf0eb42eb843280b3016411143f98c0a495a1fbc3f907ee1dba99bc4f90e694886037860524414cd63858734a66702040c953318e161d7a997c08103354cb638392aaa6570ff400453298c3216fa964c7e30ffe4b22993c52503314c962ef83aea64713e40cd5321901a20ca98fc16903354c7626e8440a6370d840d3928ea63314cc0dc5317872612fa98ac3930d9246f2989c7b103694c4603180fea5b701b496d530f82c60c348fd530d86ea07328cfc3950aba467c25f482b81aa20aa985c6770ea54c261b29266a3b7476c3a7479b8aea058c383879b110e1d4a983c43f24061d4a982c15f01aa060c981d1cd10154c0627c81cca5c30ecc06a92e110154a5e94b84c0a5c31f8c1eb51e387b20f5c25d91e287ab143c36484cd07260f6497083d4a5ff152c21a52fd8e2e0dd43b352fb8e764bbe37e92ee90d3057c06a8868a5f319c497bc0cd25eb195c05a8fc0a5e720343de523f8d9248fa978c319030a137c39352ef8cfe1d4a976c4f50e694bae01e803708614ba6216804307594b9e01f80c6a5cb14c43a952098f4621ce53791ab241243c2341c51310e510162028683089d4b4637e8752a2eb4b448ba9254a5c70e4c1f352c38b5a1bba405c7bb101621a28d3c3672586469a970c4dd0e46062296fc4dd07a94b7601b80cb002a022a96dc50b0bfe0f641eb84dd09b6060c25d8724a5b31cfc96bc6fd0ea949561869254a5ab0eec22852d3880610ba968c163061a0622967c6fd23e54b361d98440a59700f41d452c98da64b1e2ff9220a58b14742cc487182ee21c2961c8870f7e06fa95bd2b710254b0628e8590a22b159c099911524314afe0af819f0371))) (q (q (ReplayFast.packedGroup 6 0x33a62d186908c6b0594380850906ce18d4673d38d0b0d338e23191f699770d6492342f58a2a13148bf86c9025a0bd265cccbb0cb2195c65c4cbb9b3a196c65d452d8f7a20343dd857701aa0ecc270852d088133863dc80b50aca4c4a66ec5130ad2165266bc51126ed333e2b18cce8a6314c421f4ccf8e76195c28985690cea11641fa92fb11021fc443a8417262a1d3a402c3f50cfe1074402875285eb1c0417a4ccd8a2615a48de91c1008e053a0e7c727241a1d4a0b9c51522fd05be01f8043098d03760b780dd02de07440e781732241332e9058764999311a447c4cc78e7e23e2662c54b0859330e27484f707d933069c0928e997b02141f44ae995fa0d845744caf8e0e47ca0b7c1a902de07325fac6dd10792fce2aa92b2801302c40044bf18c0e01cc3bd8844944f00dc06447d3944e1f4c98d4bef88e20fd41d9912497db11c41fa929b25612aee2b58aba97d70e5405a935497d3058c0af8b2297cb1c0437e8b8c97c72f8c2ca84e709d246ca5f1c5410a7e0dcc9808b1586e61d821d7c56b075d2afe28d84a10b312af60998fee9577126c2cb4a2d8a36127c2cc4a2782ca289a514c3b325491f4e3df87d2900715741ca8802944f0d8487c43e387660f8a511c7010dfa371a502c045126b177410a493392662fdc1b28d0e92670d8c1b38bf88bd33474698836118050f8e036930487b70f8c1ed84fa8bcf17a42f384fa925f155427f892e8b3f167c16391d28b3f167c83e49318aaa120447c492f8e0e23e643e8584902b3bbc3a68ef48fab0e5425f47a98db229223cdc73b24f61d523a0d18b0b091ce628887ff239a1ca426f81848cfb003412c4679891e165a31ac52b0a5243f22cfc2c321610bd60b182f4875f12642cb432f8db21b5458a4251890216220d0c16d223901960328cac80cf0ebc1f34065956e32940d081df03ce2d3c03280670cf102be37e815f033e48b2033cca50266019c0578251065e2fcc5f88739241d0cbe65281330ac2057c19787af232e1ce4515432f99661b4c65a42518a0a04cc28e87b50e1e469436491af0e6a17e430e8c4704a228145f58be900d611cc8cf42518a0a04cc2b0815f0f5e289c94b40af8aea14140998561095a094428e80af0d921304409832f17ca28140b1870724ea4a5c40f8c4700c601b41d8935317d10cbe09985610a0a13044098a6f0f5e4d6451142518266158412887d517e10946099856102be09443d7832f232d094612886d30f3509460cf8ccb033a33ea057c51d234a03340578be5140a2fac05a872f0c3a186c623808f061201ac781406784a2167c65987b50d9218d45fa88f911f6019a31ac7af0f51167e9ca867d0e81094631a8cb30a3a094449786c90b3e2fd447c88fb10d9167e3d7874084a304cc2b0825117e62f9440a8be284a304cc2b0815f0b3e094467e4635826618d23eacbf30faa2f92497c5050a3a1cbc8d292490c3a186c6748bf5199e311c671815f061245ba33cc1e71452077c5f78cf70f5e1b240cf867919ea14743da92491992067467c49278e1e46ba43ec87d1059223e88d92388fbb1edc9c24159864201ac0c0415382b2003c0a94739864245020d0cb4f00ca32940d08ab68bc31b4c39341a18bc2068465a41a38a42186c1f341a18342335c55d87dd0e1e46bc099856121e61ce44178831272a44643f191cd03b60d0c26086c90e5e17e40d147dd8fba32ba40ac1630dba4e4a3eec1330ac243cc39c882f10624e9c88c87e3239a1304364872f0bf2187430d8c4723ca288c660847d00d6478a0d0ccd7034243ca3eac163061a4802128c251239232f239cc1b7052e07aa2f0ccf7068633620d0c1a1105d01966568065156d019e38b83710ec21d0c28e91b680cb32945a780650bc2077c0f38739272a15d40998561033e057c03388150dfa48b466e40678bc2079c3a087af0d92019c3dac51d23d11ebe0af819f0a0a04cc2b092970982204c40e8a6f0f6a46a40dc47398e724e523d4c7d514551ce6652815f033e15dc28281330fba1d0433c8cfd0e2e0dc43b087650a7e1ce433b87af19c211fc03685ff030648dc3d447af8ac212b428d86950b22339c24580b519d606d41fa87e10f5d1f7603387d582be067c28281330ac2147438787310e6a1b242e792970982204c40e8a6f0f6a499c0dc939b036a0d6407b87610eca223c44893788f67140495845e18bc24e922cfc505026615842cf4741945a0d0c51245e18266077c0f385e10c6b18d433e87408f373334987910526b11d065f993a117c919f665a867982be067c88a9219253203dc95b46358e3a28b4197920e8bc3077c0f385e10c6a33ec5f88853199518d628284ad0a3a02bc5f98be50e7618d42b586950b222fa42438bed0cfe0ecc3cd4635940a2fcc34c8671019a4bd45f540af8a3a14140998561033e057c31a80af036a1ebc3d98a6f239a205c878818503061304035806d0d924ea2057c19f0c6a057c05a80af033a4d6467387bb0d2a47349b940af998615ac34a859119821164243806d015e331231aca2d033a288a2f0d39b0bc2019e0338cfa8bc3147428281330ac2077c2cfc59f09821b24924459f902629bc2cf834317e64c6c666459f97ce4df465f40af87664c12004c0b5015e0e643f7800886db01040634099870e46ac2b084ad034a1cfc0da87e10ea600cc04c840d0cfe) (ReplayFast.packedGroup 6 0x5a48da47dd8fba06ea71bc17505f519be13b866e9c6b14949244e33842a0a1c1094275813e09d23fbc7f70d51329606f840708a12fb6958866b0c761d7a41ac3b30aca143c1ca8133097e20d4409880717d931be2af91db0981301e23c92a897f715a426344c389860eb2308c61126512f6e2f286410b7d205628e870b26e913ce32c86a489e303848d6925e8213002c00a80ca81e70d740848c6f06b22fec5ed932b180e03cc2788295052608ec279881504c239aa40ac325264113ce2bd857d0d2615fc7368ead06be4c849a9867f06ca2ffa278c35d18de04241ac8bdb2656301c07981f909e213cc17b82af17f64ddc40a8e33194a3a9c74b82331d5608d471b8ea922ee3b02652d3771c7e3294130832504ca4c8408a8e4a994b38d4130857b0afa3a7c13383251d3a34d469486b70cfe34ba40acc6f02120d649bb835d2656301c27884f305ee2fec67682d91ca608442ec88151949394e020803b1caa3974733823904ca394a733c2651c6139761328e5c9cab38dc75482391d4d03ce2bd857f270603bc149937701e637f48b585a1042238d2079c57b0afe002c00680f292cf259c4b585be9c7f4dcc7584ced8bd608ec2e98cec82130d742c5810886b7091c10841099dde04246378bfb06b60d74138826d194a20541a08ea10bba399c73c80411f564c82084cc6f17f60d6c1ae857b0afe02948b080ef01e604242d182930016084471d4ca58afa15fc6028d8306ca34ca637ce3f1da12fee1ae857d0afe2f8465b836519450d6e71f8c6f06b62fec7464c6f86ba0d6c6528e3f18de045c5ed82571caa18fc1388ecaa73b095412b800d273939861c1837a9c7738ec725826d1cc104262bd857f02113aae130826d1d554e8632585be9d633ac41338eee935f01044d7539d8b4608429cdc09f04a94e662e99397808208429bfc11101dd4df62f5821c9d8317ac2e68bde86b70d6c1c0937e8493174c1248e998076084271dc26b26f938d671a8e3b1d310d6e1ad8ed09c7738ec11b8ec0a72b16ac337537d84e23a729acc3f50e7610fa734c0d51cd14d5602a8220a4db057c9364e959b0635ec73ac67f1ac539be2f8821c9c6708947378e6b046a08cc73a8e711c6534fe33f8b62980f13c427982fa97b70d6c5fd435d86ba2f6c2bf857b26b12f6e1ae8bdb044a301c1508e7902223a52603c57b0afe0a349aa435f8af615fc51e8c0101aa357a1aece3f1da215ec2be857f06b62fec146828f26424d4c349836517fe34fc600435b8afa15fc1ad8d3506be2fe21adc57d0afe0d6c1ae8c06a65715f42bf932b180e4df4690539396422dbc764d19316b53a6e1a18d2c9c7f3b249bf4e359c6a08e41198e9a9c6b38fc11a8e34a60b00e40464ef180aa087a766c05504353b261c18e949ce30154627c5eb043d2f6e5ed828726092f6e9bf8ec917b639c46278e8c9d930a246378e949ce331bc7464d3f8cfe3bc263fc6bf0dbd313e2bd857d05120a4408f811117b61a4c7668ec91ce210ec6274c6f8af215fc0f64bdf843e006c2df4bdb8afa15fc637857d0afe2f7c5ed836518fd2f7e2be857f06b60d745ef4bfb8afa15fc6918bfb06ca34fa9c6c23f00aa4e162f8821ea70715ec2bf810d01dd4e060278218a6ff15f42bf837aa6fb0d8469a53778afa15fc63bcc4b18b20d945eb4c6f98de2f641af8c76a6e715ec2be86ad0d254d66148935581de39e2084c10901dd4c169828c4aa6a715ec2be857f180e359406a8a42a65715fc49953218af615fc5fc8d2901aa28c2331c6630b7d4c5e0cf855b03694c5627f938490fb1cec43e8588a627208c3e453058afa15e42bf8c5917ae314492e8b36a60317c46fe52f58a3e165296dc5250e694ade31f827722c1475608e8598936f147c0f191d4936b26dc4da8026a567147c0f28196a56318e433542cf9fde4084167904c87c30e5423890c8807b0f842e8803d0759444e2609113244d200e2808802a54b17342ea872c814704a40518026a537141c155529982ea0dbc0ed81d0a51f14342ff9346887f11a433f927b0ea6134c26d8585264210fa93dc885110e20343d2843f09a2161291bc50708f623e2916c03d0ba20f841d5520f91d617fc46d41cf8dfa073a905c85510654806008801f018d2ec65d88601167931865a385ff1679317663085ff18b947fe51e80b51aa947de8db8384a3a74724836826b1f35472613282611f0541ae1728f9982560ae27c0cf8104ca09ac8354f819f3209847c051b787020a340f08064a35309c4132908ca32f042408c8450a2ff003400e8150a2cb002c00b81509f570a4c1084cd3a13a098483c4b51944a2d4405a8cd29f233e4484982651f553e4613382711f2126f60c88088935f1764108498b939226bc23289bc930326044c5931b121945063cb8838a24b075c0e647dd89fe1f72890c0b50209446e18590b0a22b121c2c851058bba083a7b6d105017202cc5294f699eda09847b4510593e602dc5c950fd80820832505d0f906c22cc40598a0aa1f32e6c0598a56a1e33de4830826920751d063a0872880ff191412b407980fe01e401350b18a12180493085869deb09141064dc78bb2083a67ec03f02ad01662f8805899f714242c34cf98a4e161267bc7630eca1c548e34cf58aae161206ec37301b933ce2ab84750b0933c60228049098d33ae2d785b50d21)) (q (ReplayFast.packedGroup 6 0x482c353541995860cd454354178c021a9a3b3d35b0ecd504e0319412a82b06cc7bc41a181060682a09c12d032550461a18dcaa81f0cf45c7540d807e0542407c80f0f8206e22ebc5d70cd95026a04933da67a34f2a04d33d2812502e1a18d22a8134cf45ae540786c2475aa02c5ab0cd946663ff87249bff4ab48cc8dfea80716dc336510782be441c0dc540188b21a9a8ebc55923ad178628185e0a7ff1b4c23043f98a1a0fe29fecd591a9a02d41ca8848a7f72f1c5da8395177d40266e990091ba929f653e8a6d072a29da3b7c76f085d4fde24d8674a67b4cf4652c33527ed12262448ca4a7f3358c06a8a40a7ef05bc699533d82de2db253cca790379127624e843082df0d2c0b7474b8e961e721d2c6ed074a133287fc34315851ce60968738a0bb419482e872320991a1e2b584990b2505be19b8b5a80970e8c87f816f19e2012a33cc6790d0e123c29e853f089e13d43af528588b64cf290dc509250937fe2af921a99174fdc6ff860519154fde30085ff19014af62b58487257a1be29fac4870b254fce1d29160a50b15642c343478ad64bd21a2c34506632d5c1a58330868b0d1c198cd0b06620d145ce446188e21182941c395250511862ae83950bfe1182941c5030aba12f238cc7192509118628684609597021c88f481981aa2b2a3fcc51b09161642230c4bd103244643fc8867250510662308418a7e317fc3b851678a26459a1dfc38f077d4fbe3c78102a25f1e3c080406789160eec28d8067212540261ca8ddc94f329e408046798d0e123c33c912f0b2115de2bb9008a7db1c5c3af500987ea035423090090372135c3ce87b8a7d7173431153e985ca17549944085810a0fba9f3c071031141ce1689072a78f16849e353e58b5e16e438d8c609d6316e42da83911d614f8e2d385af0c454f862d485b10c494f7e778819aa7bb09149de53db8aee069c39e92a0a7b3014c074532580924c92579c39515e54f5e9d38880a7ab168c2d58624a7a70114109508d80d642329e8c04501c54f3e10182e4a0d741ac17053cd8b4616943a353cb82560ada6efc21b043a01748be441f843e017417b441b8836149c20f4dc1a3564b5a1b3c36706ca0d846e043679bbe0d9c6d7486fa1ea21bc98d50a7858a429a8bac06b0c0245d29e4c6990c02317290dc50324354f1e2d5866aa78b035422053c386ca0d9c52553c180a602228bbc73b22ed4a761b8929ca7774eec82453bf8b4616cc37753bd8bba09fc9cb53bb9fd205fc78e417185e60bec0b882b6a76f4edc9d953b98e2e1d928bbd17725594d263609348a76f16942d9866aa5e30cf463846d58daa4bc2071c5d90429037e06f80e2a76b177410953b38baa1bba152c30d0e021ffc3e890f505de1b2415282e28f771eec8e69242a7631bf4854443789ce10da847d08f21314ebe1b292d8a75b0dc41c25097a12e099c86e52f18a12161c41887ff239a4bc2181c70106054eae1ca90caa54321d488c85630a061b4c25e92a1274d4d262ee86f0a4db49b48e052a188161d3a936c5152541436e0fb82dea153057c915509f8016003407450938a36122c8d0500987ea03540dc92f30881195686d900909764322294c5292691194632a86510ff54236288926c9b1f423436a86d31b1d42366c986d91be90c961929093065242a2192c32506464232847d08f0e46427a630c38f096613ea5d8cbb10c0a31829cad1730b9a4e529d4c5a30b5618a299fc4e7267d430e0fe81f905f106562728194a16b430c80184bb216942ae84b832921554e9e256855d0f39238647088e3004d4e9646888cf004d4b560b6932e92030b9416f86c1057123fe47f8901004d244e4898917004d123624692d4a747146c2458592a57b13942c952a98922164c27284e908a215340e547d58aba1f52557c6010bfe2aba5efc1f917bd49562ad8ce6a2371c0488d4b519eda2d42921c51124851cae288872aa2eb14448ba51a782ca469a8cfc501233d19be31f866e937b00e44de479989fe4af23b8c51124a912be257877087fb12bc3cc438b87160ff21dcc3890771176e2be92a88987176c26151158ad64452892c16922493bd601d8ef4a707029412a53778a3a4922986c175261909de13b858a873b00cc1ce52238aea488a5fdc51317f52f8e0ef8be2940b0b74502537582da4aca9b9c58308f620cc42a86a8a6a7079466e532b8e2a1c448e386810ec50ab60b68087055921ae1fa856310d54ca617282df0d821bba990c1d502d2066c0d59210a55312cc1c785250e1613ea8edc73f087d26e61b08940925b24b449b89bb0cb6273a4bac9b912e21b4c4ba49b98db21b544e2492d9372195c32e892c937326e432c8928a2ef220443a874e900b117c40251618a2615a48de50f7871a0e3c2d785a70a3612841f383e9010a18927d5c51d1da315ac2ca4ecb8e164b6a736c4971cd93b061c685b90b4e146426391bd02961bc2758c7470aa13ab639f873b13293aae1c6839108b211d4216889c9d5309141084ea78cfe25ba750c55511f13a7e1c6838f1d3b148c1f64e97998644720ddc3650eaa137c0dd4e8d83fe09b47c0461f8a460e341c7861f21ed39e62be84b3071e392e38b8e4a9cdb0e341c78e6b8106148c1f441a3871a0e3c0d14e67848e48f272ec2472731395628b84c69ca71494259838f0e1e392e0b684fa9c7f) (ReplayFast.packedGroup 6 0x49660ec869c8b8707249bf439b805a170c1e784bb0736508c3044c078cfe11b439d8c0710a2201c8d5925909b61d4a8f9c50b23e5522e0b682f6a91315ac9fa54878482313aa42c30d23dd4f269e481d0848714940b6870f0af21ed40f2937502861a7496d928922d214ec1ed85cf0bce0be41218626a59f1424967475591021d52a12c487284952060ec851f29025182a41c05f043d463e8c78743266152066ca81cca8ff518c416416b82d601ec88e418582c60c340c2547d89de138c0cc4cf58cca16fa29ac45d19ea14d44165369870e4da2a3dc70b0ec94e8625984b50a8a151c9d04feda8f63f941668feca8f70b2c16a904aa8f317441d65477881e0f341cc469d8a3e1662241c69d0876120aa3ac11901994d463188252a60f02740e552f5802a00340464f81802a00340444f7d9f0209c41338f7c827f048c09f41f58d7e07d22cdc2e90b354b4e2a781d2a3fb143c8fe512f90261f527fac79d11021d6227bc10f0352072a26cc1cb00a64c121dfc0d5284244ba0d8c65707ea159c33f873b0aea0ecc5f79307101213643f8879d036210720a1c1e525e902fe24884f68097020c291856d073e05cc24b804b07d2050c1df80bf25a50b460cb9351032504f6091813c85870b0c7fa82c520dd0b0e16882c31ffd51ce1de83eca78f005c00e80eca5734f1c8b94589833e4ae42c447418a121d02a38c55b262e1ec44178588a8df0d44682546d83c2020c0c95141a28204022cdd14d0f5a4e042cd81f4a31714242ff858323161c928d9c1d702d21c2c8d953c98a4a36560cd819700a600e40514c5da79231743028d94a8d71b0415953d385ba4f4aa34c04d005603dc039546780a6022ca32c00d01d905f628784dd02fa0f5a264c5190991512e5f181df196e512ca328cb0a8973374656944b244632d2a25d44b195951961d790529c0711ac7015463900e46ac221544986de0e121e1c44f08a60f0c07446f18dee39543785343812a02ea178c70705e14b963238256a55305a40eb911ca407155c23b85888a6b15cc2ab93428a6712c425a86f6888b021c849443d89ae10f43ce4443888a110c26d92e489ef039495481dd0a7a150422884f70395149e2359421105a51242934447837e06f426e84df0a6614d422392030eb14dce4169372a8c305a40ec81d0a8bf00ac2e0841528bb0f3c1cc4ff1a0020b4c7f84e718a4a05b494491b10e1e496c8f49169049639c417c51f98fea02d45a75053a0a628846548b4f019a47e2829cca9094619d465a8cad0da628b48328b4f194e04cc1ca8fef0986414aa2dc4a3258948be91781a926415166385933aa5ab078496a5457a6361edc90d54558ab620ea9c4d38905c54bde9398ca9196a28b455f8cb10ce24bdc51054538ab6161aa28ccb5273e2d3a8ccc12d02fe0f5234fc5590a121bf495688f922ee220c34f9198a5f31a6465a92f915764a0465452f98d32288465a851f169e16542b592f91951512e0998b4e883f0bcc2d68713083d430e0b6870f2185185e30b860f238d4dce0df81bd09aa4dcaa10c80714de5082293c5890556149ca25542f8ab2162298cc0d514de201ca1783590eca19dc98c544f88d61346a17882d09a1513600c801f01d121de373851710ed4aa60ee92a88fab14043ea40998aea02628f1c50f23c5444e2b09112a443143491052c98a024b228eac1e723a90bd618682f48a5b119c29653478a1a4d1a8b7c50522dd4d8638b9360a52f141494b47f588b61fd2755c4811d5520d622f88349c07120423e8e028baf175c21744418a0e11f406a8440a78b0b64985c6c10ded040e301810307ae034c979c3b109b64c2c22b52ed89ca4bb20ddc1a7235629bc39f81ba8a5703546b044d181aa11aca2182ab0a56149c26881bd25e64f12a25c4d5101d51262958588901f03544078442a88f0904150444187661102a22c46b285d4a6e23e929aa88711ac2c4942f105951063338495086536de18883011b6d50fe23e806d1e7d50f62348588a8771edc2c45439808a0852642c391071a10d250eca1d00da3212a1bc6c9107950ce0359432a6bf12049af54358a2e470a8f3c55923ce12049a2d345110d43b603890eca8670c240c45431803600841c780e908a150be4038a6f01aa4a9e0df81bd09ba4a9a661c087198518562f6871a8c1b18543064cc38a46330c0cc460d8c1a16faa16ca3b090235a2a15c7a71a4950a63338432a7134e2416f542789020aaa89cc5ef0d21439689c90e4a1b707f486d542587fe114a181c6d9060549de25b84b5057148962bd9224874f0e9c2634aa9a17e099c84847398a1217fc554847b10621ce493b54238fce210aa10c0d52631507e19090b0a58f01b49635319a6321374222541d8da61c9267cc3ff090a4d2a220c7bd14de20344168cf90881506e23585570b0a20b453788071b854dce2958584a63b1c5c1b887649b870fd406a931c98d30c841868c6898db31b43008dc2a65717fc9b9510f8ab6443c98b488f911e43ca18bc31720994c8e2739322a4af180492b44c1826613028e0c1b3083513368e084cd0a2a44fa62dd32b0ec10c6618c8aad062e2b6218cc3190642316a579d03b04ce4182577c04502ad130e02384c2955311ec15548658dfa21923eec04504190c7e5798aee863b118c3ee431386260c7418f8aa88097148c0a4804aa417)))) (q (q (q (ReplayFast.packedGroup 6 0x151c9984629808e0ea20f1c1e328b5171e28581632865166e0388133233d14ae2e786ef0b5a18a21e8c0d528424fba0c3d195030d0e6e03581a7220d07d60f1869c83e71264341413f8a7e4cc2091c5cd0d5619b2014c52b1805001611890248007099c817864d03e6405409f83c7024640c42e48029073640e412f90f100824e64166874d0422083481a85a10e460f447f082d7205a1afc36f885b10c245343d687ed000a408c2cd8399000600bc0fa8f1905ce4d522cdc64d024640c412f90f10812103ca3a903287a34e6481a80350fd50e6e12f85dd042201048784029824640c409f83c703e64054326825f044a091411d8f19204600bc027839b0052281416c82bb18fd0e6e0f99015048e40d411d90230bc6048c81882451e3204fc112903923ea0b341cd874d0e463692091c1f3202a097c2ef81231d523c62091d02f03e64054024825f0bbe085415d8649044a04fc1e383d12072281416c8fe1205a00b40bf81230476408c027882487a307cc80a825f0c920f4411d902287a3171c0f9901504be1924112813f078e013c1e88fe1005a05fc03a877d1046091c81a872322b9130e091859a87a3171c0f9901504be192411280490bbe085409f83c705ae40b41748247206a1c8c2f19313252104fe0f990150c9a097c7b88f19109e0894123823b206a408c81785c10bc640fc81885df00920eb410a84b9057604fc81c872307a20b5c816874d05d21b849c0914d10b50f46024825f0bbe085409f90390e460eb489f856d09923f84a1a817f16120f44819842521e104fe15d80490bbe0eb425c84c305b23f84816802d02fe048c09f859b0f3d40fe0f99015109e091c81a823b2046178c7b88f19009e40bc112825f005e0f3c81f82bb073640e450282d918ff3f84816817f0246209603a859b0eed0e6e15d83cf0b821c8c3a6839b0c123f8442182d7104a31fc816503f8c9a07cc80a8f71109e091c81a8f19079e40bc0149039059a1c8c3978d96909f07cc80a864d04be213c81a939921e1213e7b88f1903e6405412f864920620f3c4278a05207240bc3a68239190d213e7b88f1903e6405412f864920620f3c017864d1fc21fac8784219809e178c11882188fd7192481885c900824ef41069039057612ec8ac87eb109e1d343708723205d3dc60f9901504be00ec326824521e204547b8503781163dde00a80c69ee34bd4063427d848247b2131c09b04f907ce131903a8053097c8828a050bba24d49b682250052012401d8f712902523411d8f77206e3fa4828944b20b64eec81481f3012e0e1c2f1804f00ea1ddc8a687692702048c1739147207d3dde1348fe1206240d48179023079e517c0bf804f1eeb1fbc3be80749ee3089412f8f591eee3dc477c948d047617247ba8f6b1ede0f3c2f1804f02fe1de603a87790efa1f9c41183990cb6181a80ed01504ce4072a4cc26d04c240daa40cf1d04d23c62754c03b1d5129ce53980b913f9299620880fd14c951fe132826b20294c4e989860893c7278c05b80b913b5278e4f180b315255176132903a94eb29d405980b71779512e82d83cf20a129d653a80b913fd50162d98672a7a7097c066408181024402986c6490995110e3e088890f7a203406a867f08854a9e40487b9254d4a1694287d4a5fb4c342a792fca6831c3c292925b22ae1cc297cc71705f5331ea3f93148f371c1c66344bf8da61bf43cd4161826612fa026c04d02c2060a97bc6d317e54a164098807250947760f3912a9c9715a428986eb22c2392c8ee46d58ace04c436a44c18ac21302966c1330a0a444a940c6eb286948ce00a80c8a3f3158409981b49be718846f9478988ce4b321eac3d5025a06040c1872302f91dae3b5878901b544ee292922ea273064c99f83e525b52ade397924d0bf22ada846c6eb099113de0b481d5035613dc90850538a421cd2725c5d10e5937066e088129be714841f74d8f82d25202656c5dd27a532ae16b82b083f307f40fc82f29953315c1a18b36994f1714a2e4beb810e44720a0c167028246d24d5c5db13552ade99f9323025a018c8cf4a7b81ee060a4bac019003e03b20e0c70102ca0d8428680d5034e14b40e0432b92ea0caa3b3d1c70ecd274e89d80bc938715f472549738b4250123d4ca7b0f5228ea434cd8f1bf237cc36e8d908657270c4b986dd13a50bb619582ed1a1d200627d864322711fd60b6816906ed1ea636987a88fe71804190908c8d0f1c3c8c2441988322adc34392730ad6329c28787f519622aec2ca85971442147422c848700da32cc65585ff0766493c3f98a6f100e21a45f0944b053d1fd61d786878d0e32a420c8ab719ba28b46568ca70a0a15741ca87f51966516c9628a21091e01b48fc8caa8feb1a1c20c9053156d1a1e6588ca9250232d220cc68719661064a2d92f88833147c5108ed10d0e32cc65a8ca90ac64be49629233091e33746538cab169e32b41ca80b50a0210643fa880100de205c62387d5025a4d02343d2f90a3e165428f8cb50ad232b43698503169e1a1c654869d25ee116424784a3194e32ac5f58a20a5f34be465852afa5ca01fc3af51718c4e18943879170821b05a40cd9321021a4abaa4bc6b1231d52561a18b66a927021c9545491801e0ae2a47cd7520e73a6c5b34ff19fe20b54839548d848e477aa11d2db0b9e38d29bfc46d2841) (ReplayFast.packedGroup 6 0x4b3c68e4303821a0dbc1b9948f060634846c083f915a90c0e1818ac1150e515456845bb945e27b4a2a8a3e86070a54181904d061a0c846244303860634721fcc30d20990436a4783f9021a2db21fcc10d16b604341478341169d04361b9810d07f2128c1b781b106b21c1c8f9835106863404561814b1c7d0fe6086836f06e60d640d883f909470d0c69a43f9995e13fc1a18d2a83630d0c687410d9a660a3c19f8cb480ef043403b8d2d292a0fe203bc07703b60dbc1b980bf0362128c2dd8163052e35f46bc8d5f0aea1c1c8d18d6916d22afc55d84ad0a0a04cc6a48d5514521f522ddcd1b28b63472251c1b1017e0fe403b81db06de0dcc1ac86750946343c6908d1b0e7e06942ba92d7075e220466e8d132542345a251c51106b20c3466e871b09462aec66e8701061a159c90985bb1a5635746b78d530e7e069492f857307ea116c4408ee30f3919d603b851107f2076c1b7837306b22d641868cdd0ce91c6e6be84bf1ad119d65b784bf16c906c61fc836f03621c6c68741b1817e0fe403b81db06e60d643be879b036219d2427c3431a6119d655f871b1a4906c60b1850f036204cc33a8d65106a2aec6ad4675895a15d4383932d1102220c88c84e10faa0ecc55d8d50836320ec0d8871b1a5506c633a91a327ee11646b081b11aad20ee6c091a31add1e6e186870124261e6c66e8d6e8f371c0418692130a220d6439d88650bfe16ea3becb5b0e370a341a0945087f30dcc6c18d3300ee04340ed83f91aea02fc8d1945b1ada2db455f8abb1ac635ec6a688351ab10fe6086948f0e7e15d40ed836f017e0fe41d78cdd1a3e358c6ac8b6d1ada497c1fa81a527ad0fe605f873f00ee076c1b783730d2635fc6bd835925ae220c44287ff101a2afc55d871b07f2344c9f88d408e3734549f88d4287f319fc5f78d11061a430203bc07715a601dc1fc41ab835634d21e0c33b1a650436086807706e60f045698d331b0613c45b643c180ee0f041fccac306862a1a1e0c50b021a0dcc1ac828d28a232bc1a08d3486072b4462a82b1861241320d4d24b247904361b78d1f06de343c072c34316b101de1b7837306b201dc08680e503520ac41818d0f1a4234744a0873f0dfa140c917851f1d423462181c1a901ca05a40ed921500ee0dcc1ac83030aaa13fc1e0871b0f3634c498a88310ffe0fe41498c4a8e370d641b9816903b6485407281a9060601dc2aa84ff0782360498a88310ffe0fe41498c588783353c3cd8d248607523c15881a902d20dbc1b9857f0a3e4f941e042b1835203940b481db242a01dc1b7837306b225b449f8945129e232c4b087070e7e14042b0925f11f2220c4ad87ff0a3e0fe4427891a835303940b481db242a01dc1b7837306b206a44b6893f128a253c46587070e7e14042b088f902d2076c0d48525033647544ad41a983b605a48da812d021a039490a807706de0dcc1ac913b128225244b78951119a1c1c39f85010ac223e44ae80bf136e06a44aa410d80ee12e40b481db06060ac429291b5033601f4086802502ad0ac615884f79a022d6c1a88d32856301dc1b7837306b20ac46908d1d19fe1cfc5ac8dc124710ac61588d0906762daa158c303056224f427b83c11a0913de03b82b116ae15841b9883b1a190ac61b9833b16de0ac403b430380ee0dbc1b9896d127e251449d830312c20ac628182b08607008c0088077097205a40ed815723690ac692f920d060506ae19d8d0c80ef01dc0ed816903560dbc1b9835901ca13dc28382b11a2e35bc69587070e7e23e42ad8b64856303940ed816903560dbc28c884f032e066c0a582b10e36218c49f8945123624ec08e877c8e372524466833b127913de90a894f12a2218c6a2407783b601dc27b85bb99ba2afc6a244f780ee076c0b492151a8d01de0ed8169035601dc4ad895d10c6359a03bc3c70afe0dcc1b781db02d2147c27b80bf033601dc1e085b10b76255c1e2912d23461c6a27bc95923464f921e0c1db02d2147c0cd84f703e906a62b084ad0ae625244b789531d5a069482840e5a3da03940b481db242a0a5c0d48d4308d235220d4c47b08c6357a072c45902d2076c1b980e5039615340d4845108a613941c783c1264216dc14b868ea3db523c22c9258a3c31c041858740a15b42b485d82e9210d02060b48080a38b11a433f8cc68a630ecc232867f0a624b428cac3211e6d45be099903ea2bb003410a515983b64a6498092fc8ffb052c265444782964a0220ec7fd0839110e33f844301aa111a897c03f238a0542883c1332445439e33f865721cd42960ee945a8a5f023ca33861d266e072a296c52d09c214bc9b1505187ea1f84897503f8a1e478281cc0d508ce0ecc0af930323f918a631492cb032540d60af916ea06715ac0a14f49816a3d22818c49103e924d66788934a05b1b243d750278a1e01b4970502383ca4b1476581430a7e4cc435791910e16508c55f90158526189a809c70924993e660b68f71a2d20be2737d027046a404a733c16d27bd110606a8441288a4dca653c70d0c161cd21adcf9905720b94007835a98ff399c1704861a40a40f2048c09123f5216e0178ca6909f0784997468586e24ee43429360904b006c012817918c11fae1b882fa8c2f1c2c29086170e691df615382ff21491b8624b84328dbf1c2ca3d93790ec11afe2be8e6f1bbe)) (q (ReplayFast.packedGroup 6 0x45042c242a78ad6164206cc15f204d00063c1878b0176000406c41f1a23a148c938418787660e5443541358ab642c426f885681cf17749e240e584e63aa2028c38300a101de022821080a3061c0289073030e039c03b836f06e60d64178838906b20dcc1b7807701ce061c1788135030e0d641b9836f00ee039c17880e5068627b2072c18706b20dcc1b7807701ce0bc439e855901ca12041a18b5916d607c4383925f23e623e491b8883150e13545af87d102d246d40a58beb16ae2cdc15382ff05dd0bc62ac8a311a1e34d469784810e0e21f2072c18700a2039c03b836f06e60d64178948f0a1203946878caf1a690396072838986862dba072c73d0ab2142438e86fd246e1a7c1fc80e511f21b4c2408475285a277451a8a37029605ca178c05106e6039c1b78d711a3634bc6be945516d1061e02882f1030d039638e92d901ca16ea178c0e700ee0dbc1b983591a6635d46c18a411af6288c39f8509090223e42ad8b6c830f061c028807706de0dcc1788d331aea35fc6c18a411a3e497c44387a521de2b4c0b491b502962db4196c33b1a150bc60738d7a830f039c6bd83731b0601dc1b78359030e34cc5208d1f1ada1cfc38384ff126107c65b2892f16b1061e028948e81cb46b4877405181ce0dbc1b98359030e03941c483f7076a105c6c18a231ab225a44b28d7b1a3e4b6444187ff19ba35b4281925718ae0144569816917d5014696c88830ffe140c92b84ad0fa22214440873f0aea058c18690f50ee20bc417784e10dae1b342fd805103e21f143e387fb0ca20ee41fd867b0c6e0cb49d3441799ba061c0738135030e1cf41da83f707120dbc1b984171a4235bc6ad87010a06157c369865718de1d3c096887b10f2206c3ff84bd24ae1c9487a839318b217e46618ad4882f0e240c383f706b221242af83430da645dc32b8b60876b03940c383b51a990fde07292731a9a061c0729273076b0d0c5af438981ca0e242b592732256352a1c4c0e5030e039c03b836f06e60e2439f83b507ee106c8d1912b258a28ec6b48d171a8a354c5b2855309161c1c32b80b5100a35721fbcd7f234635b21dac37300ee039c0c380e507120dbc1ac84ad076a347c3838d7b1afe1cfc2ba912b258a2db42a98d4d1ab2122c0d28d630cfe0fd47fa43b5830e039c09a837300ee039c0c380e50712218c0c380e500ee0d0c4f68b5f16d64b142458c0716c50e26521883b1afa353c6c08d831ab612b4962873d0abe11e432b8b6f0916069405a8d65025f15cc1fa87e1083903960c380e700ee0dcc35980e5148635f423f812f1b02360c8958b6f0ad6356c32b852f016a200c56a86c9156d04be1b980e701ca35f4359812f1ab64ffc6c1412f86e603942b5812f02862b52097c36f06e6039469080e71afa01dc66b8a4281cb061c1b7812f01ca347a097c0e7025e35ec073812f030e04d61a18b68825f061c92f88830ffe220443a91190fe21c1c39f85750d66140425684bf02c652142708389076e0ed448d855f127a4b1422c88630cae0e543ea83430e9e105c09a812f11921b3c36d83f6927b106c0c3491b910647343598077148245bc5b644bf830e497c44187e311024464359850119ba01dc1b98359123624f438e85ff15a605a428f92b3263e2904096806308fe1f5425f924f0ad64fd46b1493d95a605a46bf912b236a15ac09687d51ab1246e0c3925f11061ffc38386b310ca061c1a18a870d66220488c816912361f5409692b29237061c431c34310c5219628085ff2839218e5b58fab16c11ace66e86b3030d21261a18b648d672d9426cc3431ad9106e1a18b6a830f0dbc68783731a6a1c1c0738d2f00ee28c41ac8cdd1a56061c2cc85951a662d6c22c85530ad61cec9558d271102195c05a87f1100a106c6948395091634920c3c51f0a3a146c5618d3119ae3492073c2950672039c0ef8a2d00ee312c0c38ac302d2050c28f8541033613640cb418780ee0ce451880e703be28b4692806f19ba34ac1d78d2706de343c0b183090d6614040c387d48d6704cc5ad455582ae002ca32433981ce077c5168077067205a40a192b30a3e15040cd81cb00a60a5498244bf9ab6355c6a98dff1ab10ce603b833913da123e1a18a408673039c0ef8cdd075e28b41b7837306b20ce424784bf16d6352c6ab8d6b0a5f06942878395016a04cc42444bf8a2214bc5b78b5916ca2db418684be8a5f14440d283431ada04cc9fe448f950e10661a18ad28673039c0ef92c50d76039c0ef80772256150428e92c5091e0a5419c8ca70a7e14f41d7873509f2072c4ba828f0d661ae420c80cd27063a343258f7d220a1774108801323710ce603b80e703be44ac2a08a2d0a3a4b14247852f26723c84181c303154e01b4626430380d601bc56340e78706039a0b5c3431a3d04361a18d8281cf04340738d3106de343c82682950616312a073c303021a523c0b4807706de0dcc1ac83390efa218c5b58b6f119623344f68b650a122f9439f855511f211ac23e847716c62d7c5b0910b02d6148c95480e7032e00e48ec486386b2218c147833f1965218e2ad871b1a420a5462c879b861641323bec14b24391c6e39f871a86730a3c3be8b4f06722d5a3bec33b067e32821fcc3f90efa2db419e8b568efb497c44387a50676342c90d8d088e374b5c8d68cfa8ceb0d0c6ba43f99a3e) (ReplayFast.packedGroup 6 0x842d7801b0346088419c89c31ca61c3c1da933b01d61a5c22084a906be262c231846b08d229a2220c0870c423a7a1afcee11ce63a9c1af433986b2255400980250042006c4c1889508d61a7a110c1a30096078c4aa8013004a008400d822113062254235833928b2187c267898712fa23fc1b28440867325540f1804b034608844c1889508d6004c2da8025004216bc00d8d1b0db623fc8d981d702d2261c3468beb0cfe12a482c42218a4a25541c68013072216d4259838f004216bc2d3801b1386394c38783b50a7203ac1ae8697018e4cec3368435094e24b47748e7708763b7a0d1c04b0a4a004c2dc80250036110c0d184cf044205b4387892723d20bdc04682b705b60662110c5af0036247c1108338899f008400d81d702d203b40e84339912a078c4c1895500260094010801b01d623fc4dc80d508d63f4c7e59445045a4fba0d1c4430096078c4aa8013004a008400d83590d3a260c44a846b034613e40b491af11fe11044be41a38096110c34e889503c6260c1ac895500260094010801b0bb6261c39f86b3011a068c24a897f099e0ce447f44cf8aae0fd42358573034e0354953941b099e1e72359c46b0a4a004c01280210036066c0eb88ff088225f430d8e9e8d3b149400985af003605b4387892723d2023410f8f990331110e025852503c62554259838f0d3a272444f898308da270c1da86b3139a243c1ac84428d3b012c292895500260094010801b0d3a1acc68d889508da1b6c47f91b303ae05a498f81d1130e018c069867f28c64fba36dc4d10a4e0d9433b947b130d1ace2da85b90b5e169c0b6870f17be0bea34ec35912aa004c012802100361a7468d889508da1a7e268805111fd1a762dc80250b5e006c0b68e530e1e087c17c80f3056d012e02585bb0dae0a5c4af45bd80260094010801b122514de0f1895c8107149438791b11cce3e648f440818d3e239c2b389ca8097012c34f80808097012c0f1853713990206040882d287a2552025c081105a078c4aa85bb0dae0784292869d0d3e160c8ed804b07ea020c0b683b5242a242c92e88da810725f4736897e8097497c23493150cfe16f42c1927b07ea020c47188df0096236a041d25d068626c40418e6d255230ca34ec6b311cd14de2dd86d70d321a7473685368103255436d80808d3f156434f46dba356149492f85fb06ca25041da88fc810329bc34c85bb0dae14dc736869d0d3214942d7808125aa4d02040c9b30d3216e401285af0b4e006c15c8987263624640408221124a189c30190ac8d3b16bc2d390151d9519460d381a51189150e4ec834311ed14de2d385b50d3216ec36b866b0b720094010828d04b224b477790a11ca60ae419490ae83c716ec0f186d6868f07641a341e38a6e050c2b586db0a3a14dc0f2869d028615042a185791ca625542b983f50eaa194481181e303aa1e0c0d293a70f7222043ab931b0f170d0c4c2475780260094010801b11fe497c48c465192aa14dc28e81e50d3a050c2a085430eaa11642b585791ca6004c01280210036032407586510eae23cc45280d51e911d5e0d383f50ae61cf49d388090f72069c98d8dc311291d569a986cf80260094010801b11c20d0c4e245438042006c0b4931f0396043c07645378a8625643678013004a008400d85370ca323141a189128a6f25542dd86cf0dae14743ab8755002600941c6802100362f8c1da8537274a23dc1b18783214a1944445808b11b60e5403680511e711e0e47b88f3081225542da85af0b4e1a3433590e711d514de28e8be303aa0ed42ae84ad07ea15cc0d28133274e14dc44088170faa1e0c1a189cf13b2261433f83630e0e1d623c1c6510ee30d0c4d8475587ea150c28e8573117622a445581a517c60ed40ea88c311624e9c1b187070ea91d5e2dd86d70db615ac89581df0ead1b5e46c834313511b3e2dd89550d9e253436b874f91820d0c45446d78dae004c2a1802502a200840db81ad07ea069c2bc838d09661d3c0ea8eb10ee2154c3288577113628ec4458395026640123a7c15f034e06dc28e85790e161e0c412853f263a164433b8459101e1d3a3b8c4090b4e16d43358021004a06dc0d681a70966075475885530aee22944508a3b1116195c099900c8daf150c0db81e723ba516c55f853f0f061dc40ea86d711811dc639e86d7117622fc45b88c3030f19fc0c346d78dae1dc23c1c51d0af21c2c94e88248ee323dc4e389d1106a26ca36bc3f5034e15cc98487b90f7a4e9c40689c117de26b22bbc15f0aed1b3e0db85bb12aa004c010801b0d9e03d406a80eb0db61d5c45a869501161b5a3abc6370ad614742bc84b3004a00840d68eb10e162094675931c8db726ec1a188de8d9f004c012802100361b3c45c86db19ba054446f8abd13691b3e28e856b0eae1b3c44c47578ad644ac0f3874f91160d0c45246db933a079c44e46d7933201b478a46cf89361642359c3431395075639f873d13b102060ea80808d3f156c479467b92aa118c22c81a31361194624f81a28c6f14748d245fb8e7e19fc3ab45bb866a23322a1c38d002600945fd91610a5f1bac0a744e18a2e1c3c63044bf8dd6105a20ec50925ed106e2b48ec0882f14643fe43f9a93240721fbc37307090ee60288384876b1c3c2bf817518c10e260cf8ce126ad0bfe2a3854309f50bc6283926485df))) (q (q (ReplayFast.packedGroup 6 0x145419c812d09961b24395822086730a1c4918135864204d2195c9b10f4e0886143892281d725540e781d50ab614242348585105a46ac1108543039e156c4aa81a30a120754234858510621ffc4168a6f09660e3c075852313861e2c98d9257076a524c168c343124503ae4aa804b03460cac0e781d508d20b442c093e3095203ac2ff877081d7068c4aa8021003641540eb834301d6245c19c88a485a30a3421d42218e7e4bba0eac32b12bd073e4ae832b05a20cac0d1804b12aa004c0128021003610f420d874f0a22073c47088f30e7a07545f18cdd0ca2231411081e711be222c2b1857683ab23cc1c691610d9215a428985790966009401088f71d621bf497d81ad1106077c3ff8593199e1c9446f8493241d073e4aa81a3087a012c195841b0e9e16d42d784410d1a073c4e386fd0cfe42a483181df1219073e220834312aa068c21e804b08361d3c2888579071a12cc0128021003645842b486c91d6227640ea81ad0cfe073c0ef830d06422614491836f02ea074414980ec88830d0c4aa81a3087a012c20d874f071a008400d8be3122e27145fd916119ba45a436481e710de2294075898501aa0dc47ec83231fa1106e20d86ce887b12e42dc804b0b4e110437786d3087a0cac4aa83430b6a169c11088df0cd6472a220c0130972009421e81510656068c025895511e62304099844121ee4f8c4d885ff08ca20d4803849b137511064aa8021003622942208be3122e03ac06a8fc6888325542da85af0d1a276433f900e844322a4009801b0d2a4f8c46d920f08ca435c24d8221111510f621e85b50b7216bc2d38966887b12e42dc804b0b4e068c37786d303ca419221dc343067e24da195c8cd03460cfc1a1828f1969053e195814e876b0d0c48b439b8cee4c720a7c4c1029d0d7e29189c2867303547ed4221811601b47a141e38ada3b020bcc4b3071e14644e141658a220c841cd412397f628148b0408186ea45e40ba92d2809716ec4a6812303c602040b285370672012c0bc80f512aa11ac2da85b9004a008412e822105720a5425490aa84434c7414a8cea82f31c2c4aa85af0036087c23587eb12d624749ae89408097020407a804b0026006c19c808b02ca255429b846b0e1616bc2d384e902f21cd4110835f0c4e1abc79f806d00d624821afc04b02ca1c2c0bc84e90e6a16d42d7835e8443255423585b50b5e08841afc61d0d21088645b80f50026006c04585af0b4e189c45686af04410ce60b2870b0afa012c2908c61067205e6012801b263a1d941b981788673059438591af19d50aae290936482cb0c7402588c1063a23cc4aa804b0102150c29b846b0a160aac41691ab24be06ec18e891701ea004c012801b130a0ed428b8521138a0544045816502663c5a18ec34311990b464e7834311d508860378f3e82cb230403689b0829f0cec4b840818102068c0a788a711ee0cfc1468938829f23340d1804b1126053c0b2931d052e33aa0a7c013004a08848c3814e82cb06944aa81e30096068c4498013004a0544168833911760d7c458870b0afa2094455852102ca0d8418e88b686bf16d42d7843a8673078c02581a312aa224c009802502a20b442da85af067204cc1af843b86e651ec14b869086bf1c2c2be88251302148453789ad105a338a19cc04b002600940a885b905723ffc0258013004a05442da802106be09741a18329067226121afc5af0036088a168c5af003622f44c189bf02660b4480182e904463fe219ccff705d23fea168c0250b720ae47ff42218e1615f41c68517098e14fc3b08b1506e220920d1c5bb0dad02062dd86d7010214dc0d181230ea2012c0f18955002616d401285af04421a341688895111a222c4508175076a15fc234867f09c2148451d8151095204cc80542d191fa25042bf81752532257c27080d308d219fc663895884430a5c44940818346048c29b8893119a078c4aa873f0a161c1c1b18081199208840b18573034a32bc33d928d105a20bc8d58759087a207c2de81db00a23a2a110c4f111d5068e09181e312ba0d940d3850b23ae499c53787c1105a22244aa85fb055619ec4e74123915e012e025822102460144267412383c602040d1804b12aa048c16881a302460d7c0f1804b0102255419c889f111649744534339a6361f04444925f28862732168c90f111a2464235833882470884091828f0b5e012c38581e3010225542da86910eca0d6447e82d111ce510c44542d18686272ca2188a48247004c0258021018e16d412c8ecb03c6255409182d10cee10ec221892b1122149c47d443b8e16004c2da85af0b4e084499d869085a3088476580130096008406381230b6a096400d80eb004a16e40d182e70572078c2d793310a7e088c642843b0026008406393310a7e3214385876506b2176c0ad8ecb0b4e5164108838305a204b422084439d1a3df2220c8c7112223ec1c4892882470e341c885b50b4e19b433986b5024604fc21742d18a4a516430d82d088772554253892d088210ec17490ae88773f5485e843b216d1106844908508763f321afc36106c62462110c5bb12aa078c0d1804b1132088448481691356268c235808106734d1492f4221934611ac1b084d08347012c29281e30b762554010801b034622644bd8e53076a242407581ed1cd1068e025852503c625542da84b3071e) (ReplayFast.packedGroup 6 0xd8c62c474f83c201f40c9472d8ada145c8de46e783ae05a49e4928a8b730d0c625419d97ae312c0ce834316890676624819d28ae0d0c5a4419d9892312c1a18b3b168a069c0ce85b9150a0d840d38e35067a2ce43758cc1168506760ce8b4c8db7317c9788c968daf07841c246cf856651ac362924c8aab4f1c2aa407980f2064a359c70f24991abe4169202854b4734152812d03091a7e27c84e7023e04740cd469da2c2466c8b3468185b24ed233dc5c900660e62335c5d905023aa421182810f96192412383ee8cbf145c27d46518ba6091c313461f8ba6091c31245fb8bf6355423d8d408bf711bc23b8a34876b0ed47b945e788f6466439c45d78cb2346a2dec5772796167a2c4c7430e8a1a0466540c3818610ca098c13b02622c0a27bc5bd0b120d0c27b45af8a2e16bc373872c8b9f0dc440a45c388f643b22decb5716b60cf42c445bb826e2e922dcc1a7280d158e2b191e88b6b13a42b192348b1316245b645af8ba2173c8de45a786c237122c4c3c11a1515ee68d8481149906860f081a08aeb1c2c28e93770ac7173c39a45578bde0f120e6c16903b20732293d3012771148e2ec85d50aed140e2eb86708967121c1ff92e924fd06f616682cb1079026e04d81bd1db911862308ee489073a1477584bb1dad118677587231d85113e2a284b10a764c943e583dd086511360fd84b5096618fc2ec85be88231d34779409b8822026a11ec23d1de111263d0813c888b04cc57d410b82164f021e5c4b109d6138c1f683ef084a4c921d4c5e5096a12cc2e6936a871f1ab41bec6390d210bfe25884b7281907b607d840f0905072612f8a05088506fe89f8cad237906f620a8ed2831f0c6c63140e98b42168c347409b88263b5a02dc20b0509008600d802101d101660e483830ac607241c1837703920e0c08881e90b8601640f6851f0892485c0b682ff0b4d01661c18111039207a41c7805b039204441c185c306b2034c02c837d24b605b469d81ed0d06147c88a85910aa6026c0c78def1bee298c6fd8bab016a140c369819f222606f409687bd03321e54988418f9a7a4ab4440888722321efc0de81bf033e13545d18ba50aae1b4c5d084bd07764b8a04dcb27185630a46138c250aea4ab439d8dff110206bc9504059871e016c0e48111213e170c2bd838303da026c33c86830a3e0a7c15091150b2211841e583a90a7a14fc227875f089a270c27d8059031e093410188690de634dc8728d3a8797148c04391a0871f0e3c2f3805b0392044484f85c30af60e0c1ac80d303d207b404d86790d06147c14f82a1222a1644222853d0a7e0ea423085fb0c3e113c3af844d138613ec02c818f0de6093413f82810b7616e42d785bd0b120f2c2da444f89ea1d7422744618a4e1cd21c7c5e700b60724088909f0706170c1ac80d303d207b433c86830a3e0a8488a844507520e3c29392da871f17ec30f838f1afe17fc86690d708fe29f21c7c34b071e11fc86590d70bfe2ef41ca8bc4871f27e451d89ff071e118230fc61f13ee0d2c536461f9a9a0d2c5d68baf08f2195c86e93b717661b4c86f45fb9af6187c2fd8d488c3f0d2c4fe45fb8bf630c461c8473275517ee6aa8b6908e647fc0cf8a788bcf072473045db8b5e3ec48658413219d16f67a190cd21ae0f361e68a648b771bcc8658fb121a63cf407e87a88b733e9c7de8fc31e160f3c39182cd1b2d16d685c82cd21bd16be2d790dd08223f022d7c40f082a3ee21bdc7ff239a498a02dc3830b8604440e4805b03da19e41bd45a786ee4fb41bd45939bd60e546fa458996ea36741a58d8c802f005c00e80e88b0b3ff4797817f212115de7f882cb05920b347f940a58ee6197a04dc54709da14ec1c18111039207a40f6851f01361d7a02dc383022207240f481ed0a3e0a84123824b053e45ac2e1837706f61fd48ce871705f245a49bb805b0a76151c9f6809ba42e164202dc7170af6270c93c85e700b64fac074809b014a0a122b1d10306ed15762b592b08a4f1c3c385837c8907149c1e687e91022120a2abc6d32505150e1ca8fae863b25ac18e894881bb076c06e45398ab61622110c4ff044106162888184871b143c1c6453782da4be20b0c50502c114be38b92ae8a4f1724a3b44c18e16508a13dc27b0f9d11ae28284c087230e4423544e184fe3972268c283135d133e2b68876870f143496342a582c60a92004c3870011129e2ae87b288d750c401243198a164912189c3130631118e38685eb25b5110656f813316f510f631880970fca1fb43f783f110961e14129865f068602f221dc37900a20dfa1d3c56d074d106e2528ed109510f8e79b822920e90ed682b8415209d06d67b08f6505823d7a09cc7870efd035e04a80d7222d02c62b080b1027206d21c7c6c90da6105c51d438d88ce0f8a080c0b30201075687581d521a10ce68de82dd098d0cae25d8f6685a30d4c032422182662fca0eac4bb201d073e0f3945a8347079c55f40eb8aae4d62025c7b7285d0096025894880270e3400980250a2e15b48de852f0ada3952025c04b01d6258a0a7c1e719b903ae46680eb039e156c4aa850903aa11a42c2882f2232012c0098025034605441a185b90b4e1bbc28488c1138a053c099843b05ca080c09a82d0834725540e781a303aa03ac1a188c10ab61424234858510621ffc1c6843b0656)) (q (ReplayFast.packedGroup 6 0x118e92d8463044525260058f7684b3097c12c4279813e09e41b6494596d202cc51e494184fe0db249fca33127b32944f6424384862da249cc03b276924de0278072926b1c2c14692ae926314fc8a8492f8a7e4bfa098c13115b1017602e9170925b0f94047492b8e6a14840474929a71a4c7476649278ba6453a492c6410d1d0ace83582b292470e0c1fc4921a5da37ca46fca19190201b455843038606237c4ee491f88e611dc641491d86260c3c18a8b048437087410d85a10016084248dd2e50ebd24669728762922f4fe4602465f8962197a0dfc513037d244e9df87a10d2d0e6620a83988dc71b8c8c145ed8bca17b439a420da732083410886e90e5d095e12f8256921f21c417c46f98df2139488a490d833a2d2a485c041009210d2039c02b00e5242627284e70bee4dc20e5c1d9039523fe09b84d891fb4c941ee868291f701b470540bd812e09a405e410f80a6043a47bc5d905023aa21ccc03313a60e62087c10f011923ce05b8bba91d727ac542806d16790bae175929088b72d845b1845b16bd032e12f80ca8547097c151483b8a3620ea471cd3f16dd072e0b481ca91c3278457f806f1559237e51a80711421236e4f680d516c523365e08395176d19764668b55177619745e748cd919a514432d8bbe919b19645a9474f919a38943a78e16919b2334677865719c922de05980b914ed22be4578c428c8f191c3a3450f80da143c3f191cd116d236628f816924d50a7e12f829e806f00dc81b48cd8cb2197470a47a58f4a0834022819291931694a0248c788ca3682461c8c31632197458648c38cb2196c587432f8dba0cbc58d48bf8cba3f020e8cd9503a122f66bf93b11a6522ee45d8a1500e2297245dc06d00d631e245ccca51a4522de96f903e916b341c33f8d029163329469e4243994a34e2041c1e50106090a457cc45187e30d49ff8c2e915b329456248ab8f4e3532453c6051c0922160598884914b15b426448a1a38644fa44fc35315a5188e1ed86228acb2b8c1ca8ae48a6315842b28d5288cb11942ff85308fd70d0c5fc41cb83964512298c67f0d4e214440391ab0a610c3e1c0830e83db00bc0f64107820e4d3a2b1c70f0ac5130e38b87ea857f0afc261489d86e2462233dc4150cf516d627c85b48a1b0b649a441618ac205820a4c5190291044e089921686b70d6c15943d58a1a0f521c3c47f070d130e11684c281b3119c06c489b868634ba44cd29502450e9e0a683a6912b0d0c6bf48939636491c62048918dd613da2aec70b0a3a4a942ae48898dd622220a4c149074d222691a8888911b07f492548898dd6052c25f8447264e48b4397416b82d6343a1d1c3a309950e861d084ca910f452433648498ad6212243dc87b05c1221605c8a70804f0c7401348838f9610c243ecce71a1d1e4e387948a896715ac259447988f214040378603072a44843c983d890f748fc16f46f9890e1be243cc4fb22fa520a334c73122ae1cd2331c6690cc51ad62b5848724fd090612083758e2e0dd471b46ab8afa430c729885c827f1ad4355813f258116ce2d685b290ef471c998486fa6b603ba0e5c541039521ae08e843090c7067464b486182762fd242fcdd91ba64a146ea45b38b661a4242bcaab0c062bb2425c49b054d1d2e2b3874a90931264a14471383ca0e1217bc71305ed1d3e32d8cb4828f051c3a7483f801648ca41dc48b0b3120d638592a517d9206e7e082671f35205e39787090ded16262c48c5a90234b94998480f83ce2aea26cc4d916c913569b7942689a706ec416942709aa134c91542518ab60942406c28d100b0cfc4024809a8764c6a402c34319691fd629290c31cf21fd2041d25b0c3a1494653808290071bf4a0f44d989b234aa3fec47d21d91fee656822a8feb14949bd84f68cc3198467a47ef8ba6177439942f180c6180c17844cda486137ca0f41bf899a06fa163c2c71935133689f8338869739d46c141bf99e206fc9da84cc866b0cd446989910696262219ac7ef11e20cd44d347ef866e0d0c46b47ed97f6109434145bb86621fb2098c1310b762a3a3f6cd891b260d0c5b9430f861e063a3eac2691e650c3e1898311061e2aca0c7c31315b6063c6c8401d803a33f23e8c1e126651f3e15e82cb1ffd19f602785e317e10d9e1b38c1118360d8c61d431f8cfa0842067c31f15d9008e008802302a2436a048c19f02be02448fc401d803a003c06747c78b42168c34b47c19946328419d8b4e8f7f09549c180a703951b9e02886e68f7b095c12a85a322b91ee649a91bc8f6f1c3c91a82fa8f6702dc5ba474189021d02063c01d001e031a066c0cd1f4d1e9601d820c8f43168496147958e02462a169c5eb1de20b4a29bc3710a6d1e2e3859052845708ac7379024845708ac8238227203508ae115822f2031065e0cb81671201012e240804a8f070a1c625828719511dc6240938721dd0f5e97983d68eb33fa47f5869b1fcd1d5e1aa87d726a10b4e0b69289223a18aa167c14b0325019e074885f0d2603a403342c7993217fc64342c599ba055a109c2c504260b4c8b482ce8427084c162c2c5057a1d5c16482cd202e32b482042c5a07a218416282c71fca32b48254757a07a0b2c7f146818b5a454a169c68105a60b3480c4681a0960b2480f421384263fb441f800f0d01084e02293cb0b4a084a3aacc491896) (ReplayFast.packedGroup 6 0x251c4a18d31189634d43d392190dfa0c840ac91f31a4a13643938729025a0da428a84b10d921b4436585fd0fbe1c6417183a10eda0abc31785be81bb0d0c51840cd86de3294147868705a20e12004c0091af6002444d406583b60e12004c065050e033400480dd0ab6094441891cd15a635fc2668c56819b0194143834321fe037400480cc81030dcc1ba852701010336240942f106247342ad8d31099a312a02dc25d00b501b61cd94168013019406e848100120dcc385947b230e1d841438677004613642a7874309fe4c544178831107220cc88c87e30f2e215403680cd08d61b24924872f246a14842f2892703a637f417d906a819b2ad44608617161611e4301806f161e1a8c1ec81050c9a0e4c056892e80db03742408009230e136498a883310aa0dcc032947b0cee0a1c07a81890d4e17e43c5834310ad019600480dd090209444188839239a1e5c402815d00ca0bbc65a80b3020a01b40808cb5016603d46d88dd3061a4c3c26c82f50199040641c8797196a0404069808085df0d4c65140658012037440280651bca002406e806506a632ca032c373194a1c2c8c38b1507ee008c26c854f00ca13fc1a982ef01a6074c19f84e90b6a265436f873481bb03741468a3101ba0a34247418981c220cc42a83730e1651ec4cc87310ec219dc320872f246a148429f854b0a9e17e439b85e5229e074c35386910ba2112c2fd416382c6292a06ec0dd052628c452083411441037642880dd0c320dec509818914ad0dee1bd8189143e0d04623418981c220c48e687ff0a16156ca0f813506421cac26f812d0266062436482e509b21924265851506050dee515834114fd037630c800911fa201469880dd188e0d4c63a40dd81c220c43ff855b026a446c1bd872b025a04cc4bb89791b561b2426c83a301b91866070883310aa00241b9870b28f626648c287610cee19041fb872f004614fc0ed85f9237e179414e86a71d5618648e3485180120dcc1c281db10a2277a47ec37505264562428c34313cd1e364ef834113cd1b8e07a8960847f08fc494409d813a2542362c22512390836020820c865f12e419743c989da0f2217ecca505f906fe2b481be8cfb23f489f41d983b22142335c7090dc5035e06a80d6832f46340cb443d846219f2169c2d326f90f26271873484d309a421e4001812a00021c5c66b2649084e15d821282fb038441891cd0fc61ffc4179119105a142c2b8847b0bfe47bc0be83c883630e2c3c64163a236284a0aecafb06a62ae204cccb1067e34ba004c0091af6226c004c98b001232d41468ad301320a1c4c88d1e8133038441891cd0ab60264143815d1c562a042668c9e82bb35fc4018c56813315fc1b78175051a2b4c38782fb1a66360c520828712ca038441891cd105e44643d8882d0a16315c4bd806b09b21dc40b081330306013426f815d013100264c5899d21fe0024251855b02c606c4143939e836316e424080e110721e5c0358105068606cc09a8d3082c7288451f82870dfa507c508400982c601444cc92350afe00220b1c999273e06c4251816301c220c48e6850b0ab625f4278935f1896080c17282e120d604b4362903f22c634924beca31130e28ba004d39f06861c3c17d8a31050e12044a180e110721e5c41891cd0fc620bc88c850b12f6312c26c806b02c204cc1108771020a172c0c1897d009a0574004499d93160a34a28499b86a62902490c6211241266636486eb04421362177c55b0166120417749918ab62b4c520935f18ad262e1a98989867e34ca40fc4ff0a162a5a1e4c4ad0266058440f83c90305260e92e8982930f4ad492f4445888a2e72288c51106424f9a0e8c16903a24a2a3fecab9197e289462387fd19a126166fd8ca517a9260e92a8db08efb497460246e982d21df230cc6e90c3126061a98c2092ff1ba436f44d58a0e13524bec07108f6180c8f1497b8962145c43c481180fe2042308c31d0c2125d63758517222117ee21685fa92e30c748e3496f8a2e4744396479d895a157c3ce43a582960e92452c6c90da622924b6c50928a620b44b4ca6f12d1229645284d892d7462c52843a38a2a0e8a4b4d31b1a3d179e61e8c1327e230b21d0c51507410e962b683a4870f11fc03687ff0fc647341c343d58bce05fc8f5918a870f0f541c34967867a2be248cc07f1231258e5e98bc314022ed42968a9c91d70f9499148bf8d061362183c96111d601bc54842fd860e2a2417e8a8a862302dc45f4307860e0c445b8496182f601ac475495f8d761cba098c4b9194a04cc098480b9656301c59a4721978632946f845739b3214b46d040d9a3760362296c3b308ce15cc288815f01aa40e406c880b0e4214b242fcdd91bba19fc42f495d8bf2444246ec99b194a23724adca4f194a27ca4accd8d060236d2279cd931b6e2c1a236c46d0cfe13ca4abc51f2699214628f931e88bf02e422f90d902323efa279d37f10a111b633f846d09e525562d585ad0e8d030620180c11091024619080b301211f563ea8f02800b3c6c00290468fab1f54795492b925601ac0378b08925729ac03889e481fb287455940fb81fa3e5407d8f4c81fb03dc07e8fce8be711dc50b44639de217cc02a8c4f08c624aa4a9c5a10b5619ca4a8c0c70359253e86d91b880af015c1f341258baa04924a6d37d00bb17ac627805f00b9))))) (q (q (q (ReplayFast.packedGroup 6 0x43fc206c831239a20bc3d8882d14de067c099815f257e29ec8fc4407a65a2fda1fec00901bf037c5fc436ba6860dac3bf43fb987a160c616431983fa07dc43d400180020c641ebc29714610dd61ac924715850c9e14b8a0886330004160c297091d088692e810c837b1c6c1ac838483770d0c60941a18676361a0aec3511a01000627b80010376057426c81bd1462136487988310ffe13fc0d08d330442378468d86d3083a49bc09687d118e508860f090f3106200242ad858106a6088420e812d0fa251b40c9819d00c6446c6d5847b259108861468cda8343078426c90f31062068414682211bc60d4c66c42219a660d4c66d8cd1083a11eca0992c8837b38d429284c10d9220f40968a31028e07840b0c28d0fa208440cb415d844206f426c81bb21e620bc88c815d15ee378c90c8de082bb136415d82c121e620c44c789931bca2bec0ae816085831364879882f22322b0c90c8d30844306f40dd80010012160411081eb13be32ec1c2422185820dc411083851bc60d4c8db42c189b20b041a9844515f636c48f282f1852631d2160c19f09b20b04660835923ed0b061468cbe84430dc494e83850a7e152c3a2828d126a46dc08f81170a060d4c219909708ea37520dec1bb001228240048c2106a60a345f34189801206220ddc80d091d016e3158c4f0bd618948b9910b002a20fc2d1805a835731b46e24185801230120bec00901bf0d0c602407386862832000c4d90002037c0398d31111e3402039c0df00e634d20b0d0f31062473441791190f6220b4537819f09fe04cc110815f257e47e40b08185026a06ea0aec5ff044205f438f925080e7037c697800101be057469880730356136427f92551462068468741ab89b243cc41887ff0dfa34944328d3280e7136400080df02ba34c415d81ab078e01ca0ddc6cd0306013404a81bb28d101ce879882d09fe495441891cd105e44643d88a6f033e156c5618943128e04cc110815f257e200c8fc81610d9a060c026809500e606ee01987770f5a1da415484ae8357136406f80011a621bf4561817d1a4905760ae80df81be06ac92e8a4283570a3492e833f196d037e06f8009140d04ee0048c0281bf0a34004833f17c1000626c800101be06ac0dd813b14b6362c0f081bd209904ee26c84ff24aa0b040f08a45149604eca1b86b2858339c482681bd1b0906ee0d580df000213640048c09141204ec0f08e710d9e20f482682c1208506ae06f800109b2054c0d590f3106247345618133063206f468041ab80122a8c604813306e9062619d8c0c81bf000406f925d0355037e004833b06863032000c4d9000203ac51881e10282051c69a84ff02ba43cc92a882d10621f8c69791ab03c2149468792d52186068494481891a4a34cc625831d00c6484406f840708f6180c39d83d68313078429292d503424a246928c4b05e234a20aec00917f103ae086800906861df2000c4d9000203ac69984d9000203ac0c48139851a0bba075c43909fe00240d2834321e620b4417883114de1ec488c91cd01d6311458f89d513ae491c0af813302c247e495f83230066013404a83fd0ed503ae004877c800313640c484ff001206ec879882f1066446442a81390002102422e80eb18422bec6f184451bd2067c4c1899902c219fc423885f082a057435040eb801213fc25680eb18462bf40cf82210e9214d2075c4ff095a0024075873b183a067c29a4139801243cc417911909fe15c409c8af11bb630646ec8dd7026605840cf873b08ea211c206879c837713640c484ff095a00240d281bb000243cc29a882d0e7e1cf45378c45163e0c9c9334189946200241a189e7141a2a041b2924680031364000828d03110dae3ed836a8313136400490f31066215441787b105de30846f18cb5088a37a433f8469262e09c435240d786a6337a000c009034a43cc416882f14de1ec488c880504be0d0c0008c45163e27544eb9247257e057c099816123f20c8c01983fd01ad0006879882f22321ec441691ab034a00242ad925d0e7e2a9461e8911122a10fc110816123f219fc8e283fb0b961d4c00087050e06208209cc4ff001243cc416882f106229bc88c91cd0312097c0dd8af1183204cc0b092bf221e02540268033017604e406d41bba1e620b40048343186e06ec70f4189900a37641a98cd48013329400481891a45112e0a586eb097e111c94f4189801206221fbc58308f6180c90543b992d629521d1d04d20860ba481543a1a82a3fba004c00903ae0ee21cdcf0b1f4e08e47de437b81ba29021bac1bd20050da63e082f7867e3402168c06b0ee10a964bd82fa8013002427b425195ae0d0c56e41db994a50446f64189868622c2004c009194a34f40048ca528150576290895c820b0cfc45c4065855e0bda004c065051e0022080cfbd1f4e1c8c7e1406580ca262465a40cd851e0bba032c009052a00246528065052e0a3c04080cd01c220c48e68343020204142e38353228504161a98cbe82030d4c51240cd86a61f62032c0cd21fe038441891cd00ca0d0c08281010eaa171c687410580120d0c07a855b13321cbc30d8353051e1ff2032c34300c904060808db3054a379a080d2cf1a61019602880651461033600490ff06de033403280dd0686038441891cd0ffe20bc88c836f03f205d4173850b0afe06dc2ad8ca5063a) (q (ReplayFast.packedGroup 6 0x13240b984c707261b24240928f1a49035665f8cd10f2a336205dc57d21b60dc438b89c30a6e467443f85f50ece0f12053c827014712042ff93471061004e0368013230e0d0c051804d0ada156c561850b01c2057c41892bb01a603541a980a7221634a2053c0a70f0650ac69840a799b633441c38cd881470024026855b154626040708be710624734143839080271604004804d01ea07ac2ad801306860d4c05183750709028e5518c1f183a308c5f38803050e2f62009c009009a01b42ad86eb25021314396812d07260d0c06d80130116142c21f408b95fa214c57040138012013403686eb098a4a04096872d07260d0c06d888d0a2e0e9c00984cf0b0203d40f589750e1e0dd413e82f305f60b5c157815b02ee21c404586470e8e16ac31d862707f20a1c05d408b880601b426280f5011603cc004812d0726036c446856d096202842a880a701460d4c05d8287050a453c21184531c0651c429c80f71e7d02ee55c8cd10176336209ac47d00e5036e5518c1d182a02ee877848100e7143c4184069899e1a1c3759281267206a43358145057101360348d3300d20134518815d03c201b40a48519074a052c0b0406980da01cc38e804d0a1205f492e9453068620b4537931b01760a5c03440bb9502228c52680950676292204ac5370a3212c44e185f503c60e949b040698a12514c4168a6f263601b428c834324ba12c403481a103c24b540d88c9f062e36a2034c1e10a12514c41887e30ffe1c74036856d0992052c149921f059e1b240b981ab1a36018c3928db908f647aa026c0691a6601340348a3105220bba034c2c1009b013469984f7017601cc026882710621ffc0368069012a295452582f527e2294204ac0090ab6160409a80db0f4e025209ac06d0012160417a81731a3604b409a809481b700242ad85811b56374488d809585260672034c095017601cc0268827106247343f1882f0f6206f4036856d0ab601a452a80db14a21e9c110932b0f064c5c1388a2481b701b40b9812d026a0d4c3c18a2080d3491c1ac815f00e6209c41891cd0a1201b406d80691a49036e92382e7104e20b453792bf02be20c48e687e3105e1ec43a885090812329406d931703060d4c015836a81b701b42b6855b044234ba05dc04d158502560398009009a209c41887ff037a01b460e8aa31412308404a8c0f05ea4fc460a409580121b546048c1d00da0dc404a851502e60e7c2628497025a0b6c09a9229197a2f6204ac0090ab630543d3829317b1013603985090312514c4168343067625a4685818908320d0c520924706b2057c039850928a620c48e6806d009a01a628a8173073e131424b812d06b901360398d7b0a12514c4168a6f257e057c41891cd0fc620bc3d8806d0ada102425c855b1a9a17fc23d8221262e060c026833f012a01a405d87810efe1fa43c380db07664cac1ce83d2831306f4039806d00120d0c5528189141a209c41887ff05e2304c17a85e685e3002461e806d06e20bc428a8173073e131424b812d05b604d49148cbd17b90bc6004855b185a1e9c1d8422188f617fc39c850907a906f6039855b037a088452c8de315f637a440182f0844306f409c8a30837b088403980090ab606f41a18aa5187a311440183b185262f720dec0090ab6160450781eb037906c62be816d0a6e1c5c96a887880e701cc08681b11a610d760c182db00c64a4a193c33b1b4906c6039810d112904ee2d38892821b01b406bd18709ed01ce06b80730362035c086807380e604ec14b8a5a82770d0c14b8a8080e701b42b6813b211a0a5c03983b714b101ce004925d00e504ee09d925d07ad04ee004832700da00241a18aa5031213c43438c1281af035c09d81b19c560d0c6f3413b81ae043609d925d1a61035e0d880d7021a0a3452d41b186ba4974699835d03620ec21dbc35114890ec692e815c83630d7492e8d2f00da4a0409686eb098a156c1ae925d08123494283858308f6443c41688310fc606c44b7870f087d06c68d585070e76067c2ad857109ba135c26d83b3076e4aec3f08753012a036c31981b086bb035c036856d001205f45048c2106ba42341a88c0886bb002460e806d1546142c070882d106246ac3f1840706a2302437584c5182a11ec28b86eb074e0d7448289030e1e25bc1d883b30cbe3064244887081af0f0440280d71bd10f061e0925d19460d4c69943c180122014610835317cd0e4660e8c1f099a2f62036c4d900da21841e04103987a304c620925717b901be037810281634974707406d80da342c1a18d0100db02c469980b107fa103419f8cb5051e136427f855b0002161c4168a6f2636347c92e8d830fea35fc19f8cb5106621546bd8481050e01b462b40b186a602c41a1828f194502c61c883fd068634bc26c800106860bbc14384ff0ab6161c41787b1033e02c4419885510621f8c3ff848109fe34c44a18c4b0da61e6430092210e4a1aa437f86fb0cae194c327936887230ff42068439033e156c26c84ff0002161c4179119063220cc42a80f500120d0c21f8e351d9617e4222835928f625fc33b839128022632222ccc11a1d10fe43e8d34887300041a182ef01ea0a1c20ec41d070639c220ec16d0e1e1e4c17d841d22d21aca20ec16d08c64c9a203c933080d103626c84ff00020ff4879840d15a6136427f800121e6) (ReplayFast.packedGroup 6 0x4bc51b4163834a04be39e812e821f0064053912b0a7615e42928ddf070a4b148d1816306fe23640ec81cb0072043c41d83e50aaa1cbc16e822a825f195c097414196ce05045008b3317aa2f3c2698b9c828315649c940a7803210740a080a702cf00246ba41418032029c0b3946f0282052621d83848283050429292490d7e1b9415c83a30291059e00480a796da00641478163014e0c7446586e682c7006429286bf24922d641d1815d05b21b3a053cb6f13da2c84028cb6716b2479c5b44019803205e45b54019803201449ba812d0e260dbc1b8816309b2059c0be8343180a147c053417d8e260dc41ac9375025a34cc6ff8d3482cf1c4c1b8937516da0d640968dff16dd058e66e8050814f06946c186fd275e22043d88a411056489c6b194891ab101460b18019289200641c280e116da0d641b8805116ce0dc4590855923262dba028cb9f172e4b3c5ce40198f06029c28f857902ce014400c8c0280a3029c28f857902fa00660b48be327ca014446c81d9007205a40e68d8f28c246042a0801901da4e8c046417d82fa059c3cd81bb181d05f6053851f02ce05f459888ef11da06120bec0a70a3e0a3c2bc817d02d22f8c9f28183119e061602881d0830705a428f857917c64f94028830b1b1e234c47a88e927c20d8c30090b282fb059c59040a7814e1e0a070c00901c103ae1858b670ab203ac5b4416782ce1e0a0bbc863001224320b3c16702ee05e64278d7e82ef2dac0b3c1670f3605aa0b3c0a716b2050c66e856b09b21c041858b6d0bc22d6c5b093db10cd029e053816396d600246b940a7851e029c004879b01b5029e0538b5882c32ccc5968559165e27a45918b2d0c0212048f040a796ce029c5b4415da0564084113904c82b32cbc5948b33101627a2025c04b263505361a18b1a80cf1284033934a8297002474d4149868636ba0a2c50b0b8e473ca1341398dfa04e209dc7f9011d04e6284860124c2509a09ac9db276227a2086cb9f17362e5c5be86351649040e984815f0f7503de1b28363164503ce37e87f281af035c5ac40eb8e0218043a040e18cea34b206dcdaf068636fa06bcb5b06c62dba066cbd30ab2033454d40d59e8e3cf425d8f16819b2e245e6935f13fd02ee5b6855913da2d645b4935f150d02c664a806d1691029e88d855b0ab22db2051c5592235025615a859e811731746318da30c06365a039c70f05490136172804d05c501a66348c8c80c30184013406585ae2284265404d85ae4c32009c42d04b610ba004c069030a01cc03480090116029c68f87d31a150026032807300d225b40398065001201a402680131c32371498d829714de1abc53f40098012013403480a31882142404a8c3d002630cc67988310ffe040c039833f050e32d2053c07300d2013419340a381460254039806912d9028e04a807300d20134009855b1c32389c6e28475101102560048069180a022e0348073065a019604a80730ab6022c420806900da01946c14095811601cc0348095104e20c48e6833f196a1e0c569815f2486290204ac07300d20cfc1468cb4811701340348d7e80e734cc034c34300122fe41a1815d06860334045807300da052c28c819f009a004c2ad80691a62486c41787b106a6028c05880a708ee02d491380951a5d02c61a987b1033e156c5128b5119b211dc91380958cae21d43f88529221a0252053ca5502c6292c10193cf0e022404364816715960ee2051c06d029614642ad81e128da065c89f84170d920a3406a408b868601b40398065019a022a032c14b0a3246740b684b10afa05e438b83710a6e21fc032917d043e08f415682e50dda02ea045c06900e601b428c921f03c20134698921b10621ffc41788750f6220b48d58509033e156c6978a311a6a11d432b922701164d9a039c34306ea00242c08385027207aa034c0131a4d013603680d701d634cc075806900e600240268bf881171b2404a407380da222403686eb00d2145c0098073267219ac397906b0c26186c89f84cb029a0a3c108407380d203ac00980090ab601cc60b8c23181e2a8c60e873b0e0e142c23a893311f101ce0758069033e022c8eb80731a6902563f8812d09960e4c8e04073801224ca034c0eb02ba1a1c036404d86a2362c4298d84802713dc0398d33014601cc036804d002601a492e8d7f104e20b4537931b1a3e052c86d80951b050136036804d002601a403980a31a66160400480f503d6029c4b680f2814f49749d68d8281470614039c01306860332034c28f00d1004e009804d00da15b40398519088e13240a584c70d9205cc1c980a31bc637940538dd28147156c004804d002601b403984470ada1324364814b02e61464263839301b6436c07a80a3012a02c4413882d106229bc98d8d1b0af64a3c6dc40b19c4e382c26a8dc48147156c00480db24ba02c47148e2b014620a206dcc41187a30b405183fa80e7004c6998013009a01b403980db01c205cc0968d7f0a12209c88788310166473465a878302b22b4a079c009027503862ad8d7f067e32d43c188ab15a5036e004855b154a310461e80e1067e20c465a91cd099a1e0a039c013009a01b4004855b021a1bac94084c50e5a04b41c980db01624974414847d00e62c7a06dcaa5185a04d41fd4013809a01b40098447068634c46978827106201b428c814b0ada))) (q (q (ReplayFast.packedGroup 6 0x14c037806b00a2006401c81e5051e4a7498e805f0a7e19dc274859108b20f440398d7f00d6079419081651e6e04ec9fc40838032006c01c808303be1faa041c019003600e4028805300de020c14780f30945020e03581e5051e4a7498e805f0a7e19dc274859108b20f441a180739a5e34c469483210c021fe4053406f803200e40f28ad3003200e40f290ff0035014e1bd801a80a3006401c81df03ca006c147805300a201bc051816a80a70e0c0ef81e50af201cc28e870b26ee2094029873480e705ac0f2807301060dea051c06b03be07941848f37011e3e0434a8a271f4e06cc05a818117fa48246ad408380d6077c0f283091e6e023c7c0808280df01bc5204083a7b21a548848fd7144e00a47d3917523fd01ce560807315a50206040822d0466421c30f906881033ca47a182270c3e3c92039c0cd15a22b3c30080a721761a5495c9287159101be5178a0710a6290a028cad301062b0201cc0e100370a3c00d402593e6280c09a89fe803700641c18073004a006400d803900de1ed428e870f0e6a077c0f28a8713da01ac5b78051213e45ac08582f31e523cdc16c805b844e3c92028cb2100b63cec0288fd880df07944f68a8716d601ac0ef81e5064201bc0408f3680e700641c180728103427c08540738032006c01c8579004a01cc387851d0f6a1cd42b1853300ba0bcc360817080e727b40ef81e5150e01ac039909f0216043c79b407383ca2a1c4f68b6b00df01ac0ef81e506423f5c79b808f0d2a442446d815880730064012808100720a3c5b38b6d03d60dbc2bf817513da028c03984d90e761c3c17d881f21e620b4418883923561f8c3cb8a8716d201ac168848101a6074c2a4854d10f214840478b5f1e7e01bc25440a381462a745e58bcf17a60c8409c40a396ce15645438b6910062daa040c01903ae00e45908b6716da1564764405b86ca2d6a01cc01b16dd009600d80250032077c0f28b5913da2dbc543803916d9014646d9109011d00e61848be90e762c8443991a70f46034c46d91fd22122d7a012c02516ce0a3c05d40258032075c00d828f16de27b4590805116d9006e00c803906e21c5c14781f900364a740f2931d0a7e19dc02f84e90b22016c2da87350b9e453c245802480b727b45b5805b16d1017e94e87450a96151c98e87170afa130c98093850be221e402f86910b1e114202dc4e902b6164402d8459282d016e42c87ab24862a1a00dc0390032006c04081ea803700e43fa8537113a0dc40fc828f16d613dc98e929d047e0abc98093850be2151c3a2801b00be1a442df835f00b6082c5d8804ba0f242ec1198f428073006401c828f03ca2f8c2be804b0a3a1c2c9bb88250e6a0e0c029c4f712fe461c011404b93da2d64025870116d5012e5b58b69150e1fcc59040398032012c0f58373051e00e45008b8b153a2f2c0a28bce807300e4918947b09ee19dc8c384d90046157c5b390f31062473402980a30b8e234468d861707ee2e02051c8a91532185c1fb8a9080a7222c4f889db13fa185c2e189f6809700640eb804b14022e2c5ce8b3317964c6c1b081a7289e29bc6608bc3105a136494d92030a322ed45df83bb02e60e7c242819107d1012e147801903ae012c76584c1070648c4a3d80530e86239c4728bda80a713047658e350e1614940eb923128f613dc2a387450bca453c8c3869109b249e4879818d105a253c53788c511aa4c6c468404b80a6012c5c380eb1791012e02980a317122f34598804b1735028e0b0921b105a29bc0518d1b26362e62051d21b1066215441887e30ffe20b453785090ab21204300911b0d521a9c5be86570cee0cf40d38b8316e22294392922109be2e049b18cf91709014e4f889fb13fa028c4ff40198f06014ca24805302820a3c07c812f0032052c0a6810315a630140ae88bc8207053487f87eb02ba03ce0798d79020634ba079c0f3109d05768d187b5205a13620a6c4a31b05052e5208019025e03e40a0828f00a6290c4ee8a070e76052c8d18fab0f6a1364364850502660d0c6378a550cae294a0a5ca31276228fa0a4cd7f01e635ea0a0c0f9001235d40a580f980a600640a0944913da2a1c03580f9258a14743878735125a3c8207ccb6b00d60c8478d808f1f024f649398fc9144e3dbc07c8b21208a122c46d4141851e04bc0299449028104be9d68052821f0c8418a8b7680a71e0c0298148819b0c2c56840a7811e0c0c3158f3081072b544298aa080a7014c00c8cdd09b2020c05382b1026603340358fef1e42459491d40cd949a0d0c52540a7814e2b9c1a18ae0814f084c826830b04a2029c28e93770d7e0e8c16c815c814f053457c408381062d62029c0530f0502366bb83631a59014e0298019011a2d9c8268309162e0d0c57a408d80320024041d04d06122a1a029c05301b62e1a029c00916b100e601c89ed01d62d6201cc0cd179100663c18019014e020c0538019070a468c26c84ad258a44ac29d85790a4a377c087812f06fe23640ec81cb0072014c046816307ca1fea0b1c5250e6223ac397412fa25614ec2bc8525070a0d6496284590aa614fc7d5828f0aea2f8c924870b1d964cc441a91910c4e19dc41d913907b6449c0968cad02b60a14056812f180a29041c48d58825f04bc5fc8c0117fe058c5fe412f833e04bc1c483bf1aa104be5188a3d1472) (ReplayFast.packedGroup 6 0x2aca040ce1f1c3a0d2c32d845e80fb117c5874067852e0a4c0a781e709224b1403e927300cd01f60f38491258a02fc03682970526053c26c800100325144315807d0ce2028c457808106a638a2040c0b101be17fc04080cd1921037e1a98e0e819b18042b0808116223874099807102be1b4c94b40b1993a2c7470d80cd1c19028e00c829703ce12440a7807d0ce24b1414980bf00da136400094510c56028c6bc8d55159e314c6a48c01064240d2051c0a30cb602c406f8603226e315206fcc4d0c02352a058c08106a63532051cac91aae441c6ac408188e2196c86a406d852e0a4c0f380190346203c0368491258a18ac32e867116be2dac5b0913716d101b614b880f034601b40a784d916be2db45b18b61030e2da203ed2bd01d24554259406d8346053c26c8001153e141414b8bd105262d3400c9451176e01c4301880f17822334238865b0fee0f62025c01d1c4e1814704401d8c02028a000c2930dae0a5c00c80010ce226dc025806c8003012c00e80f918a207844ab807d0001007600e80810032012c0f0817702d21efc0d287a5028e0002040c1f5023a07641bf401d852e012c0f08019003a19c436b837306e205dc0d1814f0286136431481f5206214fc08e869f02321d7c0c980b10cee04b459f8b3d250a2d0200ec9b7009607849d6801d070901b607c8c50803b0dcc0bb4001803a000408c81f500d9000600e84d9052e0a4c02581e100320004096806d034626dc31480b1167e020432e8b3d08b2124425383f5168102c614b829300960064a2880b106a63262058c9b703460a4c025801928a20d4c6478c870cb602e42a1406d8526012c036804b166d01b60368c5081032d2c59f8b47167a195c1f0400189b20a5c149804b03c20064a2880f503264cfca36811d02ca1f2c108824903a217740cf81950162020400080df1762075c32a408181021d3c32a419583c2064c08e81f482cb07840c24081990632242388c92803b0074149804b03c2053c374921f02ed007614981e102ca04540c9801d0101037e00080de82cb078400c945105261e940754081809603e436d405b8b52500a025c01900b602040f08525032608949918077052e012a0aec27120e2419c1168f22827709b409d8f33044e3c9a09dc2330452420203bc7ef00ed0486090826d1e1208cc7d141219df63dec1168f7e8117138c277819a8103022c0a3805b052e08940f0801928a2012c10885a10bb2174c09090e32176099c040913d213904860f08019044a0a5c045805b009619240a382110ba63a5c0c982d7059e51440e6815d12ae40cc0fa821b02320e6c05c8c8b074636ea00ec019136e053c00e408b82760464090805b03c207c409081e3052e00640459450827704840f1805b052e078400c94510276089400c94510c921f740ca8e9d011504ee09d91c9030609ac13b906c8243016c14b822503c20064a28948d0c5606f48e48183272a125c0b2812104024adc83641bd852e08949ea8019291a51440de81eb84ea05120f1c225003251440f181eb21fa41e20f5c1ff04da334c12d90e283c7089400c94511f7a09c413590e31b8e41e20aec1cd00da057430186011c0d075e1388fb280b7045411281e10032514402d80eb21e2074e00c939c82bb229c711405b91ee07841c281150032162c0ae404b844a016c169804b03a608d411b8f3683a7490483a41d1822a21aa045c22501160d340e6c22517622f343018bb2837b45cc9ca862b077a10a42138e6a837700641a99450836309b41388f7e835738440a441a58032248ca2841a186260c3c63e419f8a4a1cca0cecfc306563ec20cbd0a31ffa12ec84a419184fe1922041c27f04764e5a02dc08307c608b402d418980320624a28418d863a25cc33685b70c7221da0aec01902ba51420c1c1831f0609c483d418384da060a0c4d02104c240ea0c2c01901d651420c1c26b1f81060600c87bc82fb346c32d86591b7905e653980b311e505d6579945082c305840b9cca5119505860b0894a819303240a44161927607ec0fb81fd02c20b2415e906e82e31964192416b8b4233a20b3c53f198905965ab801906d1058e00c858a82c30064a28907504c242420aec38301e5056e83581a9292208420acc52522da4b6a0a6c427054d052e6e68dc9072a372a0a4c285088651420a2c14520f6099c836414584c209b48504141934a3294474413b9e163e0c11b8fbc827340bc7f0817f1e3104d6135826520d904be1168f6a81f3002407c8b6c805300a451f406585b20192087c649067103c62e980f082074a543dc40f9803203e40048b4e81f3002407bc34116b503cea3f8f6881d74084830826f1ef1038607b8b8d06c22cd206fcb3f08ea2d1a066c4710c06166a033c62d0a7a019a00cc28d003102ee4998ae8814f17241cc40398072290a035c06b23290086a26802110dd028e3018e0a8107420c794823320d101ce58d896715b50066143801880df059c5b6405f96fa0c345cd405d8f9e429c8014053902e1cd2028cef31db612ec7444039a786281a00dc2e502560b8200cc01918ae006c00c85b880372cdc00cc019003600e40ef805100a601bc02f87b50d92017426c87af01bd017628e85630e1e1cd42bc84b10d0e19ac147838300ba05c202fc0190072077c0418c050106014c037805f1b060a3c0a4405f8106)) (q (ReplayFast.packedGroup 6 0x7cc3e540c1859e100410080c104ba05220d3c0f506de3294183416f820a0ccc098c1df075d041607a856b093204141ff8695026200648d2868309ca44a484f816e826303d4098416f85021dba0b4cbb5194a37aa082c10502d203d4077856b0932358c9038fdd08ce35320b4c0f5122d059e1338f0e820b03d431b8169020a0d4c5b5410581ea05a42b584990b22147c34a80ef02ce04147ee816f08ce0d4c548416f86a62a520b4c56b0932164428f83af003207a20b3c69506a62c845af852d16c501ae0358ca516da05bc035415fa34a147ca0c410590322a82035d1a50a3e18dc0358ad100d6028431b8a3f00d618dc1b1806b0c6e04146fc8353174d04162b592070cf218dc24c88bf17c62dac09981a680d71264341856b240e19e403584d902be04cc0b38169020a2f8c0d3c3531a9a358c1c68c04820b01ac082816980d600641b4416780d602840b3801914c20d0c527416780d602844cd415fa34a147c1b0806b234a147c44f406ba34a147c543806b16ba00645f18b2506822cca035c0a1234a147c27e856b240e19e431b849902be06dc45f89630abe1b4c46d829500d60e4c25e8813103a29bc3ba81b9034e2cec2888b9080d7469428f80a100d6139c24c83af00321a0c1b98317018e50340b3866502d20dd20b3c16706790dd6268890086e715ac217854b067b0e0c3b041b7836e0284098d1a50a3e07a41d740a18ad6084c8f8833281230284164406b80d602440988b79067a0d245b9433d812204c45bc863716ee2a242b58499101e481c45f868313de023c36986f30dc63d1a098c499117e0cf431b84b902a61bcc2bb409180d618dc24c8131101e0ebc34181df09b20d341a98c0d18ca2b7452480911b4904c619e863703e604c20c7c5770b3e054c0958ccc80d7126431b833d0032084c03541318de6054c65284d910d204c2035c6830d2a054c379818f011e15dc65289ef15122ddc0358b38867b12648a5833d04020304109894108610cf68a5833d04de10c20c7c18f0de6023c4348f3506df22ec470436d8da644d21b5cf470e9a3d12098c18f200215dc0988b7286d3502c69e41a19e263c3425d8f10831f06840c742a9a18e431479d83cd1f59085e22a845309ca4e42003c3f10f5a085c15480070b3a094a1b3ce2f1c621542033c5e500cd068615d86c503410d8e00c8d3a86c300645624357803216ea1aac357194a0d52118c5c10bc608c4303435f8bb207c2180c2fd151e2dcc1808b7e86670414199435d8bb20d621adc5c922b50cce1998b8f06822ea2199c34906662e7212fc5c5079e10f2026c5170dd6013417182e50c4201920d5c25f0355056e12f815a86b3097c8aa433f84be23220c6c25f0319016e12f805a867b097c87e407784be01da061c0c328a1043e12f810e8207097c081432da8825142026c25f0099006600c94508657097c4a9432784be204201bc25f006d0c7e12f8918863b097c4b940c18182514218bc25f24010c5612f89488213097c084431384be246a187c25f1d310c2612f9396813b097c04e42f584be50e2106c25f04190bc612f92e685df097c89742db84be22620cac19528a10b4e12f888685a3097c18f42cf90925142091c25f02450b2612f836c818f097c06342c184be4e6a083c25f020d0ae612f85028317097c0c542b584be477a131c25f04c50ac612f8ea8855b097c94a42a584be31fa14ec25f06b50a6e12f948c8533097c882429184be4db2147c25f0a5d0a3612f92e481c7097c071428b84be4f42144c25f0b150a1e12f8cec8493097c124428584be4e62141c25f273901fe12f807e8503097c9a7427f84be3bd2139c25f197109be12f8dc684db097c9c1426184be281212ac25f25b906a612f81a884a3097c32440a984be02a2121c25f228d08fe12f884c847b097c89142378506514211ac28128a108261049450842b097c10a423384fe5142062c0c528a108ae13994508407080ca28420f84be083a108c25f042108a612f8298844f097c14d422184be0a7210dc25f04a9084e148945084170a2ca2842018cce51420ffc25f0ce107f612f867283f3082ca2841f184be19b20f1c28928a10786121801d803a2da20eccaf906822c6a034c0691561075e79782651e1503f649580fc83a30064a2883031e7e116c19f8b51189634c456183211e050736133827106463e3a086c367001203840864175803205d2033c64500cd06f618e894e834b0c7448441a3863a33da0cfc31d121d065618e8662830f0c743304079863a01e20bbc31d0b1105a618e868482cb0c74a4b4147863a463a074c31d0c19037e18e8870819b0c745ed40bf863a2052058c31d26b5026618e885c81030c74436407d863a46e2036c31d0d85019e18e85be8027004c0368297003b006404c4013852e079c00c8013157619c2009c1a3052e019c349806d05260064a28807d0c56020424d856b06a60d2c00e90e104da099c009401d803a0b1a009d077213619240548012810301f403681a3052e019c34981e7003251441a9834b0102417c32d8e191c021194709407d80da01f40d1829700ce1a4c14981e7003251449628fab023a0d4c1a5905f0cb6380464780711e3d01f60d1829700ce1a4c03681e700020064a2880b116260d2c58f8b0b08ca2c6c7d58671118601f2058c1bb00d9028e5578b090c06) (ReplayFast.packedGroup 6 0x1054134820184563aba0f7c1fd090607bc1388e6283fb12c426c41ef890609c40e8ce470976395a0c4ce870366398a0acc1591d0e0b2c7624159859a0b54740405d896212dc577805c81c73abc071811f0541038e1e380a79c923a447478e7b012e06cc053405d896a12dc15b805d0215021e27584e30312021c07182910ba609fc1f640e3810e06242a284eb0a76138c21a80e300760a6c1f640878312056424a85450a76021c21a827b03873abc1328e64810f062404382470509021e0ac8427010e13ac27183ed09da138c9ee873509623bb47638ee71de60144391874d1c41021e0c48159092a125c25884b709d6138c0228151038613841f680870441070e16b818904c21514275853b09c610d42ec88f701420fb20c4c5450a7608cc11a843482c707bc74941598a8a13ac29d84e3085a10bc1f483e7049208da098c2470e6903ee1988ad881db03b410080fb03ce00640af83411ed903ee0768019026203e407d413180320a5c0ff41038f6627ba07dc885177202dc4fd40ed84b61ab400c818902c604c412d820107060a5c14a820d042607f4108800b001a03b4195821f0c7a0cfc35b825111ee1ae41f5817704de03ec2868101001a00640ad80f9086e46746b981df0786074207dc01927120bcc341825d04160e6c0e140ed8656087c35b825111ee1ae41f5817704de1a649c592ed02b20b6420282f301da09ac12f8f971dfe3e4c07d810284d73e147c38f8b1dfa08e43aa425f86063c141768f0084bb3e547d48f8905da3e7212dc1ff003108be45a84408263058c0c481310031084e0d185b703f9083600c85d902c60624098415f82be22dc5df412b820209ac83a907d0e4641e200dc1b9003604ac2cf810a840309dc100420b8012082c5d6847d13f1082e23b846f13ed080600c818928ba3de20f9c11527a5062600c93d303120a4c268418984b600649e98117031107b63ae86148387325c1a08c7083730b940dc41bf980a0d045fc41b98aee042a0dbc18f021503ce079801883630c7431c838f07fe0ae20d5c3cf10b600bc7ba41a79e82099c796412982520542001c003277505be87880188147028c0b7418b9d8608bc752412f92c62cca002c005050a062c09782711edd062e8249029045a3c72002c005025e40a4117905a825f000c1388279025e3be2030c4ef09d612dc030417b80960d4c5d841778bb20114108416f82de3e5c138909882df099c1328fba82d3079c9e9415f916e02dc500413b8af212c42b480a881a3010c00c81ff03060b040a2406981a20062021c043052e009400c93d300d204ec82e86b701d504ee034804302761adc82e413b808601a414b802500324f4c51682950e3a41749d485d305a243c2034c043052e009400c93d3052a28b466e871d02be04ec03490f082bf010c14b802500324f4c66e871d00d2060a09ac81b04e2099484740e98032052414b93d280d30cfc9d9404380861adc0f3802500324f4c0c181e500861aec34180230d6e1ac41c1829503ce009400c93d303be1c7433e82870492174c15a81770422427c10b828300d210dc1798591055e14f429f864b01d20742034cf91007201a43ea813504ca03ea09acfa31f4a3d447cf8f0303da3e82034c71d0bb601a4634830b15c9010e14a8019026a0a0c09a81e7004a00649e981e50e3a010c0c1863f031607f48bf852327d2042a0aec1b11f4609ac838404383ce009400c93d300861a0a09dc5dd037e4efc168413587060a540f3802500324f4c0ef81e50e3a04d412881230276206c35c833f11ee4ecc1f5830322623c1a0a1c2671f8104ee9e9827104ca278c850825103ee1ae435688f70bb20fac0d182a921220c8463b413583ce009400c93d301a30344098d1c91f35034609a8018815302a414680d104350486090813b02b9043e56e8a49181a15cc6d2410b86ae0bdc5ab4105857616f2025c04b058d040e017825e81ff08bc17540dd821e040a069c31902c10316106801880cf07ec033402380460582060c257003102be4468160815b436c0b040a1911a0a92035c8e303c1010e35c8182804b030402186370142009452f8a7f037627fa012c0a1018202b40bd804300d618dc05789f502620092057c0430142037405080c5018202b40218a0114c204c450680af14b10316062804300d615ac54091f113090316060804300d6031400c821314c50316060806b0ad60314021806b06a6280a062d1f106a62eaa060cca516da0d240218213127902b6060815f01590306021856b0032203c0a1878c815b010c56289b7127d010e1d7810502624cf4021810502620d241a98b5c8087010c24c8683015a030434a81050c6e04c41a380f50402082c35e808f034e14ac0b440438ad6126434180ad01821a54082863700d604c41a380f50d5a010c48980c50416023c0d38168818b1004341840304ae031444181aa818b100c07a89410289010e3568433085a010c3e383ac818344a427291a4815b05bc1058105093218dc0358131068e05bc100810b0182031405681c301a615ac2bc86830b221a5427181a701fe1e3c40381b70d7a190c0dc9225279a12ca0dcc6970f4205a61b58f3f0e42119c0b441b7820a04c431b83470d2a069c24c86830ad61ac4a3c852b0df210b41b583f30e421e240b4410ba5d6042a060c69502de030410084990862)))) (q (q (q (ReplayFast.packedGroup 6 0x2d605a8ca5036636d473e82e91cfd02d659f8ba3060a2e0a01ac019096239447238e4f006a0ca40a58ca5000d01c62a2853b0962009c3e5805d086a15242a3947d017208ac75780711cae39447238e4f06ce0ca40bf80ce80e301742a2853b0962009c3e58435017200f4364822b1d5e51f427684ef05f203ec0388e831c7a05fc75e407184563abc00c84b1004e1f2c20a81d100e2080c12380b505fa2562038c4b1027a2cfc5d18b8300e20c1471c413d994a14c40998db524ea31ea07dc53b003251f42a284b1004e1f2c21a80c301f6080c09e841515263294580413d9d6a38f47518ebd065208b455540b59d7a38e475f83cf0169030e2ee82bb0a6502e6a3e84ed09de0be42a485470a8a14ec0308087013e0ba405c82711c8e05fc1b340b98962009c3e58a8b15ca159405c8e56813f09c4728408784e2393a030c2711c990176119805d1d5e099c776405d846601040fb913d013e09d413685a30562018201ec53b0962009c3e58545086a07bc00c822b1d5e00f402e82370e9a062475c808586522e4a02ec4b104ba3adc2418329172900f625880270f9601746528ded1b9e164c01e405d8962009c3e593fb173a00f61948eb4804f00f40138251003212c4992854509d614ec271838b0322017201ec03d004e12c499285df096a13ac27180870716091c122808507de125414f82030dee1044776409b80fe17da043c027003200f425885df096a13ac27684e307160ac412383cb05561bbc024874d1dd9012673182711dd500f62588027264a177c0fb8545096a13bc29d84e30092021c01e83dd0136006437b86ef05ba183c99382a7032a030c0b1409b804e091c1284087809212c401385df096a13b427187350ddd01260d78049010e026c09e853b031612c401393250a8a0f7c1198432835f0124043809b09da138c399813d03163b1c7228ee71de608e439182cd1936080c6d2418b804e12c499285df055a094416b808503163abc15883cb014d062e013825109624c942a2853b04f210cc24a849304f213b4277823b05f60a7c07c838307422f2a04dc4b1004e13ac271838b013504f627584b109c60e2c013409b804e13842274087a4ee0122042c4eb09c6125c0424049804e12c427584ed09de138c024809b055a09448b1838b014208ec7618eb708c20be40438ea4813712c427584ed09c60e2c119822b1d6e113c757873308c20ca46f240499d8e009c2ef84ed09de0124156825122c60284158823b07960be413880939cc6393c72d80931c99021e1748dc48093026c02482e3068901262588027009212dc0438156813700641158eaf1b9e0ca475d40878406006429d864d004e12c4992854504660176370832d054101566f68ca5177d00b63a68e42804f017401681f90406006401382d705ba011404383c703ee13b42778233045608d47578055027a0be408e8ec31d6e397c752832905d236b4633809b045a0f94720413d896212dc27584e30bd64e849c686b105424df41f4811f269a054208ec4ed09de0be405a811d0e9a05f40e88e4f027a39320beceb51d4604f619482e91b61047676c81d11cc502d672881d11d79015602e802705ba00b411a82d704563abc11983c700aa04f405a405589d6138c1f383ed023a0174013802d040601544de8e92827b13b4271873301c607447318e4f1ca2396c10683290e463792071c4ed09de0be427187331db23af475a8ea31daa1d34049c2e90e463712016c05d004e0b5c16e84eb09c602841f688f7012609c402e802705ba0b5c050802d016a029c89e8eae8143174c05040b580ba009c76182d71d6e3a9417484ed09de0be416e84eb09c60fb439984611dca09140c58c6a8127017401382dd005a0b5c04384ed09de398c7278e511cae397c053874d1d5e44f417c8e4d05d205f46de927d081e371472c87230d76396a016c08709d6138c27080e2804f13ac271802707da138401680b5004e138c27583e907da177404382470d76024c151811f1c9209c412d8e908127138c275802707d20fb435d8247005a021c0498220814f099c1328e5e812703b408f8e9104e23922016c05d040602d49de822b0a76152402e8203003202d42778027223e0b6415d83c70a8e15147578235027a393c7288e4706ce0ca4016817f115a001a013c8f7004d01ee19481b3000d009e05a85dd0562080402e80b5040600ec16c86c9010e07dc9de801905760f1c09e8e4f1ca238b47238e571cbe0ca401a8007194a06bc6e580a7081e102c013811b12b5009e2588019194a373403184ab096e4b34575912100f61e44013874b01261d5a003c019000d04f600c82bb012e04f47418ed71d7a3ad40d980310c620ca41298b8f16761f3418d8448827b006415d803303a209747428ec31d6e0ca4003cb8f16760c6c182813d000e1e7a0e8c0330b921054134867a816b02d404384eb09c6138411980e383e60fb205ac1fd09c613ac05a83ed0ba60fa404383c70d76082c0e8808709c613ac05a83ed0ba60fa435d824704b607bc00c822b01c5082e731825b03de082c241425b8cde08d41328eae816b23dc04384b103de006412d8ca5031209743a68df51bda074465280b501360474530425d9cbe06cc742425b810e12c40288d53178e3bb411bc20d082a084e3a68ed8841b1d34731420b9db2398c019867b0b92) (ReplayFast.packedGroup 6 0x15f408c84a502120954110868b0446188c126404980a20064491876480670144024803280a3006403f831280930064184829327a500ce01e8513003200ac019875f263a1d0c37784f702b6091c11d81a4806700ac01e851b01e203b400c8049026a2f8c0288a7500660e0c2c787610e860156058802114ce00a47a940518032079c878404980320ac401e85130a3e146c076802b0f4209844b88761070600c4001829301462b3a01ec0ed17c60064015857d007a079c1c193d30ec21d9418f81490a7e151c2a5854f0e8613dc4b880cd04423e4415885910162008410285f1094a2004055947301be4c94024850d10363db40bc817102bd01269e9814924da04d46558a7500523d3c7a582ed1e9900f600c85950b3214fc3af802d0067006403f80ed21e100c60c9800313c6206a016c11927a500ae28e870b005600b401880330032088419381310aea02fc0c6838302923eac9e940338a3a00b4018802b05420144998803326ee1a24345807d09ed00d6161810a806700ac28e802d00620a8402893310b6605ac918829f26ee1c2c2be805500b200f40e58035038e012429d856b0ad200cc27d85ed0dee155c8938203107e052201ec2a1007a0ddc0f4919d24b605b4a238f7080ab14742cc93650835014638587430e8a184439a40358a3a00d49bb802d00561c2c2be92312662071c0e2816b0b66200400383c924ee14cc03383a905be0bfc0a44049806200ac150870b0a3a4d9201ec24b0e6900d638582410e6900ce015853f0aba4cc2018c51d109600ac41a9377005a00ac385851d0afa00c434192c50b22079c08d8111022e077429d853d0a7e15049189331006612342d9816b0dee1cd4490894d00ce089c055814901ce08240cf837680671c2c018851d0b2214fc99892c5022e079c0fa9377005a00ac2ba87350bda453c32881e302920a3c0ae864500fa0c0417e835309e500c6015870b0a3a046408f84a1092244ac29f93310b6605ac39a85ed00ce19440a4402d805614740fb81fb005a1a5441a81490092045c55f402d805a2f8c19a402d82c200ac385851d00620504019817311ae265c2b38035112e11fc0249115005a00f422589a0809307ec0fb8011003e20d4064403d932e140444b89070e16267c98c881301a500d628e802b02c200c40b98997006605040fd81f7002216a4385884b106a0eac72588dd0292268432b8471072a0464864403391e232944d3403182c216dc0fd81f7003e16c42d4870b003249240c68669037a052414982f0805b225c4cf8907116603644cb402b805a3294015810b06760d441a680191b9d00ae0168ca5005600cc01889a7052e228a018c35300320cd2016c02b005a23c450081cf175200cc1a2402d8056147401881cf066a02041a2802c806327cc19b8341003227d2015c02b0702147419a8081068900ae015803117c600b40188be3066a00ce28e8080806303d4012851d006200cc00c80ed24920c9c9e981c9015a0202019c70b0a3a00cc99887650a7e494c355837680671ac428e93348063058428e8165266900ae27b80310056009428e803301324cd40fb81fb134e04fc074403380460202018c70b235d00b60858351281d00ae012870b0ad216bc448869c800f12c400384d8804f091c1134007800e00ac01684e109c613b439a85d90962009c3e584b509621bbc028402d800e08d413b81c28057001c47b84b1096e0114015802d09da13bc11a828b05ae05dc11d82f909c6098412387330a92151c17f811727a600c41998383206644943af810d1d9d00c611a86390d5a0d7a016c08b02a100ae003823502ee070c11d8247046a13ac276809b0899001e25884b7000e00ac00384b1004e1f2c01682d900a100b6258802d01ce001a016c159021500ae02282d702ad001e77685450a7612c401387cb00ba10d4015823b227a3abc0538007195a00c404b802d0c623ad475e821306520af412987d706a900b611d8cad227a00b475740318962009c3e58062800f44f4757823b014e151429d84b1004e1f2c21a803d000e00d472b4007803212c401387cb009200cc7418eb51d7a00c40034033803218c42e48033082a02f45d18b930f0a0cdc05240498962009c3e58ca503663a0c73f8329029500f6061803c8057012403885450a7612c401387cb00ba10d402a822b1d5e018401580639cae393c10683292011018602284b1096e0b740ab402b84563abc27684ef05f2151429d84b1004e1f2c21a802b005a05f475e402d80661054031402b845612c401387cb1d5e151429d8435046e00b401580630425015603884ed09de0be42a2853b0962009c3e5805d086a0184043809f04c20ba413884b1004e1f2c72b820d1b7a0e546dc404980e213b427782f90a8a14ec25880270f96017421a84e3048a32b402a8249013e01dc02482710e9a024a02ac24500aa32b425880270f9608ac757811d072e0e540318e4f041a0ca46ea4063812e00640ed80bd0efe1e141f8877326a20d6c194874d1d7101566568063025a13b427782f90962009c3e58e571d6a3b647518ebd04e2038c3a682e9003217e402a8db90826467a038c5450a7612c401387cb00ba10d40388245007a177449c830f01ca0aec75780851cae3a0c75a8ebd006201ea003c329000d021600c8035082a13b427782f9016a3a0475981b30109)) (q (ReplayFast.packedGroup 6 0x57c7e04037806e0004034801d00be00cc2ee85d90ba6006415682db0b461684934869520661a3489984d900e601b43698d99118e36a2039c32f026e1d6201bc00100d2007402f80330bba17642e98019055a0b6c2d185a10026077c0f284d900ee4f4c93486950d1a00dc0394077803200cc16d84d903ca077c0008069003a017c2ee85d90ba60ab42d185a1002609fc03892690d2a1a34039d1330f520354039832f0dba1b6447d407386da043a038c07100e6369452383111b3501ce080815f06a6040a038c0670db204d48bd913280d3017c021810b0032019e1a6834f17a5017e01985dd0ba61cba019c067024a019c2ea80ed27e605842d085a500be40cc01981530a4613640ef8695000200742d1801300321a3c37c810f00d21b4c808822f21d500ce03380ed0baa40cc0c781610b421694033805f01da15ac2ea85cd0b2e00640198fab025601b66d281bb16ed01a60878da7148e367c2368c0a80cf168c00c81eb03060062032c2470e5d01862d285ad0c4d017e0c380ec80b7016c00c405d81f22b3202dc35301ed016699292730f95002606b8009011a036a008c5c50021015e7af8f5d1ec60bb47ad40559f6a3ecc34d8fb680a3001c048404b805e0f3c02787c3043100461e785e300221822024d32704920b9201ed15f0fd900ce21381fe8063247c018846f143500b61288249005900c664185f3190100b601d808f0112127c28d8056805701041648263260d00a600d80950215008e85f82711f4d008631f91d2802f1f2441187c50fce0f3c42d865b046100461e78843108a1f9c3bd885b016e24da000c0190056000427387110e2e0044076814d054e108c144801700d217542b5824304c2048c9c486f0802f004400084e701da445438a802506fa15ac2ca87170e2202bc00f85d90706068a008c0170046000427387170e2a13d427684f917c60064015857d00220c5c9e98315013a40cc012856b0d2a0a9c111803721f6108403685dd049a0882008c02b0032000438880170042008c27387170e2a13e45f1814903ee1774121826112e20ac40cc801119ba15a406e8383052a1d8c7c880b1103600a40168f6d0d2a0172016cf91039a0c92014ca0b1a390086160813b0021005e00b80010e2e1c4400f40178002139c00b856b0b2a0e0c00c80170ad615f400084ed015e02a45f1802309ce445434a80250e2a00ac30f8221004205ac951854d013a242c21a8f91026a38cc3e58065103643e419191a8802f005c0f2800109ce006401193d30e2e1c5438884f500560e0c18f80310d061644992853f0ec600a4021861f026900a600c93d3015e2f8c0158a75005a00a414a8247040e0f9c02a402997c6006401582210cf21ac4077802907ce3d5404780fd02cd00c600b81e50032008c9e98be3005616340188221008619e49038a7501de00a404780fd1ded00c600b801900464f4c1c1831f0056091c09a8a75103500b600c810b047e0b6c039815311fe06d2010c1a3040e13da00bc00109ce006401193d30e2e1c4427a8be3005633741c285950b324c940f6853d00420a54123824507da4c8c2528457213e09b400b81510061008600c93d30041008e00084e70e2e1c4400c802b03ce053c149884b0b3203b40168011003e008614190f0803f41ac082810a80234efc37782570bba0522000c0010022079c55d80ed0041004600085a301822f8c00c802b0022008c389876109ee00f42ee85d30bbe081c00f93d3026a29d4024867901de00a40194049803200042d180c1002213dc01e82070441007e0128695125e00dc02480fd02f6007a024c36b0096069a01ec145003100c60188018804700041c180110043168c0608174803f019c133909c8023006414480010bb2175407693f3206600ac0088019018e50349f484f6802303b42b58025000217642d185a1003203cc1c187650d22121c0d840018032008400f801103ee07ec0008023004a016c0fb81fb00320c5c0a44023803203b40658148800300040a780228043008414b8021004a00649e98be30cf203bc015804300520094076801914ea00ce00c8f5504ce01447a6402180320124019856b007a00843b280590706020c27081a50b29008600c803d056200cc34a856b206601440248be3005603c403087430eb6017c05883850522079c01082c900e2144c3418425067101c600c87cb0dde13648bf8071005206840ec80771f8a05fc7ea407783b2099c2c2407180ce099c0cb40679552018e874872321c50186019803d0032001c2b58051009215f43b0838315760064048816e80bf00ac0198695007a006402480590d6a15ac819805117c6152c2a7875b12e224c4497890b070a3e442f7849b02261f2c156858f225a02ac03280df1036017487c8a0b064a175c6e2405d80ba27740598a9515162a0c54881c1151901764a2805d025e02cc520405d8cb20c9485f835300bd016634a87650ebe0e0c4978cdd0f9500f60288019009200f40a4404983e20d643a2875e807b00cc34a856b2066014400c803d0706165c2138144807b00643b08765070a1d0c4b880cd03ce17c41108037049900ce028801901da00f427184e509d2146c28f85130066052402481690709012607680d1009201440a4801900560e0c1b880590b2e4f4c177853d232e045499480030b662b6c37a818e80b3) (ReplayFast.packedGroup 5 0x13c00887e503564534186821880373ec41329094802b42741328fbc80130b44115400580324f4c00c80250441000e39780030c3a0a1400291830cd61c3c00f40058c3a000c14281b9007e0014004801b037200a4809815480130b84004924d0e120aca004c01b281a06e2002c1b900361acca0640038c36184c30e86bb000a1c3c3da8003029238ec0dc91830e62138c0548009086215ba004c04728f1001635d80af00121ac40a383790c36184c30e800505620a5c0a4801b25ea20dc11e81a90d8e00a2002d2350012186c30586130c3a0a5c1c1821d258a44040138005002a0dac55a8a1f190e50fc64b4005800a0482013c43104a203aa00ac01504a2466c0dc401591be00c41da40098c36182c309861d002a002491a86bb052e08740c1824904220ad41288045009a0124218802700a6176c46f40539e7e0dac6478a1f08e6321a013c18304a2011421885db1aa642d406a822d1f1a09c484540158c26187400181490f6e521c00a821a8007084402280028013060c309861d0422011400486130c3a0844006821a801305240048027029100ee01e8037a14209c47cd4009848e094414d8229009a257c24e803d0bb6065c6a940038ba607dc1238211056a002c0018165189e0ccc108800d043600dc28e90f107061edc0048f908007091c15a82e30ba608440068249007609f432880610b561c3414e8259004e1ed492687b70706000c02e403d84ca050a01dc247056a174c2908037a3d21cc4384815a806b3d1486790e31f82422c0318010806708e48714021881206aa00ec001002600740108fab006600649e980ed030900ce00e80210a3a337401980190536014a010c10b00320d3c1a68021006a40cc0688bd2806b008400e8cdd0066054c0c7938f0585008600c834d003a3374019816105ea08541078291001a003c01d84d9030201e45438137027209947ac401d8042006400e82db004a00d401b40218032007416d8033006a008400e801905b6060c01ac01d03ca00040098019018e00f49e9401d83ca077c01980010026006426c8153006a0ab410a820f03020a5400e829b213e01a4032806703aa017ca1280ed00e644ca034c033003200d414d86f30a3a014a033c00100660064107829106b20a6c34086f700ca04d4033806c80bf3a540dd806a804300840f84035806a07940db403781da060a01ac1e502a600d49858033803200cc16d803700be07940a9405f803200cc16d8037008a0b14093827f02a6147c0cd4037800201a400e805f006617742ec85d300320b6c2d08013006e13649e9807080e7006426c80730db2019a039c01927a61364139806d0da6))) (q (q (ReplayFast.packedGroup 4 0xa42bc801d070a08140038247048a0a540f08021004e09b403f8289027602a402d856b0b1a057c992821700aa0fac5334027804200a41c281df0032009c0779093006203b401d40318ad6445424383ff0a261dba013c021003200ec0148001070a07840ef801901da0d7437c8033004e016c018834b16b629640598f5680673f64013c05b122d00560148001002a035c02b813301762a82010c029070a077c2bc8019020e4f4c2b58051003700a400081e100b6255449286f9122e0d2c7ef40158032009c05980388013176413d863f052a0022008c23b044a0064008824f04ca00f40eb801b002a3e347d38f6701da013c0bf802080630d040df83651b0500be01d80188053016c037402781c22d6a011c28923a5007e0088019002e44f401b40178032008c00b839b04e200cc7a240178032005c00f82711e8a433c871908b006a00bc1e7804f053232b403a82d9201a1ddc15f90ae802300641128247047600440118017003e09c47a290cf21c6422c01a802f079e013c13081ab00ea403405b8777057e012c85782e70485007e7d88fc11f7a3c2c7c685c9079e00bc02785e30ef1005e00c801f04e23ec47de8f0b1f1a013c00b8f7901fe0e0c7d6401f9e8a00d40bf82612019004600c80ed08120a240eb8f9b212a424483f801510b6) (ReplayFast.packedGroup 3 0x1a5433484ed035a4522008c009000e031401740098032001c1108029000a00640038251003a048c0f280250086136453a802d01da4f4c004819d00760b5c89e80a1002d002601280ed0086077c00c8251024600742ee82d90dde4efc108800d0706096420f85e91f2100160048029000a001e01480210706001c2bc82950082006414093d30ad6165402884e90056006a003c0070051002600c8f7904e2099483080092075001e0108383003e0a5400c8cdd048e091402c80070af215ac054801d040a00ec10382d3206604a4008401f848e00841c18cdd01da0164122801f00420e0c076816e803f093c00f40218032)) (q (ReplayFast.packedGroup 2 0xc213842b0032007481992c10d064fa4063940c800b00640c180038006001c0e94003800e0024002801904a203140068029024607940ef80250a3a13640768ca700060e0c2ee826101ce3e44108800b043e0bcc00a400d80520044004800700321764108800f001a0c741af80ed000a15e40ef851d0ad6) (ReplayFast.packedGroup 1 0xa048029000600040094003800e000c00c814500320b04002800780060064011802901da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26002 : (runProg 6 (evenMask 217) (s26002,get4 s26002 0) p26002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R Z7255 u92 92),(R u1 Z3 1)⟩,⟨Z894,(R (R Z4766 u78 78) u126 126),Z894,Z894⟩,⟨(R u109 Z1924 109),(R (R Z5231 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R Z5794 u126 126),Z2646,Z2646⟩⟩,⟨⟨Z184,Z3882,(R Z7527 u92 92),Z184⟩,⟨(R u88 Z1134 88),(R Z4903 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2069,Z5382,Z2069,Z2069⟩,⟨Z2815,(R Z6194 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4208,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1416,Z5013,Z1416,Z1416⟩,⟨(R u43 Z2244 43),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),Z6720,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R Z5129 u78 78),Z1625,Z1625⟩,⟨Z2435,(R (R Z5585 u23 23) u87 87),Z2435,Z2435⟩,⟨Z3375,Z6942,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z986,(R (R Z4799 u23 23) u87 87),Z986,Z986⟩,⟨Z1973,(R (R Z5266 u93 93) u126 126),Z1973,Z1973⟩,⟨Z2674,(R Z5860 u126 126),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z227 65),Z4036,(R (R Z7629 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z4923 u23 23) u87 87),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2093,(R (R Z5418 u23 23) u87 87),Z2093,Z2093⟩,⟨(R Z2861 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z401,Z4280,Z401,Z401⟩,⟨Z1433,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1433,Z1433⟩,⟨(R u107 Z2276 107),(R (R Z5531 u23 23) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3061,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u45 Z625 45),Z4566,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,(R Z5148 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R Z5636 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3415,(R Z6995 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z7351 u16 16),(R u65 Z67 65)⟩,⟨(R u88 Z1022 88),(R (R (R Z4824 u23 23) u87 87) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2018,(R Z5310 u126 126),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6014,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z283,(R Z4116 u126 126),(R (R (R Z7767 u64 64) u92 92) u128 128),Z283⟩,⟨Z1311,(R (R Z4967 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2178,Z5445,Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R Z6552 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,(R (R Z4376 u23 23) u87 87),Z488,Z488⟩,⟨(R u30 Z1528 30),(R Z5081 u78 78),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2317 109),(R (R Z5551 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3125 45),Z6874,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨(R u107 Z1827 107),(R Z5171 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z5701,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R (R Z7033 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3848,(R (R (R Z7394 u16 16) u64 64) u128 128),Z139⟩,⟨(R u30 Z1100 30),(R Z4866 u126 126),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2053,Z5348,Z2053,Z2053⟩,⟨Z2763,Z6088,Z2763,Z2763⟩⟩,⟨⟨Z331,(R Z4166 u78 78),Z7843,Z331⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4991 u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R Z5479 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2972,Z6664,Z2972,Z2972⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4410 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1584,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2336 45),(R (R Z5569 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),(R Z6907 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z820,Z4741,Z820,Z820⟩,⟨Z1879,(R (R Z5208 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z5747 u93 93),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7175 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z7279,(R u1 Z18 1)⟩,⟨Z926,(R Z4773 u93 93),Z926,Z926⟩,⟨Z1943,(R Z5236 u93 93),Z1943,Z1943⟩,⟨Z2652,(R Z5812 u126 126),Z2652,Z2652⟩⟩,⟨⟨Z188,Z3886,Z7561,Z188⟩,⟨(R u88 Z1239 88),(R Z4908 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2079,Z5392,Z2079,Z2079⟩,⟨Z2827,(R (R Z6230 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u88 Z382 88),Z4216,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1421,Z5026,Z1421,Z1421⟩,⟨(R u43 Z2248 43),(R (R Z5518 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),Z6727,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4514 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5135 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5598 u93 93),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7316 u16 16),Z35⟩,⟨Z992,Z4809,Z992,Z992⟩,⟨Z1988,(R Z5275 u126 126),Z1988,Z1988⟩,⟨Z2678,(R Z5871 u126 126),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u78 78),Z7708,(R u65 Z239 65)⟩,⟨Z1275,Z4939,Z1275,Z1275⟩,⟨Z2100,(R (R Z5423 u23 23) u87 87),Z2100,Z2100⟩,⟨(R (R Z2866 u24 24) u64 64),Z6432,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4340,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1471 30),(R Z5065 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2300 45),(R (R (R Z5535 u23 23) u87 87) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4584 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,(R (R Z5155 u78 78) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z5652 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,Z7010,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R (R Z7358 u16 16) u92 92),(R u65 Z71 65)⟩,⟨Z1031,(R Z4836 u126 126),Z1031,Z1031⟩,⟨Z2029,(R (R Z5328 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2726 113),(R Z6038 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4133 u23 23) u78 78) u87 87),Z7819,(R Z295 u78 78)⟩,⟨(R u30 Z1318 30),(R (R Z4971 u23 23) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2204,Z5450,Z2204,Z2204⟩,⟨Z2946,Z6608,Z2946,Z2946⟩⟩,⟨⟨Z500,(R (R (R Z4380 u23 23) u87 87) u93 93),Z500,Z500⟩,⟨(R u30 Z1534 30),(R Z5085 u78 78),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2324 109),(R (R Z5555 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u30 Z3165 30),(R Z6885 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨Z1841,(R Z5184 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z5708 u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R (R Z7058 u16 16) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z156,Z3860,(R (R Z7410 u64 64) u128 128),Z156⟩,⟨Z1105,Z4872,Z1105,Z1105⟩,⟨Z2057,Z5355,Z2057,Z2057⟩,⟨Z2779,(R Z6108 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z347 u87 87),(R Z4174 u78 78),(R (R Z7851 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1362,Z5001,Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z5487,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2987,Z6692,Z2987,Z2987⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4415 u23 23) u87 87) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1593 u23 23),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2356 109),(R (R Z5573 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R Z6917 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z824 u78 78),(R Z4751 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1885,Z5213,Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R (R Z5752 u93 93) u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,(R Z7184 u16 16),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7292 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4785 u23 23) u87 87),Z932,Z932⟩,⟨Z1956,Z5253,Z1956,Z1956⟩,⟨Z2663,Z5819,Z2663,Z2663⟩⟩,⟨⟨Z193,Z3992,(R (R (R Z7596 u64 64) u92 92) u128 128),Z193⟩,⟨(R u88 Z1243 88),(R Z4912 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2084,Z5396,Z2084,Z2084⟩,⟨(R Z2836 u87 87),(R Z6278 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4245 u126 126),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1425,Z5035,Z1425,Z1425⟩,⟨(R u43 Z2252 43),(R (R Z5523 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),Z6741,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z602,(R (R Z4546 u93 93) u126 126),Z602,Z602⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5139 u78 78) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z5614,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3393,Z6963,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7325 u16 16),(R u1 Z40 1)⟩,⟨Z999,(R (R (R Z4815 u23 23) u87 87) u93 93),Z999,Z999⟩,⟨Z1992,Z5288,Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z5956,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z258,Z4076,(R (R Z7732 u64 64) u128 128),Z258⟩,⟨(R Z1301 u93 93),Z4944,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5427 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2873 88),(R (R Z6448 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z471,Z4359,Z471,Z471⟩,⟨(R u30 Z1520 30),(R Z5070 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2309 45),(R (R (R Z5539 u23 23) u87 87) u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6843 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4616 u126 126),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1784,(R Z5161 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R (R Z5661 u93 93) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R (R Z7021 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7379 u16 16),(R u1 Z104 1)⟩,⟨(R Z1065 u23 23),(R Z4850 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R (R Z5335 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2737,(R Z6062 u92 92),Z2737,Z2737⟩⟩,⟨⟨(R Z299 u78 78),(R Z4144 u78 78),(R (R Z7831 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2212 43),(R Z5455 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2957,(R (R Z6628 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4388 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1538 30),(R (R Z5091 u78 78) u93 93),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2328 109),(R (R Z5559 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z6891 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨Z1856,(R Z5189 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z5721 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,(R (R Z7127 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3866,(R Z7449 u92 92),Z161⟩,⟨(R u30 Z1115 30),Z4878,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2061,(R Z5368 u93 93),Z2061,Z2061⟩,⟨(R Z2784 u126 126),Z6140,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4182 u78 78) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1385,(R Z5005 u93 93),Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z5500,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2994 u126 126),(R (R Z6708 u64 64) u128 128),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4448,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R Z5115 u78 78),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5577 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,(R Z6925 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z5219,Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z5772 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,(R Z7192 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z7297 u16 16) u92 92),(R u65 Z26 65)⟩,⟨Z960,Z4791,Z960,Z960⟩,⟨Z1965,(R Z5261 u93 93),Z1965,Z1965⟩,⟨Z2669,(R Z5835 u126 126),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z201 1),Z4012,Z7623,(R u1 Z201 1)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z4917 u78 78),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2089,(R Z5413 u126 126),Z2089,Z2089⟩,⟨Z2840,(R Z6312 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u88 Z395 88),Z4252,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1429,(R Z5052 u126 126),Z1429,Z1429⟩,⟨(R u107 Z2272 107),(R (R Z5527 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3045 107),(R Z6766 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4556,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,(R (R Z5144 u78 78) u93 93),Z1754,Z1754⟩,⟨(R Z2486 u128 128),(R Z5623 u126 126),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3401,Z6967,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7330 u16 16),(R u65 Z63 65)⟩,⟨Z1009,(R (R Z4819 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1996,Z5299,Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z5990 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4092,(R (R (R Z7758 u64 64) u92 92) u128 128),Z267⟩,⟨(R Z1306 u93 93),(R Z4955 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2155,Z5435,Z2155,Z2155⟩,⟨(R u88 Z2882 88),Z6526,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z477,Z4368,Z477,Z477⟩,⟨(R u30 Z1524 30),(R Z5075 u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2313 109),(R (R Z5547 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z6856,Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),Z4636,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,(R Z5167 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2518 113),(R Z5678 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R (R Z7026 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R Z7385 u16 16),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R (R Z4857 u93 93) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,(R (R Z5339 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2749,Z6078,Z2749,Z2749⟩⟩,⟨⟨(R Z321 u23 23),(R Z4152 u78 78),Z7837,(R Z321 u23 23)⟩,⟨Z1342,Z4981,Z1342,Z1342⟩,⟨(R u43 Z2217 43),(R Z5460 u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2962,Z6646,Z2962,Z2962⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4400 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R (R (R Z5564 u23 23) u87 87) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R Z6901 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z810,(R Z4732 u126 126),Z810,Z810⟩,⟨Z1863,(R Z5197 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R (R Z5736 u93 93) u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3599,(R (R Z7151 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z175,Z3876,(R (R Z7482 u64 64) u128 128),Z175⟩,⟨Z1127,Z4885,Z1127,Z1127⟩,⟨Z2065,Z5373,Z2065,Z2065⟩,⟨Z2789,(R (R Z6168 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z357,Z4194,Z357,Z357⟩,⟨(R Z1410 u92 92),(R Z5009 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),Z5505,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2998 u126 126),(R Z6715 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z559,(R Z4472 u93 93),Z559,Z559⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5125 u78 78) u126 126),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5581 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1899 45),(R (R (R Z5224 u23 23) u87 87) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,(R Z5786 u126 126),Z2628,Z2628⟩,⟨Z3656,(R (R Z7214 u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z5 1)⟩,⟨Z920,(R Z4767 u78 78),Z920,Z920⟩,⟨(R u109 Z1925 109),(R (R Z5232 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,Z5798,Z2647,Z2647⟩⟩,⟨⟨Z185,Z3883,(R (R (R Z7530 u64 64) u92 92) u128 128),Z185⟩,⟨Z1140,(R Z4904 u78 78),Z1140,Z1140⟩,⟨Z2072,Z5385,Z2072,Z2072⟩,⟨Z2816,Z6206,Z2816,Z2816⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4210 u93 93),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1417,Z5015,Z1417,Z1417⟩,⟨(R u43 Z2245 43),(R (R Z5514 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3011 43),(R Z6721 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4496,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u88 Z1659 88),(R Z5130 u78 78),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R Z2456 u64 64),(R (R (R Z5586 u23 23) u87 87) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3378,(R (R Z6945 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7307 u16 16),(R u65 Z31 65)⟩,⟨(R Z988 u87 87),Z4801,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1981,(R Z5267 u93 93),Z1981,Z1981⟩,⟨Z2675,Z5863,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z231 65),(R Z4042 u126 126),(R (R Z7632 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u88 Z1253 88),(R Z4926 u93 93),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2095,(R (R (R Z5420 u23 23) u87 87) u93 93),Z2095,Z2095⟩,⟨(R Z2863 u24 24),Z6374,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4308 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1467 30),(R Z5061 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2277 107),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3067,Z6789,Z3067,Z3067⟩⟩,⟨⟨(R u45 Z627 45),Z4572,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1772,(R Z5149 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z5647,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z6997 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4825 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2020,Z5311,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,Z4120,(R (R (R Z7768 u64 64) u92 92) u128 128),Z289⟩,⟨(R u30 Z1312 30),(R (R (R Z4968 u23 23) u87 87) u93 93),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2201,Z5446,Z2201,Z2201⟩,⟨(R u113 Z2930 113),(R Z6554 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z489,(R (R (R Z4377 u23 23) u87 87) u93 93),Z489,Z489⟩,⟨(R u30 Z1529 30),(R Z5082 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2320 109),(R (R Z5552 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R (R Z6877 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z752,Z4684,Z752,Z752⟩,⟨(R u107 Z1828 107),(R (R Z5176 u78 78) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z5703 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R Z7036 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R (R Z7396 u16 16) u64 64) u128 128),Z141⟩,⟨Z1102,Z4867,Z1102,Z1102⟩,⟨Z2054,Z5349,Z2054,Z2054⟩,⟨Z2770,Z6094,Z2770,Z2770⟩⟩,⟨⟨Z333,(R Z4168 u78 78),(R (R Z7845 u64 64) u128 128),Z333⟩,⟨(R (R Z1356 u92 92) u94 94),Z4993,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2226 107),Z5480,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2975,(R (R Z6669 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4412 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1585,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R (R (R Z5570 u23 23) u87 87) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3261 u128 128),Z6909,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z821,Z4743,Z821,Z821⟩,⟨Z1880,Z5209,Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R (R Z5748 u93 93) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R Z7177 u16 16),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7280,(R u65 Z19 65)⟩,⟨Z927,Z4781,Z927,Z927⟩,⟨Z1949,Z5244,Z1949,Z1949⟩,⟨Z2659,(R Z5814 u126 126),Z2659,Z2659⟩⟩,⟨⟨Z189,(R Z3980 u78 78),(R (R Z7563 u64 64) u128 128),Z189⟩,⟨(R u88 Z1240 88),(R Z4909 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2080,Z5393,Z2080,Z2080⟩,⟨Z2830,(R Z6261 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨Z1422,(R Z5027 u126 126),Z1422,Z1422⟩,⟨(R u43 Z2249 43),(R (R (R Z5519 u23 23) u87 87) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),(R (R Z6730 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4532 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5136 u78 78) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5607 u93 93),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3388,Z6954,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z993,Z4810,Z993,Z993⟩,⟨Z1989,Z5276,Z1989,Z1989⟩,⟨Z2679,(R Z5872 u126 126),Z2679,Z2679⟩⟩,⟨⟨Z244,Z4056,(R (R Z7722 u64 64) u128 128),Z244⟩,⟨Z1276,(R Z4941 u93 93),Z1276,Z1276⟩,⟨Z2102,(R (R Z5424 u23 23) u87 87),Z2102,Z2102⟩,⟨Z2867,Z6436,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,(R Z5066 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R Z6808 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4588,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,(R Z5156 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R Z5654 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,Z7012,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3816,(R (R Z7360 u16 16) u92 92),Z87⟩,⟨(R u88 Z1034 88),(R Z4838 u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2032,(R (R (R Z5329 u23 23) u87 87) u93 93),Z2032,Z2032⟩,⟨Z2731,Z6044,Z2731,Z2731⟩⟩,⟨⟨Z296,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7822 u64 64) u128 128),Z296⟩,⟨(R u30 Z1319 30),(R (R Z4972 u23 23) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2205,Z5451,Z2205,Z2205⟩,⟨Z2947,Z6616,Z2947,Z2947⟩⟩,⟨⟨Z501,(R (R Z4382 u23 23) u87 87),Z501,Z501⟩,⟨(R u30 Z1535 30),(R (R Z5086 u78 78) u126 126),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2325 109),(R (R Z5556 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u30 Z3167 30),Z6887,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z772,(R Z4704 u126 126),Z772,Z772⟩,⟨Z1849,(R (R Z5185 u78 78) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z5709 u93 93),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3517,Z7087,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z7419,Z158⟩,⟨(R u30 Z1112 30),Z4873,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2058,Z5360,Z2058,Z2058⟩,⟨(R Z2781 u126 126),Z6112,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z348,(R Z4176 u78 78),(R (R Z7852 u64 64) u128 128),Z348⟩,⟨Z1365,(R Z5002 u93 93),Z1365,Z1365⟩,⟨(R u107 Z2232 107),(R Z5492 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2988,Z6694,Z2988,Z2988⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4416 u23 23) u87 87) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1594 u23 23),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2357 109),(R (R Z5574 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,(R Z6918 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z825 u78 78),(R Z4752 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1886,Z5214,Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R Z5759 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3637,(R Z7185 u16 16),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7293 u16 16),(R u65 Z23 65)⟩,⟨Z933,(R Z4788 u93 93),Z933,Z933⟩,⟨Z1959,(R Z5256 u126 126),Z1959,Z1959⟩,⟨Z2665,(R Z5821 u126 126),Z2665,Z2665⟩⟩,⟨⟨Z194,(R (R Z3996 u23 23) u87 87),Z7608,Z194⟩,⟨(R u88 Z1244 88),(R Z4913 u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2086,Z5408,Z2086,Z2086⟩,⟨(R Z2837 u87 87),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4246 u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1426,(R Z5040 u126 126),Z1426,Z1426⟩,⟨(R u107 Z2269 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),Z6746,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4547 u93 93) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1731,(R (R Z5140 u78 78) u93 93),Z1731,Z1731⟩,⟨Z2483,(R Z5615 u126 126),Z2483,Z2483⟩,⟨Z3394,Z6964,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7326 u16 16),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z4816 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1993,(R Z5290 u126 126),Z1993,Z1993⟩,⟨(R u49 Z2693 49),Z5960,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z261,Z4082,(R Z7743 u92 92),Z261⟩,⟨(R Z1302 u93 93),Z4949,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5428 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2876 88),(R Z6494 u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z472,(R Z4361 u126 126),Z472,Z472⟩,⟨(R u30 Z1521 30),(R (R Z5071 u78 78) u126 126),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2310 45),(R (R (R (R Z5540 u23 23) u87 87) u93 93) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3102 u92 92),(R Z6844 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u30 Z688 30),Z4620,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1789 43),(R Z5162 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z5662 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7022,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1067,(R Z4851 u93 93),Z1067,Z1067⟩,⟨Z2046,(R (R Z5336 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2745,(R Z6064 u92 92),Z2745,Z2745⟩⟩,⟨⟨Z300,(R (R Z4146 u78 78) u93 93),(R (R Z7832 u64 64) u128 128),Z300⟩,⟨(R u30 Z1325 30),(R (R (R Z4977 u23 23) u87 87) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2213 43),(R Z5456 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2958,Z6630,Z2958,Z2958⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4392 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1539 30),(R Z5094 u78 78),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨Z2329,(R (R Z5560 u23 23) u87 87),Z2329,Z2329⟩,⟨(R Z3232 u64 64),Z6895,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R Z4724 u126 126),Z776,Z776⟩,⟨Z1858,(R (R Z5190 u78 78) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z5723 u93 93) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3578,(R Z7129 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R Z7451 u92 92),Z164⟩,⟨(R u88 Z1122 88),Z4879,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2062,(R Z5369 u93 93),Z2062,Z2062⟩,⟨(R Z2785 u126 126),Z6148,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4184 u78 78) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),(R Z5006 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2237 107),(R Z5501 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2995 u126 126),(R (R Z6710 u64 64) u128 128),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4460,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z5117 u78 78),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5578 u23 23) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R Z6926 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4757 u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,(R Z5220 u126 126),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z5776,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,Z7200,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R Z7302 u16 16),(R u65 Z27 65)⟩,⟨(R Z983 u87 87),Z4794,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1966,(R Z5263 u93 93),Z1966,Z1966⟩,⟨Z2671,Z5836,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z4016,Z7624,(R u65 Z221 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z4918 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2090,(R Z5415 u126 126),Z2090,Z2090⟩,⟨Z2841,Z6332,Z2841,Z2841⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4258 u23 23) u87 87),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1430,(R Z5054 u126 126),Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R (R Z5528 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,(R (R Z6769 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z616 u92 92),Z4558,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1755,(R (R Z5145 u78 78) u93 93),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z5629,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3403,(R (R Z6970 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1016 88),(R (R Z4820 u23 23) u87 87),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2006,Z5306,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z5992 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z270,Z4100,(R (R (R Z7762 u64 64) u92 92) u128 128),Z270⟩,⟨Z1307,Z4960,Z1307,Z1307⟩,⟨Z2175,(R Z5441 u126 126),Z2175,Z2175⟩,⟨(R u88 Z2885 88),(R (R Z6530 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z478,(R (R Z4370 u23 23) u87 87),Z478,Z478⟩,⟨(R u30 Z1525 30),(R (R Z5077 u78 78) u93 93),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2314 109),(R (R Z5548 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),(R (R Z6862 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4644 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5168 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z5684,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7027,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z7388 u16 16),(R u65 Z127 65)⟩,⟨(R Z1093 u93 93),(R Z4858 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2050,Z5342,Z2050,Z2050⟩,⟨Z2750,Z6082,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u23 23),(R Z4156 u78 78),Z7838,(R Z323 u23 23)⟩,⟨Z1343,Z4988,Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R Z5461 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2963,(R (R Z6650 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z512,(R (R Z4402 u23 23) u87 87),Z512,Z512⟩,⟨Z1575,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1575,Z1575⟩,⟨(R u45 Z2333 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3252,Z6903,Z3252,Z3252⟩⟩,⟨⟨Z811,(R Z4733 u78 78),Z811,Z811⟩,⟨Z1869,Z5198,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z5737 u93 93),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3606,Z7158,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z176,Z3878,(R (R Z7485 u64 64) u128 128),Z176⟩,⟨Z1128,Z4891,Z1128,Z1128⟩,⟨Z2066,Z5374,Z2066,Z2066⟩,⟨Z2790,(R Z6170 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨(R Z1411 u92 92),(R (R Z5010 u93 93) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5506 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3002 43),Z6716,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5126 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5582 u23 23) u87 87) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,Z6932,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1904 45),(R (R Z5225 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2633,(R Z5788 u126 126),Z2633,Z2633⟩,⟨Z3670,(R Z7217 u92 92),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R (R Z7277 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z923,Z4769,Z923,Z923⟩,⟨(R u109 Z1930 109),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,Z5807,Z2648,Z2648⟩⟩,⟨⟨Z186,Z3884,Z7553,Z186⟩,⟨(R Z1146 u94 94),(R Z4905 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2076,Z5387,Z2076,Z2076⟩,⟨Z2818,Z6218,Z2818,Z2818⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4212 u93 93),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1418,Z5018,Z1418,Z1418⟩,⟨(R u43 Z2246 43),(R (R Z5516 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),Z6723,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4508 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5131 u78 78),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R Z2457 u16 16),(R Z5587 u93 93),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3380,(R Z6949 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R Z7310 u16 16) u92 92),(R u65 Z32 65)⟩,⟨Z989,(R Z4802 u93 93),Z989,Z989⟩,⟨Z1982,Z5269,Z1982,Z1982⟩,⟨Z2676,(R Z5864 u126 126),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z232 65),(R Z4044 u126 126),(R Z7691 u92 92),(R u65 Z232 65)⟩,⟨Z1254,(R Z4935 u126 126),Z1254,Z1254⟩,⟨Z2098,(R (R Z5421 u23 23) u87 87),Z2098,Z2098⟩,⟨(R (R Z2864 u24 24) u64 64),Z6386,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z429,Z4312,Z429,Z429⟩,⟨(R u30 Z1468 30),(R (R Z5062 u78 78) u93 93),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2278 107),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),(R (R Z6792 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4574,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1774,(R Z5151 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z5650 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R Z6998 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7356 u16 16) u92 92),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),(R Z4827 u93 93),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2021,(R Z5312 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R Z4124 u78 78),(R (R Z7802 u64 64) u128 128),Z292⟩,⟨(R u30 Z1313 30),(R (R Z4969 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2202,Z5447,Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R Z6562 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,(R (R (R Z4378 u23 23) u87 87) u93 93),Z495,Z495⟩,⟨(R u30 Z1531 30),(R Z5083 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2322 109),(R (R Z5553 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R (R Z6880 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z753,(R Z4688 u126 126),Z753,Z753⟩,⟨Z1833,(R Z5180 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z5705 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3858,(R (R (R Z7397 u16 16) u64 64) u128 128),Z146⟩,⟨(R u30 Z1103 30),Z4868,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2055,(R Z5350 u126 126),Z2055,Z2055⟩,⟨Z2772,(R (R Z6098 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z335,(R Z4170 u78 78),(R (R Z7848 u64 64) u128 128),Z335⟩,⟨(R (R Z1359 u92 92) u94 94),Z4994,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2228 107),Z5483,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2976,Z6674,Z2976,Z2976⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4413 u23 23) u87 87) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R (R Z5571 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3262 u128 128),Z6915,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z822,Z4748,Z822,Z822⟩,⟨Z1882,Z5210,Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R (R Z5750 u93 93) u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,(R (R Z7178 u16 16) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7289 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z930,(R Z4782 u126 126),Z930,Z930⟩,⟨Z1950,(R Z5245 u126 126),Z1950,Z1950⟩,⟨Z2660,Z5815,Z2660,Z2660⟩⟩,⟨⟨Z190,Z3984,Z7584,Z190⟩,⟨(R u88 Z1241 88),(R (R Z4910 u78 78) u93 93),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2082,Z5394,Z2082,Z2082⟩,⟨Z2834,(R Z6264 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u88 Z385 88),Z4232,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1423,Z5032,Z1423,Z1423⟩,⟨(R u43 Z2250 43),(R (R Z5520 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),Z6731,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z592,(R Z4540 u93 93),Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5137 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,Z5609,Z2476,Z2476⟩,⟨Z3390,(R (R Z6958 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7321 u16 16),(R u1 Z37 1)⟩,⟨Z997,(R Z4811 u126 126),Z997,Z997⟩,⟨Z1990,(R Z5283 u126 126),Z1990,Z1990⟩,⟨Z2680,Z5879,Z2680,Z2680⟩⟩,⟨⟨Z247,Z4060,(R (R Z7726 u64 64) u128 128),Z247⟩,⟨Z1278,Z4942,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5425 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2870 88),Z6440,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1483,(R Z5068 u78 78),Z1483,Z1483⟩,⟨(R u45 Z2306 45),(R (R (R Z5537 u23 23) u87 87) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3099 u128 128),Z6813,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4600,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1781,(R Z5157 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z5655 u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R (R Z7015 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),(R Z4847 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,(R (R Z5331 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2734,Z6046,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7826 u64 64) u128 128),(R Z297 u78 78)⟩,⟨(R u30 Z1320 30),(R (R Z4974 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2206,(R Z5452 u126 126),Z2206,Z2206⟩,⟨Z2949,Z6620,Z2949,Z2949⟩⟩,⟨⟨Z505,(R (R Z4384 u23 23) u87 87),Z505,Z505⟩,⟨(R u30 Z1536 30),(R Z5087 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z5557 u23 23) u87 87) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u30 Z3176 30),Z6888,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z773,Z4708,Z773,Z773⟩,⟨Z1850,(R Z5187 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z5711 u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3521,Z7091,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3863,(R (R Z7422 u64 64) u128 128),Z159⟩,⟨(R u30 Z1113 30),(R Z4874 u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2059,(R Z5361 u126 126),Z2059,Z2059⟩,⟨(R Z2782 u126 126),Z6120,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4178 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1371,(R Z5003 u93 93),Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5494,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,(R (R Z6698 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4418 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1597 u23 23),(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2360 109),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,(R Z6919 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1887,Z5215,Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R Z5766 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,(R Z7186 u16 16),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7294 u16 16),(R u65 Z24 65)⟩,⟨Z934,Z4789,Z934,Z934⟩,⟨Z1962,(R Z5259 u93 93),Z1962,Z1962⟩,⟨Z2666,Z5828,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z4004,(R (R Z7617 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u88 Z1245 88),(R Z4914 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2087,Z5409,Z2087,Z2087⟩,⟨(R Z2838 u87 87),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4247 u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1427,(R Z5045 u126 126),Z1427,Z1427⟩,⟨(R u107 Z2270 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),(R (R Z6747 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z613,(R (R Z4548 u93 93) u126 126),Z613,Z613⟩,⟨Z1742,(R (R Z5142 u78 78) u93 93),Z1742,Z1742⟩,⟨(R Z2484 u128 128),Z5621,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3395,Z6965,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7327 u16 16),(R u1 Z44 1)⟩,⟨Z1004,(R (R Z4817 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1994,Z5291,Z1994,Z1994⟩,⟨(R u49 Z2700 49),Z5972,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z262,Z4084,(R (R (R Z7753 u64 64) u92 92) u128 128),Z262⟩,⟨Z1304,(R Z4950 u126 126),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5429 u23 23) u87 87) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,Z6506,Z2878,Z2878⟩⟩,⟨⟨Z474,(R Z4363 u126 126),Z474,Z474⟩,⟨(R u30 Z1522 30),(R Z5072 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6846 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4626,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5163 u78 78) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),Z5664,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7023,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7383 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4855 u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2047,(R (R Z5337 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2746,Z6072,Z2746,Z2746⟩⟩,⟨⟨Z309,(R (R Z4148 u78 78) u93 93),Z7833,Z309⟩,⟨(R u30 Z1326 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2214 43),(R Z5457 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,Z6634,Z2959,Z2959⟩⟩,⟨⟨Z509,(R (R Z4396 u23 23) u87 87),Z509,Z509⟩,⟨(R u30 Z1541 30),(R Z5098 u78 78),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2330 45),(R (R Z5562 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),Z6897,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z808,(R Z4729 u126 126),Z808,Z808⟩,⟨Z1859,(R (R Z5192 u78 78) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z5730 u93 93) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,(R Z7133 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3874,(R (R (R Z7452 u64 64) u92 92) u128 128),Z165⟩,⟨(R u88 Z1124 88),Z4880,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2063,(R (R Z5371 u93 93) u126 126),Z2063,Z2063⟩,⟨(R Z2786 u126 126),Z6152,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z353,(R Z4186 u78 78),Z353,Z353⟩,⟨(R Z1408 u92 92),(R Z5007 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),Z5503,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2996,(R (R Z6712 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u107 Z557 107),(R Z4464 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,(R Z5119 u78 78),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5579 u23 23) u87 87) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,(R Z6927 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),Z5221,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R Z5777 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,(R (R Z7201 u64 64) u128 128),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7303 u16 16),(R u65 Z28 65)⟩,⟨(R Z984 u87 87),Z4796,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1967,(R Z5264 u93 93),Z1967,Z1967⟩,⟨Z2672,(R Z5837 u126 126),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z225 65),Z4020,(R (R Z7626 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z4919 u78 78) u126 126),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2091,Z5416,Z2091,Z2091⟩,⟨Z2843,Z6336,Z2843,Z2843⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4260 u23 23) u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1431,Z5055,Z1431,Z1431⟩,⟨(R u107 Z2274 107),(R (R Z5529 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z6775 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z617 u92 92),Z4560,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1756,(R (R (R Z5146 u78 78) u93 93) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z5630 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3405,Z6986,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R (R Z7343 u16 16) u92 92),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z4822 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2008,(R Z5308 u126 126),Z2008,Z2008⟩,⟨(R u113 Z2713 113),Z6002,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z272,Z4104,(R Z7763 u92 92),Z272⟩,⟨(R u30 Z1308 30),Z4961,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2176,Z5442,Z2176,Z2176⟩,⟨(R Z2887 u128 128),(R Z6542 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z480,(R (R Z4372 u23 23) u87 87),Z480,Z480⟩,⟨(R u30 Z1526 30),(R Z5079 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2315 109),(R (R (R Z5549 u23 23) u87 87) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3115 45),(R (R Z6868 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5169 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z5685 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3464,(R (R Z7030 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4859,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2051,Z5343,Z2051,Z2051⟩,⟨Z2754,Z6084,Z2754,Z2754⟩⟩,⟨⟨Z328,(R Z4158 u78 78),(R (R Z7839 u64 64) u128 128),Z328⟩,⟨Z1353,(R Z4989 u126 126),Z1353,Z1353⟩,⟨(R u43 Z2223 43),(R (R Z5462 u93 93) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,Z6658,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4404 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1576,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R (R Z5566 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3255,Z6904,Z3255,Z3255⟩⟩,⟨⟨Z812,(R (R Z4737 u23 23) u87 87),Z812,Z812⟩,⟨Z1875,(R Z5206 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R (R Z5741 u93 93) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3608,(R (R Z7162 u64 64) u128 128),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z178,Z3880,(R (R Z7488 u64 64) u128 128),Z178⟩,⟨Z1131,(R Z4892 u126 126),Z1131,Z1131⟩,⟨Z2067,Z5379,Z2067,Z2067⟩,⟨Z2792,Z6178,Z2792,Z2792⟩⟩,⟨⟨Z366,(R (R Z4200 u23 23) u87 87),Z366,Z366⟩,⟨Z1414,(R Z5011 u93 93),Z1414,Z1414⟩,⟨Z2242,(R Z5508 u126 126),Z2242,Z2242⟩,⟨(R u43 Z3005 43),Z6717,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z573,Z4480,Z573,Z573⟩,⟨(R Z1623 u87 87),(R (R Z5127 u78 78) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5583 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,Z6933,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1913,(R (R Z5227 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2637,Z5789,Z2637,Z2637⟩,⟨Z3671,(R (R Z7226 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7278,(R u1 Z12 1)⟩,⟨Z924,(R (R Z4770 u23 23) u87 87),Z924,Z924⟩,⟨(R u109 Z1931 109),(R (R Z5234 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,Z5808,Z2651,Z2651⟩⟩,⟨⟨Z187,Z3885,(R (R Z7560 u64 64) u128 128),Z187⟩,⟨(R u88 Z1238 88),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2077,(R Z5388 u126 126),Z2077,Z2077⟩,⟨Z2821,Z6226,Z2821,Z2821⟩⟩,⟨⟨Z381,Z4214,Z381,Z381⟩,⟨Z1419,(R Z5019 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R (R Z5517 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),Z6726,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z589,Z4512,Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5596 u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3382,Z6951,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z7315 u16 16),(R u65 Z34 65)⟩,⟨Z991,Z4804,Z991,Z991⟩,⟨Z1985,Z5271,Z1985,Z1985⟩,⟨Z2677,(R Z5869 u126 126),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z237 65)⟩,⟨Z1255,(R (R Z4938 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2099,(R (R Z5422 u23 23) u87 87),Z2099,Z2099⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6412 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4325 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1470 30),(R Z5063 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2299 45),(R (R (R Z5534 u23 23) u87 87) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),Z6802,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4582 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z5154 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z5651,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,(R (R (R Z7000 u64 64) u92 92) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R (R Z7357 u16 16) u92 92),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),Z4835,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2022,(R (R Z5313 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6034,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4132 u78 78),(R (R Z7807 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R u30 Z1314 30),(R (R Z4970 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2203,Z5449,Z2203,Z2203⟩,⟨Z2942,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z499,(R (R (R Z4379 u23 23) u87 87) u93 93),Z499,Z499⟩,⟨(R u30 Z1532 30),(R Z5084 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2323 109),(R (R Z5554 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z6883 u64 64) u128 128),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z756,Z4692,Z756,Z756⟩,⟨Z1837,(R (R Z5181 u78 78) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z5707 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,(R (R Z7052 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3859,Z7407,Z152⟩,⟨(R u30 Z1104 30),Z4869,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2056,(R Z5352 u93 93),Z2056,Z2056⟩,⟨Z2776,(R (R Z6100 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z341,(R Z4172 u78 78),(R (R Z7850 u64 64) u128 128),Z341⟩,⟨Z1360,(R Z5000 u126 126),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R Z5486 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2986,(R (R Z6686 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4414 u23 23) u87 87) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1591,Z1591⟩,⟨(R u45 Z2339 45),(R (R Z5572 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,(R (R Z6916 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z823,(R Z4749 u126 126),Z823,Z823⟩,⟨Z1884,(R Z5211 u93 93),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z5751 u93 93),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,(R Z7183 u16 16),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R (R Z7291 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z931,Z4783,Z931,Z931⟩,⟨Z1955,(R Z5247 u93 93),Z1955,Z1955⟩,⟨Z2662,(R Z5816 u126 126),Z2662,Z2662⟩⟩,⟨⟨Z192,Z3990,(R Z7593 u92 92),Z192⟩,⟨(R u88 Z1242 88),(R Z4911 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2083,(R Z5395 u126 126),Z2083,Z2083⟩,⟨(R Z2835 u87 87),(R Z6266 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z386,Z4236,Z386,Z386⟩,⟨Z1424,(R Z5034 u126 126),Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R (R (R Z5521 u23 23) u87 87) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),Z6735,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z596,(R (R Z4545 u93 93) u126 126),Z596,Z596⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5138 u78 78) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z5611,Z2479,Z2479⟩,⟨Z3392,Z6960,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R Z7322 u16 16) u92 92),(R u1 Z39 1)⟩,⟨Z998,(R (R Z4814 u23 23) u87 87),Z998,Z998⟩,⟨Z1991,Z5284,Z1991,Z1991⟩,⟨Z2681,Z5954,Z2681,Z2681⟩⟩,⟨⟨Z249,(R (R Z4068 u23 23) u87 87),(R (R Z7729 u64 64) u128 128),Z249⟩,⟨Z1284,Z4943,Z1284,Z1284⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5426 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,(R (R Z6446 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z463,Z4357,Z463,Z463⟩,⟨Z1492,(R Z5069 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2308 45),(R (R (R Z5538 u23 23) u87 87) u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u30 Z677 30),Z4604,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1782,(R Z5159 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z5658 u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7018,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7377 u16 16),(R u1 Z91 1)⟩,⟨Z1042,(R Z4849 u93 93),Z1042,Z1042⟩,⟨Z2043,(R (R Z5333 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2736,Z6058,Z2736,Z2736⟩⟩,⟨⟨(R Z298 u78 78),(R Z4142 u78 78),(R (R Z7829 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1321,(R (R Z4975 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u43 Z2210 43),Z5453,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2952,(R (R Z6626 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4386 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1537 30),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2327 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z6890,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z774,(R Z4716 u126 126),Z774,Z774⟩,⟨Z1853,(R (R Z5188 u78 78) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z5715 u93 93) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,Z7101,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R (R Z7443 u64 64) u128 128),Z160⟩,⟨Z1114,Z4876,Z1114,Z1114⟩,⟨Z2060,(R Z5363 u93 93),Z2060,Z2060⟩,⟨Z2783,(R Z6132 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R Z350 u87 87),(R Z4180 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1383,(R Z5004 u93 93),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z5499,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2993 u126 126),(R (R Z6700 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4420 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1604,Z1604⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5576 u23 23) u87 87),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3325,(R (R Z6922 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z829 u78 78),(R Z4755 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1888,Z5218,Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z5767,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7296 u16 16),(R u65 Z25 65)⟩,⟨(R Z959 u23 23),Z4790,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,(R Z5260 u93 93),Z1964,Z1964⟩,⟨Z2668,(R Z5830 u126 126),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R (R Z7622 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u88 Z1247 88),(R Z4915 u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2088,(R Z5410 u126 126),Z2088,Z2088⟩,⟨(R Z2839 u87 87),Z6300,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4248 u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1428,(R Z5049 u126 126),Z1428,Z1428⟩,⟨(R u107 Z2271 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3044 107),(R (R Z6763 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z614 u92 92),Z4554,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1746,(R (R Z5143 u78 78) u93 93),Z1746,Z1746⟩,⟨(R Z2485 u128 128),Z5622,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3399,Z6966,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7328 u16 16),(R u65 Z62 65)⟩,⟨Z1005,(R (R Z4818 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1995,(R Z5296 u126 126),Z1995,Z1995⟩,⟨Z2705,Z5980,Z2705,Z2705⟩⟩,⟨⟨Z263,Z4088,(R Z7755 u92 92),Z263⟩,⟨(R Z1305 u93 93),(R (R Z4952 u23 23) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5430 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2879 88),Z6518,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z475,(R Z4364 u126 126),Z475,Z475⟩,⟨(R u30 Z1523 30),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2312 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R u43 Z1793 43),(R Z5164 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2517 113),(R Z5670 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7024,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z7384 u16 16),(R u65 Z118 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4856 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2048,(R (R (R Z5338 u23 23) u87 87) u126 126),Z2048,Z2048⟩,⟨Z2748,Z6074,Z2748,Z2748⟩⟩,⟨⟨Z318,(R Z4150 u78 78),(R (R Z7836 u64 64) u128 128),Z318⟩,⟨Z1341,(R Z4980 u93 93),Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R Z5459 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2960,Z6638,Z2960,Z2960⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4398 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1544 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 Z2331 45),(R (R Z5563 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),Z6898,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z809,(R Z4731 u126 126),Z809,Z809⟩,⟨Z1862,(R (R Z5194 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z5734 u93 93),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3598,(R (R (R Z7136 u64 64) u92 92) u128 128),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z172,Z3875,Z7480,Z172⟩,⟨(R u88 Z1125 88),(R Z4881 u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2064,(R Z5372 u93 93),Z2064,Z2064⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨Z354,(R Z4188 u78 78),Z354,Z354⟩,⟨(R Z1409 u92 92),(R Z5008 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),(R Z5504 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2997 u126 126),Z6713,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4470 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5124 u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5580 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,(R Z6928 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1898 45),(R (R Z5223 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,Z5778,Z2626,Z2626⟩,⟨Z3654,Z7202,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7305 u16 16),(R u65 Z29 65)⟩,⟨(R Z985 u87 87),(R Z4797 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1969,(R Z5265 u93 93),Z1969,Z1969⟩,⟨Z2673,(R Z5852 u126 126),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z4032,Z7628,(R u65 Z226 65)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z4920 u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2092,(R Z5417 u126 126),Z2092,Z2092⟩,⟨Z2852,Z6340,Z2852,Z2852⟩⟩,⟨⟨(R u88 Z399 88),Z4268,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1432,(R Z5056 u126 126),Z1432,Z1432⟩,⟨(R u107 Z2275 107),(R (R (R Z5530 u23 23) u87 87) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3056,(R Z6776 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u45 Z622 45),Z4562,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,(R (R Z5147 u78 78) u93 93),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z5635,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3412,(R Z6994 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7349 u16 16),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),(R (R Z4823 u23 23) u87 87),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2017,Z5309,Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4108,(R (R (R Z7765 u64 64) u92 92) u128 128),Z277⟩,⟨Z1310,(R Z4964 u126 126),Z1310,Z1310⟩,⟨Z2177,(R Z5443 u93 93),Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R Z6550 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z483,(R (R Z4374 u23 23) u87 87),Z483,Z483⟩,⟨(R u30 Z1527 30),(R Z5080 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2316 109),(R (R Z5550 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3121 45),(R (R Z6873 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4676,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5170 u78 78) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z5700 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7031,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R Z7392 u16 16),(R u65 Z130 65)⟩,⟨Z1095,Z4865,Z1095,Z1095⟩,⟨Z2052,Z5347,Z2052,Z2052⟩,⟨Z2759,Z6086,Z2759,Z2759⟩⟩,⟨⟨Z330,(R Z4160 u78 78),(R (R Z7842 u64 64) u128 128),Z330⟩,⟨(R (R Z1354 u92 92) u94 94),Z4990,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2224 43),(R Z5463 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2968,Z6660,Z2968,Z2968⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4408 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R (R Z5568 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),Z6906,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z813,(R Z4740 u93 93),Z813,Z813⟩,⟨Z1876,Z5207,Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z5746 u93 93),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3609,(R (R Z7171 u64 64) u128 128),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z181,Z3881,(R (R Z7500 u64 64) u128 128),Z181⟩,⟨(R u88 Z1133 88),(R Z4901 u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2068,Z5381,Z2068,Z2068⟩,⟨Z2795,Z6190,Z2795,Z2795⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4206,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1415,Z5012,Z1415,Z1415⟩,⟨(R u43 Z2243 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3007 43),Z6718,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z579,Z4484,Z579,Z579⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5128 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5584 u23 23) u87 87) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3372,(R Z6936 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z883,(R Z4765 u78 78),Z883,Z883⟩,⟨(R u109 Z1918 109),(R (R Z5228 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,Z5792,Z2645,Z2645⟩,⟨Z3672,(R (R Z7247 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26002 ok26002)
