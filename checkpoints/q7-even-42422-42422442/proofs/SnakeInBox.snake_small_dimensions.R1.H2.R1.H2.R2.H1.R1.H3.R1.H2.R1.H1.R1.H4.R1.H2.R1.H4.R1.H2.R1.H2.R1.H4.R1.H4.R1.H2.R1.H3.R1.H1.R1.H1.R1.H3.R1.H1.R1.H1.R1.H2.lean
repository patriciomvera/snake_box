import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 9002803834970951778346) (lf 57349)) (node (lf 4094042155) (lf 8265042148516679974936) (lf 4094042155) (lf 4094042155)) (node (lf 15772246155) (lf 950362884998135822) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915945) (lf 7231970430594467725324) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3178857) (lf 129754184122416) (lf 13624254603)) (node (lf 133053122240658) (lf 6715425583125804515368) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709085556937) (lf 14966718512) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 10738630676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893319) (lf 139648580960286) (lf 134156391448686) (lf 10268893319)) (node (lf 66524279136297) (lf 113261912113206) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 747685508200841224) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205941) (lf 792727003643379754) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 138552290541646) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 9298086864632337252424) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 765699906978791436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067180221) (lf 8560054952304818077732) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7231970447087142141994) (lf 4630618117)) (node (lf 7315365925) (lf 6641584558137745408030) (lf 7315365925) (lf 7315365925)) (node (lf 121510062301381) (lf 122606956314666) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 114358605185036) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497675) (lf 3375481) (lf 1062952873400696888) (lf 2080497675)) (node (lf 64325255864357) (lf 136350717116456) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 950367286131720252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 6567833605142233874452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520954929289) (lf 112162266251316) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311925) (lf 9298276005921082507318) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608356753915930) (lf 6494001586253917896712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 1098975076840013872) (lf 8523800679) (lf 8523800679))) (node (node (lf 100066833784966) (lf 7526983234382605828120) (lf 100066833784966) (lf 100066833784966)) (node (lf 125908377247941) (lf 9298276022413756923988) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 6567779557548658819084) (lf 7315726437) (lf 7315726437)) (node (lf 140204578889919) (lf 9002812838871671652388) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 9003074050948594499626) (lf 4765048839)) (node (lf 7449600043) (lf 7379517371482252951582) (lf 7449600043) (lf 7449600043)) (node (lf 100948774286038799349235726) (lf 1062965521542905892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194637) (lf 6936714440123032567822) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3359103) (lf 8707800054874742849596) (lf 12013707411)) (node (lf 134702322458773) (lf 9297978767246163886132) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 1062965524495695952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 7231970434992514236436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579275) (lf 1638472) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 116561923440716) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 104462731952136) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 882808891795603516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061861) (lf 9150341748868272947224) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035941177416278150) (lf 1062965519663857672) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 104464611000356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170948) (lf 3539287) (lf 9002857881465015205936) (lf 9740205152083657170948)) (node (lf 62126769446953) (lf 8265042151815214858270) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 1062972119015325738) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 8707709957593427836942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136316053) (lf 123155503644696) (lf 114362363281476) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 9298077846437966217268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 90170691354660) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 105014166282391) (lf 112163608428616) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 139653010145376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 8781289767206029213708) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 15570567272) (lf 16980599027) (lf 16980599027))) (node (node (lf 97318121808009) (lf 7600878297068635340824) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 950373879980359692) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7231916387398939181068) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 846767993437749286) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 7231925411090868355114) (lf 1106053)) (node (lf 2885984269) (lf 7600977376260437671960) (lf 2885984269) (lf 2885984269)) (node (lf 44535388872717) (lf 1062965520066510862) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 9002857861673805905932) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3285391) (lf 1071954575231483954) (lf 11476885643)) (node (lf 31339638579221) (lf 8855247895680004816936) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966728) (lf 1062965522482430002) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144045712696983758) (lf 6936714443421567451156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282224791) (lf 105564391079976) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 138550679928886) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711884953) (lf 87970057486344) (lf 16711884953) (lf 16711884953)) (node (lf 139104664330421) (lf 882798996190953514) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229469349) (lf 131956428636256) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9298276015816687157320) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 846764700271607820) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703836) (lf 6567833613938326896676) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9002857878166480322602) (lf 9463472261)) (node (lf 4228259883) (lf 8264898036627138740254) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323533) (lf 127557510103144) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 3473785) (lf 1062953972912341048) (lf 113810124955787)) (node (lf 64325524299797) (lf 9298059825442386935848) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 1062972120223285308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 8707655917696434176020) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119307817394313) (lf 136351522422836) (lf 119307817394313) (lf 119307817394313)) (node (lf 8389107765) (lf 112163071557696) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 6567806576947399835656) (lf 2056413) (lf 2056413)) (node (lf 16712130791) (lf 936846589766008882) (lf 16712130791) (lf 16712130791))) (node (node (lf 126456052375686) (lf 8855148807692109463576) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026932878649892996) (lf 9372081032898448162936) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 1071946878650089508) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 7010564485504485965872) (lf 13355786375)) (node (lf 7449403407) (lf 9297978755151535980574) (lf 7449403407) (lf 7449403407)) (node (lf 114912858267791) (lf 14161313828) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 91268994875406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704425491) (lf 3473791) (lf 129754989428796) (lf 5704425491)) (node (lf 1098981675319459988) (lf 112162266251316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2023641) (lf 1071984268823871592) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 8707718968091217477652) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279072875734843412) (lf 1835104) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 4228309023) (lf 138552156323916) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1098981673909780540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999397) (lf 7379508360984463310872) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 950349690724188172) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 6936741460621285212172) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 9003074047650059616292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 104465416306736) (lf 110512261243017)) (node (lf 16107700401) (lf 8855355976573503766558) (lf 16107700401) (lf 16107700401)) (node (lf 62128917192783) (lf 950357389721616432) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735147) (lf 130851414065166) (lf 8523735147) (lf 8523735147))) (node (node (lf 954862087250813074) (lf 139648178307096) (lf 8707908152260916215888) (lf 954862087250813074)) (node (lf 1107989974220161190) (lf 8855392017465150701620) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385241) (lf 6936606350433440595976) (lf 5973385241) (lf 5973385241)) (node (lf 112434528969722038816768052) (lf 1098968479770247204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8191210140627843104910) (lf 136352864600136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222010417) (lf 139654889193596) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 6124985642184786214924) (lf 1843423) (lf 1843423)) (node (lf 1144052860663513322) (lf 16375873652) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 792726454291169416) (lf 105563317338136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443769540) (lf 1071979316256817164) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 96766418878476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 103365233573926) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 97867943788586) (lf 1204359)) (node (lf 7315218445) (lf 9371900836136794882072) (lf 7315218445) (lf 7315218445)) (node (lf 100344237589254090412032012) (lf 950356288330924052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 9002866868873060663308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 630797) (lf 3482023) (lf 8781496953679609561138) (lf 630797)) (node (lf 64325524299827) (lf 9150404808059149271080) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069898670280) (lf 116011630624824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 6494019607249497178132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301641) (lf 123156577386536) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023593) (lf 8265060179407863906358) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 1062937482117349384) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618382004) (lf 1098971778305130538) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026919682362613892) (lf 139654083887216) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 55531042086981) (lf 8855446074954330406990) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1044923083876270092) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 8560081973902582349860) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 9002866885365735079978) (lf 10000375941)) (node (lf 7449485351) (lf 7379508364282998194206) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898132676) (lf 950356289404665892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 8707529813608332689422) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033034) (lf 3219847) (lf 1099008059235991608) (lf 113260302033034)) (node (lf 103915996995733) (lf 9298167911833444024360) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 14161510460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 8707664924895688933396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972861642219094152) (lf 109963377180726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12886450356) (lf 136352327729216) (lf 12886450356) (lf 12886450356)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 11946688562) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 950340894362599432) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 6272640659568023879692) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7231970443788607258660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 855780690384846896) (lf 13356032135)) (node (lf 532529) (lf 112160789856286) (lf 532529) (lf 532529)) (node (lf 131405532684431) (lf 1062965521677123622) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 792711603501269006) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 92369177608216) (lf 8560172060188781084734) (lf 46732801155093)) (node (lf 65424767508531) (lf 131953475846196) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728663) (lf 1071986468652433516) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 9003074038853966594068) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 2080894) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 123159530176596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1024093) (lf 6124958620587021942796) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933528) (lf 936856485370658884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727649128457) (lf 8264952076524132401176) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 950356287794053132) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 765703199876530214) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812294652502150) (lf 3473761) (lf 8707800048277673082928) (lf 900812294652502150)) (node (lf 1378131176279400466) (lf 9298113863140357341214) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 62128917192777) (lf 950362887279837232) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 792721505279934484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 1294366) (lf 129756331606096) (lf 1237015)) (node (lf 35737953558581) (lf 9150666023434607001652) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 720654014831771656) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320661) (lf 801732003874881574) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123705863954585) (lf 123158993305676) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047702576) (lf 8265096213702441074752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 666609714423037964) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 8707610890496253411364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1044931881915941000) (lf 116558433779736) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769480) (lf 122606285078542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 846753699786588172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 129753513033766) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 1062942977796014122) (lf 872488965)) (node (lf 4094042125) (lf 9298239960631389061144) (lf 4094042125) (lf 4094042125)) (node (lf 114912724082885) (lf 1044951121959649300) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063176) (lf 107761535320076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13691363466) (lf 3277173) (lf 9003074055346641010738) (lf 13691363466)) (node (lf 33538930286629) (lf 113260972589096) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990867) (lf 130856044576824) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 7010528441314304147476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988180) (lf 139649252048936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94300641436780481776877608) (lf 8265096208204882935862) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 679963) (lf 6936714436824497684488) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 846773497706807344) (lf 2023543) (lf 2023543))) (node (node (lf 3691307015) (lf 6641539518842936737816) (lf 3691307015) (lf 3691307015)) (node (lf 11953940565911115702276) (lf 9298167936022699835476) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990887) (lf 10738565132) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902398014) (lf 96768029491236) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 8707800044979138199594) (lf 13221666949)) (node (lf 4228210727) (lf 8855247890182446678046) (lf 4228210727) (lf 4228210727)) (node (lf 8707854107422429315212) (lf 1004406082002976804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 792721504877281294) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3441021) (lf 9002866895261339729980) (lf 3422724115)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 14966833214) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 1062930883168108564) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 253979) (lf 136351656640566) (lf 253979) (lf 253979)) (node (lf 138551351550132) (lf 116561655005256) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056347) (lf 8560136001704948105224) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 127554087092280) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 7600815246673852039192) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 950357387037261832) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 7010510422517748121612) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 8781496945983028166692) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098481635332) (lf 3539285) (lf 7231970450385677025328) (lf 9740061028098481635332)) (node (lf 7583834161) (lf 136350046027806) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 122606955462698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399416012) (lf 846754799298215950) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 99516071190675) (lf 105563317338136) (lf 9003074061943710777406) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 8265042163909842763828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 16376291444) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 747687708834709540) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777367054) (lf 123158187999296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935550622) (lf 139652204838996) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 6936615359831718608908) (lf 14832804045) (lf 14832804045)) (node (lf 8523849851) (lf 1062963872007028816) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447402149) (lf 9371756720948718764056) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 1004406080392364044) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 6567833600744187363340) (lf 16577847527) (lf 16577847527)) (node (lf 3424537) (lf 6936768496512700645414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 8781695110963702595632) (lf 2885804043)) (node (lf 100067639189650) (lf 9150666011339979096094) (lf 100067639189650) (lf 100067639189650)) (node (lf 132505178595533) (lf 1062965522348212272) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 936836693356052500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563207) (lf 123155906297886) (lf 130857453863016) (lf 2080563207)) (node (lf 35737953558569) (lf 9372080995515052818484) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 9002650693891923230728) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028069) (lf 1044926383753330726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123156108132504) (lf 139651667968076) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115691421857) (lf 8855355999663247949896) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348688) (lf 9002677717688710758412) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 765702100364902436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15704875146) (lf 138548666662936) (lf 15704875146) (lf 15704875146)) (node (lf 13893214411) (lf 1004396184921784334) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 1071933684510556172) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 7010555475006696325162) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 96768432144426) (lf 155653)) (node (lf 3288686605) (lf 8855337958876459368472) (lf 3288686605) (lf 3288686605)) (node (lf 1679437) (lf 1004407180038225934) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7674692288364302270476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 3211625) (lf 130853695766576) (lf 10403045515)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 950362887414054962) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 6493992585651732906004) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282175639) (lf 98967321215016) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 765699906710355976) (lf 15101272217) (lf 15101272217)) (node (lf 136905641074869) (lf 801734202898137130) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557105701) (lf 139651802185806) (lf 3557105701) (lf 3557105701)) (node (lf 106115624304800) (lf 8855446071655795523656) (lf 106115624304800) (lf 106115624304800)) (node (lf 8302034753247350751392) (lf 792721504743063564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527037) (lf 8707628904894762926116) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 7674692304856976687146) (lf 2483200005)) (node (lf 7315169293) (lf 6715371534432717832222) (lf 7315169293) (lf 7315169293)) (node (lf 130306155323589) (lf 14161281080) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794827) (lf 3408249) (lf 1071960072789655608) (lf 43432789794827)) (node (lf 64325255864341) (lf 138549740404776) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 950373883201585212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 792714902036152340) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88520954912905) (lf 113261777895476) (lf 88520954912905) (lf 88520954912905)) (node (lf 532541) (lf 9372062982216054931510) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 6936723444023752441864) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 11812470832) (lf 8523800631) (lf 8523800631))) (node (node (lf 126456052383911) (lf 7600770210677578252312) (lf 126456052383911) (lf 126456052383911)) (node (lf 117111747289221) (lf 9372081019704308629600) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 738667308461096972) (lf 7852597349) (lf 7852597349)) (node (lf 140204578824383) (lf 97867541135396) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 129753781469226) (lf 9597689991)) (node (lf 7449436175) (lf 7527091324072197799966) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465358) (lf 1062972118612672548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 8707601871202370748430) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3383707) (lf 114361826410556) (lf 12013723795)) (node (lf 846776247694688404) (lf 9371765743541136310324) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777875) (lf 1071972723750453328) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 8707709960891962720276) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86871821664394) (lf 1671244) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 936852087324147772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786647049) (lf 9297915701458217795608) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 950337596096102412) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6494019602851450667020) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 8707800041680603316260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3359067) (lf 103365904662576) (lf 92919001325703)) (node (lf 132504104607913) (lf 9150485867354883948574) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434573) (lf 1071979318270083114) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 103363622961166) (lf 8523751535) (lf 8523751535))) (node (node (lf 117110136283269) (lf 131951596797976) (lf 129755526299716) (lf 117110136283269)) (node (lf 135802505322675) (lf 8855364995867386429492) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 6124949611188743929864) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 846766900637040676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 105014166282383) (lf 113263120072776) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796011678) (lf 138554572243056) (lf 139650796011678) (lf 139650796011678)) (node (lf 778319) (lf 78074720927756) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 1099008062188847212) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104984289445) (lf 8264961083723387158552) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 1044951121422778380) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 1062940778772758566) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8560090984400371990570) (lf 1138821)) (node (lf 7315218469) (lf 8855355973274968883224) (lf 7315218469) (lf 7315218469)) (node (lf 59928820162573) (lf 1071979316391034894) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 103363488743436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3375473) (lf 1098976173398360114) (lf 13624500363)) (node (lf 64325255864371) (lf 9150395800859894513704) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322191048) (lf 1062972119552196658) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 109962437656616) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 139650191573046) (lf 31339638497305) (lf 31339638497305)) (node (lf 9150593986187708924056) (lf 846764700003172360) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 134705544077493) (lf 936842191719497770) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 98967322140804) (lf 138553498501216) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734412161093) (lf 8265069198701746569292) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 855771899526365196) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 792723698129174564) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 103365502009386) (lf 10000343173)) (node (lf 3288686607) (lf 9297915704756752678942) (lf 3288686607) (lf 3288686607)) (node (lf 121509793800333) (lf 1728672) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 130851279847436) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955783) (lf 3506553) (lf 12751192120) (lf 113810124955783)) (node (lf 64324987297813) (lf 9150503887250951602216) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 1071972722408276028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 9002803822876323872788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720660063086346376) (lf 138550545711156) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 8560054936911655288840) (lf 1810587) (lf 1810587)) (node (lf 16712130743) (lf 1044932980823097394) (lf 16712130743) (lf 16712130743))) (node (node (lf 1384489) (lf 9150296712871999160344) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404100) (lf 950336496316022792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 1148555359906676926) (lf 1098968476816965668) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 8707664940288851722288) (lf 11208351879)) (node (lf 7449600015) (lf 9371765731446508404766) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967695) (lf 14966620196) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 765690005736996878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677893637) (lf 3506559) (lf 130854501072956) (lf 1677893637)) (node (lf 1499191) (lf 113261777895476) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 1099005866588143720) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 104463537258516) (lf 16846332147) (lf 16846332147))) (node (node (lf 1279072875734843404) (lf 1966192) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 8523341879) (lf 139651667968076) (lf 8523341879) (lf 8523341879)) (node (lf 761941) (lf 134149546344456) (lf 761941) (lf 761941)) (node (lf 1121531563521933528) (lf 12617777212) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 7527082313574408159256) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1004392886252634124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 7010528436916257636364) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309476966532) (lf 3375457) (lf 8707746005082144538672) (lf 756688309476966532)) (node (lf 131954281685160) (lf 9150503881753393463326) (lf 131954281685160) (lf 131954281685160)) (node (lf 53331750395977) (lf 1004400585250062384) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 738678309751390228) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230218758660702340) (lf 92369580261406) (lf 8781695128555888640080) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 9150539922645040398388) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288969) (lf 8707493781512778776584) (lf 6510288969) (lf 6510288969)) (node (lf 112434676543674628493180980) (lf 11007164452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 8191210140627843072142) (lf 138551887888456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568176) (lf 8265042170506912530496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 6494001601647080685604) (lf 2072701) (lf 2072701))) (node (node (lf 1044931881915957412) (lf 109961363914776) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7969930299079227113608) (lf 1098994316951322636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 7010564465713276665868) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 104464745218086) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 846770192461004842) (lf 1204363)) (node (lf 4094042149) (lf 8855446045267516456984) (lf 4094042149) (lf 4094042149)) (node (lf 100344827939109294114947084) (lf 116008409301012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 104463000387596) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9463480452) (lf 3506545) (lf 103366038880306) (lf 9463480452)) (node (lf 29140480991253) (lf 9297978760649094119464) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898653896) (lf 127557509644344) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 6567806583544469602324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 131952670539816) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 9298077847537477845046) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 1098966279136378888) (lf 761883) (lf 761883)) (node (lf 9150688575524852891828) (lf 11409817642) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125356406513796) (lf 138555109113976) (lf 125356406513796) (lf 125356406513796)) (node (lf 46734412128261) (lf 9298239990318203011150) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 8707655926492527198244) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 104465013653546) (lf 11074117765)) (node (lf 4228259855) (lf 7527082316872943042590) (lf 4228259855) (lf 4228259855)) (node (lf 8117504253868195217548) (lf 1004399484933111844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 738678309348737038) (lf 16040943787) (lf 16040943787))) (node (node (lf 113260302033030) (lf 3375485) (lf 15838576696) (lf 113260302033030)) (node (lf 134702859460787) (lf 9298239969427482083368) (lf 134702859460787) (lf 134702859460787)) (node (lf 729159) (lf 14966816828) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 9002812830075578630164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972865490711134344) (lf 112162400469046) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138551351550132) (lf 138551351017536) (lf 138551351550132) (lf 138551351550132)) (node (lf 1728667) (lf 846751500763332616) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 103364830920760) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 116009215262728) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 6494001588452941152268) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7674692301558441803812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 1062946276330897456) (lf 7305658333200028598407)) (node (lf 925745) (lf 116558836432926) (lf 925745) (lf 925745)) (node (lf 8781650092566125297862) (lf 1071979318001647654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 6936768483318561112078) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704425477) (lf 98966247473176) (lf 107764890763326) (lf 5704425477)) (node (lf 34638441930791) (lf 136351522422836) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 1099008065611399276) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960965571011592206) (lf 109964048269376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 131955623329876) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 6272532573176966791180) (lf 15101305045) (lf 15101305045)) (node (lf 136905708339416) (lf 1062957274937262148) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 57728185999369) (lf 8855247886883911794712) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 950357387305697292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 6936741474914936373286) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900812294652502148) (lf 3490145) (lf 8781587024572645507120) (lf 900812294652502148)) (node (lf 11289920813158069854226) (lf 8855446048566051340318) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12396716465226540220488) (lf 950367285326413872) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090831) (lf 801728704534691860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080579607) (lf 109961766567966) (lf 130855843250256) (lf 2080579607)) (node (lf 31339772813353) (lf 9298239976024551850036) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 6272532570977943535624) (lf 5973286937) (lf 5973286937)) (node (lf 136905641320629) (lf 91270202982438) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 123708011454623) (lf 131955086458956) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047669808) (lf 9298167925027583557696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 6936642381429482881036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 91270471270436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 950349690858405902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 882782497342423052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 6567833617236861780010) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1098971775351849002) (lf 1409359877)) (node (lf 7315365937) (lf 9372026936926361485336) (lf 7315365937) (lf 7315365937)) (node (lf 130306155323595) (lf 1062965520469164052) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063144) (lf 8560226075896518934540) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112159649513604) (lf 3309941) (lf 129754318340146) (lf 112159649513604)) (node (lf 33538930286613) (lf 116559507521576) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 134154579509304) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 8707628896098669903892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988168) (lf 100067638165556) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94300641405253634983526424) (lf 9150593966940080570422) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007691) (lf 8560027915313891016712) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 936845490254381104) (lf 8523817079) (lf 8523817079))) (node (node (lf 10847144912192706764806) (lf 6715326495137909162008) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747322053) (lf 9371954912317672259668) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 801730897383931940) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 114360618450986) (lf 13221798021)) (node (lf 2886000655) (lf 9297969747952281223198) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898083468) (lf 950363985986175012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 87970460139534) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3473789) (lf 104466221613116) (lf 3422773267)) (node (lf 103915996881045) (lf 7379517383576880857140) (lf 103915996881045) (lf 103915996881045)) (node (lf 974919) (lf 950373883738456132) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 1098959680723943444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221203) (lf 138550679928886) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 103363220307976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 129753110380600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833174537) (lf 7822176175558769311768) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 116007603994632) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 9002857874867945439268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3359063) (lf 8560136023695180660784) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 138549069316126) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 1004406082405629994) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598604) (lf 855761998687174670) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 109961363914776) (lf 129755123646526) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 8855337974269622157364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 5239505895649074839560) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 765702107344224292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 136352327729216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650863194294) (lf 131956428636256) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980353237) (lf 7010402336126691033100) (lf 16980353237) (lf 16980353237)) (node (lf 8523833459) (lf 1098992669026058320) (lf 8523833459) (lf 8523833459))) (node (node (lf 97318121824393) (lf 100065759117336) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 950363984375562252) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 792710503989641228) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 8560081975002093977638) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 127555160834096) (lf 9597722763)) (node (lf 133053122248883) (lf 9298239963929923944478) (lf 133053122248883) (lf 133053122248883)) (node (lf 123709085573321) (lf 1071972721602969648) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 1044923084413141012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691241495) (lf 131951999451166) (lf 134155988795496) (lf 3691241495)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 720657313366704136) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028053) (lf 1062940782262845478) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1008911880453079192) (lf 123159127523406) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 8265069196502723313736) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 81373255860236) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088509751603462204) (lf 6936741473815424745508) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15704875146) (lf 139648178307096) (lf 15704875146) (lf 15704875146)) (node (lf 15772262603) (lf 950356287928270862) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 1098955282677432332) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 7231916403891613597738) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3309875) (lf 801734195918815274) (lf 155655)) (node (lf 7315267627) (lf 9150485864056349065240) (lf 7315267627) (lf 7315267627)) (node (lf 59928551710733) (lf 1044951121556996110) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 8707709956493916209164) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3309929) (lf 134152230699056) (lf 11476787339)) (node (lf 33538930286643) (lf 7379508369780556333096) (lf 33538930286643) (lf 33538930286643)) (node (lf 132506252353741) (lf 950367285460631602) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374734) (lf 6567779561946705330196) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542185) (lf 131953610063926) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885001) (lf 792721504474628104) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461525) (lf 93469226237994) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348927599102173188) (lf 136353669906516) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115624206496) (lf 9150666034429723279432) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764448) (lf 801728703997820940) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664395965) (lf 9002776810074652622884) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8560136020396645777450) (lf 4630683653)) (node (lf 7315365901) (lf 92369580261406) (lf 7315365901) (lf 7315365901)) (node (lf 114912724033677) (lf 116011631378500) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 8781713105571002810380) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080497671) (lf 3424633) (lf 1098981670956531768) (lf 2080497671)) (node (lf 33538661720085) (lf 139649252048936) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 1044951124644003900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 6936768486617095995412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119307817394325) (lf 123157382692916) (lf 119307817394325) (lf 119307817394325)) (node (lf 8389140541) (lf 9372080996614564446262) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 97867272749106) (lf 16712130803) (lf 16712130803))) (node (node (lf 126455112851590) (lf 7822131139562495524888) (lf 126455112851590) (lf 126455112851590)) (node (lf 1026937276964864197) (lf 9298276037806919712880) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047258181) (lf 6936714439023520940044) (lf 7047258181) (lf 7047258181)) (node (lf 140204310388927) (lf 846766893926121508) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 134151828045866) (lf 10134560903)) (node (lf 4228177935) (lf 7822239229252087496734) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644900102929432590) (lf 1071972720797663268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 6936723447322287325198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3408255) (lf 127555966140476) (lf 12013756563)) (node (lf 1098981675319574692) (lf 105565196386356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827033) (lf 1062977069569114216) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 9002857866071852417044) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4093812749) (lf 1687630) (lf 4093812749) (lf 4093812749)) (node (lf 8523358271) (lf 131955086458956) (lf 8523358271) (lf 8523358271)) (node (lf 794717) (lf 114358336749576) (lf 794717) (lf 794717)) (node (lf 13872496543862660726840) (lf 1044938478381236284) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727649128485) (lf 6715425574329711493144) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 1004380791624548364) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 6567806579146423091212) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 114360215797796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261111943) (lf 3391835) (lf 8707718983484380266544) (lf 110512261111943)) (node (lf 12886352040) (lf 9298059819944828796958) (lf 12886352040) (lf 12886352040)) (node (lf 53331750412361) (lf 14161362986) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 104463134605326) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 136349643374616) (lf 130855037943876) (lf 810731505810817156)) (node (lf 100617327796375) (lf 9298086853637220974644) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 6272523563778688778248) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 936838893184614436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191075032088930599054) (lf 123158724870216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 720657313635139596) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 15839002732) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104447385737) (lf 9297978751853001097240) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 1062965519932293132) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 8781442889593360089100) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 11140530214) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 8707664936990316838954) (lf 1204357)) (node (lf 4093992973) (lf 9298077831044803428376) (lf 4093992973) (lf 4093992973)) (node (lf 59928551661581) (lf 116009215361044) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 8707718963693170966540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 11945836594) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 100066832859176) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360118984) (lf 14161428530) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 90169885884436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 112161460944936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279119897) (lf 7527172402059630149686) (lf 66524279119897) (lf 66524279119897)) (node (lf 761939) (lf 936836692550746120) (lf 761939) (lf 761939)) (node (lf 9298276040563618513108) (lf 1044928582776586282) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125356406538405) (lf 139653010145376) (lf 125356406538405) (lf 125356406538405)) (node (lf 55531042054213) (lf 8855365009061525962828) (lf 55531042054213) (lf 55531042054213)) (node (lf 942183) (lf 882793497290637324) (lf 942183) (lf 942183)) (node (lf 1139548161054572732) (lf 6936768495413189017636) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 8560145027595900534826) (lf 11074084997)) (node (lf 7449485355) (lf 6715425577628246376478) (lf 7449485355) (lf 7449485355)) (node (lf 130305886822541) (lf 1826976) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 86871016292486) (lf 3539321) (lf 13153894456) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 9371864816135868874792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1071979319478042684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 96766955749396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969714099905612644488) (lf 139650057355316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1024061) (lf 123158187999296) (lf 1024061) (lf 1024061)) (node (lf 2056415) (lf 93467615510536) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 1062947379332612146) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276964839556) (lf 1004379691844468744) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693605) (lf 9002749775282748817420) (lf 7315693605) (lf 7315693605)) (node (lf 1148553160883421374) (lf 11006312484) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 9002812845468741419056) (lf 13355835527)) (node (lf 1450033) (lf 105563719991326) (lf 1450033) (lf 1450033)) (node (lf 131405532717255) (lf 950356289538883622) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823949) (lf 6936741461720796839950) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3556974613) (lf 3539327) (lf 134153036005436) (lf 3556974613)) (node (lf 34638441930803) (lf 116560312827956) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728711) (lf 15570985064) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 114359142055956) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998019837231116) (lf 2031736) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 69823216672799) (lf 123159127523406) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 720654015100207116) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437736) (lf 1062953976402378814) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31339370061833) (lf 7600869289869380583448) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 950350790235832332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 7231889365801174908940) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 130852890460196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900803497552822404) (lf 3408225) (lf 107763951239216) (lf 900803497552822404)) (node (lf 131954281685160) (lf 9298077834343338311710) (lf 131954281685160) (lf 131954281685160)) (node (lf 62127843418185) (lf 116010288349232) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 747685509006147604) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087049461892) (lf 98966650126366) (lf 127557308317776) (lf 954862087049461892)) (node (lf 1107986125593821334) (lf 9298167918430513791028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967257) (lf 76974940848136) (lf 8120967257) (lf 8120967257)) (node (lf 112434676557187076642734132) (lf 765703206855852070) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 8265060184905422045248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 6493920523659648335884) (lf 2089183) (lf 2089183)) (node (lf 68727732084797) (lf 6936723459416915230756) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1044928033423917192) (lf 112160387203096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 14161117196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 8707664920497642422284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 80273610948740) (lf 3350935) (lf 855777391849963562) (lf 80273610948740)) (node (lf 3288637453) (lf 9298167903037351002136) (lf 3288637453) (lf 3288637453)) (node (lf 100344827939107644646129676) (lf 950362885400789012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789159081) (lf 8707745985290935238668) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112159649513604) (lf 3178869) (lf 8707718984583891894322) (lf 112159649513604)) (node (lf 64324987412517) (lf 105564391079976) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 129756532932664) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 765693304271880212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330428896601853558792) (lf 136350717116456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 9371864823832450269238) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 6125057697579801018376) (lf 680011) (lf 680011)) (node (lf 9298262528114529304756) (lf 801737501433020464) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 9372081009808703979598) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990885) (lf 1071944681640542220) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 7449600049) (lf 7822230222052832739358) (lf 7449600049) (lf 7449600049)) (node (lf 8707800064226900869260) (lf 116009483042852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 747685508603494414) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 3391869) (lf 16375513144) (lf 927828394254614662)) (node (lf 99517816152213) (lf 9298275998224501112872) (lf 99517816152213) (lf 99517816152213)) (node (lf 974937) (lf 1062972120357503038) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 97866467393556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972865490711117960) (lf 113261912113206) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16913006781) (lf 139650862661696) (lf 16913006781) (lf 16913006781)) (node (lf 2056395) (lf 1062924286098341896) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 104464342564920) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061863) (lf 7379454317788934766616) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027736546106405347334) (lf 1004396184519131144) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16443580645) (lf 747674507715854348) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 8560136017098110894116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1098975073886732336) (lf 1122313)) (node (lf 4362477609) (lf 123155906297886) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 1098994318696153126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 8707655914397899292686) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5704687637) (lf 100065759117336) (lf 8560226103384309628990) (lf 5704687637)) (node (lf 34638307680295) (lf 138550545711156) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 15839420524) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 130851816718356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 112163071557696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 136353669906516) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 6493893502061884063756) (lf 15101305037) (lf 15101305037)) (node (lf 136905574121688) (lf 13154648132) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 97318121824421) (lf 9150395792063801491480) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 116007872430092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 93469628776486) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 114361021104176) (lf 2885787659)) (node (lf 1378164161628233746) (lf 9298167906335885885470) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 114912858317001) (lf 950373882396278832) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 87970862792724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691192343) (lf 112160789856286) (lf 8781713156148537688168) (lf 3691192343)) (node (lf 31339772813337) (lf 9372026952319524274228) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901657) (lf 6936615357632695353352) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576213) (lf 846768000148668454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123708011454617) (lf 136353133035596) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187618913452080) (lf 7600977402648716738632) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 7010429357724455305228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 6494019616045590200356) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400970) (lf 131951596797976) (lf 1400970) (lf 1400970)) (node (lf 5302231115) (lf 1004392886386851854) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 936825693676175372) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 792726996664057898) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630585349) (lf 3473729) (lf 11408965674) (lf 4630585349)) (node (lf 7315267597) (lf 9298275989428408090648) (lf 7315267597) (lf 7315267597)) (node (lf 114912724082829) (lf 1098994317488193556) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 8707800028486463782924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13691363460) (lf 3342709) (lf 134152364916786) (lf 13691363460)) (node (lf 64325524332597) (lf 123156577386536) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1728568) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 9002776801278559600660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 1474612) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 9298167919530025418806) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 8707601867903835865096) (lf 614427) (lf 614427)) (node (lf 8121147447) (lf 1044931881311469616) (lf 8121147447) (lf 8121147447))) (node (node (lf 100616656707719) (lf 86871619387416) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 9150666041026793046100) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 6272631652368769122316) (lf 133056612319460) (lf 133056612319460)) (node (lf 14093884494345342271550) (lf 8707664933691781955620) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 8707908131370195288106) (lf 1006706695)) (node (lf 7449436199) (lf 9371756724247253647390) (lf 7449436199) (lf 7449436199)) (node (lf 61028331806735) (lf 1004407181514620964) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 10738581518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3506557) (lf 8707746011679214305340) (lf 10134659219)) (node (lf 134702859460773) (lf 7527091336166825705524) (lf 134702859460773) (lf 134702859460773)) (node (lf 581655) (lf 1062965523690389572) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 9932570644) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 221195) (lf 139650191573046) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 131954818023496) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 7231979435594699227144) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 134151156957240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999399) (lf 8264898033328603856920) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 950362884595482632) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 103365099356196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 8707709976285125509168) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 139648580960286) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 1004407181917274154) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366860) (lf 1062927584633225230) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 99516071190661) (lf 112160387203096) (lf 130854635290686) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9150485879449511854132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 5460866824533992112136) (lf 2023575) (lf 2023575)) (node (lf 68727597867061) (lf 792723705108496420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88521357615247) (lf 138551351017536) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019871287656606) (lf 136354475212896) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353229) (lf 7674485122781442850828) (lf 16980353229) (lf 16980353229)) (node (lf 8523833451) (lf 1062977066146562152) (lf 8523833451) (lf 8523833451))) (node (node (lf 128104984289447) (lf 7379517368183718068248) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 1004407179904008204) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 6936768482219049484300) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 8707655927592038826022) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403029131) (lf 3260771) (lf 8781713125362212110384) (lf 10403029131)) (node (lf 1089971177462849682) (lf 9298275992726942973982) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132505178595529) (lf 1098994319367241776) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 1062937482922655764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 136350046027806) (lf 130857722298476) (lf 10268893331)) (node (lf 66524816023607) (lf 109963377180726) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 81372987424776) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028021) (lf 1098969579281874982) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123158188531870) (lf 131955220676686) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557105825) (lf 8855365006862502707272) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890896033) (lf 738678309214519308) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067245805) (lf 7010528450110397169700) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15704875146) (lf 8265006119719660945432) (lf 15704875146) (lf 15704875146)) (node (lf 13758980235) (lf 116008006647822) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 9395699724) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 8560081977201117233194) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506485) (lf 7010564482205951082538) (lf 1161938600137375748)) (node (lf 4093992997) (lf 9371846792941266337816) (lf 4093992997) (lf 4093992997)) (node (lf 59928820162629) (lf 1044957718626762766) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 8781496932788888633356) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3342697) (lf 1062947375842525234) (lf 13624270987)) (node (lf 31339638579237) (lf 8264952085320225423400) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 1044951123972915250) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788341966) (lf 738671706507608084) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282159251) (lf 1376296) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 136351656640566) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564270233) (lf 801728703729385480) (lf 14564270233) (lf 14564270233)) (node (lf 139104664461493) (lf 846770199171924010) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115489988768) (lf 9298239987019668127816) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714698912) (lf 87970325921804) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104127525053) (lf 93469494558756) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 8707709972986590625834) (lf 4630814725)) (node (lf 3288686631) (lf 7379454321087469649950) (lf 3288686631) (lf 3288686631)) (node (lf 121510062301325) (lf 116012436684880) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 3449251) (lf 12616958008) (lf 5301854223)) (node (lf 64325524299813) (lf 8855301938875533361192) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 1062965523153518652) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488242360368) (lf 7010555462912068419604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307280490633) (lf 131953475846196) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 109964048269376) (lf 499765) (lf 499765)) (node (lf 1810635) (lf 8707610875103090622472) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 846774597218435122) (lf 17114800375) (lf 17114800375))) (node (node (lf 1035927981128999046) (lf 8264852997332330070040) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 954875284611965060) (lf 9372081028500401651824) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258149) (lf 7010501415318493364236) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678942) (lf 1062939679261130788) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 801737494453698608) (lf 11208302727)) (node (lf 7449600039) (lf 8264961087021922041886) (lf 7449600039) (lf 7449600039)) (node (lf 131405666967751) (lf 1071979317867429924) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 8707610878401625505806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3441023) (lf 9003074060844199149628) (lf 1220629)) (node (lf 1098981675319574676) (lf 109963242962996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777863) (lf 1062977070374420584) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 103364025614356) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279055281267048460) (lf 1736788) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 69823350956063) (lf 136353133035596) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 8707908112678497615880) (lf 6241820749) (lf 6241820749)) (node (lf 13872496542763149099064) (lf 1062952876890751036) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31338833158153) (lf 98966247473176) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 950340894631034892) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 765688906225369100) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325701) (lf 3440987) (lf 9002866888664269963312) (lf 92919001325701)) (node (lf 16107577512) (lf 8265060166213724373022) (lf 16107577512) (lf 16107577512)) (node (lf 62127843434569) (lf 14966669354) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 8781713106670514438158) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954846693886673028) (lf 138548666662936) (lf 134153572876356) (lf 954846693886673028)) (node (lf 855784546461073558) (lf 8265096207105371308084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901717) (lf 630578718380752904) (lf 8120901717) (lf 8120901717)) (node (lf 112434676557187077582389300) (lf 1062939682751217700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260921) (lf 139654620758136) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 6051198665889813790732) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 15973220462) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289417) (lf 9371765728147973521432) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 1062972117002059788) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 9002803818478277361676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 7010609516003201613862) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 9002812842170206535722) (lf 1138823)) (node (lf 7315365931) (lf 9298113859841822457880) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939109294114947140) (lf 950350790772703252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 8781505939988143390732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 3457393) (lf 7010609522600271380530) (lf 1155085)) (node (lf 33538661834773) (lf 8264961092519480180776) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069898670284) (lf 116011093688376) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 747678905762365460) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 113260972589096) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 9298059833138968330294) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 1044923083607834632) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 1062942981286101034) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125355601207428) (lf 138554572243056) (lf 125355601207428) (lf 125355601207428)) (node (lf 46734143692805) (lf 8855446073854818779212) (lf 46734143692805) (lf 46734143692805)) (node (lf 1594336947366314084) (lf 936836692819181580) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1139548160517701820) (lf 7010555471708161441828) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8707718980185845383210) (lf 13221568645)) (node (lf 3288653839) (lf 98966650126366) (lf 3288653839) (lf 3288653839)) (node (lf 130306960629901) (lf 1004396186398179364) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 666610813934665742) (lf 16846282987) (lf 16846282987))) (node (node (lf 113259295359110) (lf 3187075) (lf 15570108472) (lf 113259295359110)) (node (lf 103915996995749) (lf 9150539916047970631720) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 1098994320172548156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 801722101290909716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972865490711134356) (lf 1490998) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472885) (lf 131954281152576) (lf 139101174472885) (lf 139101174472885)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 1098976176351641650) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 9371657641756916432920) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1004380791356112904) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 90169349013516) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 7010609514903689986084) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 97868346441776) (lf 11208417415)) (node (lf 401449) (lf 109961766567966) (lf 401449) (lf 401449)) (node (lf 113813078204559) (lf 950362886608748582) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 93468018163726) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704458261) (lf 86871619387416) (lf 7674728344649111994430) (lf 5704458261)) (node (lf 31339772796967) (lf 123157382692916) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 1071986467847127148) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 127553281785876) (lf 16846348531) (lf 16846348531))) (node (node (lf 1279072875734794252) (lf 2064508) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341855) (lf 131955220676686) (lf 8523341855) (lf 8523341855)) (node (lf 761933) (lf 6051171644292049518604) (lf 761933) (lf 761933)) (node (lf 136905708437720) (lf 12751994942) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 57728186064937) (lf 7822230218754297856024) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 1004393985764278284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 7674611223571009454092) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 134151425392676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812293645844612) (lf 3440993) (lf 8560226095687728234544) (lf 900812293645844612)) (node (lf 1466419) (lf 8265096195010743402526) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 122607358115888) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 765699907515662356) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 100066161770526) (lf 8781713142954398154832) (lf 954862087250813060)) (node (lf 1107989974220062870) (lf 9371954894725486215220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288921) (lf 5460875831733246869512) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028083) (lf 792724804620124198) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 106113677910169) (lf 113263388508236) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047702584) (lf 9298077853035035983936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 6567707499954620760076) (lf 1826975) (lf 1826975)) (node (lf 68727329366077) (lf 8560036937906308562980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1044931881915957384) (lf 113259898847256) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262138234951729288) (lf 950340894765252622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 97865930522636) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 8781713119864653971494) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 882798990016839722) (lf 1089541)) (node (lf 7315267621) (lf 9371954879332323426328) (lf 7315267621) (lf 7315267621)) (node (lf 100344827939109294114897932) (lf 950367283447365652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835670185) (lf 8781532961585907662860) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112159649513604) (lf 3195253) (lf 127555295051826) (lf 112159649513604)) (node (lf 64324987412501) (lf 112161460944936) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 129757338239032) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 6936741465019331723284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573011789929414664) (lf 138549740404776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94298575369917379513745432) (lf 8265069186607118663734) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007699) (lf 6493992579054663139336) (lf 1007699) (lf 1007699)) (node (lf 9298276040562678857908) (lf 96767761121328) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3691323431) (lf 139654889193596) (lf 3691323431) (lf 3691323431)) (node (lf 11953940565910847266820) (lf 8855446078252865290324) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1925351) (lf 1098966279404814348) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902529118) (lf 9002803831672416895012) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 107763548586026) (lf 11074183301)) (node (lf 7449485327) (lf 8264952079822667284510) (lf 7449485327) (lf 7449485327)) (node (lf 8707854109071898132620) (lf 950362886474530852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 765699907113009166) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3416479) (lf 8707718990081450033212) (lf 1204243)) (node (lf 134702322573477) (lf 9372080988917983051816) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 14161526846) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 846758097833099284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 16912982196) (lf 113263120072776) (lf 16912982196) (lf 16912982196)) (node (lf 1663131) (lf 9127264264) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 114359947362360) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786663433) (lf 7527028270378879615000) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 950356287525617672) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 6936723446222775697420) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 8707709969688055742500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 11811618864) (lf 40134926082057)) (node (lf 7583703081) (lf 131951999451166) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 14161330214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 96766553096206) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980840614172431630340) (lf 1245208) (lf 114361960628286) (lf 83418980840614172431630340)) (node (lf 34638307680279) (lf 139650057355316) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826967) (lf 15839518828) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 113262583201856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 138552693194836) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980386013) (lf 639588116658765836) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 1044949473497514064) (lf 2056315) (lf 2056315))) (node (node (lf 92919941079177) (lf 9297969744653746339864) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 950362884863918092) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 93467883945996) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 792724797640802342) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 8707908134668730171440) (lf 5033271307)) (node (lf 133602945179827) (lf 9371954882630858309662) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573325) (lf 1044951123838697520) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 846764700808478740) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080563219) (lf 113260301500446) (lf 129757942218856) (lf 2080563219)) (node (lf 66524279136309) (lf 9298276004821570879540) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272277) (lf 7231763262812585050120) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 936839992696242214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105563922088088) (lf 138552156323916) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691421873) (lf 8265060189303468556360) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348696) (lf 8707529812508821061644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 6567806592340562624548) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1917099) (lf 136349643374616) (lf 1917099) (lf 1917099)) (node (lf 12175328513094859710474) (lf 1004393985898496014) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 108807751488355205487591464) (lf 1062926485121597452) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522847) (lf 6936768498711723900970) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 7010609518202224869418) (lf 1409392645)) (node (lf 4093943821) (lf 9372080980121890029592) (lf 4093943821) (lf 4093943821)) (node (lf 130305886871693) (lf 14161182740) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150634525732254580904) (lf 8781587004781436207116) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3252619) (lf 855787287454646328) (lf 1171471)) (node (lf 31339638464533) (lf 131952670539816) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1826872) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 93468420816916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520954929301) (lf 109963242962996) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 1007643) (lf 90169080578056) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 1062946279820984368) (lf 8523800691) (lf 8523800691))) (node (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 9298239993616737894484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 8781451909986754379812) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 127554758180906) (lf 2617319431)) (node (lf 4228210703) (lf 100066161770526) (lf 4228210703) (lf 4228210703)) (node (lf 100949364644900102929465414) (lf 1044951123033391140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 6493992582353198022670) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3539325) (lf 107764756545596) (lf 10403094675)) (node (lf 134702859460757) (lf 8264961099116549947444) (lf 134702859460757) (lf 134702859460757)) (node (lf 974871) (lf 14161576004) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 7010609506107596963860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 1572928) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 138551887888456) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 8560145008904202862600) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 1310776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241161) (lf 8855193843688383250456) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1044951121154342920) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 8781397853597086302220) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 8707718976887310499876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657170950) (lf 3490135) (lf 8781496952580097933360) (lf 9740205152083657170950)) (node (lf 7583834161) (lf 8265006123018195828766) (lf 7583834161) (lf 7583834161)) (node (lf 44535523156041) (lf 1044957720505810986) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7010609502809062080526) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 113259898847256) (lf 134153170223166) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 9298059832039456702516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002143725928598) (lf 720652915320127496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306045013) (lf 801730904363253796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 105014166282395) (lf 139650862661696) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650863194270) (lf 138553498501216) (lf 139650863194270) (lf 139650863194270)) (node (lf 1135030266232471756) (lf 8707502790911056789516) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114833147) (lf 1099005863165591656) (lf 17114833147) (lf 17114833147))) (node (node (lf 128104447402121) (lf 7527091320773662916632) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 950367282910494732) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7010555458514021908492) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 96768163708966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11476770955) (lf 3309923) (lf 9003074054247129382960) (lf 11476770955)) (node (lf 133052988022930) (lf 9372080983420424912926) (lf 133052988022930) (lf 133052988022930)) (node (lf 132506252353743) (lf 14161412144) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 1098966279941685268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 138549069316126) (lf 134156257230956) (lf 10671562903)) (node (lf 31339772715033) (lf 112162400469046) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 738678308946083848) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205973) (lf 11141382182) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 123158188531864) (lf 136353267253326) (lf 123158188531864) (lf 123158188531864)) (node (lf 869299194305052832) (lf 9150512912042392404040) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709622460577) (lf 747685508469276684) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245757) (lf 7674611236765148987428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288686629) (lf 7527172385566955733016) (lf 3288686629) (lf 3288686629)) (node (lf 15772278987) (lf 122605076414478) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 7010609501709550452748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260711) (lf 8707655929791062081578) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p33905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c042ce529d84b20dca94cc7270ada1bbc37c875f25314a6e0679241892a490294cc7a7252f19c433a859ca52b1424097528d8aca4a32949c8c310d5491e2b29246a52315bc1a8928f8212059a946c57710d6230c923c7ed1182491a945c509246949a62b29268a4931544924526f8ad249ba926c4e9092a4932944d111250f0dbc439928590ea207a941c321242d4a0628286110ea549fe435927d9186230293dc55d0c9e1e3a93cc325242d49de2b2872306821e6293ac86b222149ce2b28723069a1e62924c347249149c62778576a4df13ec2a98584a4db1e64935c8c11186205c1b752698a86485c92888b5096a22dc4368576a4cf1c8c1a09250a48715a4921526584b20dc2931c3b707e1498689e8774a4bf22dc45a525d9172214c252525b90da444292cc85710ea22f43ba525787aa20ce42888b71065495689e9110a47b142491e4853914e214a929c54b092a138c2529143222149462b28759242e1e64927c8b5116e2312926c4a50232492e42888b70fad49262b28759242e22d445b87ef118a491e0aa84bf0f31491642888b70fdd490e280922aa483129491fc853114e1f940a4523d82de03fc097523b8ba21e9a91cc7750aee44f689e88b4a46f1c9c2b685fb0b3a1d9c33887a6a46b040c0975233892e1bfc8a5859ca4631bbc37c859ca45f21d43fa522d8e561d3a3f1c8b70fc548ae2ab8584a45313743a752278e86489643988751155488e19f911324430dbc90fc7ed243b230c40b521b82061ccc17552198ada1c9c3d452178eb21dd290ac1392226484e0a492118fda483e46187e08803100429d465d8ad21972906c72724171c0c904c4fb0e9d481e0a08166a40b15641cd84aaa40701fc34347fb80b61fec45787c4a40317842ef84dea3ff18cc34051fd8e661ea28fdc59b018a09fa8fcc59723ef011c0d251f5915647ce43a87dca3e316cc30d51ef8b66195a8f6c62d03f701fc0fd51eb8bba1a0204ec0890a75026604c800b013947a628284de913f1774319889f0351479e31681f6a3cb1ae42d985d703ba186a8f1c5c10e1d47862eb81dd2345458626384c922c1477e2e88680a3bb030415c9180a3b7154c25651d98e56475e28286170ea1475604281f8a3a710341cc482d90d220b28e8c41f085e14ea8e7c0c1239b00c407251cb8b9a17d28e4c07f03e9471e24f8396a38b165c2cd81a900220a028e1c4f909bd453e2da861c913b00e425380ec8f7f00e48a747558f7e22723a6c74d09921d528e0c6270ca946fe02581a8a37b15743c651bb8b361a023d8c7b1000d46e602581f90b2e06a28dbc5bf0ca946d634a85f0a3671e1c3c0910aa363225c4588882a35f10b41d651ad8b5e127c1cc4803806e0aec0c947df915e200a3e1c7c30fbd1eee29a84368f271eec44d478b8f1614a43c951ab80a2137a8d4c5d10c39469e1cc86eb113320ac3dbc88911311ece05c86c7104a20ac3d987b710061f3c44c82730dd20c0c06b51a58066062a8d1c04b0349468645787faa33f00ec2e28190a33b013422885db0781466e314862b0a75466608582eea32f170c3668193001a09f28c3c1d5232a063c2c88593230d4656004800b034a165c0fc4271817209c28c9c803115e203a8c8c2af22fd463e01d85c50751463601d918b8b8a0eaa8c4c4fb095d1f4606b87bb8f761f42002c1bd059e0fcc0028272a30f069444fc00f03f110ee26582ee886b10ec29384349053227c4145185807617140c7408b8c6e022c0fd518381824606366827e90f7170c366827f001a064a3dac7b510f6163a8bfc27904f600342ca81928cbb154c27b85828cb319642c9865ca2fb230c3f6517b8ba218628bcc5b70c3145de2de8788816713043f888a710b902c6058800f016545d636682b70e2545ce8ba917308da117c4be5175a2e6259c2318962a2e324a44c2c9850dca264a87dd17121f545ce4b7897308ce25828b8d0ff0d1a44028b7c6cd0b6a1c328b6cd370e7a352a8b5c08522d318b40fe51678e361d148b2c37322c72294453881aa2c315a42bf87a70a6a114a8afc569092e13dc26f4d1b837206b468d515d8ad214042c2515b8ad211dc1fc8454a26715ac899515980fe024a8abcbdb17ba137a8aac2810b3607f2171c6d105c60a028a9c63503f11b3e26f853b0d9e16743b38736a23f447c0b69151828200521f9c5cd03350fb61f984c707d9453e253914d8b820eb28a5c6310c5e14ea8a4c3ff0a7618bc22d51478a0e04c28a2c5070265450e43685f9916e21422fbc5f90b1617da8a0c853114e1f9289fc7e3227b22dc436513b87ea104289ac7290e4a1d8c2ce48498ada137c3d0853a8f831f04424513189fe11ec1db9131226a0fc41ff85d10c2a1a0289cc0e1026112e625f84b90f3144de2b583b707f211d422a51358ad211ec899c3b708b144c61db856908f61152897c569090215542c0512d87f210c2895c6d304fd1a1e31981fc8d0b1a1c2cb8684a2531fb446187d4a24f142409951258f32448e3fa8875119504d639a859c825704d4265812aa24302240fd511f820a04fc0b6511d8b6a186288dc649223319442ce51138ace04e4889511789b2132403483eea22b13d41818742a2270cfc88751118ac2138c29f8576a21f03ec0aa510d89de15ca885c07d010214ea884c593220f00dc0c95105818209f2881c0310129) (ReplayFast.packedGroup 6 0x4f4e308874aa7a300a403553cf86ae4a3a9aac4970e0a4d5291dc73124754f363af91fc895317b425453cb8c8a4c4a9e4c34b24fd4f1e15182ab1f494f1608482eaa787127c63e48378dca20da9e0c5690aaa12042c153958ad214142438588a6b3158417f9358a5431cac95052f38dca4f02973c13925a5210645e8875108120de24a8551065620da938c8571179497636b874c915315a49794873820604c241bc77501aa49723eec7270e9e1d4c37992368fb31584938887310de21d445388ab0fb24e523edc56125cd12a624b805709ea0c5445484bf0976046c3ed87dd112221d441b88ab07a21d1c1c486d709514c9e27a8551264d4e5627a831500ae17b49ca47ed91861fb498153c18aa20cac9c745778ac215da9dfc139260547d6180871d0e8522a624b84f5062a17b48fa8745097a22a4455889110ea20dc3ee83d1022a0e2406384aaa3eb13d418a80570bda046c8fa8744a77b05c409753bb87f2155423b843085d31c6c3ac855106561b7417487749147228c39f51638ace03cc0aa436da2c60db29dcc4710d4d4ede06392bea76b205c1b853b38ec61d842ce53b1903620d64538834a7074e0c3a652858c964ec2411c7d9114e206c1b747f58fea4a141b547eb90461faa9cad39502354ec6322859ca75f155c98748c1918615944608798a75b15a4915536185f24d829d5d2250e894ea6327878aa74f1cac9d2c6fd0e9d4e8e284874ea51b4a3425b84b522494e863958752a73f1bf43a6539d8e3a1d12256c4fd095947f62b7835723f9128e24a84a2a7370c7c066936f06e94e662b481770b094e5e067924ca43f159c90f5395897e1d129a6c7e31031202e3f888a710164d329c9c62726254ba627d92e8a483152c92053918ea6175426f538f81aa49029c6c7270e9d4e2e06a8148a7130b149be82c68f73001c43487b8a70f151409c92e38ace4b8a256c70909594e162d9859ca7071aac3c55381818e0522887c567069a443a9bfc495018e12929bec037031d4c0e2b3930290af21d442b537b809a02ba421c8c310854dd60148092823b159438d9374822b047425b8114a6f30d2c9a653778aae4c7e2b48171263d4dd633186a70f3a49f444553738e964b1491b53718a3e14440a4536f82324db696b881aa5d3125c974536b896e12d41705369892a139c06a86e10a96129295ec4972579481624b9204a6cf00d4049536590ee4d8e4108374a6c3095419e836aa6bf1a9c447c891111d48a62659228a6bb15743278788a6b71ca42fd874aa6b303d496d53578aba1e229aac39f09514d4e12a834506e54d4637e878b26a21d3a974c6fb25d14c162749304895b125c2ad84aca6a3192c32292d4a69f15743c7534d832e0b82899c47d22654d2e0678148a443159c9105349892e12b245ac71b0eb20d1493642e98e860ba445a5347a4be20629a2c551019a4bbc9548118a24b15948925343a6361d0a936c56524d94d063ac933ea64f12540679326a67f0cac36e9238a67b136c26c82eaa677156c3c8533987f214ea913c4ed22221b84913533786124cd618f836ea4ff15842a1875924fd21462a48850a66703542a586e124810ba645b88a285cf0b9c26e82e8a6631fa443a88bc90a31d6438d849509ce1b6c428532f8a96033c079924ca24b44940aa532d8e664c22995c4fd025d4c262b69308a6531254993c6db09494c962a884f50db64a6a90fc155243e0dca991c569263d4c8622580b0a63f140c2c2531da43a0dc2947c52b0a464a3a428c4a510a2215c45b88751146231445e873f0f2e1a343b8531b8bf2228a98cc71b24a148e62b084ed0a8648e298bc49507161282404c8c310114c56451874290b7230c42d84c0a6271cb4398859ca623147c939530f8ad2121c27f8580a61b0a34770482190462082985c8c9108f224442353098ebe1ea2983c7090ab61e32982c0cf02314b4e2b3834d25a54c0e1a4910ea6030cbc1c352ff89da15142bb527f8f3249fc2bb44ad81c212b297ec4f10bce1d122b9c4eb08e215ca97dc5d70c394be68858014a5ef1d843c652f58eb249ca979c555090a1602978c60525da1672977c0cd06560522976c6450ec61e22923c5b90319483e0a4920f248d4bae2b7835125d6010c0b552eb8ade0d449489207027e0052969c75925a6443a974c55b09594b9e2a29270a54b205c40f88c310ea1fb443992a502a94b961a385650cc609641b8881711861fb44608155097e1e728edc49723b54b8e93880f310ee05543fbc8230fed4b867998f4905423b8a96fc2a71f454b76453880aa5b71514277927102324b6643792d7914e1f6296ac7290e4a1672969d12324e548869108154a5a322dc45a8776a59f205c40f88c310ea1fb443981550a2615da935c34124d649da90ed21d11814ab62b2854525594b362b6835502ce14e43d45293a5261fb2965c44b0d054b263b387650b394b1e01880e50026026a962c4990eca1b528c4c49723114b0e3fa928506e14b0624b855909594afe24b84aca57b0e6c25452bb8676499295cc5b30ca94ade12c8374a56b125c25452b390ea21ca958c6270d5647ba957c0c104f14ab627792870aed4aae0a492a98fc61f5a894c13901e6484c0aa4073a2520462038c071001201ca953c5570f1948de3029236a54b12dc2bb52a3a1263ef414390a6a54317943a9529f8de6)) (q (ReplayFast.packedGroup 6 0x5aaa6cc13902a9535e1e084dea83b035476344178942507420b513b8a8e44eca0e84a0a6374c6c39f54d587163632a62c83510620f4c07894c49097212c3fb8156a9a717041d254d187fa10e289fd4b7227e15daa67d2b30aed5336365870ea997040403754c980f6024aa63c2f70e85531602a8132a987040c09954c1876e114aa5fd11b297b4ecc3c454bb90da50463f1925f282152e628d8412a7eb217441a93f4a96f04e40a454b58cf21e9a9e5c64b279552ce1fa88148dab1c9436a54b18a1252a4a57c4dd025d52b6309939ea9570ec49f654a98a12529e3098752a843508425254a5875616f421b54a38e7a3cea896c479225952863938752a93f22042f8549da52615d2a4dc75f29331c9c3d35497898e136c09854958c1a1672a49c509026152462e283aca2df0b0c8b782c8a91f1374099548d908e21c2a45c0ff0265522693e88430eb219843cb84bb0889521e3138656a5b713dc96d41eb808e07aaa42c4ff090e1622a41c3890dae4ad2a40c55522b951fe1ab8166a4af0e2c2a3925709454d0e9a184a4a8fb00d41d447bd8aca03d439187bd11961e5a985c43f26161e5aa3dc4dd02cd51e6309874ca86b152406886e509490f56084873306ae0baa1e7c4f30dae12c41c483d5286a0f3aa3bc535087151d60cf87350bc551ce39983570f5d51c641f87e6a8df1d64a2dc71b28b551b6036946b80220392a34c6d70e9d519e3d487a70676197c0ac844328cb211c3f95463a76614eaa30c429012d4dfe36b937ea8bf0c3408c945d897e1d0aa2dc6610f2d516629a843728af10c401a83aaa8ab10c49b3c07b26cd514e2ab8580a8a31474208544f8062024a08ad24b022951361fd859ca8974da43709342a8931cbc13b86d4a88f146c3cb54458a3e1e62a21d17d24fa4c46988910e8ce716741ff867308a5105628e8414a88313d418682e8a87f1d64a1ec71b0f2d50ee00980e4a8731664386483390661282a1bc0850d0d50d625e873d023550ce38d8798a76f1b5c9db539d86064e72a18c0f50606046aa17c71b24fd11061d88440a85b00bc1d3542b8b7619528e9c10b23a550a62808580a84f03cc09c8152a84b14fc36d911122861282a11c86b22fa054aa10c5f910da15daa0fd30b087d507641f8854a83714fc3709404a8331114985879aa82f21b42ba4893887e1a843e0c7c11125505638d94138eb21e62a08d3710ee94fa6282861727d20fbaa07c8b90ee950362e083a8a8170fe422947178aae161a388c7170b2a1c4298ac4e90db61524252924d0bf212fc98a54098a021622a03c3f5088150162ba91430949500e2ee81a8a803452c34153798962463c164485f8a9e033c982838b26f11ee63dc885ea7ff198c3ce53fd8e661ea29fdc5b7075146660ce9198a7eb4fd439f53f98aa613dc2c053f38c7a1a829f8c85d27e24fcc1c486d709614fde01d85c503254fd625d83cca7e7179c3a353f1906a21742f383cd09761d129f7c75f0f4d4fb61fa843ea7d71f8c44453e989b21d429f3d2b5257e038c1d453c789b21d4a9cdc03907514e3e331834b0f394de692584a2a5ff15542c052f18b6e0e92977c72b0ea14bae1db83e8a5b7154c2c2510d85fe4432967c02b005e12aa952c10b2537012426f527987424ad2924c63d0d5148ce06384aea3a7041c00a51a78bf64bc28a4c6f1246544e6183939aa25314243ee511f8a964e3a68dc10925d515862b092da9187158496748b78ace44a2458c54b253522be2b092a4914f16bc8d347b385161eca452c56f223d225e391937891230c9492448898aa24bba443c56b22910b8e00982e290ff0aa49e3487d8aa249e243cc56125fd21d62d591d290d306dc68d486789fa44e20abc56702ad15ee2b0857a8883158c22044a5892a1292250c495094115e62b085788f3315943cc415b8ace056a0a9c56702a505662b381588f3715943cd47978aca1e5a3cfc5650f3d11162b18444887f158c21f44438ac6110a3dec8750f791fa643a87e890cb22c444b48279162209a41fc891107d20c6453883090bb229c4524839916e20e241ec8b710792056461885c876b20541da4863902a221a417c815105d1f2643487c89027222440947cf91121f3a430c8af10c11ec645787b08b1f21f42c7486190f2163a42fc87f0b1d1486433852090bb218c290483990ca1482260c861098120c642e84c08f7b217c26043f790720fda1dac8310769001e3de80068ae715842b953e581f605562b381548aeb15842ba53e383ee166c0fa93e1802609fa95ec4f90ab24af29efc0ff02cd1e762b2879ca22b1c7488a53558ab64d5291dc56d24754e8628493a0a40f15bc903522b8ada48aa8d6c025235945d62e1917490f70adc43d5197856e465a36ac4990da9161e2b485868b0b15a42c245838ad2160a2c0c5690b0112c624b84b08957125c25544af892e12ba22ac56b08a916262b4858888af15ac22b44538ad6114a22cc56b08b1116e2b5845a8f5f15b43d747a78ada1e9a3d5c56d0f554f76081912682d715bc0b541658ade05920b3c56f02cd05a62b781688f5315b43d447ad8ada1eb29e0c4ff278148663af9218a7b70d4c99652c58e5a4b12897c4ff225d4f663a7874d26b61c9497852d98ece1d9433a9237253e1d320b6c56f02d9443607a84ef0ac2046c96c910ca7af0fe421b53d58a0a) (ReplayFast.packedGroup 6 0x8a472555f78c4e3f462df93129c9757a480282d51fa2053c1198e4aa02f127c80b4e51abd63abc1be93db065e3944afac2f70606271a728d5bb0ebe1eac823905105aa3f5c0a78e51047e57a47fa55f3a216513a827d04f20ae0a2c1448287210a3ab4ab88f98a2ef156c3829177256957c6273911e9f0b3e147e482051f2d36b66d68fc9043a3e5aaf7cf991b5e08747e555ed9b323d941088f129d5f3abcaf5d3db125d579e1438eeaabc3022c3199121a24214ea834d03320d207fc10282031f82436cad78e12abb7098c1c24eafabbe576c98484c9065e13749ed95e7070a57ac85582cf1d5e57847f555eb859a3cfaaf3d5db26121cc49ed81a32bd63fac16795e6abd70b541668fe4abd318cc0fb55e7a1560b547f255e580ce018c00a55e3837e3daa9d5c4ed0bd24eac2bb55e183b604caaefd219129957760f0818aa11704e4a5b87ed0fc13dde7bb908b041608246f6508b9f3a08446d04f77a01a3ddc1118dc49f43004c0764eb3a21656cc0494eaf9d5e0c341818ab89d5f271c17b89da9d0b3abc7598fa105463a12759c2a1053e3aca757d08b1d5e0aac7cd533389ce4ccaaedd3db065e56ec79855d98b7e0632aebc03101d946fe2a780910299053e2ee91be828f051c289814eabab13b42bb450f8886143c2ba55d3818e4812ae8c7ab0f5a1cc496455cfa59256322a0c5410ae9573601b84b0ab9700dc01d84aaab9306a439885dd0f5d551607d871d09da0d34aa29507aa0e15daae3c4830c9e1b12ae2c33b270d445642e92d72229570e44786a495c318fc3208ae0ab7f13d408c511589ea56fc88a55c18a3610faadfd3b7023156f62dd870eab6f4ad4adb92beab7709ec36986d10f5156e695f92b5018256de01c80e4a9eb0d34a7a910eab6b4ecca66520589f24812ad9c031006a12aaa0fc66f07620fd4a0f879eab634c4c3d655af80665562ad6c07b015d56ae2778576ab5304e4a8b9110ab4f132c26d83eea9ef53dc9f255a5a22a48943ed55a38b361c4a082c13f020a059aad0c6e524a5508629f9420ab3f0a4416e47f98ff20e52acec27b0da61b343c651198c4e4462acdc21504463aa2accc5f32b2f016c3e48884ab2b03d4a9c558bab1627c22b0c0f50ac1564e0148094a897139ca2555918aae5396984875f0e5a1e34a72878e82b703ec1d8834902b551eea3d85852b1f132426592cca8f714ac294835528f656361aa87a8ab17033474055418aaa5502ac4c0cf1d014e5e2a580f5272d561e09c9162a1cf0e2c873551187163d52059c3b1016551960689510a4b3166c32b415b814e51940ad44178a8e0e2c20b4807a4b21292156c4a5100e0ab2ac2ce2d210a08547e7558383ea55f2abfc6430eed2b9e36e86db15cd55f6abe95812afe3fdc10f8dc2ab0307fc10a82131b9155fe10382091bb955f6abb8f8d1b3e08347ba5577aaee367410c8f7aaaf707fc10b8213204d55e6103820b20b955de10182011b49043605e810caaeb18642cc8712aae741846f3820d200155c601b956f8b86064aab6d5652ad70d3c51f55698cc6437208ec5e70239559e583956586920d2c52e407381e601cc8b155638ec21e3aab0c0390759557e288857687cb0f941ed84deaabb17542e984deaab714fc2524a0189c613a42728a00aa3716d4a8d5543840e084c80152dfaa86556c96f9092aab70a4414a8fbcaa873f3caa190ccaab316fc0c955578ade15b41b155558e361c7449e555381ea0462aa8c38b0945553e9389216aa9b1b84495554b89ea217496b8745097e0462aa4c00b03f154462a49510a2770e2c89d554788fe161aaa2c5130a224492aa1c28d2139201e42b8806aa8312142c3553f89fe1612507c6e10dba283aa9ec33f01f6230c1b7553baa060fa2a9cc0cd0ac154de3d487ab0e5a4f2c94b95358e0e1e2aa84c0cd2a1151669d78557090a193ca2c927aa25b193c89655338e564a02a98c5fb0e99450e8a1936881df1f8c92d40e981de0034074552f819e1582a96c6db0e85544607a86e52a214b6639387a925b21eb2a95c5d7035154a6005806caa4f14049165525a21e48bc465834d0e464ffa16fc55705bd548e0aa924509490b7e28082deaa4303341868560aa3f033417a8560aa3b00cc04947b5810a00521fbc7b507ed46e604291b8aa3716cc3c555198eb220daa8bc7ed10d5545631691b6aa2704e4981917d10d61f6aa32d4650889544617a924caa1f149c2c05227861a489aa86c32f0dfa0e04a85d5050f15542617a8118aa0f510c43555058d721d32a81c02f075954062e1870ca9ff098c1c054fd814e054aa7dc53f0ae953e633c8452a9ef4a4c88854f5a2461e7216fc75f0e4e48643d38379271a1d4c3c786f90dde174416f54f38c1a1d329e4c723279153c6395938d06a61d4c3d487ad0e0253be2e892c8a9db1ea43d6938d0ea61d9c3b294eb8ba216d42ce5311a5921e9a406c80d25ba48bc4639310a9d300cc0c954e78e361d0a307c6030c1e1672a72c5bb0e250b7e313859c832b185c3a9411b90de4b5c435880901ea046408d80c700aa0b1c0f7826f032a0b7aa71c35325921ea2a70c18f00120692a6fc1c320ad1fe641787f8a0db41b424f8eaca9bb19f433d859ca9b716f41d4484b8f4e1ea432f833b10961112054c14101520592887c139221d5226330875924fa52243cd809f0676))) (q (q (ReplayFast.packedGroup 6 0x2fde2b5856f0162300a5f4cbc517ee2fa41218c5d17fe583a5fbcbc52c12591a5f4cc63195a08ec1068207041e314c5f48c4719a20754b054bf58bae07542dc94e097cf15ac2b685dd034a1a240049644978b479c5e24bcf83c6063a5e2ccb319ae58545f3822504422f3c5fa8bc5230e480c5fb824718152f3e125824518c2480c5e74c61988e461c6294be797ce32e261cc1a903d930b60fa81f7001659125f3c56d0ade30b41bd835e97b330e45ec8bcb04422f9a62dcc6118b6082c6544c61840e0884630564986e648743ce56479966319c1078cd6ac1700ccb0556458b26063a8abc5b9196b00cc0c744d389a6135426b84c5196a455ab21cc6f043a325ab20c5d7034558fe3638274ac7b175c9c2563b8b720794b1cc02d031d55b60ef956c987330e4111821f195158de2cb8656987330e41128c42996b088c65a41a78bba069aab6c5d71843011c0d34ba78ada15bcab2956d16152e4e5d3866f1725301e2ee81a297ff0dec6104baf83562ffc5fa81c9038e301cb158baeac6b135426b82eeac67012c0d05617ac2e15b42b78a4d069e2cd2b18c02b00dd58be2eb859cac5b011c0d0562b808e58a62eb81a4ac4f00f402c56078ada581cb12c34f15492fe6b128bf90496318ab12c241047e302ab11c6c70dcd58861a38341147d587e3ac928cac3b0d7c175561b83b6011c2ee81a4ac3315a42b7817cac2f15b42b7834506862972b00c03f03352f3eb008bceac2b15ac2b780b0ac23172c2f9560f8ada15bc1af56098ad615b43578684aadb15b42b7956cac0315ac2b686332c0140963819024a9f7138ca7d56078ade2892b00c5dd0d1157f64318800abeb17748d155e38a121d4a16dc29b053e3eea16cc2db097e0b62ae4c05100961152965c6270bba1ab496555bb80b62e3641787ca96fb140c0ba812e96f32df45bc84651719564614f82891f115586ab0829f05123e72ab0cfa70526421a5bac46f16e92dde231846716ed2dd6234847116e92df6230846b16f9546e3138652a8c73a04775829f1e7d4fd627d855b0df64ad233bc677077a114a1f1c55d28c500be1f185b7005e0eaa812c50901c24b0481284ae882f139420b53cb8b6616ec3a54083817e020c00a535989e2179c9fa51199bba3e34111905ca0b718343a850258e56040c7fec75102623ed601785b707c60ea27c0c62d0b7e195a728c03301352c6e17a8b1a9a43033c9ac4d1789da2a242bd4d15911e21c2544d5c310e10eb62ad855d07592a162de85c10f1506e654485e7150906ce0d981c50372074468a41b39a2e072c0d98d209c97392c72890629a2f578c68b4e519f32087c6f44e4b9c963ef410a8e0a9c97084c10c8dae9c07380c8128fb503fe416a701ce030402084c7c04e039f22081c7fe4db19b624c24398872d0ebe1eac70191190132392c70185bf1ca24e4e9c98f871bae087c8155393a72608341038daea72757f47de51c585923dde06082809ca31d7caf487aa9c07380c725875f0f564f6c3c587070b863944af495bb1eed3f467e891c51b92082c6d251c584224e4a7e8ce051f6e08248134eaf9d5e083410f8f829d5f374c1038daa9b634c24725875f0f564c4c313878f0aba3abc04c86330c4e584c04c95f71fa236c2757ce031c964c243af87ab27b63abc313863327961e3cae491c50aba0024007809b070207547bb4eafa6124c4c3af9309099245dc3d593db029e392c398872d2c02068cae481db0012004475782812c1d3abe72583832612137426492191d5e5644076852b026205b40bc4fc78016004c0734e0384de392c3af87ab1c06189cafa83810d5e4c24398872d2232195c38385bf0589380e725875f0f1e1574afb8e4b0ebe1e3c2ae93db26121eacafa93071f8e1e2c2ab826f0e0e0264b04852b0e5a13746d8814f279605b4b038383070205e40ea81dd0586558488b94dd092245cc70e8da90442380a6d8cdbd1b62083c6db53cb8e62068a7e3c75f1c9657d498487ab2c223f1c3c7878b0aba1c1cb048fd1813257dc11c8dd69f8f392c984875f0f56189c7e3951b26253f1e3af87ab0c4e392cafa826f26121cc43968fc72c0e583cb0b4fc7a6121d7c3d586271fa25844725921927b657a49e590c5207e081c7e353cb85aa2a3458393cb0bd22c120aec15d2c29585e88c8656ac2b020c05656119c961d7c3d596110f1e1574af480992c27584cb0a902f041a3832b0ac20f044a372ab09d0b7203e08446ff5611a6121cc43af87ab2c021abc31386831c9609bcafa82672c1e1cb4a6e560f83121c1c162560d828614eab05c5bf031d58263199312a80b138ca0256079c9653fab02c16f02cd580e18093aaac03392c1c055f5abea3abaaffc4770b0157f67058209205557ee0ba93acabf3170c0c655f78122250aaface512bbe157472593db214e42ec70582cd29c957ae6c082071af9577e193891ca9cb0244499539384463dea757ce4b261213243af87ab243253943c79177272539467259309099e13243af92190ada02642ae8eb329c9392eaef95eb1d5e0df41979309099e1374264875f0f5615b472595f51ca2415cafc95e91b8e07fc1028da32bee37daafcc203042a0874afc95f71f5957d604c855d2216024c01480310261394617b891c9c9757ac19795f51ca257ac9ed832f2b761d7c3d58e4b215557e6af490189c97) (ReplayFast.packedGroup 6 0x11fc9fc56dd8dae1d02aa3c4ff08f616028b2d1650e8554ee42e945ca3b713dc8ed4b9f995e31f410d8cd295d32e7c5748af2876f11ec1db84ff2a76498aa41c5bd0b660fa23a3c85d106a1d1ca4183cca2c70c4c27a871b068e458a8b0c67908fe551c8b08580adb74a5c3d356d98e661e9ab6bc3890dae43aab6ac0d1100d5b4e0ff8fbcada31c7417e8742ad9f16cc30c56cd868e0cfc58f54e1859216eca7056cb8db61dd2a0ac34f28295b261a387590f32232c9179586ad8f093c82b56c58bce11b435356c3908e2152852d0a5054a3eaa5cfcae90dc22e7ab60c5dd03dd5afeaae8618a687139c9a156bd83c25a1ab5dc2ef05ce1cbc13f56b9a4fa1e72a48c03b29215ade35687a6ad6b0e2c4f856b3806e0642b58c5bb2af1458e3a188a122fa49f4a229162ad5f00dcaac51c5a38a0b12b56c07b01595aae060827ead5306840d1804f24015a9e863907f04263f22b52c4f723b6503462356a3834a013c17556a187c24b3c1d4569fa4fa4e3a92cc59524b15a765b0834d16055a6e147908ca6f31c249bc56998992132c17656978d1617a40dc53fb87be4fea994c4e726515a5618190b2ad27132426582eaad231b2c3b443bb877601941f7568f8b26166c387568d92a20d344975685ad0a58ec7ae53fd86a64ff2b45d6851e755a262c9859b0e195a1e2e18cb4ad0b39f40898d10820f0b9c177810704fd45368a683ecad070a1c75856818e661eb2262c4c50a7559fe3669664acfb16ec2de84b08ca716542cd8652acf70eec1f856678dba599a2a0c4610a8159e62e18190acef16ec3865675a056400c1098f86ace70efc22d56718ebe1e3ab37c56b076e470ab36c24f1e2d07ae0f581f0acd71c4475d565183063ef221dc4c9087507ae0f5806ca07b594481e566986a60e0ab33c4ed0aee21bc42e92d728bd054e0a9809f08b5531e38e94c6accb170c387566388ae116c1db849295d31b6c36e8ae8a6f34afc27c9378acc3011c0d455a38b26568ab2fc46b12cd5976967812cacb70cfc5855621ac422972b2cc32106de488440c851f24be595e19086dd0ee9592612c871b0cc60d14b245347a68e0dc2a19c009001602b2931c4ff08f6498a8b3c3472cae12dc8b34c5b81e61c6c1a38c5b22fa49f4a1954b98eee1444a5c4c5b8626205c1b7831309ea22843ea87430552316ab2bc71b068e0dcc90f88170a3e2302b2ac63d0ee550ce1a394330a3e458ab29cf932aee3ffab28d0190e7a4102b27c1f90b26064a352c6410d493e167c2964f042e07fc820564fa0fe082c800564d9bce127c6b65035ac9a08741019034ac9b41ac1088ffaa95f164c2cb861ea5d7130c268812ea0b31324a574d698202014a66ecd6919ba06dc6b64d679aee359c10b8d6c9d4b040c975813292f74164830849f1d4920ce85a8ebd093e42b2030c46f08c625ea02fc8330799000602f800100c11d063a084b50e8d592e16482c30d9a0a02b23c33f125d55462a39550ac071514a8355818e3a580aa84c0f52a11506e276941aa4af139492b55798c5a195a5bccb7516f12dde2348b76a71f1c8c9c754058a7e501216dc2a305b555de0ff9578aad75604abb5565aad61e54ab2542589c650929cec4f5273950c627a9430a96f1514a5b489182722242a4ac32f2929302e2e08c0aac7b1d6493b55ff8aaa57fab02c0ff2c09394603f8e50abbb00b4aee5635810a07d2b0fc501271951fe084947ea86b13a4a1a4875804221d2428c56510a1311e27b8c46abf7140cafd547b82e651eaab8c2c12ae1585e2ab9428a6ab13e49aa5615a2be4fe4224919d0bb6121c3414b7d82062df2b07c2fd24450b7e16f9242a27f035489f56098eb20d1c9465607a586055aadfc57308e221c444786a8aa4705d496d551b8e621cb496492970f55470e24b91c2887f11941d8843e889b457c2ed844d0d05219e081806910cd538616482c30d9a1c3241bd2f30a3e20da89fc53f09c644faa4ac6fd0f154bae26482eca44f135429d48078dca201a875c4f70aa64ad2874c5550b093dbe39395e29a5f43a4837869121d534967428ebb050e3a2a434c1e1031d070e29c878e836706cc69788691ede070c69251afab4e4512851c4bf02a942461318386830306047e882211d5d42267ed9019042e3fd27edc1ff0416414a7dcc7eb029932e62a58cb899a31ccc6684f919bb637dc1028dc69a5f06cc6978f9103623f6a7d4c1e327113e7e0f1915699af13ec2554cd18206137a65cc0d50272548a631c31f18c532b60488146995304241774c6381aa152c90a4c618dfa317e284938c98bb317462f8fa9051a428a62fc287050a3ee262ecf9f21120a648484c5b862656fa62cc71b244d18a6a8d86530c521e9a629c47d25d5311e2a984aa9817129c1d5410d821a02f400480e498071804a4a48b189d222c25ffc5d10c5e16723bdc5010e4e53b23b9c7730a221dea5fcc63f0d492fde09c928c97d304e4b0f4be78a22147c9714bb5975e2ed25e2c0350b7a46ba5dacc4b1966084c6404baf8ad615b45e28be92c2e58545d782630d0a2fe25d7cbe9178a0cec5d396352c2a135426b82eb04ee581c5f38baf047e316461781c718b607245da8c5f23f258f25f3cbe9178a0cec5d396352c2a2f9c5fc4bf1aaca2c2a05ac56b0ade002400580b497d32fa45fb960f06f615ac2b780b117e1)) (q (ReplayFast.packedGroup 6 0x3eaa88cd7e12232084c10a8e04a2335f846f1821f22315f861108223042e37726d2d7e11b4a367c11291189b4b086c6d257e19f2636ac10c8fb6afbf4804a6b57dd8ebe4a9abedc72305c15f6631a81f6afaf033445b57d58ab61d7c3c457d39dae42d414f8fceafa302fc0725447892e126438a529d868a4ffa3d7c33d2539111639987ae8887111422184bb288d5f3e393915d281214a435a87a6af9b03fc0b8816aaf97003400581f90b3609fabe4c0190b421034be3c3c907295f1675b8ebb054e3a1abe1c0d5064e35cabe0c33f01f604e496157bf8e4e52a2bdec4b524a15eee0678072aa03540416356a38a8a15da1e7c0c702260f3a305c2e70b321cbcb5145ff82160baa26dc0cf116d05661a3815882a703c426d81528a1f182c2ff92c882b349f48be815889671fcc287884709661112b10c5430af149e637f84fb24f1459e8b39620aab7138caad44a189c61282aa8c4e52aa1531627894c4a22b0c0c88a4eb3892e3acaa2fc4f528bd58262a19608a09f0a0c827541f88be507a42fc4e910bd538e39994e2ae4f5c9c21957b589f65ed2bdcc2b72f6f1b3438a57b58df648b29e3c4c7278d5eb61a786632f595ece2ee91feaf4b03ecbd256d7810a5b5a25cc1dd04d505660ab81590a3e12e2bd8c0d128095ebe32686c49183230440b57ad90d6557e8be927d0f361e7428f90a291870d1c40b881f118649f4959955f09715eae3ac832105e249aa6d2c21d1b494a7e394875286531b9419448078a86138c40344a7894e4a7ab8bd56f2e2e064abd4c771053a1ddabd3c7590eed59ce24d849904f954f643086e6aa0f13bc17d953ca24b0ef422a489785fe225a5f3c3f92ce5144e27780f3069a1c8ca838be70a264492bd2c72322495e8e31f8776af4313ec960529fa85610e2886c0572219416e94f905aaf3f1704218579d8c0a1d32ad3c0692b4d5e6e184831313b119ae26d82ee8147028c33587b88e6f176439b55a78a0e569c09856fb81e65beabccc20d20055e5e1288370aa03540416156b9ad7221aabcac439086a0fe424857939f0e3f2c1088daeaf23040cb0e578f89321c4abc6d2a500dd5e2e1fc8456af130c4c4ed513da27a1dda3e7c7cf1055128629f84a0af0f126c24c8280ae0f0fe4b83845aaf0b18fc86453398ad64ce21d1c3a309555e0e85390b3041e4072bc0c0a71cc95c560538980a7e313b42f3974d08e221bcb8a93f0aeff430c3b790f0aefb209c441577b84a6400a9d5c31527555de60cf8106aeef1b6c39f548d8f4e1ea432f833b0a1e055c289851d0aea523422157758e660d4c3d6450f8fe645f4423886b0a1d53e61fc847929f1545ea8b85748f83119c3e057738bce56fa98dd31b09494be6268810125f15dc61de84deaedf0c9c8df5143a2864442bb6c4fd29854b169629296a91f1324a47576b8bca1a82bb4c2a302915d9e3af927aaecb033c2525763811e051aa73c6d729cd5d8695f84b109f2463aa8dd51b0f511f0612987c0aebf00342ca827eaebb082c783575ba4da5d66b2d836eaeaf00dc076575586864b0a1b4c3691e7d5d4e91d96cf223a1e22605c03918155d461118f1eae9f22bc1b8574d88e215ea1b4cf2306d23d2a9dcc5e727715036255940d257d533ea67881eae9700dc0c55749a892446c3c856b5ad6a27b2ba3c0a72c0d5d169c092beacb720643f19370a2cf0d1cb2d426184c217a48b357438e12476aba0c6d723b5034e06987b8ae7f53743d7573d86464ada99dc70926754de62ad9378ae770d0c94e57398ebe4d72b9bc3232e395cd629487a8ae6705146cc573189da545cb7e572f869e055ab96c5bd0b764ad2b95c6dd298d202e07d834910164c0a3e0c3b1014e1f02b94c03101cd5c9e2de8654ae4b165c32a4b37966e11c42328b4e966f2cdc2348b3c915722ac9599708ae2318ec7c88211043a3fd2194c3292e215b562a496d4a5c7150c971572380860052a96c4e72a594d361b8934d02953cd61b08f34ae4303cc07d89e4930f261c4b5838b12ed5296a528432ae3f09644c7521f867e03ec90f486190c22252b8ec54f0122052ab22c03300fe59140fc571b871e128aa9dd53b06dd1f4613880b90fa15c663859717874212c2b8ac0c72a953d867b48f610e7a3cfab89c3252c1e24ba402c6430122364a3e8c7d110091f0633287c0ae2318fc3b956d7809602b25ccc38b173252aa207c40f2dae1dc2961d2c302a95c3e8b0867908fe149c294845309b21e9aa5cc7e70fd620fc45f94b8a957117ca55570d8686029c12c9606ae170964471547187ea51c4208570989da5bf2994c54926515c1e266853aae0b22bc932570384b2249ab80c4770b055bfe1d090eaadfb150c2bb47c18d4e1f0422256fb8686096490f56f9868651729b1d3631159596646d846711bd517619086dd06120dbc40d885d28ba59642899220a8bb12dca2e553baa764882b7bc3652deb0ccc7a551e38956478c95f56f38686055ab78c54d0eee146c207553b903612dca9d47478bce13c442e874709764bf2b77c3331e915bb60788154add3139c37096e8add70c94b0756e98272035418f9240ad870bf4184831313892e66b6184e70a8e1282573cb9915ce2bb28e1c56d02061ccc8e183d9228d5b9e3af96e586b21ea2b71c1032dc301a48a34b9985062b9c3708b988e0f1c1c37b859cadbf) (q (ReplayFast.packedGroup 6 0x214c28f940eb1430c941ba589f8e065e82c4ec50102e61622c4dc72723ad62660b993acac1304e4b0454bd8a06155c2c086fb27ea4ba406f93a30e9a1ca49fd85b7084652f2c4bd17d29b160b61fa83b13059625609c8347064a052c3f0917d24fa536425f9412b12704ac82c83e72bc5495e3a693a30bca495a89dc4f10db644eac48c0670261623e3819348b11b0354aad536590f20c449b2588b8a0a1d4ac44c5b70e95621e18f913eb10b14141f85625ac4a28929bdc0ff26f55ace2e196b2b1070ad495743dd89be0f7409957358e4e5cd48ae57c78b4a5f1a8c9c28b232562062a486db263161fe395850927421d3c2da97b6ace759cc88286d30a7561f60349144a4af4164a4780c700aa495a08ac30f019e015c08a5121811618b4890587b865e1c242ad974327f243ac3c5878d01c616f4211876307524c3c32b5287a50e1f6ac3cc0c723b5487e09c921eb0ef0bf49354a35850e4262518ca31071628d2c3ac49904fd61ce0f3812ab0e303fc0b24087810e02bac37c343067a28fab9fd2c92e7d33462b68cd0b0db040494d554daa9a3b72c35c2111ee95c962c89724aa9b3c041048d82a2e35a24a154b9da2e255344a34ae995d22e9457886e517395e3608180ff06b14be607e92f8aa9b1b6caa64519868e04e43ac832524da12fc910450d81ea5424066831f0faa1f5c42d87e30a3214340a455778fd613028f4d3dd02064a54015872b0a0615a48ae94a9272a1494bc64fb7afb257a43d34f8d8c3a186c39591e89ef73decabd95771fed3dee7c68fb7040a3dea2e9c4fb0ab6174ac34d0a71f7a06bc7f458678d6660d2c32c0990aba442ac31c00d05015f1677a81bb1a154296866873d21893db60e381bb1ed921febe2887f214961860f19246b0bf0d4c399921b22561ea2a9ac64b2a696176af185b518bd616e18f985985e2488a9c5c54b27154c8e284872701fe15bc0b893230a4a14a429584df293246740b2581982e26062c2bc509032961563589834b0a7058c05851938636464c13958518036168c1e4849f072e4fb6bbe85f48f2f210c93e93ed09761e5ac27c72b05d55c062aa9700af47154419697a2aca30c9cb28584d83ba58a2c25c32d2e39612619686431c09611e2808557065e525437e98270ba561162648082afdb5fb40b5584381da04c2c20c35321754cd61789334a85f13b4a174861a99e0dc2334c7590a8613bcc18857724fe21ac43688770e421c7c93e925f10421e6c3bb877506de19a42d4830710c21ba2c1fc343307b04e419292c284c30c4413057cd864a1d64c19544588ee5e2a9e7c25902394dee0b88503288a5f32224c1710a0604242b4873306ae51fc9e797cd240e14cc2c184df08924deac1dc3132c9160e639183412eb560de02881a4b06b48dc3b29498a88b020c0b351f9a7ba4a2c08185090e4e1d7c9c6949927421bbc37c91dd0ba2167417681df23f1110e221886a9187205c46188af24fa12d4a2245d38f1a1d343a785d32765046607a8303023160ce17d926ab0631c6c189926cb05f4324bcfcfbd041640aaa2cc4850c9e155c3c7878b28b214d4bcf582d8cde4c2a9dac3472abe4ed23fac2f10fea4f92c15c4d1098604c2c14c64d0b395036967940cad4b154c96796a4b04f1c04c12c5b30e9938ee7998e3b1e2e080410d8219304938ee71d8ee10442081c10f98259e763c148f68d869c7738ec6c3820d044a3c148f38f3a9c7700ccc12818f03aa3bcca6491591c7608ec78258258b2616fc79d820f044a3c140fd8d86b0471c9c3d6567dacfa12c495f842d09f251f2c10c5d72345607ec0f8e771e920a8c799581fb03e39d414e8e7eb03f0a6c1548f3c913316bc44c581d8b6e0eaac0dc407078e0e52c0cc5030b11226624f91c711321bb2c0bc49f238e226437444738d1e10f423951f18d7247c2c0acd650dd63612c09c45b09196046049980f80fa0592c06c00f001601ba7e8c00f001601aa757cfd11d5e08941078d9c8b4f02e406b42738d8e09ca0c2c5a70309602e16797f0b0133d2c7a783771e45601e0848445300b14e40b6555385f6554ac01c3551b61532e0ba9322822b0454aa854718a9e476c87580c7071251c40a34793825e532c09546eb8172127c36380d70f261baa3e7c0d70f9e0e62453c49f0d8e229ac00d801053e0a4c84658019d7a0a1c75a57ff85263cc2146d7ff051a3a341478fa2851b0a941468eb4afff3ef4763829321255ff669d83c9217d5fee15c9104aff30ffc22d57f78022004c05750fd8d2a1a6c87e4fb99f722162bfac0bf0285508e09c94230af15fce09c94f6afe346843ef96010b1a09ca000c5a5079200045c68394a44b13b42f38573244a1cfabf7c16f01fe1c9c96657ed8a12020e099812f008600ac04157eb805a5a5e2dc819095b7126c24b80ec83735a5c0dc85ed15b543b6876907b0d2641d2876c6970d2a43b2b2ec4fd01be5972bf4c6cd04f55ace16096b2afcf006402d57e58b4217341e586990be5446600580ae9b4b44646d243d3896e12f41e9534989fa4d229d4c709065e4ea2460c759068e04e419292c306e212fc4604443908649f42215741818e5d02bf1c351070553b61a9873309f653b2bcec7290e4a1674918979c99af19e4a4d43bf88a6115c1df80ac8e1f1c5466b870eafc30abcbe5827f0026593a743ce87052e) (ReplayFast.packedGroup 6 0x3bb401f94a281af3cb476d803b0b8a46140d58021078618ec06b8eed03aa0764c638f011e1a631410d869b0e7a3c1c2fb8803110a39bc3e4801b02263d4a06bc5a91e5a3b6c01d85c503260a0c8c281ab00420f0c01f80d71cde006c089805d0f8a1f2c431859f1e060abc783821b1e02078c786873d2395167e05c980a81af16a47968edb230a06ac01d85c5032600841e18803056a3c1c781821b059e3c040f18f0d0e7a1734afe83f280433cb476d863b0042340c06b8e370356078c0ea8f0d1dda3c142d085cd0b3e3c242e2803b0756064c24e82830eaa3c4439e8a0510060ad47838f030ede0b3c376960123422252502c03b0b8a064c3aa8f110e7a0eac8c78559269239bcbd08113140a0f2c785842531b20abc78180b931d91d56141803b0b8a0eac24e8c0b056e39bc781801b022602e42d3980b0f99167e06b8f2d1db638dc0f18f0d03aa3bb42e680211a0600fc2d08f05035618ec00e83c90b3e3c1c3aa828310ca3c44ab882b72c4739bc78181130172528e02e980b0f89219614183c90b421cf43b798510bea39bc44182b510ca588c78147558c763cb476d802101ae38dc0d581e31e1a16840ea8eed0b9a167c7838d0307923c1403a8f11053a1cf43a68adc8b3f340c1e4801d07123c1421580751e221d5439e80370b3e17d46c088832317209c1cb442b85760af47378f110856471a71bc0d70042340c7968edb0c76461478485ab003a38dc78685b930c2455c0c798d91b0200dc15e840d1cde3c4421591ac9c6f00846818f2d1db64614784863b079238dc01b957103163c4415d8f071e0a1dbc0e9878b155138de0108d031e5a3b6c8c28f09079200742d5863b1cde1ba4c6c8d812f9210acafc87551e211f4e01f85cd037e066a3aace6f1a063c14095811305462722215c2bd1e22127c21546e9a30a3c242d580332d0e062c7888283093e471c41587b708563c1c3b794a30dd910ae1578f030f663c1206bc0211a063cb476d863b318e3c04c62821b00663c1c06b9157230a062c7868f0905760f240e88e6f1e0a04ac08989b481af3cb476d863b318e63140198f0104363c1cc648f110b52008468181ab01ae200c15d85b90b8a3c3478483c90d360e5c4168885294617da1cbc01d07920e5cbe3849d080603b4009910281af06ac7968edb0c76631cc6280331e02086c78398c91e2216a40108d031cde006c71b8f09231e462c215849d2e2e0a0c1578f031e0a02e4363811301ae1f343e9980b0eaa3bb437481d931a938de00d81ab1e5a3b6c31d98c7318a00cc780821b1e0e632478885a9093e38dc41787cb1e0a044c3d98f531e060f241578f0d31e316e4a744e3780363cb476d863b318e63140198f0104363c1cc648f110b52471c8d683c90c863c342dc81931e0a0a0c15781130dd63c0a010cf2d1db618ec016963b1e1a168401098c71e02631410d8f0731e2075c776822f1c6d63c601698c91e2246140c58f09055e0aec7818e6f1e0a009424f98ef8f6646b420198ca80433cb476d963b1e1a1684016863b2bba21a40f085c30b8a3c4478498e731b2360415782bb004163b61679192b1d701b4c74c00f0125639ec068092b1c7100c1ca52fb83ba4beac6fc403013158fe05c963e9ea7017401e8e37a99238da796c20b1e2539f6770820b1e0901d6afc95710b8655bca7481ab002e00ec01698e3318e637cc3081d531ce3c3c73e8f531eba5a2c77d80750b9a00fc02e87c523421ec4b0080b90596465c79658e7842239bc7848f0d1e0a3bb41e497c9022600fcc72c82f0f960172c71c1ab1aca63146c98d8d19be61840ea85ab1b2235fc6c383c90b9a00fc08998e180ba1f1c3e5882710c60e5432085f2b1b363646c48d81041e364abaecedb1dce083c77151efa3de0884bae51ef9e1e081c7a348758d7247ba010ce6f1e063c1424f80210f6621d2c6fcd110422340a434c02d10d163762048960b1b7636c76d821f1e0d636e10682091dc53d8e2cd87148b3f55c440182bb0b3e16fc7b155fdabfa17d2c6bc09111b93d8ec308019006e3d8c0c581ab03aa4fb41088f5d1ea63bec2e6803f2b2e17d29f6cf0f1e1a3c2477697c9079217349f6568f8f065a3c32d4f539eba0f247a94f63806e635c7b198d90b7e063c0f198db31ba1cf4788820d1e916376786820d1e89636e782820d1e653d8e40185b90b7e3d8ac6bc21131ae3c4440185b91e1a528e39e8f049ec73d8ca518f5cb1b3635c787820d1e8d635e11282111e0d635639e8f0cb1a702444ba58d1b1a236040ff8d7cb1a308541018edab19f02646cc8f2304063c4ac66c59b0cb5632ec6380993189632615e956eb18f631c10e82111e01631e78782031e3d63166c18d93040a360298ac0cf262954e61839538ae9f04e419285452e9d630e8c284aeb18305c496d511581ea4452c5fc3472abd62f627f847b2a1e5302c5dc5050e560652c5cd1e10e996296c529550ab9b00ecae658b7a8fe14e4a3958b58e5614249d0914f0e9d62ce39982eea83319bca0c4443888653ea9b9c72726e562c66368c69059e3132c57c13925860dc425f8817103249f43f193710f3162b63b09448aaff1544196957e8947033c25158ab868e4e1ac54c25106e95ae6b5c87dab14f1b6ca1058a5909e210ca55484190821ddab33c551019a599ac51c0c7313d5d962a59764a81f))))) (q (q (q (ReplayFast.packedGroup 6 0x20921cbcef91e723cac1678f5f051601541c491af1d4a2aec1e38f570132024c2138013020203b204bc03331923d7c79c801d00aa0e2473d812b02260a8c24f83971e560abc7b08096872f127c2d5839680f3009400e80d70b56000c10882050c7616e4401842b318a361c6b2986102260a0c15e82af1b2e361424f9815017201e2215c5b9100600742d5803322ae53a4c6481e305060abc78b8e711e423c54089849f072f02e437580798c861f3a012c01701ae000c1088205140a00946828cdf1f3e343a012d63b005a3c746c88f39319257747af82bb055e39ec03c8f2a802f035c1c4800304220814796801707860f241e28025072e3b746be8cff0062024ca64980d1c6608ec44c4397806e55c415d83971b06341478d80990126109c007801300da03b409392b4872f0aecab880372bba337c68682e58132024c213801301da0394080c4fd2569009600b83c90786035c0018211040a3cb40128e6b19f639d46b28e7103c200b4aee96bd00e201bc3c982af1cfe416402381010a1239cc39e8e6d05da06f41678a9080eb1f7c44c82cf04e1009679680251dd500f682c95e2804b005c1e485ab0712000c10882050c76009403a803d093e0b946c18d051e2e469439e82a30356075cc658eef080617348d6882b105a1edc44286ed0c7e17c2172c03d0bca577466f8d090e7a0a8c172874d15d50b9625885590131025e4ea9189139d00f679095dd1a25009600b83c90786035c0018211040a0af40128f211a2600f46cb4025802e0f241e18003042208140128d091e2e361c01ec1e1005a639a012c49f01ae0abc1418025002e0f241e185ab0006084401e809719be36140f087b300e20e6408786433029025e39e849f006601e468381e100de01c43c9804702024a5427e83971de101e624f80250b561eccc6f8398807b127c01285ab0006081431d98ef1e29005e06b8003042208147968017007a3b746c18033234a632414182bb1e4239c403c8f16807b005c06b8003140a1794108803d2d0e3d843a6894c80f31cf4215403d807a362c1bb8264807b08e4120823f1afe3654afa8d4c804306fc7794017800608447968021002e007401e889900f235f4a64823b1c6501e601e88990422078411d86e8807b08441028edd1a0a075c3aa823b1ddd008606b80030422081479680970b1a173401e8edd1b063bbc01981d731923c5c6828f2100420a0c151828b29d239c478a85950182441417280ed01ca13f4099403d812e17342c680d7000608447968865113200f40ea8ef31afe00ccc648efd00420a0c151828b29d239b4778859501824414076976d01c900f67968003040a084406b80970b52173444c803d00f216340d585ab1afa39f42f798df072917be412882f0f621f2c05b805d021e044c735803101ca0a0c15f80211dd116a62d48eeb0b9a07546bf85ef1c6916a62e6858d1dba360c71c87551dde00cc03d804b0dd2632478b8f2100420a8c1458e711e2a030400a40978356035c2d580030422081479689b1012e3b746c1875500661ba4c648f171e421cf4c2885f51ce2220c15d918a812f26c42d481ab01ae16ac0018211140a075444d8d7f1c6a17d4019807b1106025c41398e2940b3cb477549b181ae16ac0018211040a3cb411d89b11106209c1ca8403140a30840ea80991af9308604c8d7e940b000c1028f22936306ac2d585f513623b746c1803331923c5c39e8f2093633bac44dc1d51de635fc39e803331923bf244cc8651a02075467f486583b6078476c47559dba360c71c802d299116a60d5800304220814796823b0b521ba479181e11dd51ba667f8cdf19e217be01994c88b5300fcacb803f0b5617cc32095bb2f8d035e06b8002885700942d585a91132605c416863f0b1a22142f74397837a2aba06bc20f1e95008639e85ab003a074c01083950c86190437391b10bed0086415882d0f6e2214373863f0bed000e78280d71e1216ac01083c31e5a3b6c31d83970eaa3c44001842b0316063401b802d0b7239bc68191af1e1a0a8c0e981131361000e31d8f2d1db600841e180d71e1216ac1cb87551e226364783803322ae0a743b7818f03163c342c8873d0dd239bc15a8f030d8e1b9c44a889b23421f7c41680051dda21941ca8003003a09cc68182cb1841219631d98df31b11ba68ab8f0d004a1ba23aac0750b8610ac0c7803331b10e5e06b8f0900420f0c7968edb0c7606ac1cb8f0704363c040f081d51a063bb400e803f0eaa01d4ab882b70506588a3aacf2d1db60e5c783821b1e02078c78681d51dda173406b8f0903c2340c01081ab0c763c449f4829d10ca1dbc39e878b15ed0e5e0d580d71e1216ac01083c31e5a3b6c31d842b072e01d4c3095dd03aa3c447868d031dda1cf42e693ed0bea61446c088831cde00cc8c543979e5a3b6c06b8f090b5600841e1842b035618ecc638f01318a00ccc648f1129d216e4786869b0e7a17dc44188270b5239bc1cb8d0300d2632c95e80e88b5300948e3442b88560aec0128e6e81af00841e18f2d1db6171401d9185032606ac1418f0501ae340cb1d886903ae3c347808eed0b421a6c2e6821b0be63c1c44098c9055e46843ef8f111e061b1c00240d79e0a3cb476d803b0b8a064c1419185035600841e180d71e2255c4c6482b71cde3c1c781801b0226086c05c8f0103aa) (ReplayFast.packedGroup 6 0x36f47f782371c8d36f6118822f1ccd354610e8d51046208bc6b04d519b7e08dc6a84db39b7a085c1118d559b6637941248d549b7b36f4712cfdd20fa092472a4dbd842a36f41188e249c7f38fc7b982311f9938fe7b58f95049238faae6c1092d7557067a68f0f04723beaaddc32306e1565e284816f291554f605396f2a6cb096c9b2552b8a8a487a253c559094d448e2ab858728a6140c0bb479da9c6448c3ce550389924fba872d1012a064392422c845118e3d5aa8fd2b5058212aaa8bc49f1af5508606794208f3b19bc1a2879caa07127c76a54fd8cde50faa55c3453101499e192926682af04e40ab454189d652ac4218540a5274a4cb10525d8c2649723b6c76d26e153be19d94d8a9c7029cb97436790da1f8ca9783672695535617d952ea977033caa954a7864a5e9aa51d27d2c794fae9f5886ca93f03cc09c94fca50f0bec19e9286a69715149a5549d86aa5812a41c6db114551b67e58e290412410aa16c2031b313fe68159063040a4322757cc472ae243aa743c357300d228e3ba925f11453a161ab91fd021260120cac505032934966928e8505160a54743454190d615020c0c1811d5d3e3e7fc8f8f1efa080c6d3541fa93a53629f6c5390f114fa639396e4a73314049cc53cf8a0222a2783c7031e0d4d1627698a69e0f13f47834fab82e61612692ce851a4a0a241498faaa6570794bf551efa3de5d7298ec0c725152fa61a78be8a62b14c429684de9ff34c5410a82091ff14c566ef81ff1b954c3636d8d909b8f368c6e3820b1bed070e29581c28bdf13d418685eea58f572cb4b52a98ab64ad293ac09112f1488601b82bb0315487e19587db019a52ea776c5c32f7104d636697e9026a041a1fbc2af2c9d0ece1d883b307ed20562b183f5102a3bb28e5c4e50bce5dda88cc0ed001244628e3c043301a02ba8decddb1b4607fc6e351af81c24caa8d6d6fd096a504a84bd5611d713f7e0e08fde9fdb425c85782cf1fd9464e0f4952b03e1462e07a951ea31319843cb444388d219842214edb84b23b6a8b0c81b0f5d44b67d490aea22f4bf4450927d25393f5e1d394d49f531d7cba94f5f82725bea7adc501274d3d5e1d884670cc25704a1e4f538dee62b278ac71b06123c527a1c31f25c93cb6bb284a30b5e54f2795c32f2fc53c862808f1d8e56529a78dc4470d093c661a293ce9e2b0c7cbad4f0d8016064a785c17325b50f761ee87509e0f03842574f05b17e49d2781c2fd243d3c0601c93fa9dfb0384c4f4ef98a02529a77bc70323b53bd61b281769de704e418f92209de30cfc07d983c9ddf62044a34eed9076104a76dd31d0f353b6618993149d4b03a47404e7d88fe162273cc7230696507a2e0c501261e121c30892810aa61d3426c85c09ce30d5cb4043a7874e50b40954e6d8aaa532a71cd5cb2add1d5618987549c6f152c9a545c187d262142e095029c6b46acbef4e33832e0be47eb405f89ca0e2c22f83b100bd365617d93969b2304e44584d8ba7f2476c87585b700724fec1ef84850c39361609c94b7242205526c0c72b09bd348e39293a29a27077cb154d0f8aba44b2686c6cd2ff5341e39485fb0ea5341615e95f89a07137488b80690f7e451a08bd2a9022d225e07a8896812f156c24b93f50df64ba43a692090b6e00e426a87290e4a5f442ce93b3012d2f3e7bb8281059200345e74d019f520b1267fc761237a496267dc6fd2a15281637e8a0499e33c949868f329843166439a827f05d52bae015946c9577156c27d86fb27b12816a858386939f151409c951693630074be3489b8e125f5244cc3532d0219d4a7148658c0e5eba417c35305dd20ae27d87528f9f1c9c282850f0ea51f2e7b68d228f6f1c9cc1194ef0f511ece39398352bc51ec61a486ec8f2715b460396a90a6252621d3c039074d1d5609c84e92f751bb62a8832b2fad187e2da870d0b32187a375d5d92bf21e2a374d5f92b9a062a2f8c48527f1136e2a584da8bdf04e407993448b53520c362458d827201ca286c17725b510ae24393f887331bfc1cbc6f1252d0b968b0867901af14a4a4c40b78762143204bd19b0f1101d62d986ab0ca9016631386af2855009631386af0cad005e1df80b080073cb4775801700063d5200dc03331920aec1724003812e000c1028f2d1e4600ec2e28193055e46140d598c91006084443481e303aa006c03a802519be361c6c88d971aca361402c8d7e80eb3d5c79b8f291eb6351473c8ef700b30b3c39e81130172464a00dd18503aa078c2e288690076064c15782830356200c03a8e7b1e56343c79c8ef90226006c2cf803f0f8a016203ad18503aa1714434803b03260abc14181ab3192200c108869900ea226444d8e6d1dfa3bc41e585f711021f7cb1f40758d3216840d585cd016e342467d8d131a0e1cf403a949e816f17341e5803f2fca220444291a10fbe1f240cd80b7059e39d4b1f8f3c816f3c9403c8e72812f005c0018205041e18ecc6c8f411e323ccc2e2918510d253a40d581e303aa342c7a28ef50b9a00fc0128f4307965f94440888523421f240cd82cf1e4e0ad473b80798226006c02e4025884a026200bcf2d1dd6009400e801701ae16ac0018211040a01e478e8d911e7200ccc648f5f012e200c15d8595234a06ac0ea8ef92d563cac14582cf072e03a496380e5093a100c05b83992fe2)) (q (ReplayFast.packedGroup 6 0xc1c4fb519f930a315c190875f06ca0ccc85382f1214e1d7c3ab8551233e1dd445e87e923aa478e38890cca3ab15443b2875f0a6214a427e9195018e5aac0a48139160e296466883572679467e3b2875f0a520a2c5aa91952d56424a4c2cc5706421d7c1b283330612429a083c365020e315c190875f2de9041e083833b06ca26143bd817e930b0cec7ec873323aa04243b2919f020e0d943b2875f0a5226148f184f702fd261662b83210ebe0d941998984a70b13dc8f151d586ca041c0bb49858e22433436e8984a3730c1c75b51b586663b1a083cfd90e660cec62b875f06ca0ccc3b28529236a46e408391950e220c8486641078eca0cec7ec8733236a040c3af836506661d9c298856d0a12041c90d8131240216748ea86ff30fd47568ea8750a3731d9419d8733236a040c36b91b90a121d4409891d5a6560b6a8dcc6dd0eca0cec39991b50ebe14a48ca8984a36b040c8cfd6ab05d5465627e91e2a147300c8cf4fd9867a24ba667c5510eae14a43f1925f02924edc3ba4ccb806e5a5a664c7532bc614040bd4cc3850e3ef2660cfd90492417a65dd5f52d0132662df85bb05b53236b93865898af1d7c4a74c458ebe0c7cb7b4c3f8eca1d9c298856d020614249d087cf0f66300caae98b49813126cc3a4bf388ee0fe4a2b93d6955f38d417749bb868e428ca0947cd8d22529a204c0e9283909ce2048cbb198107160b1817c803f007c348869d1985007e66786971981001610a800504063194bdc94eb188a45ac5f94005800a08646584005803e080c63282bd043a00148f38047838a3312002c21d0986007c15e84cf0ea2080c632804729d6125c2668005230a2abc05c85bf177e063c8ca85e28173306c669849f1979001610e82bd0932080c63297e1003e011ca7582830f9a331460d8ccf1912334c64a80b90d8e168c8da8881110a46843ef87c904e600141658c512372075c6048bc10226589a3e6c2030b4f479c63241c599a61cf464a401f808e080c63282830932071461f97e1057a58ec10e84c309a204c40478bfd092e306c5e08cbd1912334c64a801f093e044c2d389bb0f9a07642cf8c50987f071410c8c35843a329a0e2c5b9040631945df81c50bfa063c453c00b22d107160e2820318ca3e0420195150ed618b42dc8499092e32c4bf082bd22d2002c0c7860f231a307c00f8cbf19b2229c6464bef859e2c120e2c20318ca2efc2eb862d028a303c8ea8bee808f011c0da94eb04623262023cc570406319402381c50bae30d4bdc4bf3846e2fca61ac4992709071602381c5187e073c61a41c5838207146494047808e602c1018c65008e2efc664821d178133261018c65008e2efc0e6821d192930163b78cca97fb14bc24b8525292246341ef8436977f126431685bf0b39011e2eb8047039a074464940478bae011c5df81cf1775011e1018c65005a126c0238015010a175c6648c05039e2ff2664c5d729d6606c11b8cc8b03753ac0e7823719314e163169384980330041178c4eb02f204c3ff4bef845e2fbac0ac5dd034a003c34354eb840657a463250e1893253aa204c40921c146d62e581cf0e7a46d2c05c1d723ed601e2068000b00b5df42f957fb892e133426183ef07e21094a4857f1892e126cbab57eb8d5e5f7e3138682afab00c456d53178f064c5ab91c029093601ecb9157cb892e126cb9457c9982a044c5de4bb79822044c5db44c589861312239c40708e55f1e1e38409121a18544b057118402381282ec21b040a37244018d6a9bbb4174b888dc3041e3772b88c22504223fda82ecde31ffe083482e4f91ae223e441019018af775c448294dab9b56085410e82031f0536ae6ce8dab03fe374a6cec205042e3672bdcc215043a3102bd7d18f2d664ad251ac2a11469494619292509977103465d53178b76511a878c5910b261a02870c40b19793a2e2729316905320a43a9487f90fe3864870840b21c538861e398dc889f15ac266844f0a7521fe43f90f1081238a243fc407081a388216dc87f1d160b6c74482a11d8921360b1985306f621340be970f06bd02b6008801301595dde74f8d2d02264072bb6d79509253a2e43f82db05320a74745484d86f609a2414c72b0e4e0d82239d749078e20a44268472ac9b09644c44de1ac9a37822bdc57b0a8644f28ded1bd2eda3e2c1018f78aedb08541048ff4aa9b6344aa65765874a534cc44575da9ba526abadc0911c31230e1a388c28003007400048a7852e229aa11c5452845589e00c9626a843138ca10411989ea0462a53c551294d017e2a3805eaea7040cc5944a389d2128ab52c4f72d495d363998fb6ae9316acc0d57178e4e61721fbd6fb07ed58fe14b963e80eb189c03a570789d25d92b7dc2af2f9549e62ac9278ade7468c2cb91d48147199c05156a98aba5d2298dc4e726355a1e2ac9716acb315acb835623acb2238a8e1c0e12385555e275974ca357555c0d4804f2355507e2a2941eabfb00a4a6451fb819e2762836cd053185031615980c523013fbe8fd914a9fbb085c10e8d7c874715641d14fcda0da42127cac48d21d212427b5cfa7043a368a7b1d08705aa42a27acc68f16093d462ae83369ccf164c7b14e5588c225f2723c18d0316164caa44169ac6a05a26f2cf59081a3d426b7cd711af20a2c6b7416982d205040fa4dbf9c4243c41118fc49b7b) (q (ReplayFast.packedGroup 6 0x4ede2a89410a68f43ac9cd91daa5e711fca0452c782e203fc94a516185f6554c96b9160a43f0c7c06a938b22834504aa851f38a124e924e1c2b72cf127064e089bd2c2e270a8f1c44b0919467e2df8869084646348c281e307e144ae2c896368843157421b4419891a3e542108419098940e60018d931e1e08247734de58b72078c30e461b8b72078c30d44338aba10ca6c7cde51b1d3f0e81c8e1d04123f0a851c5bf100521062ee8c07034a01447c644138a3a147c4208412879f11c41e793f0a1170b6cb5592de98af08e47f44b558eca1d9c94b95b09673532400495ac94b31f8425b98969057418c7318807845e3fa23d8c00928d51de67d682891f4515ce27192f28a1f067c17740ef81de4d2a205c00b2875041e9a38107129614a420594cb11ae15cc205947b123a315c478850f0dd9102e2b987270816247462b87650a5248dcaf189f30ef22c0c3d88a5506aa608c94b946516a21fb627d921e8ef31c9c3b292372bc627cc19594ed22562d4452a86e51b2115ce2058c57123a15cc4a685ef129251ec47845738ae6235c36e832b0aa214e4294949d2996295409c87792be22d423bcc539293a14a4a658a550eca1d7c8ca80c701b6617c8458b028ae714a44fb94cb16b9102e62b891d0656102c2b9880729d61d943af85290ef227dc09c9195018e036ca5b985f0fc21fb458348078ae6247462b9667129915ce2b9840a8ef314e44fb949d14b1102e48e8c57100e251c066832b0aa214d43ab85290dca50d4a3297b11b222164429845d0fd622e40a38779011e18ec205843714a244ac57f48078eae4cfc19585510a6a14a440386e501aa138c252940525e62164429845d02721fac45c81470ef2023c31d840b086e29445a397ef13d9201e3b28b55298e27c22b9c7270eca48dc4154107820e24720a9c349157104360bc8e80820f041c49f810d0272315c19591f30a52054ca658501276e15cc37689db27ca1fbc3f1938b199e27c22b9d1f302a6143e19d877a82a747cc0868c5706561c9c34587650ece14c42b689490ae6054c7b785092e2e478c9e2850f1806187479f833b1e624e4414480f11b09054e2b9810d18ae0cac89f91f302721c9c34585510eca1d9c29a85310a5215b440384fb243e333c2ce87ef10da1f3c851939102a62cdc2bc480781d2562a2b9c10d18ae0cac89f91f30272201c8cf98230e4e15442b687cf21462ce44f893eb0ae5467e62b832b0eca0d4c1bc827b233d201e3b287670ebe14a462f8f6f0a125c5c8f193c50e2a300c9638379254504369a38807021a29548f997ef13e60d54c118c5706561c9c3ab856d0f9e428c59d8b5109e65b52086d347100e315c19591f30a5251eca65915d276e5a5c51f80cd05ea04341bc877a821b47cc0868eb6a68f041c49f521fa3aa1bfc3a54807820e24fc4038c5723e65fbc90f86e50dae4d1c4a3521f8aa2487c46b4807a3e6315c19587650ece1d7c294880718be3dbc284971723c6515c38a8c032c5e0de4a0e8a24900f315c19591f30aa21d5c4ce80cd243e201c36b934714a5515e3b287671ede1424a2b8c031e7e28fc1798a24a3e7315c2a881070eca1d7c3ab85292c362cc456286dd06561dd445e88b90fd247cc42b885d26d22cacb618a4d2dea4cfc59656f5958a2cc43b2875f0a5213dc9c280c72dea05c4a2f89e8adeb14a42c256c3958a0cac59885510bde04e4b6189e8ac4f4c0c55c561b923a315c2a887650ebe14e43ab85290656586cb13949d29962d7452a86dd02721dd445e87e910ae4da45a896c3a7024652b13d61b065615443ab894d0dba1dd445e88b90fd247cc42b885d26d2589cb4b80cd28bd5a5e4f9947b1339589e4a6832b0aa21d943af85290bde04e44f989f127024e12b0dc94d29d71d5c99f54c7a46e3dba455c4ed0dba22aca63509fa13e5dd2a2bc76506a6040c90d96ab025d50769639868a78b1c9c3b2875f0ada09ecc3f90a3187d4ede1a9877aa68f1c9c904512baeea19e41a987330a7204249e2816d2fee44aa75dc30d01a21b8475d533dae5a475436051e38eca608c7b7971717fd47562db85b52569452623889cea14714e429484fb24121d4c2e89148a13f5d4cc2f921b070a0304664d61b025531163708b64930b00340374321a68e1dda09ad6c3214d041e48e875f06ca0ccc62b8107188a261409a87270eca1d9c298856d213e09ec89580c306420d5c0bd8cc921461404aae859c86430c8485d509f8ebe0d941998c57020e31144c281350e4e475484f90a306ae4f1284fd1d50ebe0d941998c57020e31144c281350e4e1d943b385310ada427c07484fb0b3a1d4caae810902ed427e190909ea3ab1d7c1b2833318ae041c6228985026a0c848cfc10d213d42e639385012c3e16d43a950a38e4e05ec66485b52c3d427e84990a7211f0a24763410d8e4e1d943b385310ada03a427d92090dfe16743a9955d0f6e058408641358e4e0c84298856d0a1204d4847811f2746578caae85b52591423e3b287a3187e09ec39387670ebe14a462f95e30b6a1c3c851828c826b467c75f813521720a8c84f41358eca1d9c298856d0a12427c14f82891f5e423c2e1827b026a040c900859ca33f1d94b55908f213e0a2c14390b92ae23eba4c2cc5706421d7c1b28333130a127437291e2930b315c190875f06ca0ccc853919f130a) (ReplayFast.packedGroup 6 0x412681882a31d31401e7088d749007200c2ca96aa9d4f080c1088ea721464192708ce110406414415190669c2342ac15190671c220814ad790d89f2342ac803828b0512586c8184f0d83ee07d42c98f0c9f1f0cbc1bc814b17b60df47c8816f11ae3e3c4a64f91869e23c27c7c0cd061a415c75e8229221207dc80e4ec9adea5bec0c94de39f225eea6efcea31d4235b4145962f1d55319eab890a3209208146334d759d4e35d410295af1d91370e71c92b498cf4254854828b21b130ee101821120921e0c8324bdd865e24725edcbdb2be20b9c43d830a97b71cac3a6875310f6132cc274acd9f2246f2185c72b24520bba0a5c14b06162f6c61d821515992f6e1be8379065e47248344acd86160df41bc8f8f17b6377c5ee97308617052c1858acd185e472482182171f0d30be0ff82051f952b36185814b185e08a48f387830f0e0cbc6328c67208a58dcb3e8e9f178a40dc24f8acc8617052c797830b23ce32060ff82151bad052e0a5832f06f20df46f190688297052c1be912103e20df46e18de318fe320484b9088a2430df46e18de328763acc80182412105425e8d99374a1135fa47cc4eb38c4e1aac8ef4de39b861e043c3837d2241370e1be908106fa3acc79b96969b3f378c6cf822330d5367e6cf820b1b853ace8e48eb29ef30d2c55c4eb386fa3e64801820b1e4d327e3278098988742246214c6b819e271a621cf79040a3e9a5e5cc4318d62f2a64bc2172ac25a0c84b4779b0021de47464c8b850e426a637c2171bda0a1c6fb4c6b98d6085c6458287192d31ae637828718d5310eb218c9f188608746194c9f850e088c6454c4b8ec24f848a94c2fa8760c7462597f72fda30bc4a88eb30fc621b42a295d5193d3acea5b88f0993f23c4a5b87e122fa443c4a697b5125d30be62580c72fda15c4bfb855b06fa0cbc0bc84fd257e1dfc3c18c2f193e3cbc8dd4c2f818e4afc61e8eb32b66460404982932ac201fc1028217185d5fb6bf689492bf6235abf6cc4b065e043c04b97ed1299606e3ed95d513ed5fde1978c4b02de025c4a688d72fdb0c3464f4c4b98965b5606a894698970cbc62580e902de57ec18e89471292564689f88f098970df4625414b8296241a625cead2dee3a343c182171da5052e197814b12390c2e1be97531e5e312462597308297052c46b830b193d052eac8831d2bf605bcb6a97ed04ba23c44a58949027215140a587e10fca1f8c8be885310da443caea892f129a142455d922d128e1b5cc4657edadaa57dc047825d1296193c79756d586fa060c7cc5591a8762542741c6d724590a4e74195911d460a4c8235591853e0a1c7504e839f1656447414c3d802600340494c3b86f230f461d837d1b4e3e3cb9896d4afd3400c1048de8a24331fc6409120afa7420479bc2231bd1377e79b8dde9f43002c7d057b180fe440aba9cdaf1f32080c7c356378f0257ca64fc37d193a3eb482b8c9f03fe58dc80e97318f0e1e04890572d80560392b93c21d18d94b8660492e0ae2f08747d356f7afa65bdc15082a31d195bde75e82ab1f595bd62c9859527c207e2b6ac215043a3efa824d04920a15b0e04c8dfcad2f0df47cc5637a166085c7d6562f8b8653a204ec09d03e9586eab88e98a093419c1459048abe307649235503a452613aa1cc6d11feb142491645238a4614b43c44fdb9fb63fd2970c0c50a75496e7518eb9040a3a528ddcead209e0a7c1518f9910f642127a2d3690bf2496c4a44f379c1a085c6d34f2f849a57bc10b82151c513ca62c894389e4f3d941be90809e4b0d4cba94d0b8e4e622a678d50327592ace7998d0b03a63d122ffc2e70bba17fa554c73302120bbcc5b95f502d50ede02180b1015e0504b028fd0854f48048fb42a58d0a43c41db42919566179c554428fa5b603b20c8c28f03220a9c8ee82a483230644147c28f05223c9c7948299053a3b7cb598f2e85230a1c145828505123d2477196b31ced0a3e7998f2519e20a3c1488e752d663cf2794cf251e4e0a6c7394ee58b3246ea152c2a51e663b8c14f8e76854b3b9477082a51ce93b9614c829b1cd50a9e9708ee5054e0a747704ee59e7a0a647744ab794560d3c55b45ff8346069439985fe93873b9479b82871e5106460c8981f230200344e14191806e5aac2ca8190ab9b2a645514c21820a04240b595cd1842468aaf2c10727f956c6546834b154956b6b02852b263d562e39381070f5153b6083923a9377154446089bb312a1fbc92f821d294d26ee09c89baa9d705bc07f97ed27bd2a7e17b82e895370d2ca174a99944a2a645468a9d154204e4b984a99951a04e454e92d3154a2a6490695a915352a6609c92d3154a1c9c54181070ae652643d48a9b0cbe0cec9f286ed1366317cb8b86f1252e537454f8a99096711a405384b2a7d3041c9f454cb8ab25342368c27b2fd21b449d15119afee44629f9c46f27e5531e94c93d2a8d757940955465a92604ac07f817c9fff1404aff4de39b563e4c7ff82091bc546f68de95d92f7546b61b88817103e49f495991aca02337bc7d1820920214d8e17e93630e893f3e143828b1f9d515e1bb8db0a8770de46d85435b18e6312a0ecdc70422088c7bc5411a822507482682871f2d5076150828b1f11379e6ec828b1bcd504682a8f8b052a411a9e9c5050e4e4f4a9f8c4cf22964b529e2cc030e99)))) (q (q (ReplayFast.packedGroup 6 0x42b63ac98768c8f191cc1450a9863e0c241ba50678a12341ca549066a13b082c8405097868a46b284ac2552359423e1919364a11b16e42e18750a0d30c8cbcb4d1b8686346a833c1a523ee0024c215065a3da3dea82bd1a70e99415629c91fc90cb120c432505190da5a8a824c31d0036052409b9290a01f0cbc37e9229201d411e1a182592e9d2fa62a28be8a083147cbd15027ad3e22ca1b9c34106e5406612f95ba8a230d04277836f0a2260ca807c72b274e543437e94950e9a0e041778505304e4bea805c10906a21cac177984f252204fc0b58f2b070a4604c5c45118a22533a804d2d92b15401e12c98a08a2f18fc7b245158a2e1452802c66304b24ed268dc8af063e499255ac1710a06530c68d802b16f9113e7f2844e85230a4455a5001a39236927f2d18f2a3d3f7e1d887590f79145628a930a9f9f1d6439180fb069a49cc46288c724be4b743b887772f52567a41dc3b10f7b0d3c05394188f2f4c2c28a87bc881f19843ac854d0c7a0fd43cb883b1166103a5cac6630cca2e52227d5cb2f5e59e4bb0412d8a0605c407f812c810f155499c404d809a133429d844f010d3eb66238fa3884a4fe27cecf9d15890dce3ed8877104221ac40482fb01ea1c8cbed837304625ae27cec32515a938be1178e2e839734ec7de81cb21893e6670590c9042240aa72cd013047639627c9d23127b1271617c830f13893e267519055052e411a6e3d41d2032371c1048fa69b5b026caeb4a359b5a368410b8a349b5b0a1c1458dac9d6b3e4c8468fa3054242726d0cda11f1208747ce42859d6a0a148474eb5a1260a6c75a4f939f9e3eb414a90b49f07389c14b8dec9ee75564ab7878a9bbb00fc2e695989a6f131c26485e29a3f070483197991bd107066ee902b0432375a0d6cd1f038255b469b9057035a3f9269bc1af1fbd347e7d68f99039a06d468f956d1ee534c60e08fad1f32073468f41c19f0634dc0e08d309f07071ca6f4f7bacea3decb6990629ef7550c1008f989eeb3dec8008f750402086c7c14f759f26083c7ba50019ef655ec11096529fe701fc8f689f1a2a61e3a4dcd69d14a926de4f689f11d1627aa4dac9b5137215044db4fddaa92063a7edc0f32e0e213c1c0917d29dd27564ea86111391151e2a38e8a97e355945f84fb9ad6a27aa7cdd1e71f235f643c74f8f8ab61d8437a878c9f172b24565805f158d3d163f7949e9e3f11aca0f4f0f8dfa54c26ead5731baa382410190289bab08641008dd49bbb080c1008e0a9ba714d433b93b29b9337746e48dd304065c426e9cdc9204e08646e94dc9843608741028dc88137004c006809a9dd30a8c7744edda006085c8214d839f0e30bc7cc4c439886360a764c5091a0e48c4bce93a29d4f07d40fb800f0026165c2cd81a504fe0b9a6d9d3db2c6a07dc8f395e9239207d47868597001e06a46d94e3f802200240764db39b6638fa74ec509245a040c94591dd309d384603f80149bcf03542a58fb926d136ae8238f9b042e421a6cfc0031e75360e7ed8f8a9aeb13f44014d71ad760bbc06090589a53000c6b88d291e3d35c60018f0e9a5307fc7734c67a39230ee61d8fdd1dce08546c94c3b9dba5d446c14bdb805257f4c084acd9b56367a529c1f52c6a2846044816485af006c1c2414b81d2562200dc32f123a30eca1d89512876006c19782d702de2844afd814b063a0d34529959114a9284656b834d145d0b5e19782d712391d0e016963b2ade1d3216bc01b02960cbc07488d705ea0b560668ebc829750ec4a8832f0296200c27c84fd09c24fdc75793f500360de448e8949129a151439182cb22fe4fdc17b95d5211a42b4855886f05ae0b5442e95211fca1d0c3a289eb1bce1b5c1e4916c9007156c9fb8e392551006e5ee943b18ce2c2c197814b00362844afd93f710f6200c258943b159a3d145ac4acd865e0de40a58bdb28762d9a508d43b065e052c9fb801b10f6200c2588a111d920de45ed8acd1a523a52566d43b065e052c9fb801b10f6200c2588a111d920de45ed837d159a34a65b3830d13f52b3692d8ea32b5e080c6b844b18ab612c200dc14b06fa50ec1bc832f05ce2b3400d8de71a525a4c6ba87850f0658bc71c8a111ad935d6197814b27ee0df4a1d84af142235d41018ea11d560a2c7514a1181aa03345084d29820634a40984de7805a075c0c5401b959a0cbc0a58f0d18760df4ab890a30036378c6f38203209d379e1148de69a531324175401b82960cbc00d4acd865e052c7868acd2c5e006c7494acd865e0de40a58f0d05ce57c41be8acd03ae34a4ab890a31c22378c6bc828b201a37ae10e8ff29a530cbc1be814b159a06ac9fb8e930f06378c6f580cd0512402c8068dc52012601c6944e939d263a5480d829720093a4e7498e9d0512403a566d5f9244257645668d791d270a8c1458e9298cf2f74633892e9c233c346e28de3051635e26f5ce9b1bbf3a4410e8d6a9af340046ea821d2081006e85193f70036547404c80811ea210c26bac14b06fa0cbc6ef82051af23ae47588d77051658bc6ba4d798f0656bc6b74d6d9ada080c1088ea89adb35b41028d769aeb3aac6bc82052b5e3b42633cf8f1877052c1be8379065e3c347088f911876319c6ba90ab200e0a24b178dea9c233c341be837910f6200c80390491c223a9a824d0492155401e78690ab200e) (ReplayFast.packedGroup 6 0x184c3a984c7252e51d48d3463186ca05447a7454184d615044e089e10dae1bf431849e18e9a17ec302923725925122318c631133a5c1c2fc8a5514b621b4b7e49c186ca0d6496c454184d6194c2a0831d11c2526c37e93828ca70d5c804454184d62fec13586fd27a6526caf4865f19ae46f43b593830e9a51e4302986730aa1aac9629191188629644e0865313c227742a089de9383270417c89e294b30bec52c4bfb89721b5c38086f3252e253ca4c87570e4e4a04500854b17f627cc61fd2612df92fee067970710b217e43e1886d2aa65bf458144b98e4e4a043a694790c0a28043db833b09724a2432989db14b30c3c546465385f60be44d944b9960627cc06784b9153918c627184e9134d12e6aa9936d26c109ae135894a888f0354c52426b84d6416c223958b06761c9c1b281070f4e47e4284856d262a194cb0b8557187e0d64bc6932127423fd4a7686d70dde48c4bae86270c6259c418e92e105da12e442097031246029c5fd83e587ca38d2420c13914b1194e135905b0e4e0d9422381070f4e562c24e91f90a1215b419983592f1a4e847fa987f2172486438a944705da57fc33d8653097221040ec93c783ee3dd298ad1f911e130fe9e58c3ea4331c9cb0f87530e2a53b4aa44a59a716296488f4c619256318c49d4c3f8aae1be43c444478a9647e4630894f18c242e4b0f86d70e4e14243a988f10272238422387b70676486461f9498a43304e437994dd04b2581c0538944888f0d941ac986f0f521eb429487570ece17442c087750d0622cc223917d2dda4c521b5c2f906d547e628487270ada03fc9919819263e149426f83e5278d416e82d894aa34f4b24a4c505b929209ac82d91a706ca05f4271854b0aee21dc410886b22fa55ec90c833b266a47e448d988711dd4cd6889933511d9469e271854b0aee21dc410886d0fc621ac8be8c6106ca2384a9891a711e154c6a9888ef208e24eaa98d1132a6223fa82dc94920b6138c2a5857710ee2084abd9219067609641b89591863e2472abdc91d06ce253a82dc26b1292138c2a5857710ee208482d4e8781fe15b4743505b98c203fc28487270ada0d94470957b04b20dc419d892f20b63a1e74382eeaaf72384a8d5473a9ba02c28cec2f905e22a1a743d19d28e63a1c2989201234546761ab80ff0bba57d40d2816d00a214cc668505b8e4e03fc1ab82ef0a12067c8ce94730ece416c964519d8a1244241ab921b04ee1c9c07f82ef0ada467438082b323ba5374a4996e31c6a076c638519d8e4e0bbc90d85090ea2496c8ec84b9056246746388cd0aae70c945af55618dae3fd2aa1c36506663d2c7cec365063e3e72a90d1131476546a8b0c52b02c941560cb936a9eab0cfc07d92c295832c7489f8ac086cf0354ad0426b84d60d9a1b4c31f138d09ae46b8365093a033c82a817722c245742aa850124560d947408f5501d262ecab0826b06d14586a909734a0ab458482a894aa2c30d5c3bd5055a2c2486419d9055063a0c7cbee86d70dfa365455c5161819e13a4aa1832522c22c22aa1c77b0676415627480cf104624ba470c325129d0d9e1b3905511c65c2c2a588e109c615dc43b88212a86486419d95baaa87233c82388e6a0ab0d9c1b2817f20aa550c4f94367aae625241b388f09e9f05fc1ac986f1e9d55ce1b2817f20aa033c274957316060bec79f55738fb621bc96b9553125d519e2348944969b2d7ca338b08966f2cdc5ad8b3716762cdc2338b4c9eab1c9c28097651d023d5407495611e960c944c35561857e587aaa4c59b0d05550e4fa84e30a9615dc43b88210646546c4ed5531864a546a190c33d064a546cb2d8320aa430d941ac551b84b20cf41b8550d93c6616c4e854f1867e53da778c2591de1535619289f8a8cf03d4a6a4a3b863e0c9451d5431863e0c94576436781e604e49c383670fb5212e1fa80a7109612f4a33536381aa271a411c2fb1046554a190c2590c7a0c82055c0a901560052908c3450eb20c94c185165ae3a484488950a9864a2d5a3d7c1772a7d0b8618496488333179c857411984b242a2065c71d01ea0c4c27a87af04b20cf440b881b22ca4d8c40492d70bd2179c17082dd023250c40cc80cb00b61f143ef963ea9df03cca6fc259307d4d460ba8382a13f14249a84f2b8e5e0baa664c16f06a23cac1c28263184120be081873306a620bc90d9681213e0e14664838287a711ec2c4411187a6044497e46298e4e4f2c31454cf9c52382c1078dd6891f598c247549fa85e08d4a1f547fa4be1f8cc25851f2afd403e1a8900ea8cb149ca1dc5350f19507e1aa92d8a83b57dcb6154198c2a098cae34dd38e9a1c9438a4a85a992529223cc4791a1e2a146e948a38aa20cac36e88a2a7c30d441bf53b586a20e029b2c16900052d565aa951a9a270bb468993a0a63b418c1bd90baa61757a4954d7d9293149cec138654a4cb429c76382850546460486650678206419a92dc5090ea204c468982eea0ab4154a3f5067a3be1574284872b1d92341ca5493a30ec60fec93d92e105da419c00881a4a3ef01a4a324cc9856233228efc55d1ea61bf482b51bd8dfa5ce28ddc64f292946ce404936a85730ae43a851a78ae20544a5b916d82fa4c72890c107293144261ab8733233203fc0b688a50a66019c06e949719a1436629c87a8a16b0d4c28494f12b15)) (q (ReplayFast.packedGroup 6 0x4f60488b42808301047a083390c9e04f219ccf411606001c5a1413d960615740678d9501ea310c17d86d706721f5c9ae83890fc614d409dd7630871010637e947906462c0c621834125ae0d9c54e400789d2033c2b2854b092a365407a8c4305f61c8c1a0885f06721f543eb87c3098216bc1c9880924fa1f8c16e97db02924dc436380410b9e04f409d879f000e1ee433383b486cf206c1b5431b8636163c4fc89f306ce271a2c7c49d01d20d941998f9d0a43033c763431b80be25444a4882300be1484a6a89f9222221b492f854b242e1b8c36c94a70eb221ac93e84e305060d1493f928910c21e6c39086210b1e204c12a831a9047017c4a88949129e152c888886d0fc6033c92f84e3064a529c0a38345043a2182290c2cb0a4222fcbe6963d11964acc88889f28a432da44fd832510450dd6183959483bf252c5fd837500be2b047a781df0a4224720efcc6b1e9e0964280856906ca0d7c796872b02063fd49d082eb05de1bbc60496ab0c4a077c0984c6b9dea490a560cbfb06ea490cb0b85010ad2017c24e836526ee2b040748951068a198c6358c1f1d963b541ad81611e3636027aac41d01312b061ba8bfb26ee0a0c56088d686eb0dd44a54b0181aa5584929437586ea017c2a5825912a20d1458084e32b222182580cf411c5e0354567437592924444435927d06ea2fec5f9929d0e3247ca4e8c72329e91c7e31282ec86eb2c0402f854b06ea1c7c1b489d113e51c7e02f8b0106ea2fec3b5854b019e13a47aa911110d621b493e85f9068a198c717929d0f360c7c38f4f55819e3d0471743759eaa27ec5b0911110ee09644108375060e2b5a580c28317f61dac02f854b12a240242748949222221ac436927d0bf22c02804c9f3222221dc410834520313e2e2ae94be90b74e3c90e951a81771f543eb92d70672202493e885b0bf216bc16e97db0b9e02ea7adc26f2c39340e30b8d0330ad3cb67aa916706e2205c8be8f2c9eab0c7c56b4f4f9eb6459c7ad892f11e203ec09c832304be4b0a7a4c91d12a232a44974f41863e2b3a796ca5d22262c2a76dc341125d2b063b5805f12a224745608f5b125d208e07a82fb104654bc1a08b608a230bec2884bfb92962fec4a74c6b81aa31aa5fdcbfb17e51f363ac87e10fd61f32766c8d72f9a24ba1cec435086e0e74a264bf380be2542458c55517e5148606a852085874dfc161489588ee502a312c4df240260da290c31f1c5d09d62a588b081771b1c27485650a96125479686e70eba22543cf87df0c4a09d405d85209583159424a80f509d21c8c62187d510b60d0417d88092fb6173c6ca82dd0d8e1f5c2fc927d0a9632a45609276916322c4a0797069d6f23e4888960910d6528c47748f9926e4b9c47c4ead85f249aa5a6c6d71fea2c0a45fcb4d13f11f3693e88bf0f9a1e6a751c74f229e1d4a747c3250a961b94bde95189c5f09641a289cd2cb60dc266bd23f2aa13306aa784a499530354540c31f1501310e27494ba90bf03d417d885e97f71d6419289cc96030d1433193ff0f361c7e390871f15831d747964a8185e260e252cc13914b20d1c5408abf2c122b02540d4f725a62bb252ccaef29e22b0a4e8c4e313a128467668ed50d2e3ab24eac663068a1d6476d49d184b20d144304823819e13a441149cd8cc60d1476d49c58762117c4219406938357a41578acc937b45f4a9e49b5827209647aa49a185f2488a1b5c25b06d5266e06e9890909f041c8fe47dd893a1dac372966a80bf017c4a646ab8aaa11dc9eb451d867a208a223c6d72841109e86c816c8673152c982924b09450b963998357195109ae73b8f41093e3d220feccc11ca5025618282f11445017e135809500bd052e3439437142103f620e84270a750256894872706ca041ca4c86712f7e578c35986ab0c0a3b2404a40d7802203f4a6b4095867206347ba92031b49017e135814b012a150428e83232b160cec9e782e50a02587ca5086d70bca21044ea89cd00be272a04ac3650a82147408394990cea19c432f958b279e0b9428087270ada1704b0f90b92942035c35986b12c2e5024a23844702c20ccc26f83c10012003c04a81fd1b91111e4cc899f1346111c4d0451d8a82127407480cf06ca041ca4c93cf05ca14042e0961f29421b5c2f286b12c2e14747c583332371035e35b86ab01ae50a22a0c5010fb910fe0bf8f3e829709ac2a0814b093a03a4ac5833b06ca05440bd95890646041ca4c86790cbe1c9c9408a01087e03544208e751cee1b5c182833328f25ce44da89bc887f27444e689c9014e1194a46414b8a82562c21f8357029518c618f8a2e82970d940bd899d093a052a21fc541087e09aa25cc0e9236910fe318851d087e12e428e958b06764a641b28333109e266c4e3836705e227924cdc9d105e2278a427c49d01d23adc06a928913a112e625c851d820e526418e8f9d25324e0a21fc0cf0e4e4a045008107293219e432f854b13361b5c2529241109e216428e88430f86554c5808b03087e2bf24cdc1072932562c3a694790d6659044cd8307138a0bec540499b819e12740748e751d463a3c0b18e2e8c631274074836502f618c44cd899901aa0bc473a4631819e39d418382fb1459150613585410c62278436b86fd0e021bcc4e08a59064a5354551830f265d296631889e10dae364446b49c18e4e) (q (ReplayFast.packedGroup 6 0x205c8d98860839f279c5928b050fb60c94237886d0fc620f492f81ce855b08ec815425b84763fa20e7d6550dae18f40e7877683bf3d8c7f141cfade24dc41c49232839b2a242bc41b585f615820accab9032e2a0a08ac4fb0df64e3207cc72b241502ee8cd86548147152c66b40778ac652ca02fc2c30589001e4a681df0176001c5f981b500be4f3c4788139068e247418f8c6310823a3c36b8ff518c24ebc57f921f1261017e0da8bf3000e02ec0ef805f0a96045409c834700ee07347829111251a53dc435886d0eb645f40ac85f929b203e407b988715721cac7fa92810dae2b1c2508e8b071e0e241c68ac90146343c56541cd822a0d1c7a08acf18c62d3442040779f3a01dcb04913f15a901de1a381390a1250c40e6872b00ee21049c58e8f0dae1f8c3a888190c260dbc1828ab080ef50c409c85650a961254576889111821d6428c989513761b5c36c86e3118a231c9ea87510fc6497c41c883515b2179430981492f4e188c03b84e5150e127c18d41cd868e07346318e8f16390736a188a58822b0d9408a8ff50dae07348b69252839b04547fa86d70e564a041b281cf144a040c7ad81cc839f1cac28486132f221d4436696ab098104563189167022a2954944830505f228b20e6c54b146e298406a831f060a13941564115822a288c6548a20822b0d94a5494790dae05f482c80c724a628dc08a8a4705e23cd20dacbf3000e02ec0ef805f039e0dac12d81b51fea1b5c448894e836b017c0ef80bb000e2fcc0e7836506d6096c1ae82b9129e0d1c44888c10a321b5c0e681b50e9a3504ab68fea8573017c0ef80bb000e2fcc0e7836b04b60ae4551836b279e1704a3c86d70a962c2459f8b492226491474542b997e6017c0ef80bb000e073c1b5825b068e152c15c92e715190dae2848d070dfa12e212dd3cf0b82096c7fa86d711fe152c43e88bd10ae293c7458a5084b70d941ae916704b642ac17c8a3e84b7152c12d8a5a85733be4a3c87190dae494212dca3f076628920e7c00717e602ec0ef805f06ca096c39582b923e60dac2e7894f1122230428c86d7039e07349ea88912c120c941a381390a962cec4dd84e5118a231c46587e3106a48bc0a494d9093e12f41e845cf95462fccb048a9c86d702ec5f9836b14b60d14192909514a90dae0ef80bb000e096c1b2805f0572289212dc00717e602ec0ef805f093a0d941ae91670b9e1c8431086670dfa47cc9cf8f0f0e4a184430283231f160e941b58a8d04b6437c869849f315d0dae191813922261fbc8be87e3102e5c741b58a968ccf459c3338b088e43173c05d805f22ce077ca568621161252b4333c13929ee2d7a310cbf32c124b9c58145cf8176017c8b3836506ba077c2e78a5b147e52b451282f92155173e05d8eb717e5163e36b834524a113060be928a8973155c9768f928573040c39585090c265e4415c817d2529101653a97cd148d0ece92e926687275824c5589e48683033c1c9411586820d1c52340bb80be077c003811501750d9e8ce8a8f060a2afa08ac11526ee03fc284856f0a9612747a490670e563fd494094a90dae534c1b3911124a621b406a85f912423a2c48f43678a9624947a0897112ca244406a84e507160c141568c9104de1c7a19cc2231b1104562a581150a124e9c19193771db62524271825110c104561b294ad0a124e9c9cf964104ca246449e82511c6502ee00381df093a02ec08a812d81fe05c498f852b02ca606423f9485223204b4a5891c6822b03fc0b8931f0a560594a428509258e522c021963128f20afc1918f4a8177001c0ef8bf31292253c888886d24be1424192887d0dae045439587510c2602ea18dc405076607341e840bb8176241a08ad11110d649f4b1e892e8177095484b4041867a24f2003c8d703be010400393af279e02ec79089431282045448340bb83be4ebc05d892f10be250205dd3cf1285001e0ef8041279e017c00389fb0b8202ec9e785010e561d3c36b88e70a96127443e88bd10ae26da05dd3cf0b820ce4a6a89f90eb20d9a003c1df279e140402f80071e4202ec2e0872b28d25c1c42988b910fa2d2459f8115154502ee79093cf027602ec5a5400783be04ec02f81df0636130436b80cf279e12741b280071f3a12e2260cd952e0e214c45c887d16110c6e9e7813b06362d2a1dac8db09ca54621c9d141028d0d9e46a8ead11a10ce69e7854b28f21b5c19c88e70a96499c43e89dd117a215c7454339941a499c4ef40bb92da045448c400783be0a0ca3c8007064a02ec4998b0f022a2a4a05dc56509d212546ca80f518860bec39183410175001e0038933126204544824007af9a001c4bb431b927a217c4b6413ba79e1702020c1df00be0c6c020813b067213041c9872b222221b441e87e327aa0d9c2a5849d13da3ee44f5846b2e6e0244a284393a22221b43f1886b24fa0ed41c984c18dae1bf49b19252876b276c4f692770a3e5cda1c9d35d0eae49dc4ed4339808227ca09dc9fb0083152c067804112a2494c88886d710da1f8c2fc84a3071204eca3c80cf222221b43f1887710420c8c0a38091152e0c3c9a9413b8aba193c9ae878b0a6a0c7409d404196c201047a0849d01d20d94198833886cf4d743b0855d20ad0ce6067817f1ced0106020872b019e1bf48ef93d506460ce43f288531686554459d4339828e) (ReplayFast.packedGroup 6 0x2560268007039e0bec7ce809484ab1c9c890832127a5025612a809505b20d940be826f06ce616c1ba4367925a5824495426f8a8a04e4bdf91212b16301c33c80b106763bfc4578e3d045e0dc212ac09505b250c42e0825511f2144212ad7bf2242562c1b386790676095204ac2d9147609bc4a3854514760be4bdf91212b1619c433a833b012909be53784412f7e4484ac5833b04dd0bee003804d039e0b64478837305f50dd649e960912750dce7ce854502720dd42a283652226616c4d0921522fa249c48180c710d647dcaab891e85f7073c02688f1126e50c4b2697c085f323bc48088ff2f5623b216cc2f9128e0b641c984fb06e50b664a382f905f613ec16c83738e4e44849c68321897a0e5a17cc9471f3a0be409c83210a8a0dcc1bac57916090dce19f985b270e234a190c2f90642113458e432182c2543217cc2f905f7233c477837511d90be65398321148d073e026836502fa001c0e7844505f20c9417d879506e612ecab9437386e60b6217dc2f9064a0bec4a3920d143e15845d142fb94fe483453842f989720bec4a382f92c1212eec5588e685f31e5417c42fb89721e5416c82fb0f2a0b6446791670cd112e625c8947097623a40b0893c89771c0c27d8365097512e625c920d120112ee39384bd26b618c225cc9a5148a4a1c53741cf809a0d940be8007039e11164a385090e06038477e8f070256416425c41cf800e11140e7832513160d0c9c388e6839f073c09c97212e3e5d520e7c9470976073c4a384c1097711344c54445888a12ec4974511963e616457744bd89f61bfc302874a888328dc5238a752f5629da202c45f08810e4e20284bd2c1262ac1c9985b13ad12f62888561064a12f2288c9d930b6279a25ec0f32a0e54e45614405ad9a1704a8686ed0b9d0e6638184fb313e51f425741cd8e0607321b9c32506e50bee524851113590be617c871924150be625e813905f20bec58f96c913c50bee17d92d3142d0be628c9223163d0b664d3840514ed095609c922306de2c5c4de8816812b095404a836f102e207c40492b30aee13ac16c93d30de21bfc2ce42d9948241545134255945a288417c825484df13ec5238a2906ce4d840cb881710120b64137839926e518c696496e48c4752dc3f1886d2d460d0c25b8d848c430d949f443a381be0e8a2e7cabf25ce2bba2e0caed30b62c7228dc6a11126223428d92d08af30d0cb824321946e269c0668a7506421b5c18d87ef10325482190ca37134e033407a85510af20c845334579934e28dc95e8a6109e6096489c4561b1564e1c19f8b24839f03e4b0489fb2c120c942a284fb0fb6541c43681cf0fc62c54c5194b686e726b4524837314fd130638183250982411c5829113244645f417c886b137e5a8cc4d84eb14051306192950701e6537c58244bd942a058458e444d889a114650981611609113619294ef136a278a0e6d229039911160268a54871b52dc6c287e3096e414218dc325276d058617d9222809b001c0268161128e4ddc04b85572c2e4ba49fa80390df60c6c9fd874c86374fd437d927908461e2489a920a82c30134003816102e249bc1b2838d06362d5a1c6d1f902e247a41ad937a863742a41c691f916b105860b0894e861f0c3c9f34161809a0e3c1928553092e14042b7836502c24f3ca14930f08fe0d7418d872b02123c8407c8e35089e01c41998fe91f7a34ec0d8890686bb154c2808727241a1fb4083938d0de25b6a0b0c32502c225443ac89cd129505862a984970ade1c9c8ae920d020e562c3d3815f02c2452c226853a86373b344a8430fa3aa1d320acc3bd22b501360038159063601344a392e9018e12b448e831f157638bc4a5404d929215bc1b2817f128e125c27d855b0df64ba49fa803906ba56dc20597d1002202f40b2804d25d2031c2228ab913b60c7c1874445950206d44e3435da5d2031c1ae892f036a235a1b5d2e9018e38bc55d8b5a809b02bc39584df077a01343f693b286370564003894906363e744a38561129e0dac497431b928e2384222831b204a114449d431b8e060c6c2604445928e111425e4561929e5eac48e44c191c212f449d88d51db619a225ec8e10a22235a183c307019a0ae21b5c36b063511461a282512359111607f81cc82b3001c0ac8947022a25421d9c11516c1073638180e11e0e3bf4a498fb50e9905661c78951129205640e68653125d073625e872701fe0ecc08385450e4e13ec4a5892f129e0d5c90d844504b2197c1728e87033a11444a1863d08de07320acc727097a03fc1d984fb05961304bdf879305963e741b283331fd2056417890a689830ecc7ce85451296096419e951b10c2207c27592b3128215e4b379466897b0d940bf920d2a8512ee470928711ad114627d84970ade03fc26f85db076649e42ac8fef0d06167422886f1114a037c92d43b389f61c0c07083b31e0d12e67da875087673bf47fe438f800e251a1c6c9d516a50dae36b834524d10c3e3ed886d0fc64ba4063937127ea0e2427d86fb0ab60d1428887db10de20d4435927d09de151495688610f361e64187871909764f643a88a8d160a179430b8697079a2bf209bc52b026e5d121aec4fb274d0c6e3959208860b1cac27d849723b22aba161c4fb092e1cac26f98bb27220f0215cd75924da0dbc25f84b526dd09561b7819704aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15496d413586120c4c4cc4055929e01541af8135009a1c6c2a885530b1e4d2209ac055009a073c192835f02e204d4476405580aa25421afc35f129d0d9e90282bf25790d7e02a88d712a248440264073809a13d409c9163068e1b5cc3c8072833b13643978672826b0c2445a40df908e037a02ac94f00aa04d40ce81710aa613dc454842b01c25034439831a833b0d94286819d009a0c942a984f7125e0bf419e836f1036445446b4135809a0c9402a93f9085613dc24b813502e20d9c1af804d2dd6246cc37945c86bf041cb87856906ca0d7a1b3c05508564fe40268325026a05c41b2849709ee0d9c02688ef11da23cc36e84f12da22284456917d104261bc99a4367820e5c3c2b4835f8e66040cb6c83331c6a02c435a882a860b398c1179062826b041c1b2850d23fa0ccc09a42e9868e01341848f15266e3bcc063881b096e476c42e94e680ab252c18281710aa601541748367009a265c47f893b06be510c17e8f0313a24d2445086952db90d9e1748055060a05c408193f908ba01342a984f7132e23fc130891706ce4d24070886713361b5c3858c4712d60ea41c493592bfe21144c0436791fe04e47a1892a85d30154182817105d20c9402683672dd6073c49e4367920242b447742e980aa4fe422e830502e2154c27b810305d24d2407086d7188e04c41c483e12d4a57fc192804d06ce04e40e7970d13050d9e48088f311ee4d6442242e980aa0c140b8804d0aa60ba40e796f912590ba62a8804d11da240418486dd05d24a0c27888b311e649f4aa3946f11ed0d7e47f892b30b624ea02ac94f060a05c402a831b809a5c4c4784055860a0c6c0708c4707120c94026817109ee125c66891c3075e525c02a88f11282179c278825906860f449d8837086370c140b8804d11e25be448e4307a3aa5afa182c94b11ae253c18288e1009a0c4c4a183071032401a183c63d0aa20c1a182c94b11ae253c18d830512810c6e0268313240a4af406386d706362064b9e4305809a0c4c19285510bce0d7c1b0881b0fca22e4c50869d0eee0c143b9436190ba552cba0874086bf01342a984f706261d1c40d9006867f1d1c4224321a7ee3aba183c7e324be59543bb83058dae61e43b642fba5b6154c27b84970ad21d7c44d91770cae521c8cd815f0f550be69fc87091136108c87542f185620acc8ed42d98e165bfa161d1d50c3109bead98fad187a03920e7c3250aa204e41a388910eb21b5c8ed80c7241d06d63f1925f02925d043b9419d82121ccc1ab91fd1ce214e43b3961502d9038e38490eb2e86038c2ab889b0f5e536a0b0c177245505762b587352ee1037e1fa840481af08ac8154095863e0c1a043c42321910136003894c80831c9c25e87030de20672003c007009a02542b48501010e037c4a384970aa64fe40e6930f08fe0574020872b02064e841f282ed1a0e035c8c0404182ba1bec36b81cd0082058409c8347112206d419f892b122e1c8c178880a836b057437d93f908fe14041b28613105202c4b8a8e6482c3057437f86f10df607340da404182ba1bec0b093f908fe073428080b106ca073c1b08041127a24b44c182f1014e396a0aed47902b905860e6816102ba1bc437f81b4839f041ca4c86b1294106d617c819d8e4e041cb6d4161af7e24020aec50126b6362c3a640df86ca14344a34087812a01341c7826f036a058404380df0df61b5c448898f0df640940ce40df839e2542043c26f0e560e3c04a81610206457c8128553092e14042b4804d06ca476c875961f0ea2037c06d91d507ae55741d4861d2f2209fc369835f1dca466418294452e020574043419d82723e74972410b8216067417641cf8dfe1bc416141b594ae06d40e782d91fe90b0e395810322be15a48128553092e140408387a727f24e849c894dd0d060f6c71a8fef05d9073e39581b50206457c2b48553092e14040e786d705f6031c6238131259e4a941ec96a500de14042b495ff05850bee192831b103238bc812832514ba4aecac541cf864a476cb0f80c7039d0b6637d8a5a84df02541c7804d02c20c8413782d9297a2d8a16cc26f160a444c3fb88cd0aa6623cb1e82fb30b62bd2137c2d904de0cfea5e893a84df0b6419f8553311e24f448d8551064a04e4448851904de5da219fc3250272154cc4787272b16041cb0f87a70fda0cec37894dd04b25d1c49a42d99de20cfca5e8553311e0b6219fcef10272154cc4781152e3e0cfc18f892a867f0cfc3fa892a864323ec1908367297a29221b3c553311e28b418f82fb13aa292a190c2fb064252f42a9988f14fe28ec42d432185f6154cc47876b05f10bee2a9988f0c410b6688987f7119a616c9c78af884df0d1c3e688c0836b0d942864161809a02541c783650aa64e6204ac09502c22aec1c74161812a01340038161128e4ba40638115036a09bc16c8ad1063e188a16cc1390a8a346c2a28ad7068e230c80c426f94ae4ba408a80c7145e0c7c0e7ce2f14b906d64a38161159e0c7c1b583b282c309bc0b081cf128e12b40da8343270e27ec4fa9387095a54944ed41b5947e4ba406384ad036a26720e7c7272416251a0b0c1cf05b20bec52a8323095a0584256900508a1058658f8161142d0bee16c8b9714de2c64a928b9a85b348345a84095809a001c04a826f06ca05f4aa1426f81f2251a0e7c0f916a1) (ReplayFast.packedGroup 6 0x97c4a085e71e325b14351845d128618ec059978a80e70134003871b019604e40a8807306ca1e744a580e31289097e034913081e3152c2a78b4081c711fc8914007864601cc4a8875f01e25b6432f80cb02a20d94891845d01c6001c3458055128e152c09c82692e9a097c80c9003269a207410895c281e3032c1f2892e816743c4458400780e625443af80b30e665b644a5865f01960544039836522461d7c02a89470aae001c02693af2e1e1214b5b86750ce21e2436b8707123e248c5cc89208167252c065815100e60d94891845d00aa251c9d7970f090a5b9c38c8323027202cc49a916512dd02ce2a5804d09ce125409c80b32e3a02441fa87e10fce45f441f911308220e2c49840b38ace24cc4b0911301f602ca065c0cb11e201cc9bb80f0826b2b1cc3e8a8281e30134078983b11ad03c6078894a816f119c2f380b681e3013407888d706265072078c07300aa251c2ab94590c9e1214454831d0996235c09a80f10dae0cec9ae85350a721084218936702d9028e06780a2819701cc4a880cb26ee23c2065c055128e01cc3af804d11ae23c4067831323fa24bc9cb8c430dae1f5cbee87e3063a051cafb97390196252a09ac54b026a01320ccc4e70db63302039c073129d03c602680cf06260ae2039c073064a015402694ab128d037e3aa804c80e7253c039819905c2037c078804d02721b6c19283432a760c442739241018e252c48394df04b25b8c25f83711282206c42e91ca81bf01340cc82e10a0601cc4a8832509ce04e436d9241018e5c3c454804d06ca0ecc09c8325068654ec18882e91286251448380df2dc62502174c15101620d64bc0893481e3013409c86db064a0d0ca9d831109ce490406383b3160a241412c94df06e203c425f881b2dc221748e58930833301cc4a8819905c2112447842e185c201ca0ccc2e106360c9402682e9125e1b6c273833d033209644a542e982e203fc026970f2a824c7ca42852b02ca027c49786db09ce5b444508943128a27144a042e187b2235a0ccc2fd06da5b420b0c3fd294904d60678313249a12fc9a1407380aa251a003c055000e0ebc4a34007800e013418480550e36512c4a3400791e2001c9bb80728233458498f4007800e0154039813505061c4418f8365023205c4b77413585062e7208cc31f00aa01344a3854b26d24ccc429851f1172595c47f407380e6013402a894726d221643e184e711e225449e688d7012b54244974073809a0154003894701aa1b8418f828301d20d9438883331d89015602a8073095a247408c82e9012904660268309063e015403984ad06ca025409c895101c654ec36b83312fb9038e19d932d2c8d037ea9e80a701be1fca04ac09511e102de33086a71116210c93e8f56812b6304039c04d11ae12dcc1d805511ae02541b2807301c6013427a83132e86031c08c8a5c812b015404a8073016e254208cc3430b19038e17c80e2816f0be417d4073923a01cc2a983650f5e013425b88d73076235c066804d09ea0c7c02a8951279a14744974073923a01340398313096e0464b2480b6823312dc04a80550aa6001c7d48199128102de0268313023225b2039c073012a015427b804d026a02dc4e989cb139211b419f836502c102de09a80b70f2a1144170804c816f025402a8553000e02dc1b08fa913d60666026830903310d8602680b7026a0c2403984f70aa626bc5a58a0708da1d1c40d973a826b04d4469433f9e32276209ac073012a015427b8553092e04d43af922b0b0245dc24693470dea53743d387ab09b24c4c0af8163110d04d605b804d05c223a205bc09511c501ce897809500aa13dc0268365016e05840398309062604d4bcd89d302720da4972407386ca13dc02a80b702c20254251833f06c201cc5174361947a3d7c57a41198bce0d8440d8118867f128c1b284f700aa02dc0b080950aa601340bb865d2e02117425c84bb18b623cc19f88f6897702dc1b284f700aa05844a844b991f60ba44c844a386ca13dc02a80b702c2025402684a313a659244ec44a386ca13dc02a816108a20134b24836509ee01540b089fa88a302544d482e9143502de0268451012a01542a9804d000e12e47d480b7124e066448f40b7800e015425c93cd064602542a98fa9009a128c27a80cd016e42bc2f3851d126102de27b80552bfe4f3404a80b7160912e648e8007009a154c02a8095094612dc25c983b12d912e618f8007009a154c02a8095094612dc06685e72a96206c95b44b7812a252a251c8e311b6179c251912d11d1128e38d9116816f013438e84f5169e02dc59e409580aa13dc2a9804d11525b7c2c0845d012a0c4c25187090646635c46f947111b9128e026809508a30c4c18488d2812b0d9402a850d08a24f3425188d712a224741a28094894713dc2a988a9261e1c247f292ed27ce07dc32580991b8d1146026845108e70bf4bc440b78ac602da228c4f711525072226c3571551111600e8472888308746ce442ba44241b21b7c28906dd10160df97e487cb583c02643e186a6486a1edc2b72cfd0f6676c804c87af152c25143d1803a5d221d9d6eb00990ebeb74804c874713f41d143a990f20132003c739000d0e5e5e7827a87271bec2e9438f8a9a52e21bac75f2a6d0dce26b92f886df06ec2cf436b99fe1e2a1afc5bb2d1d073e22f913a80ab)) (q (ReplayFast.packedGroup 6 0x261cbad4311892a1d64a8c831309ca22cc4b0807712c5098613083112a46251c18f868b15c2196404c871112422e740488e26863f24ac49381750a06521473e891f124624a44908091039d0c4613081750a06155445493c12e02160c22e892706222b7c572833f15ed0c463ac97a3116649f4494945b124509861309523128e035404c80f10e222e74716809131a606644bb426184c205d428185550b061174b8093c10622264c4c0833f12d50c460ba93c1027215443ac863f2f463f3c45e87e906224e045be43118eb224e4191893084c3140c454898f02ea140c2aa858308ba5c049e088a90eb2259c41d897c825b04b425b8501279e44bc7ff962304c2239c09c875925a618fcbd188d51176237c395888f0cc25dac3a94261a79e238a096c8d308fa04b404c98d706424b6c7058daf06fa37f46f482a11e5e0d7c716412d827204b41888946825b13dc45488e3225e239447388db0e361d6418f40cb825a57ec06585012486626400d83e51331032e09695fb04c226645ee80ca84c304b4afd826105c30b844a380e901aa1022170d5fb25b6635c04c801b1c15098617095fb225e09844a3854b01aa239419e88da85c357ec130894701d203541708409b1ae02646bd42e1abf6098412c801b2a8227d2130d5fb09ee6264467412d84c2548c170812d08121a2c5708659096a104c5198091013238a225ac409128e1c44345865915c20cdc8638ad50db62b4a204c1750812104c51c8a33290a02445188099074e3862209c175281212d419b86590d760e1a204c337081104b61709523082604b225ac17522ba14ac07f923d2b2e059419b8dad0e8658d40c04413929e1a2c32c894701aa05d428186e50c7e104c1fe8ed321fe42ccab88d0d19163f2a209c711066e431a096c2e12a46251c0ba8413096a04b453d8a6d290a024404c8fd714c904b60968b62896b251c388833716ca1b848664413aa46251c06a82e10a9605d43ac95190626066425a84e5116622f493e87e90f320cec25c94092b5a117425d8a690122190c20944bba90a23ca25cc1752b5a29e4a428a6285c3548c0ba85030aaa5c042c1845d05c212e449587592f4622cc476817501fe522456544b985c205d428188a929022ba45788af31472094455a8f7885c305d428185550b061174b8093c12902251c17084b901aa05d49e094810a962d9459f833d8e360cf225cc0d52a320c4c42884e51166298c5bf80ff29110b860ba8503278222a4a408b6301aa152ca8c819909ca2e12130c2e104c2251a251c4a31432190c505426184c212de04c98d7066e382a130d12f04c1128e31f8641141911f64a3871101d2035476b86e5141e2872170c2e124de05cc4674467850e3762170c8d309ee154c7d589ad05c226aa231c0c12bad0ca68cd865685d30ba45b0431b8a121bec40194391d690ba617489fb063624b40ba94812bf60ca432c899724ea25e404c83f58c8638a2194d40908ba49bc4a39481272a265c93a897912da1b943218416863724b4afd95230e22251c18d8997132a26449b4927106510c6eafd894706360fd2228c3e50893006c9214083810605aa21fd5711f79104e20991be884f0c345ae4421a426509a208c30d05ea2c8a0d6c1ad2b99103e09c840f28861f849b842dd852e0a8c16e440f869a5e92204c711173a4332191c71b063d0c46188832287fb040c39594c330fe344a1fac175290a55044b683a721ce25e2188c6e527164cc418843e5812e09621ecc30d16350db6087836c85ab03a416a43b5adfe51321d9c6fb01d10ebe06380cf2f42251a1d4c5592b710dc6a208b5c86db251c074852086d3198c3378ae2868b119c279872306890d860038b2a86af001c49f434788c6103a1a2c66107621e5a1a1c4e9106d067623e819d2cdd0cfe38d8661067e0ec428a433f8e3615942f388450762531219ec6e10bce4c6a192c4fd0206465495f872f0d9a0baa191d33314390c7e27885e711450c6e37286e117510c4e37283118aa2485a184c00714990bf61a894ea85f713f404142f9800e2b12174c00716690b862a886dd242e22cc45e927d10ae50fca7e93690cc6268c4a396df13510ae60038b2c84c3271c1da89f884bf001c59742598812251a128c5512631058617b944a819705cc7a5404d8e6a143a003c00706ca032c087804d062610fa071c6d70db64d244a340cb8196038c1d4887710420d0c83440cb819623c20abc1890c12171a065c15701c60ea443b88210195055e46b80e304be055c4a88251009a423c1d488771042241c12c8309123a0d9473895e90cbe09a4438888f01fe0d5c39982eb12964ee44a085072dc2266c88482b1056a5324abe415784be0ea443b882110da0134847832306ca09844a88357279a486c172833504ee09448348907129e067ca3f89430c8e0ae4b1a81571fee05846e4415785ca055c0ea808f03010ae6399835701fe109a130c25f109e254212fc3a910ee20847ec906884b30c8cc544161847e0904729905f0cf22ce20abc73306ae03fc3d4853902da382c04c8b39299253e4263899a82a3002c0b040e3800e252206fd2c1231d032e1a2906881671cf480a4073881a432202ac9dd0716277a003c007009a032c03982610d160d1c02a894701be1c6c3ca8139253a0964331879d11ae241c46488cb128a223c9178157013e) (q (ReplayFast.packedGroup 6 0x1af4a64944f2c6a00d403c44eb9fd2129e253847c89bf00cc61e80e52d0d113e03f951c87a313ac78f40798cde113c26f8673078e0f445c68078803300642b08fe88deb011494d4561a0c612ec864851d0a9b0874705451d8066418c117854c8977432483182171f79006600c84bb0ac21bd200cc51d0976158470590c904463ef437280188a3b12ec2b0851d0deb1bd470590c9230a0244489890d0c7e16b49a789168dff00fcbf346f58ac21bc670590c90ddb088c7de451da192158470584bb04463ef448a80190dda429c85285c310d100663458e0b1fd2432469d80190a3a43142d091852ffa377228ece0b0d7a1474861803b217e10d4be3451d8b72063a25dd8691fd212ec69d86ed0a3a4312376c5b910d11b96434963b0b861d32371c26b128d1b762d6878e8db336dc6f881bb19d119a6045868523fe50dc33446b18a521eea2d6c52928ed122e24586be8ac3099c2b08fe92406432c864807f0132547404984031f7a00d401485ad217e34ec0d884bf218a1af486184450a411586c178033299215847f4404f809e3e32248c49117ce124a353c5b923511a8e1678c828ceb5f24647462f8c5e1a02339ce971d12082c761466fa02642841058fa48cd3176c22a4667a38a09ea32ec65d0f963f8232ec65d03623db47d2465d9a3206bc699463187f2572226fc4df2179091612286308ca739647f04245848a391411c8e4c848b091411f8fd28c63397c7f3823b203d113e22790c08c47468ca198591031d18860d181a10b2200240c746199cc235641118e408c13088c6ff45f7afb21e9a2ecd7d90f55137e7d8820b2041113e811820b1f6504a627b844e824304a409084de8b9f1bc490445cba2ae062c0c787010e99171e0688e768b83176434445afae9a227a16ac2d503e1167e44a84c72bfd163e019803b0871163626384c90bc64c4208cc1710231162e06889468b0700145eb4579a9220f7c9fc457780de01c4284986c8acf32bc650849f182915963be92de8ac30ab4731454da992398a202c03f0b9a10141e58881110622148d088270f9258044d88079059e42fc7639093056a4fda253d2032056129c901902b1e96213411c90ba8a2b172c69d8403085210b486190bf2ffa1a4c2d29805136110468f38410897f34ec25f90be872b08c486594370a29016e201842d2c1642fc0d583c700b6431434f89b1000220b444285f7214e429408995711d8d016e00e81ab03b2429c7f4803f00b61f143e391a1104e0e542c585af2c02433416582cf232e424a290d6351cc512febfe89b12efa12fa28fc22720551446288902a8a3b06f4853451983a6429a28ac22f1cc514461138fe88a1f1ab4a4345078b220692260ce5512e512fe3469610897b16fc43444b9897211bcb2f44bb8376429a25cc97308e2258225bc237219512d611a90ba894f08ec73143f385a60fca23ec249219511b6bfe90c488a3155cb384073a17e01cc70543d389fe0f4a08cc0ff023110fe5bb8b7b08da2e2a213c46d12e108b6116902a8827250402b89068823090c815440f91e623f42f388fa8813082470543fda3ce40aa1f2ca65071629c21ecc54d2f4d0e3e00195c086e302444bb436d9aca363424f8d9686bf0af415d9760867b1c6c3ac94828673001c2a7855116dd05362a5932910b2214c3f588b9029a147cb65431f8a06032e07f93bc816f0ce404382590196043c18f80e90816513c7058091067a249449689212d5e193c9fc912f1f7a249c2118477123e08549fa8923016e24a218fc36d063e249219cc2590672032a19ed0c90f16088c21f4339821e033476380e90816513c4a48e0b06420cf209ecf4706723b8a043c13d019609641b6810f010e249219fc02931d5021e9fc83211f7a0c7c205944f1c1602441118209010e2484864902b21d61214191c62d28550c7e1908fbd27f2311c0438e0b1f5a0262043c0910446021c490413d8196043c12c80cd1d8e0c8c20580e9289e382c09e898d063e49e4883833d9f7a088c10490c922d240aa191c40b01d24fe41908fbd289e392c70582230412429c864902b05421aec32c841b0c5a129c86642d5805207aa130c75904c1096612c833717ba0cc2130d0272f450966065810f019a0cc419b801b1d4a0cc419b801b04b24b6cbda80cb084e3cfa12cc33101960334087832301d2098406583310646251c274825905aa0bd458f951916390b56065810f05aa0c8e065833104b2043c19b809707b2006c79f431f86e2262a12cc31f04b20cda18fc0cd021e0c8c19e894701d20984274810f01d203343888ebb063e546453e840f16410cf627b833700364eb2191c0cd021e05cc7858ea4863f10443ee8ba886230854b8b42e997ba0cda170c595319909be98e8f4a8197032c4a4412d89fa4fdc71c810081970ba41ab80cb025a57ec469412dabf6096409682e084b357ec228412dabf604b44a380e904b20354130c01b1d0104b689795fb0aae13dc96d8321115257fc00d8fbd11c604b4705821511ca236c05b88de825b13dc13740cb819604b4281817504c249bca4083fd062224ac490891b0eb24bd4927957e862305d4a04845d24de251c8ae853d2902035409c80990622196418f832312ee02443208e288647026431f8fcf29ca38a218fc973131e0244321838f2edd0c4604c92f3290a0e9c188831392ee) (ReplayFast.packedGroup 6 0x155489785690332125c9fc92db09ee12141be801b06f208b40da81070f521eac9fe87310e5a0b0c9c287b115d6069c01b84052fa20ed429d41a783e2069c0d988eb0bde240a0dac94528f64fe424292db06f20b644a5855108ba44bc18e8235027206d47a2423591e6103c1d895d10c7e08d2116d2db0036253a0ccc357022251ec18e8947033236c419d84db11e106661ab8111128e51ec897831d00f2125427a898112d623fc2b183b10272364411580f31c6e1cecabb4117827203cc08b4111929a0d5c2b8831d02220cbc12c4111928a0d5c8978941076204449fc92db08ba12140b98199132208b44804199929e1d643de88f0822344bc1ab89410762158c27a8555063a251c24a80cf033255042c3845d12a21c6c0e2898f0bce211442e8835022220c20ccc947063a05cc0cc8997261a24020ccc0cf0a9606644a74305818e033c77b8946836b18fc2a881b4822f13a471b80cf022d07ae0038952808b4b3c24b807100da07ac0228306856357dc6c942ad8692136a13ac1391499091eb4688f2846b197c28d422d8bce1f020f4c1f103d20f7c2eb9178845703cc09c854b019e4aac982422985620baa0e8c63d07b106762cb85990ed105c61cf819c81af05c406b41c589ce1b6c0dbc5491981058e48488d90952254a0a6c0cf0299053e777895c804334240108f3881af140ca4540b58a925b2a03cc6db04e9016e4b4805711c90166273833c8033006402882688033006483180511a76001c02c805b1fd257d48658079218a074434a8aa680f3016400c805b30423fa202dc01920c6014469d8007036e242200cc01900f2430c83190c50d3e014412f401980b2006402d81d922d6418c815957d0452091c85d405b803216cc03c90c300b2418c69d8fe90462016c865407980b2006403c92cb2196418c0288235038901e62ef80599cc6418c25b8e63060a3fa406b85af2f65014669d801900f2014402c86af0d76098c35c90cb218643141e58163029e45ac05a902b1f7a08241568e0a829f432c731843d029d058e028801900b21ae486285191a75053e4859133121d0166028826700a200640b1916b205601e40ea8fbd03ba43140d5805921961454204405982c601e402890a703ba431469d80190c4e4b2c0a7858321864f6c1e580590caa1d3485285bd07da25a20b1ce630032058c20890ca82c7398c028807903ba07547de80190c4e17742c186830b5e40ac0b185210c6208fcc2081a882c70064310840880a3058c03c822b1cc60e1cafa90cb20c608b402884b4845b08b4831422ba0c612dc11586b482c719cc337906300f20064a7f838722d6058c0e04673a0c6398c25b86730d6b57a481546739cc608ac831466f80f219cc83180190cde1ad4865466f8cde0e02339d0631cc612dc8318e6300f2006431385dd046608ac340867321751ad68b5822c8ce740ac1a9889e8c47605c18b46218852026228ac019055b145404c4079855a188400c916b00f240aa310c2ad0bbf3fa48318019044e45ac815405ba0c60064a1b94871ef6016c0e04521a18634ec00c8025013216f470590bf07da3882156cfe91cc600648f382ac816b07548d185e10b2e16fc0c7800b2bea012c05a86550cb61aeca0580ae816b0754aec86212346177c2df818f016a00dc005918523c2012c29082670d76193c31180af07da4de40848cc90cee142c29786248cdf189c2ee868106a6053a2c1c62723d515362c8854c898313044c4454d8b2e196a290cbf5273e1baa22fcb7917062e3c22f8b908a3f30f40a1451da0423a5c24f90288187030c13c443f96ea10fa024c04907d11446007952880f701eca30406f8c26184403744338aba50ec21944eb8b0631c225fcd731c02127c70444bb8dde0daa253d11b013111f62dd9824872b3ebc80f82091bfd08dec6d8d88805303a43714019803243241ca8029230e418c11b92030a9908de0148019072a461c83190cb08fa0e1c1c0823700a2398a23ec029003211f40ec90c521920e548c386c120c61a6c12f447d80320e54c0a801900520e54865847d2de6398a23ed187046e418a123c1631e9500a67de90c90052085c83140299f7a091c00c81dd218a43240d580290729091e1ca8fbd219211f412390c5005300a42b0424780324324123856088fb3ef423e8018872b0064253982f2056432400c83950422382a23ed0a7038e072423e44a7b05e07547fc447da18a58ac69d44058d9259920b1c04b02c65ab2028c1632dad013e2eb962900a2013a1cad51d196a003c283424783ba58a401ac00931d100667f4801920c60e5400c851120c5006600c8fe900f240ac1268035286e432c123826e806b398c12495e9219500a62d09203013245648658403006a00a425f40799fd2093411c826e803300648318fe9072a147a00cd0c90032129c705807903c21bb203cc4a71c163fa403c90c52192006425d84eb214e34ec0d5851d2056024420290c304be148435a847c8a3b08ec7318239038912ee37884a780f2432400c84a703c200a48ac979e894f3fa40f680332992129a06bc0d720c501e6864807920c6153403c8fe90a3a12ea28fc51f20c501e6864801903c63ef403c85618446382a0e2d0bb038a3d2a03cc07909d71a2c13444a7894e398a03ccfe90032079c69d803f09d6398c12f807b03ce34ec0f190c90356)))) (q (q (ReplayFast.packedGroup 6 0xeda0add2251281046603c814f004604644a4815790f221ac8be93bf125d04661f0882f27fa5dd4ba682b3055e09dc1be8529252e4d244a386db1f0a193404c8118829f01e418e80cb10f221b492f947f1296250c31f877301c7038c36d8559128d053631f913d2e1103be0018f6481af04e40774079929a01e44a7802312925c24051d47f10d901e646b80a31286035c065894d129e0c7403c894706ce053419d835306aa4e1c79f830311dd035e18e837d06f2035c065894d029b15144a7894116aa193403c87d9128e241c38583a102ad03c62ac971881af21945aa40a39296028c46b894f063a18fc06587db10da21bc3f1925f106a4b5cbd18773129a4dc436d894706ce15641e789408197008c4a440a39692028c5a486590a2e25ca051cb45004605e41be86590132028c31f897511ba5a5449940a3aeea27041ea40878e3a0582011c02306ae021c2b480a30aae1d7c00d94570b0a33c426195e1319d028e0518087013219640da80911c52190c320898e8147008c05180cb01ae1404ac58379275a0cda06bc0a301ae024419b80230146032c04395fb00361c5c5ee945725b633c43568099128e03a4af480d51ada35aa06bc087029a2d1c01180a3020e032c9fe970f010e0c7406b95fb00361c5c5ee8db1275e4b6c678845d067603c44a3865f029e5f5c504414f8272053c6f38920829f04e4a72815b12c1053601180a3020e032c9fe947b010e29ac5198a4305ee035c00d871728ae33c435680991b66378a06bc0a3066d032e19880a3836625341ab814f128e0cbc0da80910046021c18e80cb0146035c0a6850302ea162404c845d039e190c36d84171281073e011970f28f602c419797151a990536b87809113f2237c0e788da81af251c051947b01225c3c06b850302ea16241d3809908ba053432186db082e293a0a6c3e51b19035e4d189ad039e267a051c54f2e1e033c0a6813901464c9406b80a71701053e1ab832f029e008a0a6d47b0122053447f40cb819652120a7c08727f24b6c27b855306be02641be8379029d06ce2a08022834f17fcbba4163abd217620a7c14f0f56176499e87670cb62b320a7c6ad2bd22b3208cc6db2b09032e98785290046121c27f837d06f21ea45aa84d90c0e16a203bc0992bee37a2011c9510ae20c7412c81b501960464011808702c6053c4a38495034e01dca8881b2814704e405141b38272502422e854f012206cc32c809907ea25aa0d9d2f312d6258c3ac8643102901de03b81b5034e032c52780910365069e1ab802302c6251c06581b500ee140418e8175012207ac09c971d0fc245f488781a70146235a0d3c8db034e24c20f5c8f30682233a0d9c02325b6251c1c580cb010e053c04c8e1882330d5c22480228197008c28080870ae20c7408c81b303e2502492180b703d6032a0f8c1b302320d5c04381750036032a0f5d893057e1d343a783e7291d06ce011831d036a07aca0483d308ba07c43ac81b303a222cc8c4894483e307ac0119243129d07ae1ab801b036a008c2b8831d0366253c0e880b7060a22f43f48cac83d34fe44a341b38232252a06bc139084101de4a88571063a09640d9835702e6008c96d8947313a11742809899010e0c7403b81b501ae25040f480ca81af008c1ab81730a026264c4e845d25b6251c0d9831d010e01dc0da81eb0eb2457429592911cfa035c46d88df1cf223520f5c96b11ce07a692b82bf247906d6043894280ef05cc8ae92db128e14f42809899019e253c4a189410716554442a8859107e1fac03b41b386ae05cca4280230a02626404380990cb206cc402894283670d5c01185013132253a0b1c70302c61c0c28080870aa60c3a0b1d3f921d60f7c3a6414fa9a64bc43a641198276008a06bc119063e035c02182bf28f258c203bc0910c8610548df4023929a15c418e80b7004601161978356804725440438571063a02dc022809900ee251c96d83792bee008a03bc31d010e01144a1854f0132253c3ac81c50db65b2c06380cf04a222f442b854700ee196432195f71c51032e32c80990946635c714407791ae140c0ba8b7d0196521412340458ae20c7405b8007010e15a419c895f12aa257438d8077128e4fe427b855306be11740a7825f068e074431e8957117222ec23d885d111e07ac27885e70e7e1aa436b80e3049a43ac0b1804503d1053e9fc845d0eb21c6c043895508fe121c4ab982d03d501de003895d0eb2125424e81c52d961b6c0a780cf116622f419d88d924fa215c9bd943f0a8e0c2432f8953027262f403b8956833357dc6cc402385e2154c043835f050613dc9fc849d1bde384c6fe8daf059a066471682bf0e16311c6bd96a100461f440898cec83334fe436b873d21d6476c7808e228223048ca064087810e39b41ab40878aaa44bc08885010b0257fc2c2845d06ae05cc00d83790ef6021c46f88db119e239c7ef88e8810f155408885010b0a0d5c1bc877b003615c418e8087225e4f3c2aa85010b0a05cc00d894109e6160422e95ff063a252c0cc81a72d1a136cac389470fe21c0c41a83af0e9a43ac45b85e5071215441e683b11301069e91680f90dae36444a34199920223dc47f86610eb20ec42a8863f068a146c95088ee82230d5c08895ff098e456c2aa84770b0e05cc9fc83f9225e50cc542411191ae25341ab811128f6) (ReplayFast.packedGroup 6 0x13c3ed886b24fa2544331943f1299013e0e680cb0e9a15bc0228351276a03e4916830b128e130c28285d723c207740279421038a0694878982709225dfa0e6c95109de4f2449741c588e225020d9c93b271e265a0d3c045276905ee5ca8b9282930114bf1413787f211d489b945527ad035e230884a808b011402140cb8dae1c0c12f40438086253a041c0cf0389015e07f808327bd010e06581a700862fa4478404380ae2544003893f0086035c0b781b281af035c0a481370a860c740a384ef0fb621ac436927d24be5e9c0b3942f287e197c19d863b0fb621bc42e936506fa1b042f2939d125d059e9e48b06828f27dc54d89da826f035c46b831d0a861f6c436925f2f4e21ac93e8109029a0df44a6942f287e527c12582411cae58d480140d78086052449f870328f21d343028611039a1c0c904871909f610ac9148543063a235c27787db24fe21b419d87e324be04dcbd3816702da18ec1be8235299200c41cc404380860c744a384e30eb2035c36d894c808705240a380430eb20c7459584e301ae1b5c7fa93c915f5010e07f816f2b2e08cc0218bdb02d60ddc1164147829224fc4a384e30eb2150c18e911101ae21b436b87e30bf2497ca3c874d2f4e184431d807102f6235c06783d7028e0e2404795f7086a241c4a0892f08ba44320bdc7e3063a05ec1a8837d2a0651fc1578d31046a2a5c4d9808f075e051a119c2bd05761d34914963b292501be0fa90388087565c91e8233008603740374235abde3cbc79b8f268467578c3a682bf20b108b611491e71e5e5f4caf74229a1123204ba941cf81fe2f6ca27812a809702bc02581ce83d7375c1118f86839f6114177417b82120d440bd41498292032a0bdc72b05de613c159817a836b5eb488841498292253a0bdc16b31720e120a6ca53000505264a5814d0292069c3ac831d01f205ea0a6c1a70eb2150c18e814d1299069e02b89508293015c0a4417b846a251a0a4c95112960984497411989c64f22079d111128d015e003805680eb1c04a794057804625241ab811900ae44a41ab811900ae073462f86d7063a253c03a894a80f33aa4835849f20fd01d631f877324aa251a02bc0f300ae01e403a814913c20d4c15981a68293015c03c8075283e03cc46b920d128e008c18e81cf15324b6419d837906ee136c51f82ff2cd901d6079805700ea08a41a98149036901d602b8079241a251c0798075045a091c9068947063a05ec0e7caa3161207ac52d417ba41a251c011831d153208cc32f95e902f6073c33d82ad0c7e09749398f26855b2c140f58a56846b14fc31f913d2221073e3938023039e2cdc3d48d0b0bca08d2119c72700460c74c11949925520de43ab8535000608cc22e81cf2982114c26383bd1d4508ce271857a845b008c18e8a9d13e62c0c0f58a54839f1f3c59b417b8a7e138c011831d0aea21b43f1817b039e08b452d41cf953209740e7417b845a295a03ac05700f21c9c079958d06aa608c119816302f619f403a870125910526011817880eb0df41aa98230e4e563429c85350a524e343a692290a0a01d48d486a702da2b342db844b029108ce1aa81b584ce0e120bdc35530461c9cac697d90ece14e434185d12e4a1d343a982bd0996563c0b6837d16722b320a4c4310131015e01180571659035e2a18c3e80af05ec39980f3036a0c7406b8b31250203e411489e9152a29345958057164d035e4f4817b01e60ab406b81b516620c7411985e50fb621b443887e3111e2cbc52694b7018e2cccc4f8148855b008c0bf844c80af015c08b422984520b92128c49709f61892114ce712bea3a120bdc02302f62cb20f5c2ff0455073ea7d8d1517f105ee4f4825101e6483457d8a951a422caa0a4ca951652095c237924881e707ac39980f300f20d4c3d487650ece300c1a987330e9a1d4c159969281e707ac39981b5004603cc1288233055a2dc45b98549039e008c52f89fd04662dc416581ab063a0a0c0bd80cf09b6364411581170272052419d86d706321f9497791d91022214c2658b6b104e0f5caa88229136239ea156c1cf03d603cc12889e90466035e18e80d684bf50844a340d79656035c52642338e0613ec97741cf83d6094407983d505661d32079c1cf04be09444f486130c2e17942778b33165e2c9c52696fd08e203cca11938710e208cc125935e84bf07ac1ea827723fa1d9c6018251836a2cc211ac07506f207c46cf800305765a120f8c37906ee34a20f5c02303e208d403c8b5f241a251c011831d03d61b5c12889f31b222952128c1eb0dae48344a385490e4e06540118a01063a56343ab8775117a215c25280cf13e507ae906894700460c743a686010c1a07ac4f98b03055a295211ac023165a07c619a807903e21b5c11a920d128e5084123c99d2b52276a11ac33500f207c436b920d128e1c9cac68235284227e211ac7570a7e138c18e8c3e83e30cd403c920d128e138c3938195063a51e43a686010c1a07ac0f889eb13ea26748a489da83e314fcad5886b22fa07c458493bf14b507c629f95ab10da497c3f181f1045b04e49a541f194ae41049a541eb8e4e573a0e7c023165906d60038739023224fa0d9c0ff235d03c607080f08233253c08c894c829f0c04b63411980f204640a788f102c30d54a4e816f01fe05ac96683850a72523c13187ab0cf2)) (q (ReplayFast.packedGroup 6 0x1a348394095812a013c025814902ba09dc0b780ff05a24abc16b987d061e0e1c853909303ce07840ed8cc31236249c494891f0bce3fb216bc04f02de0c3c133838685a304bc27e8947173a1c4476b80d5123902560a4815d012909de48e832b129d09767bc892c812b012c027816f01fe151409991450256138427e80c7128e2e743888d4b094a17e4436894d0aea253caaa931b0796025448f41c1ae663a020d9cced1bfa074c71141a782ca35a48a841498096013c91e816f0a12565c0d38149255e03fc2b78c2b1e7e097479896611dfe0b3c49741a7809e48f40ae804b255e24744a7923d018e14240b7805706760cac79f8f3105164edc4978951118a0b44a09415d809e012c0b780ff235e251c888886b24fa138c0ae892f279225420aec1b3131d03e624c872501f215da04ac4e30129052698093a5292a1bf439284bd073d04fe4a8894b0886251207cc5090de61c941ee40cd81aa31149294095aa322542025c095009e05bc1a8928f05fa03fc025965d128e035492986e112990256027816f06a202540668c2102de0d44aed4095923a013c04a804a819b05bc0a4409582de03fc1a8834501ba0252025c16f252203fc1a8920702d60414055804a812b416409582ef03b6099a027c357009e02541aa958b3006041c46b81c127fa03e204ac0cd11ae13bc3ed886f25ae02540e040cd82ba04fc0e088d7019a0d4402785450fb621b43f1904929fe1bacb288906827f235c0e080cd02ba013c2a287db034e21b443787e320924b5c42e810906a215bc4a6895112963164186871b28be4eac4a392fd0dae241c24b855b1282013495e84f926aa4eccadb8791027e0ca2128cf7b1fe6392a0e8d4ff04c60b5a0e0c04f1239069e08483510e565ed480582ef128e006ca1093b50dae542c3c5874d245a11f428292fa82bb253c027815d12a21d6448e933f129905760d3804f123a235c3ed886f25ae13bca848343125e05744a341a791ae1f6c43792d710da497c277804f123a54244a58951129e24bc9a0832b2a560d0c0e883510212253436b89471286613c27d83a882e3635c705416787124d620aec10906a215bc27d872b1e3a0944177413789da2a7a07cc7db10de4b5c2779509160e599c58440cb8fb621b43f1888916c501de003832d1665013e003893f009e01dc13180cb034e235c13194ad125e03e44a640f584ee3caa065c0cb129d01de02780cb00ee03d446b8045129e04dc3c5864f0d720264afb814f9c4637f439e8e2c823742948534077808a013c06580f50236253c09b878b23ce193c04c81c100ed046e9da89b3029e276a07ac15d06a203d408d837b009e032c0228e3b129e0d0455082ff160d03d646b815d0196013c4a7894d008a0cc41a891bb273e525437e80f501321844b2091e706f2251c038957d019e620c48395f719b9057602780cb067a25341a0894e8237013c06589f7068227e2079c0450705032e02780450236032c1aa94fe819703cc277804f0236098c0ae80cb028e03e449740cb819651e20a3c16716cd03ce027811b02ba27ec4ed87230696504c46592b3028e51e438180f282bb013c08d8263034d046e022857102ba0d5408d8163065a014485d902b2c5a315a0aec8d70fb621ac404815d120e254444b892e82bb013c46b81090ae20b9427785450fb621ac436886f24fa17e442e894d120e25443ec93270e360c54a7e8941128e1d144a284f9092e1794629815d02e10b96022953300e20cb4028404f809e252a08dc35505ca32ec74240f98fb613bc38e95a50dae046a03ac0f9125d013e46b804f06aa36c403a87db10da497c2fc87e30a8a253c4a68253065a18fcbd1932728fe5dcc9b889471286574c4a04075809e0d5402287273046032c3d483810e9a174413380752591046e437885d06064e742f2811a809f15c4027411189fa04421d7c07d0a3d0e9e01985ca874311e493d425f843a097a1bac04506e90e7e02291c487330114b254379808a4e221b3c43f08bd04a62a9812886bf01141744259808a09621a4c579231d0d1e0119350868b01149f04341808a33ea19ec04507010ce62568d74866f1c942e74335808a3d42199c04504fd0cc60229534865f008ca2c431f808a4c1a163c045058d0b2602282c8858b0114162430f808a0cda184c04506610c1e0228332860b011498b42f1808a5f5216cc0452bb90b0e01197dc857f01145da42bd808a2eba08dc04502350aee14192648567093451a42af808a340202fc04500bd0ab60df8ddc84c313549f8425fa0ba110212ec7292721010e021950084970114a704247808645ba119c32f213d07761978a04839b467ca4841918506064209bc6d70e12097a07cd581120d013e027894a81eb1bf402285d2809f013c46b80f512a21f6c435927d01f24e3c49740f5826e07345b38545008a4e7ca4a847d0bca18ec49e839301ea094c4a3952f2b7e0bfc4b68617123107368078b66826f1f6c438888f10d649f4022894d0cc64e3c37e939f201e5254a3285e51d6618ec350845d08d211c449a94c1126103e63ed886b24fa1c6c9ff833b0212073402687db10d649f4331943d0eae094c3ed8871111e4ee47a98045128204dc68b86a50c76250c99d80f92d5104de234846f128a250c2ae911b026d07362a2871b2756241a07cc447128d013e4a5894f11ae) (q (ReplayFast.packedGroup 6 0x4ff403180871ede17944a1894b08de4fcc68a9620810f04e497180a113b6021c237929327c900468ee9181002204c2069cbe912a1021e564808713d9033676f82891dc1032e02b84fb00be28bc4ce80a51d0654aa05ac56d06a61ccc6688f2510e64a942f0973f078102a65f48b668083010462f4063929e02a427680952d4621b4435927d22fa04e402b806309fa032c981892f016a24741959341199e4ff44a840b581e2226405a40cb815213b404a96a310de217443687e300c61ce402b85591296032c48e832b2e564d04a5b892f12a2031c1a98324819713f42ac80e301c248142558941038a059a031c94f0152018c0ab809480eb21ac8be80d880c702a446b80952cce032c031966700e9032e054805f012a21e4435927d0ae201140bc9669016b50544a840ab80ea2b5a054c05f0ae2015c07980a9129a4834083912127fa02ac1d18c5f1ede5efcb3c86b3035902ae93c8559224213ec02095b9258902a6079894d00ae017c93c920d020e52649fe865f066e23c409c894b125e537498184b31289029602f899d145e462c51f40a193ea032c5684087a7d61f6a03acbe915a90046008898480c7579456b4057928e138c04a805700ea041c9fe8063019a36c44a6891d125e0cec043409fa2fa589a031c06300ae01d408393fd128e025409c84e30e4e52d448e892f128a15cc4e78465129e531c4a0407580ea015c4a38063012a04e4271911110d621b4437917d24be21744a6809f129e0dd49ed80d2813f011409c86db013e24bc9f291f5067653fc483409fa7fa1d5c19680b480eb018c02b8947012a04e496c833b06a601d202bc94700ae027c4a691431239027e02b8947012a017c2b88951123a02a406a80e90219015e031894701b6011404a813909c61514888886b10da45f42fc894d12a203e44a7834f29c65cbc0508155251a557c4a2809f014a03dc3ae875b0cbe19b41d0913312862504055805681f3497c2a286db065a485a06dc57100be018c06d80f3812a25445f4894e81b708cc06d40dd86764e1c4fd8be913f1036e0bc81dc810f03ec3708cb880c7021c4a3806301b6025409c80dd01e636c419d94f71572450c58340f381ba251c03180db012a0336888886b22fa04e406685732c4d03764a380db00c6021c04a813927b603342b9891c819b033456a40db810e018c083894700be562c9fe833b11e25fcc4974063810e251c04a813900c64f6c6d880d3867601d6a7b892e80c7251c04380d3012a04e4888886b22fa036c437885d09c615144a6894b129e1b6c9a29425018e0e2406e8075125e1c74031873f0bca569a06ec94f065a251c0698087012a444409c886b22fa036c4a6894f0db648e43ab93fc81b742d406cd303125d034e04a804500be15c40bc88d72b8a0e0a064c2a11cd5015e3dc80572e3502ae1c886df094102a64a384e32c062474580892e812b017c4784087928e017c4788951036a252a02fc007009624fa02bc0c901a5013e18380188097015c0258161009d012e02b804b009e017c04a8087128e05bc07f949d06aa0bec0b54087810e24ba04ac05f009e05bc07f805706aa05aca4e98030096151404a8ab915aa2b44b84871d2b0221bc42e82fb026a472c4a34095809e05bc02b835501e5018e0ad894a80bf013c02b97ef1299015e02f80570096013c0b780631e7e025448e82f7125d025604a894d02de3cfcacb86d10e86579c798409582de03fc5298ad31d92565c3a1835f0c8a47ba031c04f0096015c02f809502de03fc28495970da2341cb308eff00c602a4131830f03222ae2054cf230462089c7b3814b1e25017e02b804b009e05bc07f804500be4c047a5826314a63c4c0548f670d5e083c7b240a9847a090c77f96331c79017e2a2804f0096015c0b780ff235e251c271911110da17e402f804510de217405480ab16162da438e952d0602424455240ab809e012c0b780ff235e251c2718057008a1514888886d0bf2017c05480ab023203648488aa281b30c0479f40aba22221b492f8b090eb21b6c0a687708153051c5b2405f808a05bc07f856f247a565c84880dd070e03e43728f7700bd0256497894f123a253409b895080c73cfc79882cf1dfd015e025804f02de03fc0a480d9129604fcc3e8057123a04740318067024e04bc06392af012a251c06d8015028202a40b286850156069c1bb81e118b9069e129904e824f13f44a380d501290476027816f01fe04cc09584fd018e251c04ac1c52836253202bc04f027e05bc07f8105240e025402b812728d50256027813f02de03fc903804b012a03640a481cf020a09e4b02852b30fa252c2a281330256138427e80c7128e03b40048039006e069c4a8825703da047496f85b52ae9047612e811c84af06a42c885990e26079e96f891c834f15c41748eb50dae1e0caad97950bf212e4a0b413f84ce013c483894b02de095c79140d99296013c07f816f034e61f40a481e7009e05bc07f816b034e03640a48045009e03fc0b7987d04ee07840258105027e0e6213bc04f02de0dfc0f3c33b12a20476129894d1282071408e41a7809e05bc04a8267260103664a5804f01fe05bc02289510256036406e8133098e0254331813f02ca069c0e185831ecd02ae33186650156260a0d3c0ff034d04fe02780dd01b205bc07f91af128e027c055813e82bb) (ReplayFast.packedGroup 6 0x36a14ccd6d1d350a167688eb105163ae2116cda1209608546f6406180c20d7a04dcb050c8218fc5894061845a01840208045061e026c13f91810da61e242ad8dad2ded09f6acd8d66845b010409c40618082018404c822d15990186bec808b050a0a9c02082992c6a57a416882b306fa09f401181f503ee022418787850a761334bfc848f00c2309a159c4d709aa0bac15942d1af626002159c041174e134a153c08b004658d4af49663091e01847e2428584fa01041bb830f0f0a1dfc14c82a7050a472414acda1052a3a32142c3770532022cbd88bcb050a0272153c08b186230cc04e429985325ec415382b30446119c6ed42b3a0960a1c82942a7842a31ba14ccc9705250a561448f6a850b30c4bdc8bc884fb0104187827d0ab65f643c4427d9a4a01147d081f484a750441598dab062237ec14a8da2808319645ee878324b20114020827f2d560034aac96f68083010432c8bdd0f061e1c0488eb5008a56bc85182532daa35ba13bd80301b103ee3c18eb48083196492c8045008203ec165827b28ae2f743c1878701b2015c75a8253a1465d8207dc6590082515c07d80d8808319643c08023008203ec58893fd01b103ee0258afe808319645a2801b17ba1e0c011831d1686017c52880fb00822d2c391834d101a0e3416e8f688083008c5a1801b17ba01045a3825305ee3c5a030c4c100c209dc234897084ef01844b7425d80464a9a12bd0351b9909567898eeb04123662121c6bb030108de2b7853a846b0dec09f4233873e0de4c31818e816f0c9c05b4139846a0df409c4231878a34fa116c37d207108ae02b80b683bb07747fc9003041e4202113c42925fd04565958b2707162ca2020c057022a01020f8c063095a015a0d3c24d034e06b20eecff90402086c82141d1b05e07447e5820f1f0d074610382212085073e0038b6c8373001c0dc41c5a1da420c87c869f21e506e602f895882bb057483790770d1e41e20aec15d0d321a4c83e415d82ba41c20d6cd2f0d2e1a7487a41a78d2a1a7c877419f80be02da0c1c19f2d31059e0b38d4f044a390a0b3c221043e357a0b0c1610442087c6c941619afa0894773412d86be04b40b080031a523b9c7a682630305058609691c91876098c753412d86ee319c0f840c9819239d2093c2011ad6127c6e6411184320834748849f1ff502be43d818f28ca002c33b80ae8097018c02b804b025a15c40d6811102f205840b381272bbe3d2a093c33b00ae0c7c3ab812711e1059e031812d00ae15c4025811102f20e0c0b0c31d008a0d7c79f816706760e140b094631dd6102c15081f51ed21e0c0774167b012059c786815b285a3c4a0b3d463032e102c0fa411180c604b402b84ad067213f4088831d0036530c0d381b90709044602b84fd00c604440b392348373076c09b416780ae0ce42568f8f2d56247419392a28223018c02b83390ab6059c0318057067212b40818571025a5ed40e8804d123a0c9c0888069003104467c784ad0ab60c9c84580190e0a56d408881b5a2361e3a0d6c06327b62542096c04b0259064610f820d1f0d04b6096806300ae156c0d6857102f20e1c7a582671f363c4c077820d040e192c6cc8cb51dd505560dd8d7e825b015c03184ad0ab604b40d68155123a015c2ad819102cf0dec128415580ae018c256891d035a0e04126805709fa018c256855b025a040c24b93db0ae2059cb12832702a906b6031804500ae156c374816e834f0cec1bb822d2392065e775980903fe3c4a0c1c1832c4905be00d835f1dd6060c483416b844a42020b3c26f21560a647e041619006075421d415b89be02620abc211200505560288cb3054e61a20a6cda522b23dd2043c2b7010d052e8008f7482934614a8f41478b7245ea0a0d3f71b8504fec6d95eb046d04e67758f650446366209bc1031ae20b9a052c283014904d62ac8100824f15145fb411d8972259421389888233155c38b953f091904362f8832e81e70aec14280f281ff4bdc1cf40f980ae252207bc5eb171103d6300929e81e75a6c75e40f19ba61d4a071ccd9197e127c60f40e180ca59ea06fc2c901820b1206dc02301b50376011838281b7018c4a440d9863a096206bc06316bd034e115890081970d2c5b040b595ce2d72055c1c1016d02a61dc83bd0919028e6a58d43093e33f2050c27d25bd027e0dc8a8b15e217ac56e4075859201d4163409583823d2a043c2b501be12ba03ac2b53185018e4a7809500c604e40208075129a5c24435809f115624ba03ac0630082579403a808726822542043c0632bca02aa03ad5e50151018e03180410272253403a970880c7015c03180d301c213f44398103092e15b439983531e4a4a9407a9201034a602c43382c90e1602d2031c04100c6021c06580a30141032e4f6951315fd021e043804500be15c40bc966881431514c0d408781ba011402f857102f20e0a020c05f0082296c09c804100ae03cc906958b0676041c9fe872700c62d2456a8b0901f64f941e887f1167e4b7412a819516c62a8c23782f3032e4dac4e7404181e6015c906810727fa1c9cac584fb00c6125c02f808714a228fc0658f6f0da2010491d862914ae46ac31e90b321360b3c7f8408780ae03cc906958b0676041c393806302724b8c04394b5008227b406b89ee810f015c079920d020e526432f958b0676))))) (q (q (q (ReplayFast.packedGroup 6 0xd8e1b18201041e31e21b1cc71040a329a1afc5970b3618b41ce434f9b9254747ba434d82e655021a5ccf5041e33ca1a2c007068a4f3c4a64345868612149fc8947021a24fca3d894f0db60cb46c888f0868722a428188d680a7014c00a433da216547219cc02305b6311c38843319d2a405c80d4213842630c4620821b186d084e1988213044231e2198cca7042e31c2197cc5118aa1dbc62743178a6214bc18b8c0519490cae69d8d4b0ede3522194c09902c10c9667c8cef093e33da18ed0bf2186382c7108d3a85f3435c8698d411c42384a168c45908ae131ca87425f861e097cc64800b008a58bc12795710f0621ec0fa82d084bf0c7431d82f9008a58bc12795710b8621ec12f431db192002c1fb82f9008a58bcab8824f064a087418e4325a09e093a18ecdef051235ea18dcbab175a14ea18bccc7198a14ea188cdd7040a38a2183cbd52e4e325217cc2f90f060c3a17cd8c9001607d4022962f1bc50bae0208308859b174418842ad80460ab215cc78926ae156c6d64275860e1bec36b802306c209d427182b884eb001c127831d04ea447a159c6d30ed10ab6091817e85333ad412742798f060c1a13bd2c90a7509c6366870e84d74724001424f86be011417c40118e6615b408197bf0a121ecca5086711fea4a0487080110e3d06fe2d085cd037e17ca0ffc5b930c253a46e441f1803221a483141ad8b7e47020d3c69f218906866588bed043231fa0aec15d034e1a6c0d6418b8b2e0fec1f141698bfa5b02096c5a507920ab2093cdef1af60a5c716407589f61c0c03a82c70592185c04340f998ca03e410081ff186d03e6638820718610336048890c815f30b407c80af0b8657e41418cb52c721c2437e91752ae201bc07d80cd00a2049c1b28d991bae35ec6fe8def06f6083c0898e131c520b3413887df101e0c5c0d981bb23ca3702066c06f015e170cb1c8cb5185a03ec07c95712bf603347058dd71af637f4107811304ce38a44d986b90365033603780af2ae2170cb1c8cb501f230b4afd80fb024e429c8158ec70422044c13380cd2191049e10681451d3d03ee69d8d2d041a33b207cc06f015e170c0c7800b196a03e48b48d1e81f301bc05785c3196a0412057c0af230a049c2df818f006e12c4005960b00de251c8b480d4815f049c2df818f001645a48c28037096203ec1bc80092c1601bc4a380e506f603e49d9812d04ce043435d80af02d105be02d891482d357dc09cc1c91ac608fc709412d824e16fc07d80f90ec208cc025894881f3049c2df9185031e00dc258825d01f1049e037878a822301e44a34105985a372207dc06f0dd501e618d80790432086c70a8e27093e35da072c26b06da08347848e6f093e3c4206acdd501aa25ec25f82031d2e127c810407980f208946f040d58222049c6f040cd8c9e635a064c1f1137101be022801b00c205bcaec91a51c8e50d2030c06f019a01845ee81391d6901be066801b17ba011403786cd01aa4abc06440d580de1b342cd8599019a01841bb801b0046012c06a8e9d03ee40e48f88f6116b9035603786cd0b360334030801b17ba0114064840b03f20baa037c0cd00c2006c5ee804504fe5aac00980c90f0601ba066c061008a06340c5975f01a9018602291a500362f7461e8061006203248c080cc80c3099c02291a528ae018400d8c9f025a327c61e80351c220ddc00d81a1071d018600d8061008a04141bb80e5234a03ec5ee410580c2011400d810517ba008c61e91a504f20394149824f06490416025827681f704140664061803601841bb816900c2006c0228377020a03545ee80fb00c2006c0228377020a40e406acbdd008a46146828f0d2bb25d2c2588e93050a251c10880d51add01865ee804506524614aec818d03165d2cafc8e4709621654006894704fe018403c82b305323e0c14b82031af10ca600d832923ce30ea194c01b2a990c9602f891081cb30f4018944f2992039403e9870820b04146108278863f2f743c5431b92f612fc10e8ec3217a127c86343118c66167213ec27d1d1907aea369793041607aa07bc0f7174a17b45c340f78bd203da09cc7830271071e256831a832f0cec0cb41b1844a3e9c7b881bb1a3906be11081b11a6a06bc69341b1838e06c47f1430da11a4df2180c301044233ac0e38df6860333846cd81bb1b450bfe26184d1026505960b2836284570cb411542ab9f763f2410d8f96816f0a0c05b40c981920aac14f8ee885573cf41558ee0819b0bfcbff80cc85ff39cc73a82871cd503260648e7e85fb441475a40b5808a008c05a4259863a096217dcc732786304212cc05704b10bde7e681c904060bce71695171c3107268228e9f093e40da0c2cc6518fe080c5f640278b62009c0e483c50ff20612175c37d04a90ba60ea8cb485cb5c9432a8627234d0b761bb816105ae0ff211ac37704690b5e16b820708110b5e7de820d1b5d05860b08fbd1b5e08947e5416182c215848644161844205820cbc19704af3bac1038f1282c3087c714413d82c204f2030c0611af2095c24f8dde80c308141088de0808301840228f0d054e000c020425f85ae0b74144825f1d210b766f58dc485af35b4102821105123762168cde305660a2414c4285850a0b44843829721610b4614282a305124262159d04b1bda080c8064041854e01047b242a78036) (ReplayFast.packedGroup 6 0x2646eb809923ce072c1e2819906fa0dec13183c12ba202bc32d818f001204b431582e10d7212f435d81912bb20f3c1ed814f001608cc0258b5d02e650cc1df80831ac209046ad43cf80864fe403181b3153904b62a681a50d72461425e86bb07da576434595050e060adc17383cf025a08f47038e17065a261a096cdd119ca04b46e643cf9b6a36e46dd8ce303a656c21b4c36923f50f1602091e7033202641e2837b1a3d0f161e0948723ce02646eb8e2b0482384a0e5d1e7033202640e583c4879b0e546e582071b4d0f1604c91e704510f062df91e7013208a42df91e7033202640e5c37d0395079e16d80df0182079a0ccc09903310b7612681f105b90ef63d28736877332c4632820718910ede39a866b0bc50ed626184cf196231943a98201040e1ae4309960b18610ec61d791d0872316ecade94cd23a20b8204fc3912e524f4416483ed013d0b6e16482db12390ea628586f487230a0c96f91cf05b50e3eb9286272fd60fe4646438d9f7e383410f90b687135c5447f42499b72383c1248d5a86930f244d8801d31c90ce66a38d39041e34aa198c2d30c460522194c0bf01cd02ce1069031016640b218ac0032d15032e0658b0285af02bca8a4155992a06f462840218042455c16b81551e6608946c3415582aa5f1216bcf3b1df606ec6884021956600840aa8efb037a3d720aac003044a113c0aa8cde80a71344266849b00a507a619680f6832316fc9be40a78132029c0118e4a82e315a424b8553013904660b091c903a1029e02c8739004605c4895811902e60644b6792b110ea62f431680b10132072c04c809112de23d416b80a71c9d06460b8809900b2008c9c996b102e20264011811b029e479c0c8411982e2026402c865900460e0c9d6811903d2131c18a845b2ff251942dd8656862b45ac11a41e98cb2521c2dd82c321e105c601183288253008c2ab8f9080b30164011838700b6026409481711ec21ae409e417182520164011838702e21ae47b0417180b2008c1c3812900b60264a4282630e723d84a5785b91fba6362094c05900460e1c02d809904c6521496d873902e202bc09481e931b105c602c802300b6026496d873902e207a40b042f982360e8c112820d2079091e4b5864312c1090e04c818083d30b84b3b417180b6008c38b8099071a090c68f41398c5a16fc32d40cd8aae1314a2940598e720164066802300b602648f38d1e81a702645eb867531ad0336011805b0132372406695e90d8103360ba805b0132008c6d283491d5e251c2dc8dc9019a15f40fb81172d1201e47e381f4819b57a4361405980b602640ba87390046098c06686bd0d724fe40f480d307121e2c0b88059295e4bc409c85b9031e3f7401b84bf0422147209cc739295e008c0c081f91f8e091c19c891c81a7033435c805b0132008c0b08175019a1af40f486b90d660dec131805b013205cc011834917ea58ec2dc924716aa063c01b9433185a584c09c82e72c4a0adc46b831501a60834198413997e2584a069cdf71bf2355c6f98ce7088a37d2066c263019a30b4066839100b602640ba87390046034c0b0862d22d2196c7e38c9904962472069c05b0132008c06993f88253170c09496891fb903361c8837b04c6016c04c817302ea1ce401181390236016403880cd0b860f6c094870d16aa3ca4170860b2c265594ad881a324ea1b6209cc39106f6098c02d809902e605d439c838f230a3abc4a382f907460b84aec85bf2cee0de40c782b5286604e21d1cdd7073b083c71442f98132089410698d72086461435d86af097a16fc1f695d105f2407418a9624871f016c04c8023071d0e46131805b013205d401193af015e0e34066838f8322072e16b8dd6819b01c404c81cb019a382a1c6c55700463e6a1c4c26300b6026401186b90712155c057878f2fb206021c4c6bd27f2098c39c80590c3d05c608d86b92191016602d873900464c3c02c855305c21ae4b3b811a80b3121c02d8099004605c402c90c882e337246d286c30d8a18cc30a86071fb9016602d80990046098c02c8df10422088c8098c2d1f49016602d809902ea008c0b8826306f6121c0f4930f0aa614f4294805b013205cc0ba8023062a0164b0996252e1e1eac9fe80b1180e091202cc31500b21a1c359800b1fa2453485240598d7e17642f2805914562adc26d40598c86016455643858cb20264c6b84a31c09027604597d9013906be0d7865c86ef093c848416782ce1862180c3771ef509c685d8271041e081c7df42719efa0884817415382a628ba0d8c5bb085a09c20b5d06302d637a20d7c301035e06c212bc2571e950dfe35e86b71b490dde0ee95af1a3d0dd67f98da4822f165c08b434d9ef653a468f41178b36045a1a2c6630d0a43720c5c59303150a46141908a81ef03dc148412d803a04b20a4c1bd07e505060a4814080f700cc03d43438d9a167208bd285021b4ecc3c740d38d760582041c97f014e23f202dc0070686043c2aa93cf090a0434011808312b6264c98781e9069a0cb447e84db022e0cec02d94ff1229020e0698345068612140f4832d01050d16086894e81a70d149e7837501a626521bac345021a265a069c375000e0d0c1a2848512be24640f4834d065a0c540694375800e0d0c1a284850046257c0f4834d04c61b6c7ed890082d305a4344436d98ca)) (q (ReplayFast.packedGroup 6 0x2ff47cf836c837b5e1c0234185892e31941b68bc5077d042e6368c8f092e086c0c28bc51929011e023824d000a00ec24b94910936133c2619185037a0db40a281550436323c6418bd7084a01fc65180150d3a042c070861503b22c141678c4e837b00149fb82c7230a011c126803b092e524424d84cd09862f1421183bf18ca2efc30183f100d2039a0c2cc8f04322f520aac005230a093401d84972922171424c849b099e130c64a8c8906da05145f2842500fe005408580e10c2a07641668c51003e2fba023c0050a62125c26684cf09a21494261818527ee46148eb81bd039a0abc0ea8791192a322402382ed02aa31420dec005030a46140d593f705060f0c24b8c7d18da31a463c86c7178a0efc6328bbf0b92180c63b873d0b4617d48d886e6830b327429885250c761e4400285c5099e13449fb918523ae0444157886903aa5fec17680d3044a32c2069cbeb17a62f8c0698bcc82ab0b3c5904111800a461431d803b092e52442e284990936133c261836d028a2f44212807f18ea005408580e10c2a076416698b11eb231ea069c2cf0e7a2c8204dc4cf09861d446508caf191e32945eb8c4f081a1cf40de8aaa800b044400282b50582133426180d3055e0fbc25e80d309861334088800505820ad415783ef03c2133c3a88045030a026c0aa8225042232846578c8f194a3194206873d230e2aac0de8c4e82ab044400282c1056a034c15782d7008a329c0aa8307230e3192157c5b9055d05560888005192a0ad46448c51059e133c26882ed0582133426183ef0ea2011c66281e102aa2a4204dc111000a0b042988525008a1e4406982d7056a061426784d117d62f5c5e98bd517be2f94183876f18ca461c1768bcd059e026c58993d5080e2c845f0873d0d7a2f8a069c2d7000a044402280d3032208f60a28bd7045f2f9410d8bd081a7133c2618111000a034c26683e907de011416b83bf18ca00dc0c2849b03120eec0eb87b5045e05141dc8bbe828b051461a8c70828b08641128c7881a7044402282d7077e31940c284cd098658ec1f58361078900160888045030a133426784d1098605142e182b7000a08f41f7914701a60bec7cf8cb506da31b40ec8617025a2edc17689f708e627a2069c0d30986133411e83eb07de00140888045030a0d8c5e883bf044a31941b08c7886c7130c266823d07d60fbc35e81e304cd0c1e107820d17c9034e08884d1047a451c022818501a508f60a28005060e12f42e18185099a133c26196392c76075c1f48c4d0a1e31ec2f18bbf047a3192183c005028a170c088804510d231c463c836d044a0bec5e84005822201141268307000a31941ea83632e46582c10081d718010f560888045000a319412683be800b0c1c0888005049a05142e18185099a133c26182fb079e086c5f28bbf2c7658e41f481d70773143c2f14307822200141268185099a130c1f783eb060e0bec1e7836104362f921b0c6b71f010c1e0888307008a32c20a2c2d702890c1e1008c6485f706147284145828a0a7624b8946828b130c266814507de16e41f58111030a0c1c17d86bd07720a740c28111098613340a283ef0b720fac18382fb0d7a01141b08566877301142b38beb06c302e4abc820d18c90c1e12683b9000a2faa0a2c111060e12f40c2812d008a125c0a283b906c10f3e02284ea87730bec002829c860f044402280b885d72f5c3b78bea8173125c0a289470ace02e4112829d978e127c5ef4111892e0b5c1dc97f1053a00b4ab795590552093c08842a9860e0f541e78bc705462faa14ec4c3099a0fbc0c282eb098613341f785b92fe20ee416b81850932125c92383bf0c2a185c63287131f02044214dc29d183a0a6c64d429d853a0aa46094145983a2fac0a28cae85d7491c30a82ea87ab0c1c60d82a319a50f3e31d821d060e30441518c7c87832f1c5f5829717a50ee624b849b2eae133426183b930c20fba1dcc2d90932126c13f80f312390b5e04c8185892e126c26684c305ae061401995af2c5e4694a7485b907de0eecaee8069002a03ac03f8c65128e02e410282fa830b0b5c1dc84830a5e12642668525098610e4aac95d9005a0fbcc30860f0c92061216bc3b90902120c29784cd0a4a130c02283c108720b5c1f784bd077e169a16bc045079e078c13682d703320f4e63283d1841a2fb21e7c5bf077e31945df862d0c063f721e0c045077210a41e0915703c6113c1b643cdb056329c638867519561a444fa43c1877210a401983cd008a126c26684c307de0f3c1b6807f078200521e7c0450a62133c29284c32d7a1e443a98cb1092e335464e8ccd19b2038c39e876f17410f3602283b90906125c24d84cd098600dc07383cd079e10a41b68f9f07de01a413343cf879a319415a9571008a14bc2668525098610e41df85bf097a0abc1f743cd893600dc24b80e70a5e133429284c3089e10e40c88bbf00d2180c1f743c599aa32c410d8c7e87830eecb22422f97a22f341178bc2877f0efc5eb820117a10efe106820318e10616a8a81848773133426183eb2c760fa2170c1e30ea5090612091ed07710906127830505e25bda10fc2411efa087c1e64241872a08341e641cb9d32083475f412dabee04b20ccc051097a4e4a096d1e7033202641e083c5025a1abc313865b0036347a096c199054e02648f38d1f23ce) (q (ReplayFast.packedGroup 6 0x8c027837b0132058cafb94ce809f161429487a70132011e01195e9025a636200cc12b062a0e14c6b83a28023008c28087270022006402382df04ce4c2c17090b90ef60b941bd818129020262023c01104d2006201dd32b0ea5006600c8356805f02a42f140258826235a00fc02308a1006600887270a020b7c00c93cb05c90066280930b28f6587c39380230ada052c6e4836d069e170c1d38099075e02043a986010aaa09da008c05b00461504ac58011025a4c2c04c8dc906f65f3a008c35d0a82247400f805b0e4e140401180192eca251c008932311ae03a406880651d8100462a0958b003e0d64008891d0046235c286817701d2171c4a3401f8a82577a00cc7272501005600c8015049e1e54497801f11ae0d5c12c806300be071c47895451299007e00c892f002a093c0878513014900661ab804b002b1e5406c400584e62f7c5f2840717c1000614e8001002a0064182802e8003005425e80190b7e007c019960b1f3e0ba4012803b04c6532426184cf0ea604b411384032c1606acc1585bf092e00148c6852f099a115402381ad0d0a600c0bc8c25181a2ecc6118c2902260002023c499092e133426785e3094e1c3407140258b7e001429784cd085201ec35d8025302500ee00f8047002a16fc1748f9f007609a424c8497099a133c35783b50bc64a14386403b803200be24b8005231a038a00fc0151962479c1e94019802a12f424b849b006e006400f84cf09a25abc15a819103aa0bb40f181ab214612f424b8005231a14cc2988499099a5f2c04c810f080600bc2f184a7007601dc1bd8e6d2c0a1e9c0648cb6807732845de8ca5189e00fc1a4402faae2428c29885250c4e1abc3c691b6803f0bfc0734019802a064400c90a318ca0f44658401983aa078c26684cf003e2efa00ac4970936005400c8015092e00148c6802f056e038a017c497000a46340178525007614c400a878f1dd900ee2b3829b123900be00a80451811006601b82b501d9005666a8019002a07548c38c65005e093c9108d0504220f0200ac4970936005401b803b008a03b201dc055002a133c26882ed0a5e149424b8005231a006421c85330a6200ec02780532ae20b3c3c88091044a32846578bbd081a0a2c5868b13157a0f2415783168123125c002918d17be0bac589838b161d015600a84cf09a20bb42978525092e00148c68019087214c426182d903c25acc3c8963b00a60c3404d8155044a1dbc06940158032015416c81e1002a170cb1c4065800e045202ac0190a5e149424b8005231a10e4c1584cf09a20bb424b8005231a0194022824f30c201546488bd51776304c649840d079203444ff405580aa0bd405c809117a502e614482cf181d024624b8005231a32145dc8c87081a0f244ff4055892e00148c68091017203441448055190902e624b8005231a305c60c8bb1081a0f245864091892e00148c68bdf178e034402a4065b056133c26882ed0a6614c429785250076013c02982cf00ca19d41128bc702260c6a032c497000a46344ef805501222f7a029cbd5044a323a027cc83044a2f4a01dcc4f044a2f3200cc01905e233540238c65041e32c200cc04718ca3e7c24b8005231a013cc158019197a325460d8cc517820f2408989ea803300ec1078018809f5af416395dc808f00cc8c3807f03f658d42c9886900a500ee01182d904d660ac1be817e80333e7c24b8005231a133c2688c8f0ace32846418ca50b865af4174982b177a19d41768c4f07920b3c4ee4015892e00148c680b8800b00148c28005092e524426684c3002a00640f181e107e2120c134402f860e329c1088bd68033001402783c506c2001200ac111008e1dac24b80052922126426684cf27ee011400c8185002a0beca8a8647003f57a42f14015800a4fdc02281450032061408584d12dc2011c01d84972922171424c849b098608bc212807f002a0384032802f0c2a0b345cf83cd0ede31e460d8bc1003e044c4fa4019800a4fdc02280470ed6125ca4885c50932133426784c3039a21a40f182632ff644bc0ca80190e1a06820a2c00527ee011402384972922171426684c32ae20ad40a281cd055e21a413197fb225e00640d0c1550ede33520aacbeb044a334a0a2c00527ee0114088803b093606140a281ef00ca005403f81a0828b00149fb80450216133c2688111056a0bb4ab880470c2a0bec5cf832f028a18fc3b786a31609051600293f7008a055463c4111808e125c0029491099a130c0ea81d903ae5fec1f8842327ee011411781452ae20bac5f24047800a011c027c04527ed011e023804f005f001424b802f0b8a12649fb9571230a0bec15b861503c6061416683cd037a044463c41bd84360552027c04f099a130c1f88005092e52442e2852510d20614227835f03ed013e0238497000a171424c84cf0986013c3a9870c809f125c0029491084614c49a740478a62149402381bd05ae0d8c3c88005092e52442e284cd099e134426193f7230a0ad40e08c6506da21a40ea97fb07e20bbc183848309020b7402741c1800a46149fb8497292217142978525089e10dc2418481038208be0a2822f079d070622784cf09a20754177826905ba0dec0e04363892e001426684c3039a0d868f3818485af0b5c17dc4cd092e130c00281cd230a06143018bbe85af00145fe844f000a) (ReplayFast.packedGroup 6 0x4324022824d04be43fc12782032086064c2ca97e121360a2c85940d39e5e09341888e290436382c022824f04be38b406981930b2a5f846f7828b1bf9034e12780372df6049a068c295042a085c6fb82870459032606482a305124132064ceab05163a8205ac0570169011e7e180c90446011a00fc3c90b9a007c2fa40c99b5238741058dce817305744a540ad8a1203d2054d1cd1f59029ead187130cae558a050c21f0729026e9d981b480d7242c235891080934614b1d802d00e201ac24384ff009102360fd81d0810f00cca8e94c9301d01ee0f380a11239019685982251bf90156316939280a70e3402982250442369a029c6091f5d000e00182b0809f426c14b8ed2802b00544af40479efe08446d440439002218c3fe8827079226c432081be803f0f2444287c90dfd00662148e4a80230044011804709921cb43988733003204b411392ff0846479c00f93930b7615548cb95711d5e446c021870e803f006402384c9025a57fc398805b2fbe479c2aa858525fe108c73682270e661cb4267947b004615b416190eb128e007c2df80bb2ba20dec06a8fc72fe9007eab5839f052224ac196815304dd006600c804709921ccc39884d9099e1374a3d8011004615b400f8099006a0ebc736805b0aaa44bc97f81a9067e447420e88490d9e0e042e181ed04cd007e00880470e5a0064027801f09921ccc39884dd28f6008c6e481810b86465cab892c910d204c402992db0aa605041bd94ff03aa1eaca39807a809f008c09491c902e2014a00cc019008e1ccc39684d9099e1324a3d8011004615b41cf82910296054c027808b2c6a02748e495e908b615540b380a70105013e011818104e202641bd90e88033011c26480190aaa161426780230ada0274027837b0f423724885834e809f00642aa856d008e133c04e947b099257fc02d87310022008c1c0861b04ce0194a0083af05f2253200cc04701320b0c3968011004600640ba8055070237240fa8f0d02e20b8c0274055858600640ba80470992026439987310e5a1364008802306f6058c04693f90b02524429487ab00aa016430d82f880ab008c04c961328f60044c698087013653fc0f1818907d2015204dd47b0022008c133970f0d6602c404183e91abe01c40b7834a811b0b0c00c8175013251ec008857d011a099c02c970f261e634c058808300e205bc66d408d85860064011809906f6058c00881e305f2634ca67408782a645fc19089f701d2162c6b74065aba21eac0c481068033011c26480990e661cb426c947b0022008c96d8387070616142c49491077a149c032826303c607841f7948f091a116ca199635015a039c00c40658132008c61698d880a75a2438681f70b860602023c023008e164c0fb947b0022019404d83471b621ea4083809f0b8616e42e28189011a026417c98d3010e5c3c058808300a5021e04d80470b2607dc03287a9010e041c04f818904cd0236011805b225e16b419f80a502de02340f4811a814b0cac07b8338813f008c0e840198046006204dc047010e0dec032859303ee03ba046c11b0136083c81f408780ca008c023859303ee1654008856d07020e1c7ba8dc906da0d4c0ba85c32a3a171461e828101320b0c875804f0aaa041c8854065a3ce011c2dd812d2dfe44bc02d8e6d0b6616fc2de80110046019468f8e03006a30f421482d5013d019602385bf0b7604b4b7f85550ca239b4a3d801100ca04b42b68c3d083e09041d797290a76092c0834065825a155402d80470ca216fc2c9859100ca0dec3d6868308ee0e3a032c023027d011e023805b013251ecb8780b100220164041805b025a008cc6980539abe35641078fb71aa5011e01180470aae59c4984812d23ce0cec029824d06f61c5c2148d99301208347894053808e155c00880232ce204b48978fa927de479c9ed95fb0ebe51ec2b6805300ca547468f4065ab0603e41d84053801e1444a0181ef015e03e4c328d1e808f008c2b68053008e0e041c3835302ea052c03295e90f4637241b6834f0132155488540658022008c3d385f70a521d940838dc9069e026461e82810152013e7e38042808f014c0238555009e021c3d6806506f60ba47cf858d0b09021e0278869008e44bc2aa8e6d1f6e014ca3d80110046051c04687650f464b2404394dd0bba53a4a39951d014a02a627b93f9084a547a052d18d0e1a251c7e380a501060c9412289f7015238c40898e5c815327dc1079776814b046c04d820f0391026ebc18091a1fe1cf487b408d808e013c00085551f6e014c011856d0f520dec19e98d8810f0044023912f009e014c03285551cda3edca3d80230a6a14e43d192c90d6216b42c780dd0bb61774990918d27ee15fc8af808d010e474c03dd4cf129a235c011807b129e008c31f832d219101ee58283030ca608940ef4065a25e1eb43d3837b0b5a4b6c8c6404f9f6e014c011804f0301014e32a91c10ece1e9a027c047225e15547368fb70046013c1bd858708520742027c7a90f5a1d949648bff0bba099c19f81ec808f3edc011812d04863edc04c804f09ee004402387a72eea1d9438681070466078c0ea858c808f008c008804f09fe051c096805305f251ecc69804706f615fc3d4876500ab5374a39917301063572029c869009e13dc096801100463ca4ab892c90f520dec00c404f825a)))) (q (q (ReplayFast.packedGroup 6 0x26a02ac0190642001c011804700aa01a600c832100d2011e00c8175187a02a404c401982ea05cc00380110046251c074801927ee064c0c694e91e1a02e44a5834d30c250cc05e8047011a02b487280a1288a04b405f90fa811b00640ba80e91e1a001c011834d031a02f41bd819329d2004405c894b001a4fdc0b980a706d63e2c219827f01e611dc496808d068902f600880070032064c0b9818d02ea03a47868023069a50cc0ea837b30c253a405c894b001a4fdc0628557014e1b743be80bd098e140421d915b22ea1a14079892d02a655a2062c7110a0203c2061c0230aae27c205ec25d000e00640c694e90172029c01193f70aae1b743248193001a002c0b9856925fe106c05e80d92c1902f607a9230814f155c0038023025a1e2c02980a70a0203d205cc02300b6098c0968dc8815b0044003818d29d2251c01191c11b9207fc77286850e2a1aac02382f9017202b2050c22b02f5015602a8654811b054c39a97788033008c00c817501d20b6a00cc17300320264050808d0efa188420f83af0199023600c80a101321554011878f0ec60232050c0990aaa30f40b980070ad21c5438894470d9650a407e910b028500660118019225e026e096816080a7008c2ab810c8033008c00c812d030204a473381f680330064ad1802303ee4e4a00cc05b0aaa00641bd817501d205cc0038011004614047ff809b25f602f4300868501860a34173805323ce054c050405397e2014a061c0070d9a0d0cbdb911b0ec60fec0948638817b016c1338018813703c43a984bb0e52026a00cc0231c960064011906480330064011814d1b4a3dd400580990aaa0dd473381f88033008c00c8da502161e2c04c8555017a50a45ce40bd8046369404c8555029a00340058f75042605cc2b48f55017a18d4b0640bd80464f1a00cc023025a0064096912f0aaa008c7bd812d23da05448b440938c5a1952003c0070642024c05e817501d102f60038321012600dc011828f070e02f4aee80e90a0604ca05fc099128e1e2c05f86e1017102fe04c894715c202b436d83711c51024e00880bf1296024c01180070b8616fc3c585b927ee0c842c985910186031404c40c3800e0c844a38011017e252c04980230b8616fc3c585b927ee164c2c880c3018b4eec33f8b9d21f5030e3c580c31252053c08d832d06e1030e05c86e105f247fc87d40bf8126008c003832100b6247402c80bf02ea251c04c98d301d25f0a05fc91d21225d2c8d289470173634cbe14093800e170c2dc874c800f024c23e80930b7604b4b7f85910b2a001c3288e6d01d2008c64c89470022164c340859f125624a436d8ed706d24402056c22b15ed024e2c98023011a01a6011816080cf013c0b5404783c61d3201ec005008a0ecc187403b8b2a166430e40078c8e04b2002c00500de030c13a80068057004c7d0889d2995005629593ec800f00147fa8509008a093c9d1874d24521c940038ccb05f9001e127804502624cac13d8d24800b14241278005000e1d34914813103ca5bda003c309000a001c1be98730079001e0028509049e011412f830f0f061dfc00d8015252a04ac97580d109ae019cc328092800b001c002830e800f00ec12780451fea4e8c3a6872503c60bf2002c04500461bec3c287830df238fc06980050a6e02fc062889d01da10e401b802b1a06011ca5495e3008201a4bb6800680d31e143c180050a6e1bec0698045017e227421c8e3f01da00dc01580472952340c011811c800f142406a948b02be1edc0034047815a1cac3a48c38800b1e1437d877f01a61e0c0568045246200141fd8439181600e4c2b8adb244d001601d87850df61dfc0698783015a48c436b80c700461efc681804703c6184c02080690ad60ffc29d976d000a073c5a0811d280901a6681802309120d9c6df40479a061e1437d85090efe034c37c8783015a011491880230ea6133c26a82610a7618dc1ff806909120d9c883804680d3008c245403b80760c3c3938069291e006c0034069861e00ec39280450e564414056824f00d2019c05c874d03ca3ad205cc4d5099e011401187490df61e14918878301da02fc8a5818b0d82124c05c403b861e615c284874f181652a4056804527ea1e1491887830efe3e8401d95d705e200c41b980bf0246449c00d96190316440a091d59302464ce41fd8f95086100ee284874f0efe1e0c056804524621e14c2b8c0b27ea52a4011813f00ce00ecbb6979515b603b45668041023a02fc0608637046e035209fd8570a121d3c60593f5027e006c184413f808a38fc9ee825f232504d626a84cf008a03c496a93b3080104be32484bb0dfa4f12093c1271a8a433c1e490d4824f049c69e83cb21a1049e1e38230822b04546a881fd044a355208acdbd1c49044602589f2821f141c65a40cba9224f048c6406380c6032a085d6a70556088410b90608207102c09a8fa081930324142401f8b4a007a080ce1d1c361a3470f40f980020cf2064c0c9040a3a4a07bc59b03ed038e02284630202473a070c01d079200fc3fd87d281bb193c096406f80de0c3a06cc4972f1d030e01181b8802b04bc08180c2800f001c00a40c981923e22068c0d105250356127802302fa270a069c0451f42513a027cf2f01a6093410e821904064324821824f04be43fc06a80372df6013a06ac21d0432) (ReplayFast.packedGroup 6 0x741e4803f2ae2017476987c506de038484d82cb232d022670c8e291c4633b46e085ab0792007401f85cd31c1010e04482251c32388c6768dc1007e010c6cc814906f6384a044cd490046044cab88ed2803f04b420191e7000a03ec6eb9037203a3f5403d89b1007e007c412834923420c0c3e9407f9c32083481b407ba07e08347114077a0ea080481d407586ae016403a805b00ee0d5c04c812d000e01ec09d800f0e061c041d2894700fe0cb4189407f800a04b4037824709ca01fc039897680ff0014096801100de1b5c003864312f205840db82c1019e02540ba88d680f7001404c89751326634cc24407780b20d5a03ac007308e2532037c005219101ae09c805b2a2901a60028c49040e32c2031c0051f8a430c103903a80c300147bd402580aa0264897802480ab39b404c403b800a5e1201cc00503b900b6002878a801f003c3a64021800a0742007c005001e184c8ab802124120cdc395839f00f500860028613001e455c16d8031004200b400281e705b601ec69180ea805b0014162802d27461c94333402d800a079cb9482da8043001416d81e71fea5ca2007c0050c2218143098055001e1caca93802d1b4a06045ec82db2a1648243a784c3013a008421a855e804300e4c0e400f80aa003c01d983500420d6a02ac0050c0a184c016837e8043001401d86110c0a184c01086c310d206040f3980d22aa454c1bc86d500f500ee00286050c261acc6e48da50c663f72010c00f0c2217ec30286130d860dec0d1940900aa00ec0028021035d01560028435230a04f201dc005007646149cd82da807724340358d8e801f001430885fb0c0a184c007803b07021af40d180452c76063c9239185006e01d421a805510fe243202ac045230a00dc002843510fe0c745a08833014606ec6e082251fe1003e00286050c2600b46d281810616613400781f4805b063c01b802c807700ec022c00502c100ee01d86050c26063c00581f48077001401d81808083011c01ed043044a375a01dc0051b92078c132402d8b7200b40c792470012002c01e803b0682619c0fa96290082001403b8f98808300140c7800b03ea0d0402085012bda0dec18580632c2500ee002803d005a491c16385b9031e002cb1d804525f6379401d85970e520e5c0fc80552a4e4e8c185837b062a044202ac02d04da00f2023c20d0739011601692470b721414020d22d0e9e1c94119403d800a0414016c00503c6372407b80050b72078c6e482cd03b200146e49635022900a67e893748047352487190f71c523fc4048801e800b001415383088037074c87b401388060d22002c013000a093c022830f01de09543c196af1e7e3da41518e80800b0c241538099003600b402280052c5e4fdca8e81030255001604c8c3d00360014016824f008a00f4a2795d7010201f427e8559298604cc26b96731d6a00a4030401b808a30f48e6803d008a008c61e91cd01320df400d80412c5e56bc0ad8055016a01a2020c24f008a0104b7b8779085e06c201ec013049e011407795af28c5008e0098045004605fc01e80472b5e03ba023d463049d00f6022840b289d00b6184803d0026011412780471bfa00b46d782a1053e0a1c7168d7b23064042016c02d008f004c1278045008e58bc16c95af29d24fdc2ca951d187a0264081827f019101a6009904521fe08148424047808e0186009804106fa03ba023c12d085e10b4023824f2dee038c75a40478f06036a020c0131b06010476e403d807a004c04781eb049e018413c80472dee08241568eea80c3023c01e8013045207ac03081db049e011411a837d01b61e0cb7b8eb5255e030409b972c80c3099403080da808f004c7c3824f208a0a8480e403d811e00b616c802d008a556401e40418026360c617909c807b004c015c04f2102055c6f44029808a1e0c1828390802b00a487c90f70d2241ea009d1e7002a022caf496350612004c0fb81f523925f64044802b04c601ba015c37d00820cd4a688437098a596420c85970b2601141cd83df2b4604d43a94013805607dc0fa859b00260cca015c0451e1a0a6200ac30923ce00548e4802b04be00141278045061e00f404b96d504f900568e4802b000a0114127808b061e01bc04b8523002a51e43a680e90082183430082a907c500ae1878045008e157403491c903ea004c015918118961e22015c24f008a094c01580d080d3022c9fb858f087201fcb27404780d20c3c02281f727c65f6478695a3008d01a61878099049e011424b855b27c63c345e5809c80ab0114c78874c808f093c69280450572094a014d0fd21021a3434d908280333b4c76a868d1d9d001e0118019005252040038099025a04f2003c0190052520409692430a024b6c00380231e1a07fc078402980320154014804725b657ec07480110ae202aa014c02900d20c7a02ac01925b600a4008822b15a900a61938007004600a48838193001a0aea014c055004600a403491e7272500a60118019011a04b42aa8587084639b496d8028811b008c00c813d00ab006400394e9008e015404f406980324b6c00387110e261664029405583f6006496d804700fe030c388800729d2008c2cd908a808f04b421485550b0d00660ba80190aa613dc046805528a601a409684230956102c0238321004645a49c9408d80320c84011805b008e)) (q (ReplayFast.packedGroup 6 0xcc00b8569000e062401d81752992547404c808100fa009c2aa912f00b63f1c4a3833f0756252c0028429044e011c261803f11ae28444198113014500160018001089e00e2000c023000e0624016801906f6000c2b48263000200cca64951d013201f42aa858501f2132c043801e8007008c00c801506f6000c016826325b6078c0f080cb000215a42aa809d000e061c0208189017639b4126833b30120ca40094003803200541bd92db0196098c4a581e103c604b4001804103e60074037804b0d1a017a001c01504c6078c00c801706f64b6c152812d0196078400181f3003a001404789608007006400a837b025a000a016c007031200641bd81d504c6078c00b8557275a1c5ca9f84c9099600d40968053005a019c017887b23c6060c0b2403580ca11dc0304015802e008c00a91e700d1005e0088022802b00ac04580350ad2027401d857d02e601d44a58669002a076404d8085002d010e0278de8807f14ec3be80ba804f3e8c7574019804615a40038057009a06240c3800103c6078413181d51296006401f96352bd2479c0b8809d004e04a42aa857d06e25244168810107da45ca01fc0190046015c0b9803f0162498c021812d0081010e2aa95ff08ee0fe427b94a4807f006402080230022015c0b9812d008e167c01f805d00860cb44a7405d87120cb403b403f8046167c02b817302ea001cc3d939f00ca251c1db805d2ae201cc124803f012d01ce011801117e10176011805702e600445f882491cca020c0598088808f06b43428ee502b2446a00cc04d0002008c02b817302ea00440038569299230f41d780990aaa03e400f987b2766039c00c8429044e017403040198046015c003987b128e44bc008894b02ea22c43428019007f033c46b401f80461554008894b0ad202ec013819d0c5e167c1c48b951cd1004e0ea81ab003e07cc1068047011a01fc03d8dc11bfa35ec096803f0226004a002c00500e5026e0028114812f00140e54095800a0292048c00501c9023e002846c80f3001403c408d800a03ea044c005023501de002824480d3001468f4067800a070a031c0052c25017e00290ca80af00141c14051800a382a025c0052189010e0028e62807700141c34035800a08f2013c32d0075008e0028023004e07748e48066804f008c013804b006a015c00280270046012c02080331ee6010c04c4035800a010401994c900a2398c81581e1006a043c12d4041800a01047cc404b800a009c8e48f0d057a07cc000824d004630b404e81870312098c0f081e303e2007419683ad01ad009e00281190047479c0028027064e32c46598051050604b4180819926ea12f4217802300fa442c8cd81072d220acc96f40278096017c8f38057000a04b42018051196632c40cc9375097a10b4214842f00fa3ef485f80632336429c01390c50d724ae202fd1e7000a012c68f8f7b2c1600cca64805700a240ac8318e6303ae0014100880680af0cb406b404b800a04b42ae804b04a2015c7b988a70601015e002804b025a157412880af0ca2192406e91e71a3e10a420f805f00ae252a02fc0051a3e01a42ae825100ca0e04057838700ee080463f808900be07144a5405f815e17740f795fd00be017434240898b32183c2ea85d108a62cda02bc00500a207c486181e5034d012e025808900ae02ba025c089000a04b402195af2d5e012c04a837b1b61015e002812d0ca203741c9812f00ad0226096806da3ce00c2021c0050aba3e6c0214069800a010c01880af030e0624141855d18ca01a4bb3864f24f64ea48dd83770742045ca0c80650a5a17f436085c10bb605a409083a900d90196002855d2766019437b878c80d3010cbbd894a80cb00149d9911b269d017e00280af031215742b6875f2ce20d543c686490dee4c4c2ce87a7247617742ed81ef024205e2026c0050701010e01880af049a098c0f081d503c6010c1bd805f206602bc0d583650506407481f8fd51a5a1734169803f009a066a02fc005015e06240f88187041a083c02f823f04723924a648dc080bf436c7098429085a0fb40938940809b1ffc19888132eee0c64160873d2089010e0028031015e0934131818903e207540c38eff1e26083411d8d99299238f2018c00504ae00149c980050046008415f855d006230f41cc80ff0efa010caf9403180be008432780231ea6013401882bf00860ec2026c00506a24ed408484a7009a099a018c0231ea6017c0108065085a194415f855d0a6214e43be80df05923e2c01880692e524ad426594c902f20d440b64069800a1cd408f812524023dec1bd82ee80cb107c2ae95fb30f605cc1138c3d075e1314b94877d059101863428d3680bf001402f82691ef5017e002864f03a101761fc912480470014030802303a2193c1344023800a008402e8023272610b403293f50097001c56b8acf15a6012c02f84ed1572580c5174065800e015a02ec00527260084011855d016e0c9c0cf804b196632c4ace85650761015e02b8ace808701a46324023804636c4030837b032d008e0118060807b00149c94023800a5d9c134401d803e006c8c3803c8037019400e81b3044a006c6a4401d808602241128d4921c643dc7f88023003a0f2401f95f92d66017415b8ed30f8a0dbc84d401f8356078c0ea801f00ca010c04482251a92438c87b8ff10046) (q (ReplayFast.packedGroup 4 0x8c0038e6d00b6002c002862d0646024c0fc82c92dfe3f1a005c12d000201b2004c023025a00048f68031085210bc0038e6d28524fe41258c3d2e510016000803c80070114000c005000200440019185015e0e9c00580231d5e05cc02d8501025a341c015800f06f6170c7768063031e00240d282e700e5002e01180130022000405785bf031e00340059725236e04b4001856902e614042aa912f1d46133c0a1919a8027004400083a7008100460018001230a02bc008802302ea004cb058cb522ae113ca8e80990052170c04085550862120401280948027008c00091851d5e251c00880af002600548c2802b032245c417b40138006008c0ba8001230a3abc00880af00d6099c4a39185002e01e401b8fc7031e164c0094017815e170cb44818f0016004a00ac00104ce00460118003000246140038eaf02ea016c02c894731a6012409680990022010c179804100a20ad48c382af0035004602d812d00b205cc8c28eaf0022001c05785c3056e1c34b44818f0016004c1bd81f90c16559c031401383f200aa001c005000600048c280af2bda064401195ed025a3abc02d9481128e45c40484005800230b2001c001196a164c0fd800300aa008a001c001196a170c8ab83a72c1602bc0118025013244bc02d80710129000601180010006) (ReplayFast.packedGroup 0 0x357000a000401091c900060016000812d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33905 : (runProg 6 (evenMask 217) (s33905,get4 s33905 0) p33905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h29 h64 h72 h78 h87 h92 h93 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4005 u8 8) u29 29) u72 72) u93 93)
  have u81 := (R (R (R (R Z4006 u8 8) u29 29) u72 72) u93 93)
  have u33 := (R (R (R (R Z4007 u8 8) u29 29) u72 72) u93 93)
  have u97 := (R (R (R (R Z4008 u8 8) u29 29) u72 72) u93 93)
  have u14 := (R (R (R (R (R Z4757 u8 8) u29 29) u72 72) u78 78) u93 93)
  have good : Claims4 f s33905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7576,(R u1 Z3 1)⟩,⟨(R u22 Z1097 22),Z5024,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1936 109),Z6134,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2663,Z7002,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R (R Z7684 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5340,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2086,(R (R Z6492 u64 64) u128 128),Z2086,Z2086⟩,⟨(R Z2835 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4783 u8 8) u72 72),(R (R Z7852 u64 64) u128 128),(R u107 Z547 107)⟩,⟨Z1422,(R (R Z5656 u29 29) u93 93),Z1422,Z1422⟩,⟨(R u107 Z2274 107),(R Z6765 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2987,(R Z7320 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z883,(R (R Z4887 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1673 u92 92) u128 128),Z5800,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2482 u128 128),(R Z6919 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3193,Z7418,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7598,(R u1 Z42 1)⟩,⟨(R u22 Z1113 22),Z5195,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1980,(R Z6244 u16 16),Z1980,Z1980⟩,⟨(R u49 Z2682 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3858,(R Z7737 u92 92),(R u23 Z314 23)⟩,⟨Z1322,(R (R Z5370 u29 29) u93 93),Z1322,Z1322⟩,⟨Z2176,Z6574,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7227,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z596,(R (R Z4830 u8 8) u72 72),Z596,Z596⟩,⟨Z1532,Z5705,Z1532,Z1532⟩,⟨(R u45 Z2312 45),Z6794,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7341 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z4929,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1774,Z5860,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z6935,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3250,Z7442,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,Z7628,(R u1 Z104 1)⟩,⟨(R u23 Z1163 23),Z5249,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2018,Z6334,Z2018,Z2018⟩,⟨(R u22 Z2750 22),Z7073,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7783,(R u65 Z440 65)⟩,⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R u43 Z2225 43),Z6658,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),Z7258,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z4850 u8 8) u29 29) u72 72) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,(R (R Z5726 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3074 u64 64),(R Z7363 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1000,Z4949,Z1000,Z1000⟩,⟨(R Z1833 u97 97),Z6014,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3337,(R (R Z7467 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3724,Z7658,(R Z167 u8 8)⟩,⟨Z1219,Z5280,Z1219,Z1219⟩,⟨Z2051,Z6436,Z2051,Z2051⟩,⟨Z2795,Z7141,Z2795,Z2795⟩⟩,⟨⟨Z501,(R (R Z4746 u8 8) u72 72),(R (R Z7822 u64 64) u128 128),Z501⟩,⟨Z1385,Z5630,Z1385,Z1385⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z2962,(R (R Z7297 u16 16) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z756,(R (R Z4868 u8 8) u72 72),Z756,Z756⟩,⟨(R Z1623 u87 87),(R (R Z5746 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6898,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1027,Z4995,Z1027,Z1027⟩,⟨Z1876,Z6078,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6975,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7522 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7581,(R u65 Z19 65)⟩,⟨(R u22 Z1101 22),Z5029,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1956,Z6154,Z1956,Z1956⟩,⟨Z2667,Z7007,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R Z7694 u92 92),(R u65 Z237 65)⟩,⟨Z1310,Z5348,Z1310,Z1310⟩,⟨Z2096,Z6518,Z2096,Z2096⟩,⟨(R Z2839 u87 87),Z7193,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4789 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1426,(R (R Z5661 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u107 Z2278 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2991,(R Z7325 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z924,(R (R Z4894 u8 8) u72 72),Z924,Z924⟩,⟨Z1731,Z5814,Z1731,Z1731⟩,⟨(R Z2486 u128 128),(R Z6923 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3205 u128 128),Z7423,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7603,(R u65 Z62 65)⟩,⟨(R u23 Z1150 23),Z5203,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1985,(R Z6274 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z3862,(R Z7744 u92 92),Z341⟩,⟨Z1326,Z5388,Z1326,Z1326⟩,⟨Z2202,Z6588,Z2202,Z2202⟩,⟨(R Z2866 u64 64),Z7234,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4835 u8 8) u72 72),Z609,Z609⟩,⟨(R u22 Z1537 22),(R (R Z5709 u29 29) u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2316 109),Z6807,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3033 107),(R Z7347 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z4933,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1780 u97 97),Z5872,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),(R Z7450 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,Z7635,(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),Z5256,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2029,(R (R Z6346 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2768,(R (R Z7094 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z466 14),Z3884,(R (R Z7793 u64 64) u128 128),(R u14 Z466 14)⟩,⟨(R Z1359 u92 92),(R (R Z5600 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2229 107),Z6678,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),Z7268,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R (R (R Z4854 u8 8) u29 29) u72 72) u93 93),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u23 Z1589 23),(R (R Z5730 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2335 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R Z7368 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z1004,Z4982,Z1004,Z1004⟩,⟨Z1853,Z6042,Z1853,Z1853⟩,⟨Z2575,Z6962,Z2575,Z2575⟩,⟨Z3357,Z7484,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z187,Z3756,(R (R Z7666 u64 64) u128 128),Z187⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5288,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2057,Z6450,Z2057,Z2057⟩,⟨(R u23 Z2802 23),(R (R Z7171 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4750 u8 8) u72 72),Z7833,(R Z508 u78 78)⟩,⟨(R Z1408 u92 92),Z5639,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2246 43),Z6722,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2970,(R Z7305 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z774,(R (R Z4873 u8 8) u72 72),Z774,Z774⟩,⟨Z1636,(R (R Z5752 u29 29) u93 93),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6903,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3153 u93 93),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5002 u29 29) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1884,Z6092,Z1884,Z1884⟩,⟨Z2646,(R (R Z6981 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3456,(R (R Z7538 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R (R Z7587 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u22 Z1105 22),Z5046,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1965,Z6186,Z1965,Z1965⟩,⟨Z2671,Z7014,Z2671,Z2671⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3830,Z7702,(R u22 (R u14 Z267 14) 22)⟩,⟨Z1314,Z5360,Z1314,Z1314⟩,⟨(R Z2100 u72 72),(R Z6542 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,Z7215,Z2844,Z2844⟩⟩,⟨⟨Z573,(R (R Z4794 u8 8) u72 72),Z573,Z573⟩,⟨Z1431,Z5682,Z1431,Z1431⟩,⟨(R u45 Z2300 45),(R Z6775 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2995,(R Z7330 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4900 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1748,Z5843,Z1748,Z1748⟩,⟨(R u113 Z2506 113),(R Z6927 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z7429,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7610,(R u65 Z66 65)⟩,⟨(R u23 Z1155 23),Z5238,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1990,Z6302,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z7049,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3868,(R Z7764 u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1339,Z5410,Z1339,Z1339⟩,⟨Z2206,(R (R Z6598 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2872,Z7244,Z2872,Z2872⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4840 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5714 u29 29) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z992,Z4939,Z992,Z992⟩,⟨(R u43 Z1789 43),Z5962,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6946,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,Z7454,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7644 u92 92),(R u65 Z130 65)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R (R Z5260 u29 29) u93 93),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨Z2041,Z6386,Z2041,Z2041⟩,⟨Z2777,(R Z7108 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z475,(R (R Z4735 u8 8) u72 72),Z7798,Z475⟩,⟨Z1364,(R (R Z5604 u29 29) u93 93),Z1364,Z1364⟩,⟨(R u107 Z2234 107),Z6692,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z7288,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R (R (R (R Z4858 u8 8) u29 29) u72 72) u93 93),Z724,Z724⟩,⟨Z1604,(R (R Z5738 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6887,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3102 u92 92),(R Z7377 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1008,Z4986,Z1008,Z1008⟩,⟨Z1861,Z6054,Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z6966,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3418,(R Z7491 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3761,Z7674,(R Z192 u72 72)⟩,⟨(R (R Z1275 u17 17) u29 29),Z5301,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2066,Z6458,Z2066,Z2066⟩,⟨Z2815,(R Z7176 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z512,(R (R (R (R Z4773 u8 8) u29 29) u72 72) u93 93),(R (R Z7839 u64 64) u128 128),Z512⟩,⟨Z1414,Z5647,Z1414,Z1414⟩,⟨(R u43 Z2250 43),(R Z6732 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2975,(R Z7309 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z810,(R (R Z4878 u8 8) u72 72),Z810,Z810⟩,⟨(R (R Z1649 u16 16) u64 64),Z5774,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,(R Z6907 u92 92),Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z7407,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z5006 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1888,(R Z6108 u16 16),Z1888,Z1888⟩,⟨Z2650,(R Z6992 u92 92),Z2650,Z2650⟩,⟨Z3463,(R (R Z7563 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7593 u92 92),(R u1 Z36 1)⟩,⟨(R u22 Z1109 22),Z5052,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1970,Z6214,Z1970,Z1970⟩,⟨Z2675,(R (R Z7021 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3847,Z7728,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1318,(R (R Z5366 u29 29) u93 93),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6558 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z7219,Z2852,Z2852⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4798 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1435,Z5693,Z1435,Z1435⟩,⟨(R u45 Z2308 45),Z6784,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R Z7334 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u23 Z953 23),Z4924,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1756 u33 33),Z5855,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2512 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3234 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7619,(R u65 Z70 65)⟩,⟨(R u23 Z1159 23),Z5243,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1994,Z6316,Z1994,Z1994⟩,⟨Z2731,(R Z7056 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3876,Z7774,(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5587 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u43 Z2221 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R Z7253 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4846 u8 8) u72 72),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5719 u29 29) u93 93),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2327 109),Z6851,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R Z7357 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z996,Z4945,Z996,Z996⟩,⟨(R u107 Z1818 107),Z5986,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6951,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z7458,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3715,Z7653,(R Z162 u8 8)⟩,⟨(R u23 Z1210 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2047,(R Z6412 u92 92),Z2047,Z2047⟩,⟨(R Z2784 u86 86),(R Z7128 u92 92),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z488,(R (R Z4741 u8 8) u72 72),Z7813,Z488⟩,⟨Z1381,Z5620,Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,(R Z7293 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4863 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5742 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2360 109),Z6892,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3108 45),(R Z7384 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1019,Z4990,Z1019,Z1019⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6971,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3434,Z7503,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,Z7679,(R u1 Z206 1)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5307,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2078,Z6478,Z2078,Z2078⟩,⟨Z2821,(R Z7182 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4779 u8 8) u72 72),(R (R Z7847 u64 64) u128 128),(R u43 Z530 43)⟩,⟨Z1418,Z5652,Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z6746,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2983,(R Z7315 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4882 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1654,Z5792,Z1654,Z1654⟩,⟨(R (R Z2459 u16 16) u64 64),Z6915,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3183,(R Z7413 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R Z5010 u29 29) u93 93),(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨(R u109 Z1918 109),Z6120,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,(R Z6998 u92 92),Z2654,Z2654⟩,⟨Z3496,Z7570,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R (R Z7577 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u22 Z1098 22),Z5025,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1943,Z6140,Z1943,Z1943⟩,⟨Z2664,Z7003,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R (R Z7686 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1307,(R (R Z5341 u29 29) u93 93),Z1307,Z1307⟩,⟨Z2087,Z6498,Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z7190,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4786 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,(R (R Z5658 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u107 Z2275 107),(R Z6766 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2988,(R Z7321 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4888 u8 8) u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5807,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2483,(R Z6920 u16 16),Z2483,Z2483⟩,⟨Z3202,Z7419,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7599,(R u1 Z43 1)⟩,⟨(R u22 Z1114 22),Z5196,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1981,(R (R Z6254 u16 16) u92 92),Z1981,Z1981⟩,⟨(R u49 Z2687 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z315,Z3859,(R Z7738 u92 92),Z315⟩,⟨Z1323,(R (R Z5371 u29 29) u93 93),Z1323,Z1323⟩,⟨Z2177,Z6578,Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R Z7228 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z602,(R (R Z4831 u8 8) u72 72),Z602,Z602⟩,⟨(R u22 (R u14 Z1533 14) 22),Z5706,(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨(R u109 Z2313 109),Z6797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z4930,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1775,Z5868,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z6936 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3252,(R (R Z7443 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z7629 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u23 Z1164 23),Z5250,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2020,Z6336,Z2020,Z2020⟩,⟨(R u22 Z2754 22),Z7078,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R Z7786 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z5597,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2226 107),Z6662,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),Z7261,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R Z4851 u8 8) u29 29) u72 72) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1580 23),(R (R Z5727 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2332 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),(R Z7364 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1001,Z4950,Z1001,Z1001⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6959,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,Z7475,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3733,(R (R Z7659 u64 64) u128 128),Z175⟩,⟨Z1245,Z5282,Z1245,Z1245⟩,⟨Z2052,Z6440,Z2052,Z2052⟩,⟨(R u23 Z2796 23),(R (R Z7144 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z505,(R (R Z4747 u8 8) u72 72),(R (R Z7829 u64 64) u128 128),Z505⟩,⟨Z1399,Z5634,Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z6717,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R Z7298 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z758,(R (R Z4869 u8 8) u72 72),Z758,Z758⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5748 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7393 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1028,Z4997,Z1028,Z1028⟩,⟨Z1879,Z6082,Z1879,Z1879⟩,⟨Z2626,Z6978,Z2626,Z2626⟩,⟨Z3452,(R Z7527 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7583,(R u65 Z20 65)⟩,⟨(R u22 Z1102 22),Z5032,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1959,Z6160,Z1959,Z1959⟩,⟨Z2668,(R (R Z7008 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7695 u92 92),(R u65 Z239 65)⟩,⟨Z1311,Z5349,Z1311,Z1311⟩,⟨(R Z2097 u72 72),Z6520,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,Z7200,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4790 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R (R Z5662 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2294,(R Z6770 u16 16),Z2294,Z2294⟩,⟨Z2992,(R Z7326 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R Z4896 u8 8) u72 72),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1742,Z5818,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z6924 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3206 u128 128),(R Z7424 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R (R Z7604 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u23 Z1151 23),Z5206,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1987,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z344,Z3863,(R (R (R Z7747 u64 64) u92 92) u128 128),Z344⟩,⟨Z1327,Z5394,Z1327,Z1327⟩,⟨Z2203,Z6590,Z2203,Z2203⟩,⟨Z2867,Z7236,Z2867,Z2867⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4836 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u14 Z1538 14),(R (R Z5711 u29 29) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u109 Z2317 109),Z6813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3035 107),(R Z7348 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z989,Z4934,Z989,Z989⟩,⟨(R Z1781 u97 97),Z5954,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3261 u128 128),(R Z7451 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7639,(R u65 Z126 65)⟩,⟨(R u23 Z1168 23),Z5257,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2032,(R (R Z6348 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2771,(R Z7097 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z470 14),Z3885,(R (R Z7795 u64 64) u128 128),(R u14 Z470 14)⟩,⟨Z1360,(R (R Z5601 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6682,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R (R (R Z4855 u8 8) u29 29) u72 72) u93 93),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u23 Z1590 23),(R (R Z5731 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,Z4983,Z1005,Z1005⟩,⟨Z1856,Z6044,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6963,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3359,(R (R Z7485 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3758,Z7669,(R Z188 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5289,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2060,Z6452,Z2060,Z2060⟩,⟨Z2804,(R Z7173 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z509,(R (R Z4768 u8 8) u72 72),Z7834,Z509⟩,⟨(R Z1409 u92 92),Z5640,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2247 43),Z6727,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2971,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z775,(R (R Z4874 u8 8) u72 72),Z775,Z775⟩,⟨(R Z1646 u16 16),Z5756,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6904,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5003 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1885,Z6094,Z1885,Z1885⟩,⟨Z2647,Z6984,Z2647,Z2647⟩,⟨Z3458,(R (R Z7545 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7588 u92 92),(R u65 Z28 65)⟩,⟨(R u22 Z1106 22),Z5047,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1967,(R Z6194 u92 92),Z1967,Z1967⟩,⟨Z2672,(R (R Z7015 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3831,(R (R Z7704 u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1315,Z5361,Z1315,Z1315⟩,⟨(R Z2101 u72 72),(R Z6550 u92 92),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2846,Z7216,Z2846,Z2846⟩⟩,⟨⟨Z579,(R (R Z4795 u8 8) u72 72),Z579,Z579⟩,⟨Z1432,Z5685,Z1432,Z1432⟩,⟨(R u45 Z2301 45),(R Z6777 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2996,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R Z4901 u8 8) u72 72),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1749,Z5848,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),Z7430,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R (R Z7611 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u23 Z1156 23),Z5239,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1991,Z6304,Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z7053 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3873,(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨Z1340,Z5413,Z1340,Z1340⟩,⟨(R u43 Z2212 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,Z7246,Z2873,Z2873⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4841 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5715 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6839 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3044 107),(R (R Z7353 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z993,(R (R Z4941 u29 29) u93 93),Z993,Z993⟩,⟨(R u43 Z1792 43),(R Z5966 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),Z6947,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,Z7455,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R Z7648 u92 92),Z139⟩,⟨(R u23 (R u22 Z1205 22) 23),(R (R Z5262 u29 29) u93 93),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨Z2043,Z6392,Z2043,Z2043⟩,⟨Z2781,Z7109,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4738 u8 8) u72 72),(R (R Z7802 u64 64) u128 128),(R u14 Z477 14)⟩,⟨Z1365,(R (R Z5605 u29 29) u93 93),Z1365,Z1365⟩,⟨(R u107 Z2235 107),Z6694,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4859 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R (R Z5739 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u109 Z2356 109),Z6888,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7379 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1009,Z4987,Z1009,Z1009⟩,⟨Z1862,Z6058,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3420,Z7492,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3762,Z7675,(R Z193 u72 72)⟩,⟨(R Z1278 u17 17),Z5303,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2072 u8 8),Z6466,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2816,(R Z7177 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4775 u8 8) u72 72),(R (R Z7841 u64 64) u128 128),(R u43 Z519 43)⟩,⟨Z1415,Z5648,Z1415,Z1415⟩,⟨(R u43 Z2251 43),Z6735,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2976,(R (R Z7310 u16 16) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z813,(R (R Z4879 u8 8) u72 72),Z813,Z813⟩,⟨(R (R Z1650 u16 16) u64 64),Z5781,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6908,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z5007 u29 29) u93 93),Z1042,Z1042⟩,⟨Z1889,Z6110,Z1889,Z1889⟩,⟨Z2651,(R Z6994 u92 92),Z2651,Z2651⟩,⟨Z3464,Z7567,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7595 u92 92),(R u1 Z37 1)⟩,⟨(R u22 Z1110 22),Z5053,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1972,Z6218,Z1972,Z1972⟩,⟨Z2676,Z7022,Z2676,Z2676⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3848,(R (R Z7729 u64 64) u128 128),(R (R Z298 u78 78) u86 86)⟩,⟨Z1319,(R (R Z5367 u29 29) u93 93),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6562 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z7223,Z2853,Z2853⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4826 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1437,Z5699,Z1437,Z1437⟩,⟨(R u45 Z2309 45),Z6788,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R Z7337 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z960 u17 17),Z4925,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1768,Z5856,Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6932,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R Z7434 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R (R Z7622 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u23 Z1160 23),Z5245,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1995,Z6318,Z1995,Z1995⟩,⟨Z2734,(R (R Z7058 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z423 1),Z3877,(R (R Z7775 u64 64) u128 128),(R u1 Z423 1)⟩,⟨Z1350,Z5589,Z1350,Z1350⟩,⟨(R u43 Z2222 43),Z6630,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R Z7255 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4847 u8 8) u72 72),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1572,(R (R Z5720 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R (R Z7358 u16 16) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z997,Z4946,Z997,Z997⟩,⟨(R u107 Z1819 107),(R Z5990 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6954,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z7459,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3716,Z7655,(R Z164 u8 8)⟩,⟨(R u22 Z1212 22),(R (R Z5266 u29 29) u93 93),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2048,Z6416,Z2048,Z2048⟩,⟨(R Z2785 u86 86),(R Z7129 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z489,(R (R Z4742 u8 8) u72 72),(R (R Z7814 u64 64) u128 128),Z489⟩,⟨Z1382,Z5621,Z1382,Z1382⟩,⟨(R u107 Z2239 107),Z6713,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,(R Z7294 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z750,(R (R Z4865 u8 8) u72 72),Z750,Z750⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5743 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2361 109),Z6893,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3117 45),(R Z7386 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1021,(R (R Z4991 u29 29) u93 93),Z1021,Z1021⟩,⟨Z1869,Z6070,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6972 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,(R (R Z7681 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5308,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2080,Z6482,Z2080,Z2080⟩,⟨Z2827,(R Z7183 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4780 u8 8) u72 72),(R (R Z7848 u64 64) u128 128),(R u43 Z531 43)⟩,⟨Z1419,(R (R Z5653 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z6748 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2984,(R Z7316 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4884 u8 8) u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3184 u64 64),Z7414,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5011 u29 29) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1924 109),Z6122,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,(R Z6999 u92 92),Z2659,Z2659⟩,⟨Z3498,Z7571,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R Z7578 u92 92),(R u1 Z9 1)⟩,⟨(R u22 Z1099 22),Z5026,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1953,Z6150,Z1953,Z1953⟩,⟨Z2665,Z7005,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R (R Z7687 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1308,Z5343,Z1308,Z1308⟩,⟨Z2089,Z6506,Z2089,Z2089⟩,⟨(R Z2837 u87 87),Z7191,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4787 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1424,(R (R Z5659 u29 29) u93 93),Z1424,Z1424⟩,⟨(R u107 Z2276 107),(R Z6767 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2989,(R (R Z7322 u16 16) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4891 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5811,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2484 u128 128),(R Z6921 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3203,Z7421,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7600,(R u1 Z44 1)⟩,⟨(R u22 Z1115 22),(R (R Z5197 u29 29) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1982,(R Z6266 u16 16),Z1982,Z1982⟩,⟨(R u49 Z2693 49),Z7031,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3860,(R Z7739 u92 92),(R u23 Z317 23)⟩,⟨Z1324,(R (R Z5372 u29 29) u93 93),Z1324,Z1324⟩,⟨Z2178,Z6582,Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z7229,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z604,(R (R Z4833 u8 8) u72 72),Z604,Z604⟩,⟨(R u14 Z1535 14),Z5707,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z4931,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1778 u97 97),Z5869,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2525 49),Z6937,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3255,(R Z7444 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R (R Z7632 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u23 Z1165 23),Z5252,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2021,Z6338,Z2021,Z2021⟩,⟨Z2762,Z7086,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R (R Z7790 u64 64) u128 128),(R u65 Z449 65)⟩,⟨(R Z1355 u92 92),(R (R Z5598 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2227 107),Z6674,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),Z7263,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u14 Z688 14),(R (R (R (R Z4852 u8 8) u29 29) u72 72) u93 93),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u23 Z1581 23),(R (R Z5728 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3077 u64 64),(R Z7365 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1002,Z4979,Z1002,Z1002⟩,⟨Z1849,Z6032,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6960,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3351,(R (R Z7478 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z177,Z3735,Z7663,Z177⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5283,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2054,(R (R Z6446 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u23 Z2797 23),(R (R Z7151 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4748 u8 8) u72 72),(R (R Z7831 u64 64) u128 128),(R Z506 u78 78)⟩,⟨Z1400,Z5636,Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z6718,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,(R Z7301 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z772,(R (R Z4871 u8 8) u72 72),Z772,Z772⟩,⟨Z1625,(R (R Z5750 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1031,Z5000,Z1031,Z1031⟩,⟨Z1880,Z6086,Z1880,Z1880⟩,⟨Z2628,Z6979,Z2628,Z2628⟩,⟨Z3454,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7584,(R u65 Z21 65)⟩,⟨(R u22 Z1103 22),Z5034,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1962,(R Z6170 u16 16),Z1962,Z1962⟩,⟨Z2669,Z7012,Z2669,Z2669⟩⟩,⟨⟨Z244,Z3827,(R (R (R Z7696 u64 64) u92 92) u128 128),Z244⟩,⟨Z1312,(R (R Z5352 u29 29) u93 93),Z1312,Z1312⟩,⟨(R Z2098 u72 72),(R (R Z6530 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(R (R Z7201 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z559,(R (R Z4791 u8 8) u72 72),Z559,Z559⟩,⟨Z1429,Z5672,Z1429,Z1429⟩,⟨(R u45 Z2298 45),(R Z6773 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2993,(R Z7327 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R Z4897 u8 8) u72 72),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1745,Z5819,Z1745,Z1745⟩,⟨(R u49 Z2496 49),(R Z6925 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3207 u128 128),Z7425,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7607,(R u65 Z64 65)⟩,⟨(R u23 Z1152 23),Z5235,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1988,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3864,(R (R (R Z7753 u64 64) u92 92) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨Z1330,Z5396,Z1330,Z1330⟩,⟨Z2204,Z6592,Z2204,Z2204⟩,⟨Z2869,(R (R Z7237 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z613,(R (R Z4837 u8 8) u72 72),Z613,Z613⟩,⟨(R u22 (R u14 Z1539 14) 22),(R (R Z5712 u29 29) u93 93),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u109 Z2320 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),(R Z7349 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z990,Z4935,Z990,Z990⟩,⟨(R Z1782 u97 97),Z5956,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2529 49),Z6944,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7641,(R u65 Z127 65)⟩,⟨Z1201,(R (R Z5258 u29 29) u93 93),Z1201,Z1201⟩,⟨Z2034,Z6354,Z2034,Z2034⟩,⟨Z2772,Z7098,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z471 14),Z3886,(R (R Z7796 u64 64) u128 128),(R u14 Z471 14)⟩,⟨Z1361,(R (R Z5602 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u107 Z2232 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z696 14),(R (R (R (R Z4856 u8 8) u29 29) u72 72) u93 93),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1591,(R (R Z5733 u29 29) u93 93),Z1591,Z1591⟩,⟨(R u45 Z2337 45),(R Z6885 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7373 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1006,Z4984,Z1006,Z1006⟩,⟨Z1858,Z6046,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6964,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3412,(R (R Z7487 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3759,(R (R Z7672 u64 64) u128 128),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5290,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2061,(R Z6454 u92 92),Z2061,Z2061⟩,⟨(R u23 Z2805 23),(R Z7174 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4771 u8 8) u72 72),(R (R Z7836 u64 64) u128 128),(R Z510 u78 78)⟩,⟨(R Z1410 u92 92),Z5645,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2972,(R Z7307 u16 16),Z2972,Z2972⟩⟩,⟨⟨Z776,(R (R Z4875 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1647 u64 64),Z5763,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6905,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3165,Z7402,Z3165,Z3165⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5004 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1886,(R (R Z6098 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2648,Z6988,Z2648,Z2648⟩,⟨Z3460,(R (R Z7560 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3613,(R Z7589 u92 92),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1107 22),Z5049,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1968,Z6198,Z1968,Z1968⟩,⟨Z2673,Z7018,Z2673,Z2673⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3842,Z7708,(R (R Z295 u72 72) u78 78)⟩,⟨Z1316,(R (R Z5363 u29 29) u93 93),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7217 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4796 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1433,Z5686,Z1433,Z1433⟩,⟨(R u45 Z2306 45),Z6779,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2997,(R Z7332 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z936,(R (R Z4902 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1754 u33 33),Z5852,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2508 113),(R Z6929 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,Z7431,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,Z7614,(R u65 Z68 65)⟩,⟨(R u23 Z1157 23),Z5241,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1992,(R Z6310 u92 92),Z1992,Z1992⟩,⟨(R u113 Z2725 113),(R Z7054 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3874,(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z352 u87 87)⟩,⟨Z1341,Z5415,Z1341,Z1341⟩,⟨(R u43 Z2213 43),Z6616,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z7247 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4842 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5716 u29 29) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6844 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),(R (R Z7354 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z994,Z4943,Z994,Z994⟩,⟨(R Z1807 u33 33),Z5980,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 Z2550 113),(R Z6949 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3322,Z7456,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7650 u92 92),Z141⟩,⟨(R u23 Z1206 23),(R (R Z5263 u29 29) u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2044,Z6394,Z2044,Z2044⟩,⟨(R Z2782 u86 86),Z7114,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4739 u8 8) u72 72),Z7803,(R u14 Z478 14)⟩,⟨Z1371,(R (R Z5606 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u107 Z2236 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7291 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4860 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R (R Z5740 u29 29) u93 93),Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6889,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1016,Z4988,Z1016,Z1016⟩,⟨Z1863,(R Z6062 u92 92),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3432,(R (R Z7500 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R (R Z7677 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1279 u17 17) u29 29),Z5305,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2076,Z6470,Z2076,Z2076⟩,⟨Z2818,(R (R Z7178 u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4776 u8 8) u72 72),Z7843,(R u43 Z522 43)⟩,⟨Z1416,Z5649,Z1416,Z1416⟩,⟨(R u43 Z2252 43),Z6739,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2978,(R Z7311 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z822,(R (R Z4880 u8 8) u72 72),Z822,Z822⟩,⟨(R (R Z1651 u16 16) u64 64),Z5789,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6909,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3181 u64 64),Z7411,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R Z5008 u29 29) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,⟨(R u45 Z1892 45),Z6112,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,(R Z6995 u92 92),Z2652,Z2652⟩,⟨Z3465,(R Z7568 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3617,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z39 1)⟩,⟨(R u22 Z1111 22),Z5054,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1973,Z6226,Z1973,Z1973⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3849,(R (R Z7732 u64 64) u128 128),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1320,(R (R Z5368 u29 29) u93 93),Z1320,Z1320⟩,⟨Z2155,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2155,Z2155⟩,⟨Z2856,Z7225,Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4827 u8 8) u29 29) u72 72) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1519,Z5700,Z1519,Z1519⟩,⟨(R u45 Z2310 45),Z6789,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3009 43),(R Z7338 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z970,(R (R Z4926 u29 29) u93 93),Z970,Z970⟩,⟨Z1769,Z5857,Z1769,Z1769⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6933,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨(R Z3236 u64 64),Z7440,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,Z7623,(R u1 Z89 1)⟩,⟨(R u23 Z1161 23),Z5246,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2006,Z6320,Z2006,Z2006⟩,⟨Z2748,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7778,(R u65 Z434 65)⟩,⟨Z1351,Z5590,Z1351,Z1351⟩,⟨(R u43 Z2223 43),Z6638,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4848 u8 8) u72 72),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u23 Z1577 23),(R (R Z5721 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2329,Z6856,Z2329,Z2329⟩,⟨Z3067,(R (R Z7360 u16 16) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z998,Z4947,Z998,Z998⟩,⟨(R u107 Z1827 107),Z5994,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z6955,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,(R (R Z7460 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z165,Z3719,Z7656,Z165⟩,⟨(R u22 Z1214 22),(R (R Z5267 u29 29) u93 93),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2049,Z6420,Z2049,Z2049⟩,⟨(R Z2786 u86 86),(R Z7133 u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z499,(R (R Z4743 u8 8) u72 72),(R (R Z7816 u64 64) u128 128),Z499⟩,⟨Z1383,Z5622,Z1383,Z1383⟩,⟨(R u107 Z2240 107),Z6714,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2959,(R Z7295 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z752,(R (R Z4866 u8 8) u72 72),Z752,Z752⟩,⟨(R Z1621 u93 93),(R (R Z5744 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2363 109),Z6895,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3119 45),(R Z7388 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1022,Z4993,Z1022,Z1022⟩,⟨Z1873,Z6072,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6973,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,Z7508,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,Z7682,(R u65 Z225 65)⟩,⟨(R Z1304 u81 81),Z5310,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2081,Z6486,Z2081,Z2081⟩,⟨Z2830,(R Z7184 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4781 u8 8) u72 72),(R (R Z7850 u64 64) u128 128),(R u107 Z542 107)⟩,⟨Z1420,(R (R Z5654 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u107 Z2272 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2985,(R Z7318 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4885 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1665,Z5798,Z1665,Z1665⟩,⟨Z2476,(R Z6917 u16 16),Z2476,Z2476⟩,⟨Z3189,Z7415,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5016,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R u109 Z1925 109),(R Z6130 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2661,Z2661⟩,⟨Z3500,Z7573,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3569,Z7580,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1100 22),Z5028,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1955,Z6152,Z1955,Z1955⟩,⟨Z2666,Z7006,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7693 u92 92),(R u65 Z233 65)⟩,⟨Z1309,Z5347,Z1309,Z1309⟩,⟨Z2092,Z6514,Z2092,Z2092⟩,⟨(R Z2838 u87 87),(R Z7192 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z4788 u8 8) u29 29) u72 72) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1425,(R (R Z5660 u29 29) u93 93),Z1425,Z1425⟩,⟨(R u107 Z2277 107),(R Z6768 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2990,(R Z7323 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z923,(R (R Z4892 u8 8) u72 72),Z923,Z923⟩,⟨(R (R Z1677 u92 92) u128 128),Z5812,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2485 u128 128),(R (R Z6922 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3204,(R (R Z7422 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7601,(R u1 Z45 1)⟩,⟨(R u23 Z1149 23),Z5199,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1984,(R Z6270 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3861,(R (R (R Z7740 u64 64) u92 92) u128 128),(R u23 Z320 23)⟩,⟨Z1325,Z5378,Z1325,Z1325⟩,⟨Z2201,Z6586,Z2201,Z2201⟩,⟨(R Z2865 u64 64),Z7230,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4834 u8 8) u72 72),Z606,Z606⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (R Z5708 u29 29) u93 93),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u109 Z2315 109),Z6802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),(R Z7344 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z986 u81 81),Z4932,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1779 u97 97),Z5871,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2526 49),Z6938,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3258 u128 128),(R Z7449 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R Z7633 u92 92),(R u65 Z117 65)⟩,⟨(R u23 Z1166 23),Z5253,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2028,Z6340,Z2028,Z2028⟩,⟨Z2763,Z7091,Z2763,Z2763⟩⟩,⟨⟨Z459,Z3883,Z7792,Z459⟩,⟨(R Z1356 u92 92),(R (R Z5599 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2228 107),Z6676,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R (R (R Z4853 u8 8) u29 29) u72 72) u93 93),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1582,(R (R Z5729 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z6874,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3078 u64 64),(R Z7366 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1003,(R (R Z4980 u29 29) u93 93),Z1003,Z1003⟩,⟨Z1850,Z6034,Z1850,Z1850⟩,⟨Z2574,(R Z6961 u92 92),Z2574,Z2574⟩,⟨Z3352,(R (R Z7482 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z181,Z3737,Z7665,Z181⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5287,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2055,(R (R Z6448 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2801,Z7167,Z2801,Z2801⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4749 u8 8) u72 72),(R (R Z7832 u64 64) u128 128),(R Z507 u78 78)⟩,⟨(R Z1407 u92 92),Z5638,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6721 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2968,(R Z7303 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z773,(R (R Z4872 u8 8) u72 72),Z773,Z773⟩,⟨Z1626,(R (R Z5751 u29 29) u93 93),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6902,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1034,Z5001,Z1034,Z1034⟩,⟨Z1882,Z6088,Z1882,Z1882⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,⟨Z3455,Z7531,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z7586,(R u65 Z24 65)⟩,⟨(R u22 Z1104 22),Z5045,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1964,Z6178,Z1964,Z1964⟩,⟨Z2670,Z7013,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3829,Z7697,Z247⟩,⟨Z1313,Z5358,Z1313,Z1313⟩,⟨(R Z2099 u72 72),(R Z6534 u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,(R Z7205 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4792 u8 8) u72 72),Z565,Z565⟩,⟨Z1430,Z5678,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z6774 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R Z7328 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z4899 u8 8) u72 72),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1746,Z5828,Z1746,Z1746⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6926 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3208 u128 128),Z7426,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7608,(R u65 Z65 65)⟩,⟨(R u23 Z1154 23),(R (R Z5236 u29 29) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1989,Z6300,Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z7043 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3866,(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨Z2205,Z6594,Z2205,Z2205⟩,⟨Z2870,(R Z7238 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z4838 u8 8) u29 29) u72 72) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1558,(R (R Z5713 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),(R Z7351 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z991,Z4936,Z991,Z991⟩,⟨Z1784,Z5960,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,Z7453,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R (R Z7642 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u23 (R u22 Z1202 22) 23),(R (R Z5259 u29 29) u93 93),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨Z2035,Z6366,Z2035,Z2035⟩,⟨Z2774,(R (R Z7106 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4734 u8 8) u72 72),Z7797,(R u14 Z472 14)⟩,⟨Z1362,(R (R Z5603 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z6690,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R (R (R Z4857 u8 8) u29 29) u72 72) u93 93),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u23 Z1592 23),(R (R Z5734 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6886,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1007,Z4985,Z1007,Z1007⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨(R u49 Z2591 49),Z6965,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3760,Z7673,(R Z190 u72 72)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨Z2063,(R Z6456 u92 92),Z2063,Z2063⟩,⟨(R u23 Z2807 23),(R Z7175 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4772 u8 8) u72 72),Z7837,(R Z511 u78 78)⟩,⟨(R Z1411 u92 92),Z5646,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2249 43),Z6731,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2973,(R Z7308 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z809,(R (R Z4876 u8 8) u72 72),Z809,Z809⟩,⟨(R (R Z1648 u16 16) u64 64),Z5766,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6906,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3176,Z7406,Z3176,Z3176⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5005 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1887,Z6102,Z1887,Z1887⟩,⟨Z2649,(R (R Z6991 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3462,Z7561,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,(R Z7590 u92 92),Z35⟩,⟨(R u22 Z1108 22),Z5050,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨Z2674,Z7019,Z2674,Z2674⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3843,(R (R Z7726 u64 64) u128 128),(R (R Z296 u72 72) u86 86)⟩,⟨Z1317,(R (R Z5365 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6556 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z7218,Z2850,Z2850⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4797 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1434,Z5688,Z1434,Z1434⟩,⟨(R u45 Z2307 45),Z6781,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2998,(R (R Z7333 u16 16) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z4903 u8 8) u72 72),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1755 u33 33),Z5853,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2511 113),(R Z6930 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3232 u64 64),Z7432,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R (R Z7617 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u23 Z1158 23),Z5242,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1993,Z6314,Z1993,Z1993⟩,⟨(R u113 Z2726 113),(R Z7055 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3875,Z7772,Z406⟩,⟨Z1342,Z5417,Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7248 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z618,(R (R Z4844 u8 8) u72 72),Z618,Z618⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5718 u29 29) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R (R Z7356 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z995,Z4944,Z995,Z995⟩,⟨(R u107 Z1815 107),Z5982,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6950,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3324,Z7457,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R (R (R Z7651 u64 64) u92 92) u128 128),Z161⟩,⟨(R u23 Z1208 23),(R (R Z5264 u29 29) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2046,(R (R Z6398 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2783 u86 86),(R (R Z7117 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z483,(R (R (R (R Z4740 u8 8) u29 29) u72 72) u93 93),(R (R Z7807 u64 64) u128 128),Z483⟩,⟨Z1372,(R (R Z5607 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u107 Z2237 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R Z7292 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4861 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R (R Z5741 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u109 Z2358 109),(R Z6891 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R Z7383 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z1018,Z4989,Z1018,Z1018⟩,⟨Z1866,Z6066,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3433,(R Z7502 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,Z7678,(R u1 Z201 1)⟩,⟨Z1284,Z5306,Z1284,Z1284⟩,⟨Z2077,Z6474,Z2077,Z2077⟩,⟨Z2819,(R Z7179 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4777 u8 8) u72 72),(R (R Z7845 u64 64) u128 128),(R u43 Z525 43)⟩,⟨Z1417,Z5650,Z1417,Z1417⟩,⟨(R u107 Z2269 107),Z6741,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,(R Z7314 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4881 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1653,Z5791,Z1653,Z1653⟩,⟨(R (R Z2458 u16 16) u64 64),Z6913,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7412,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R Z5009 u29 29) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,⟨(R Z1913 u33 33),Z6116,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2653,(R Z6997 u92 92),Z2653,Z2653⟩,⟨Z3467,Z7569,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,Z7597,(R u1 Z40 1)⟩,⟨(R u22 Z1112 22),Z5056,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1979,(R (R Z6230 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2678,Z7024,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3854,(R Z7733 u92 92),Z300⟩,⟨Z1321,(R (R Z5369 u29 29) u93 93),Z1321,Z1321⟩,⟨Z2175,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2175,Z2175⟩,⟨Z2859,(R (R Z7226 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z592,(R (R Z4829 u8 8) u72 72),Z592,Z592⟩,⟨(R u14 Z1531 14),Z5701,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2311 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R Z7339 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z971,Z4928,Z971,Z971⟩,⟨Z1771,Z5858,Z1771,Z1771⟩,⟨Z2522,Z6934,Z2522,Z2522⟩,⟨Z3237,Z7441,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R Z7626 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u23 Z1162 23),(R (R Z5247 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2017,Z6330,Z2017,Z2017⟩,⟨(R u22 Z2749 22),Z7070,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R (R Z7781 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1352,Z5593,Z1352,Z1352⟩,⟨(R u43 Z2224 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),Z7257,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z4849 u8 8) u29 29) u72 72) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R (R Z5723 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z6858,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z999,Z4948,Z999,Z999⟩,⟨(R u107 Z1828 107),Z6010,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z6956,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3722,Z7657,(R Z166 u8 8)⟩,⟨(R u22 Z1216 22),Z5272,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2050,Z6432,Z2050,Z2050⟩,⟨Z2787,Z7137,Z2787,Z2787⟩⟩,⟨⟨Z500,(R (R Z4744 u8 8) u72 72),(R (R Z7817 u64 64) u128 128),Z500⟩,⟨Z1384,Z5623,Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z6715 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2960,(R Z7296 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z753,(R (R Z4867 u8 8) u72 72),Z753,Z753⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5745 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2381 u78 78),Z6897,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 Z3134 109),(R Z7390 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1025,Z4994,Z1025,Z1025⟩,⟨Z1875,Z6074,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6974,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,(R (R Z7511 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,Z7683,(R u65 Z226 65)⟩,⟨(R (R Z1305 u81 81) u93 93),Z5312,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2083,(R (R Z6490 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2834,(R Z7186 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4782 u8 8) u72 72),(R (R Z7851 u64 64) u128 128),(R u107 Z545 107)⟩,⟨Z1421,(R (R Z5655 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z6764 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2986,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4886 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1672 u92 92),Z5799,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2479,(R Z6918 u16 16),Z2479,Z2479⟩,⟨Z3191,Z7417,Z3191,Z3191⟩⟩,⟨⟨(R u22 Z1096 22),Z5021,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1930 109),(R Z6132 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,Z7001,Z2662,Z2662⟩,⟨Z3503,Z7574,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33905 ok33905)
