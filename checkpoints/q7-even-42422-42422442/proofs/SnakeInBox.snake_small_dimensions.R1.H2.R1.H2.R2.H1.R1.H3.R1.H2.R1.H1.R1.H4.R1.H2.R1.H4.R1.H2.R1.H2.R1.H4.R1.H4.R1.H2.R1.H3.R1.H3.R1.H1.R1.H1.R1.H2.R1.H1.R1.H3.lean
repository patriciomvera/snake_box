import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 12080021532) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672815) (lf 6936606350433440595976) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 1071950177184907306) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315365931) (lf 9150539916047970631720) (lf 7315365931) (lf 7315365931)) (node (lf 57729259970569) (lf 6936714439023520940044) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8781496953679609561138) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 16912449594) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 78072573722638) (lf 131405532684431) (lf 131405532684431)) (lf 132507192074449)) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 116008409235476) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728663) (lf 801730896981262372) (lf 1728663) (lf 1728663)) (lf 66528306077753))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 16107044892) (lf 31338833174565) (lf 31338833174565)) (node (lf 1144019871287591070) (lf 6936723444023752441864) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15638241445) (lf 846770195682263082) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 112161863598126) (lf 26941189349415) (lf 26941189349415)) (node (lf 7969930299079227113608) (lf 765688909715030028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856700463) (lf 1098986069003108408) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059469) (lf 9663963152) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 9150666030031676768320) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 738671706507608084) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867061)) (node (node (lf 118757524684936) (lf 131951059927056) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279021593) (lf 950352991003951142) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 855774093315080228) (lf 14564368537) (lf 14564368537)) (lf 8255266875))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 10603675678) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 1044909887320424456) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 127550328602672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112159850864778) (lf 3391835) (lf 112159850864778) (lf 112159850864778)) (node (lf 131403384971431) (lf 9150449850652492824628) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 882782497342423052) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 9003056046445689634876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 107214061125678) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 131955220676686) (lf 134702322573461) (lf 134702322573461)) (node (lf 679955) (lf 882786895388868628) (lf 679955) (lf 679955)) (lf 139104933028053)) (node (node (lf 105014031999119) (lf 95667712540696) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 122607492284464) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 7231889380094826070054) (lf 1827019) (lf 1827019)) (lf 139104597278908))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 40134926016521) (lf 40134926016521)) (node (lf 7181131819) (lf 783718698031890472) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172896167502018) (lf 639588116121894924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803301) (lf 114356457701424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 9150449851752004452406) (lf 35737416622121) (lf 35737416622121)) (node (lf 990906280989769868) (lf 6936714440123032567822) (lf 990906280989769868) (lf 990906280989769868)) (lf 7584211049)) (node (node (lf 954846693886673028) (lf 13826023502) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 950352988990685192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1098959680724369428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 116011630624824) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353237) (lf 846767993437749286) (lf 16980353237) (lf 16980353237)) (lf 8523751489)))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 1116992771199516700) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691372703) (lf 6936615357632695353352) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 801734199408476202) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267621) (lf 139649252048936) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527523827993837576) (lf 9002749775282748817420) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 8781695112063214223410) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3359103) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122248883) (lf 112163071557696) (lf 133053122248883) (lf 133053122248883)) (node (lf 8781650092566125265038) (lf 8781451897892126474254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507124957392)) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 950352990869733412) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 936838887815643172) (lf 1630359) (lf 1630359)) (lf 136905641238745))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1135039055815114780) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592313) (lf 765686707202113544) (lf 4362592313) (lf 4362592313)) (node (lf 1099005867796758692) (lf 9003056036550084984874) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 131953073193006) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 846753699786522636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110621361578709332567834670) (lf 1071984262045827128) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 936828446616682632) (lf 878301993096364056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178595473) (lf 6936723450620822208532) (lf 132505178595473) (lf 132505178595473)) (lf 68727329169461)) (node (node (lf 3959660571) (lf 819738698689249304) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 950357389318963242) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018828214424) (lf 1071946878650089508) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 17114816755))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 9150449838557864919070) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 7674692286165279014920) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 855787287454646320) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 9150503893848021368884) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 7231970430594467725324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773255855) (lf 8781695128555888640080) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 131955623329876) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 1098959680723877908) (lf 1728659) (lf 1728659)) (lf 136905641074869)) (node (node (lf 999903581552427150) (lf 819738698957897752) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575901) (lf 116011093688368) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 91263223595046) (lf 1728667) (lf 1728667)) (lf 140204578824383))) (node (node (node (lf 79791760605869320014209030) (lf 3440955) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15704899755) (lf 95668786282536) (lf 15704899755) (lf 15704899755)) (node (lf 8412670172895966150788) (lf 6051198665889813790732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 1099005860212703280) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124972175) (lf 3228021) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477609) (lf 131953610063926) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806795) (lf 6936723447322287325198) (lf 61028331806795) (lf 61028331806795)) (lf 7584210993)) (node (node (lf 954862087250813060) (lf 16107724912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322675) (lf 950349690724188172) (lf 135802505322675) (lf 135802505322675)) (node (lf 680007) (lf 6936723459416915230756) (lf 680007) (lf 680007)) (lf 17114800375)) (node (node (lf 3557105701) (lf 138548666662936) (lf 3557105701) (lf 3557105701)) (node (lf 35738356211759) (lf 855787288863948860) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 1098969576328593446) (lf 1040479) (lf 1040479)) (lf 8121098305)))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 136347495383068) (lf 100617059360903) (lf 100617059360903)) (node (lf 140200686117023) (lf 7674512142180183867400) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 855777391849963562) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4093943821) (lf 100067235512366) (lf 4093943821) (lf 4093943821)) (node (lf 114912455614601) (lf 747674511205515276) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501035) (lf 855787287454646328) (lf 8389501035) (lf 8389501035))) (node (node (lf 26939175837705) (lf 3473791) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 9150512907644345892928) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 7010609502809062080526) (lf 62127843434573) (lf 62127843434573)) (lf 16443662515)) (node (node (lf 3825410057) (lf 9664151568) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542169) (lf 950357388916310052) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 1098968476816900132) (lf 5973385289) (lf 5973385289)) (lf 1121531563521933528))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 95668115193886) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362543153) (lf 74770549178376) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 855781789896425520) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3539285) (lf 5167521805) (lf 5167521805)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 76973062094860) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090799) (lf 855787290541670460) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 139651399532616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178546321) (lf 6936741465019331723284) (lf 132505178546321) (lf 132505178546321)) (lf 112434676543674628493180980)) (node (node (lf 86871821664394) (lf 10200776728) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738222026805) (lf 950362886877184042) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007691) (lf 9002857874867945439268) (lf 1007691) (lf 1007691)) (lf 8389566573))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 92919873962120) (lf 113260301500446) (lf 92919873962120) (lf 92919873962120)) (node (lf 97926681079912863791333380) (lf 9002857859474782650376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 103361341259824) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789794827) (lf 3228009) (lf 43432789794827) (lf 43432789794827)) (node (lf 855780147877691534) (lf 131953475846196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 8781496932788888633356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9372026984762365821102) (lf 9003083092232709718120) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516071190675) (lf 918841539252813888) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930803) (lf 9372081013107238862932) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 846758097833099284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134705544077493)) (node (node (lf 4362330141) (lf 10201022488) (lf 4362330141) (lf 4362330141)) (node (lf 8389107741) (lf 14966161456) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1044926379994775590) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555359906676926))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288686629) (lf 100066832859176) (lf 3288686629) (lf 3288686629)) (node (lf 4899528711) (lf 666609714423037964) (lf 4899528711) (lf 4899528711)) (node (lf 132506789159081) (lf 846774590507515954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834161) (lf 12885426234) (lf 7583834161) (lf 7583834161)) (node (lf 100948774286038799349235726) (lf 765690005736996878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129722695729)) (node (node (lf 3691175955) (lf 16913031292) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220161190) (lf 116007872430092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 8781397866791225835556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880247)) (node (node (lf 98967322140804) (lf 1116979577059786780) (lf 98967322140804) (lf 98967322140804)) (node (lf 69823350956063) (lf 1098981670956818492) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1071947978162143270) (lf 1826975) (lf 1826975)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 1035927981128999046) (lf 13690830876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140200551768223) (lf 6567779555349635563528) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564549) (lf 1071950177184972842) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3539277) (lf 11476770955) (lf 11476770955)) (node (lf 11068316686594471133196) (lf 105564793733166) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 128106595131529) (lf 765688906225369100) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630988) (lf 1098981670956531768) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44533509398541) (lf 878285499884830736) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864371) (lf 131954281152576) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 1071934784022609934) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 84122707067016) (lf 109960827043856) (lf 84122707067016) (lf 84122707067016)) (node (lf 66524279119897) (lf 1044957720103157796) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 7674647265562168016932) (lf 5973286937) (lf 5973286937)) (lf 8523849851))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 819741997492781086) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953567420) (lf 7674647250169005228040) (lf 12953567420) (lf 12953567420)) (node (lf 16040911047) (lf 1098976173398310960) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3473751) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 1116991671687921716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 7010564465713276665868) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735759) (lf 8560172059089269456956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013707411) (lf 131954482479132) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 136353133035596) (lf 103915996995733) (lf 103915996995733)) (node (lf 1080978823360086160) (lf 801722100888240148) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 139104664576213)) (node (node (lf 2080563215) (lf 7527028270378879615000) (lf 2080563215) (lf 2080563215)) (node (lf 4094124085) (lf 1044951123436044330) (lf 4094124085) (lf 4094124085)) (node (lf 1810643) (lf 765703199339659302) (lf 1810643) (lf 1810643)) (lf 139105000128732))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 127554691563656) (lf 138549069316126) (lf 127554691563656) (lf 127554691563656)) (node (lf 117111478853765) (lf 936823496532164616) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404841) (lf 104460852903984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81605370723237347941498886) (lf 3195245) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719401) (lf 12214288438) (lf 3288719401) (lf 3288719401)) (node (lf 121510062301325) (lf 666610813397794830) (lf 121510062301325) (lf 121510062301325)) (lf 62129856946281)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 9002866873271107174420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828)) (node (node (lf 1946361873) (lf 9150449835259330035736) (lf 1946361873) (lf 1946361873)) (node (lf 16913006781) (lf 936846585403932722) (lf 16913006781) (lf 16913006781)) (node (lf 8389369933) (lf 801731996895559718) (lf 8389369933) (lf 8389369933)) (lf 8523849841))) (node (node (node (lf 110510650499205) (lf 3260741) (lf 110510650499205) (lf 110510650499205)) (node (lf 4093992997) (lf 109962437656616) (lf 4093992997) (lf 4093992997)) (node (lf 13893165191) (lf 6272631652368769122316) (lf 13893165191) (lf 13893165191)) (node (lf 8855486620552901755048) (lf 97863783088178) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494649641645491159056) (lf 13825065018) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858300559) (lf 801718802353356814) (lf 114912858300559) (lf 114912858300559)) (lf 7584161841)) (node (node (lf 10671562903) (lf 684626310076760080) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1004417075643023374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 6936741473815424745508) (lf 2023641) (lf 2023641)) (lf 2039929)) (node (node (lf 125356406513796) (lf 11677319196) (lf 125356406513796) (lf 125356406513796)) (node (lf 34638576082975) (lf 134154579509356) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 855777391849898026) (lf 1892581) (lf 1892581)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1116991671687872540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 7674476113383164837896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 1098971775351783466) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3424585) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315218445) (lf 131952670539816) (lf 7315218445) (lf 7315218445)) (node (lf 57729796874249) (lf 7010501415318493364236) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 9002857882564526833714) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 100617462112403) (lf 17046683706) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 1098956382188994574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507124957392)) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 116008409726996) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 90163711967268) (lf 2023647) (lf 2023647)) (lf 8121032761))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 16643981340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019320927797406) (lf 7674593206973476683784) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443547845) (lf 9002857878166480322602) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3490127) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 113261375242286) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 9002776796880513089548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438324303) (lf 1044949469739221048) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697059465) (lf 9664225296) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286629) (lf 9298276011418640646208) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 738671709997269012) (lf 114912858316945) (lf 114912858316945)) (lf 66528306045013)) (node (node (lf 118757524668552) (lf 136349106503696) (lf 118757524668552) (lf 118757524668552)) (node (lf 94298575369917379513745432) (lf 122606686961702) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16711885001) (lf 936838887815708708) (lf 16711885001) (lf 16711885001)) (lf 17114833147))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 1144001175226892318) (lf 57727649128457) (lf 57727649128457)) (node (lf 614467) (lf 74774038904840) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 7248216112) (lf 1908841) (lf 1908841))) (node (node (lf 112159649513604) (lf 3440987) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015105904783) (lf 9298023803242437673012) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388872717) (lf 76973062160396) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411798191) (lf 1071960072790048828) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46730922074131) (lf 13087653934) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996881045) (lf 136353267253326) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745107) (lf 1044916484390125588) (lf 1745107) (lf 1745107)) (lf 139104933028021)) (node (node (lf 999886538786652302) (lf 7379508360984463310872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860061) (lf 5570494512) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056415) (lf 765703203366191142) (lf 2056415) (lf 2056415)) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747488267) (lf 7084333443002902364200) (lf 32438747488267) (lf 32438747488267)) (node (lf 7822338331541218279556) (lf 639588116658765836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388489) (lf 1071971067906097200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695688745) (lf 9298023804341949300790) (lf 62125695688745) (lf 62125695688745)) (node (lf 990904631520952460) (lf 738668411462385678) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856913489)) (node (node (lf 954862087250813074) (lf 14228676692) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730988573316399126) (lf 122604673695752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729171) (lf 6272640672762163413028) (lf 729171) (lf 729171)) (lf 8523800631)) (node (node (lf 319523) (lf 9150539907251877609496) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 127558314950712) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353229) (lf 855775192826708006) (lf 16980353229) (lf 16980353229)) (lf 8389599345)))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 1135007169977434140) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117047) (lf 6272559592575707807752) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 8781451913285289263146) (lf 1990851) (lf 1990851))) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094042125) (lf 810743594331045934) (lf 4094042125) (lf 4094042125)) (node (lf 99135754527527676485877768) (lf 747674507178983436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 9003056040948131495986) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 1089971177462849682) (lf 8855355995265201438784) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8781650092016033906830) (lf 846754799298215950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175136976)) (node (node (lf 1677893641) (lf 819734300911386640) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136297) (lf 1004396186398179364) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 1044925280483147812) (lf 2023575) (lf 2023575)) (lf 1121531563521933528))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 1135043453861691420) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 6936741458422261956616) (lf 4362592305) (lf 4362592305)) (node (lf 7449944167) (lf 1098971775352274986) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3424597) (lf 42333143932939) (lf 42333143932939)) (node (lf 25841409253391) (lf 136351119769646) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 855760899175481356) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 130849266565176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114358941237388) (lf 10200834072) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864341) (lf 131954818023496) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 765693303735009300) (lf 132505178579145) (lf 132505178579145)) (lf 64328208916533)) (node (node (lf 3959676955) (lf 900803493189877784) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 93464058855466) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 1098968476816965668) (lf 761931) (lf 761931)) (lf 17114816747))) (node (node (node (lf 2617368583) (lf 3244337) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 9298023791147809767454) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 8560136001704948105224) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 882808885621522480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 3228003) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 113261777895476) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 7674692288364302270476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372026984762366017742) (lf 1071971067906326608) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509573) (lf 1116999922052169780) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675319574676) (lf 136353669906516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 801722101290909716) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 8191210140077751713934) (lf 7527091320773662916632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 122608163455024) (lf 68723839311901) (lf 68723839311901)) (node (lf 2056395) (lf 846767993437683750) (lf 2056395) (lf 2056395)) (lf 140204310388927))) (node (node (node (lf 79791760605869320014209028) (lf 3473723) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128654538793098) (lf 9371729708147047514152) (lf 128654538793098) (lf 128654538793098)) (node (lf 1630279) (lf 6272559594774731063308) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 130849266565168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198713999) (lf 3277173) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288670225) (lf 136351656640566) (lf 3288670225) (lf 3288670225)) (node (lf 61028331806735) (lf 747675610717143054) (lf 61028331806735) (lf 61028331806735)) (lf 62129856716849)) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1004392886252634124) (lf 105015642742935) (lf 105015642742935)) (node (lf 679959) (lf 7674593222366639472676) (lf 679959) (lf 679959)) (lf 16712130791)) (node (node (lf 88255274414891845003001860) (lf 139648178307096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356211743) (lf 855787289669255228) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 8560136018197622521894) (lf 778271) (lf 778271)) (lf 1729450434685173824)))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 138546787074076) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 105015642808479) (lf 666607518889443336) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 882798990016839722) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3440973) (lf 5033287691) (lf 5033287691)) (node (lf 7315365925) (lf 9150404811357684154414) (lf 7315365925) (lf 7315365925)) (node (lf 128107132035269) (lf 8781397853597086302220) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389533805) (lf 882808885621522488) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286643) (lf 116561118134336) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523155985) (lf 7231970431693979353102) (lf 44535523155985) (lf 44535523155985)) (lf 16577880243)) (node (node (lf 84628054252196339615170568) (lf 7527136352371890192400) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023605) (lf 116009483042852) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 801730897383931940) (lf 8120901717) (lf 8120901717)) (lf 136905708339416))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 8855220868584682405918) (lf 31339370061861) (lf 31339370061861)) (node (lf 532537) (lf 846751500763267080) (lf 532537) (lf 532537)) (node (lf 16577798375) (lf 1044932977064558640) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 9150404814656219037748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 1071933684510490636) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 8781505966376422457404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82814444134824463330082835) (lf 286748) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 113263388508236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080978823360118984) (lf 765693307761541140) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 139104933028083)) (node (node (lf 1946329101) (lf 1116976278524887064) (lf 1946329101) (lf 1946329101)) (node (lf 4362575931) (lf 950367284923760682) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 855774096402137124) (lf 1007643) (lf 1007643)) (lf 114852565098911132447113276))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580068) (lf 116558836432926) (lf 127554691580068) (lf 127554691580068)) (node (lf 97926681115941660810297348) (lf 7674701293364533772296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 1071960072789655600) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 25840603750407) (lf 3309929) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071952929991475342) (lf 136351522422836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114897932) (lf 7674701295563557027852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372026984762097385646) (lf 1099009158747635820) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 81371108671508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298276040563618513108)) (node (node (lf 2080579601) (lf 1116976278525132824) (lf 2080579601) (lf 2080579601)) (node (lf 139101174472885) (lf 134154579509296) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241820749) (lf 91266713255974) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094042155) (lf 11274764328) (lf 4094042155) (lf 4094042155)) (node (lf 13893181639) (lf 666609717912698892) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 855781789896474674) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198828687) (lf 3408249) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703057) (lf 1080969471201902650) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 6936741461720796839950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584194641)) (node (node (lf 3691241495) (lf 17046683683) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161174) (lf 122604942196748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 765702099828031524) (lf 1777875) (lf 1777875)) (lf 17114783975)) (node (node (lf 125356406538405) (lf 1134993975837704220) (lf 125356406538405) (lf 125356406538405)) (node (lf 34638576148527) (lf 122609506025552) (lf 34638576148527) (lf 34638576148527)) (node (lf 843877) (lf 801734195516145706) (lf 843877) (lf 843877)) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1135019264605519900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 864796144030826654) (lf 6936714436824497684488) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564517) (lf 1098971775351849002) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865974057385996) (lf 8855301942174068244526) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 128107668971721) (lf 6936741460621285212172) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 882809985133166648) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 107212047613968) (lf 3288473609) (lf 3288473609)) (node (lf 33538661834789) (lf 136352327729216) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535388905489) (lf 6272631656766815633428) (lf 44535388905489) (lf 44535388905489)) (lf 68727329415253)) (node (node (lf 972861642219094152) (lf 112159850332176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 116009483468836) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 801730900873592868) (lf 8120901657) (lf 8120901657)) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3375405) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953567420) (lf 846751500763332616) (lf 12953567420) (lf 12953567420)) (node (lf 16040911015) (lf 103358120001584) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174300680324) (lf 3490135) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943849737030778894) (lf 7822284277342989189172) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8634004080183119200394) (lf 801717706734059532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 882808888305942588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 138551552344092) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 138552156323916) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080978823225868432) (lf 81367618945044) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 139104664576181)) (node (node (lf 4228112399) (lf 7822176175558769311768) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 116009886122026) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810635) (lf 765703199876530214) (lf 1810635) (lf 1810635)) (lf 139105000128700))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 8781587002582412951560) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 1071961172301299760) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477615) (lf 1116992771199549494) (lf 4362477615) (lf 4362477615)) (node (lf 990906280989769924) (lf 6125057700878335901710) (lf 990906280989769924) (lf 990906280989769924)) (lf 7584211053)) (node (node (lf 117110136316053) (lf 13691805772) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 139654620758136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 1044916484659019796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298276040562678857908)) (node (node (lf 4362313753) (lf 109961363914776) (lf 4362313753) (lf 4362313753)) (node (lf 16912982196) (lf 122607492759602) (lf 16912982196) (lf 16912982196)) (node (lf 6241755165) (lf 6936777503711955402790) (lf 6241755165) (lf 6241755165)) (lf 8523849793))) (node (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 2885984269) (lf 112161460944936) (lf 2885984269) (lf 2885984269)) (node (lf 8486430125394151096454) (lf 738667307924226060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 1071954575231483954) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466419) (lf 14227767354) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 78069084061710) (lf 114912858267791) (lf 114912858267791)) (lf 62129454063665)) (node (node (lf 10268893319) (lf 83572547584016) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 122605076840462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777815) (lf 7010528450110397169700) (lf 1777815) (lf 1777815)) (lf 8121147509)) (node (node (lf 1368103) (lf 1080959575597105180) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 5239505895649074839560) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 882798990016774186) (lf 1925349) (lf 1925349)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 864791188308672540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216607263) (lf 6272532570977943535624) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 801734195918815274) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042149) (lf 136350717116456) (lf 4094042149) (lf 4094042149)) (node (lf 99135754527527676485877828) (lf 738667311950757900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 855781792983531570) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945179827) (lf 109964048269376) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 801718802756026382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175186152)) (node (node (lf 12282224791) (lf 95667175669776) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 950350791846445092) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 846766893926055972) (lf 1826967) (lf 1826967)) (lf 113643491687329514818043960))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 16912449564) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 8560036922513145774088) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 855777394937020458) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3539279) (lf 13624500363) (lf 13624500363)) (node (lf 26941189316623) (lf 8855364992568851546158) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 801717702841729036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438291535) (lf 1098992666072973368) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697043081) (lf 13087408144) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524332597) (lf 112163608428616) (lf 64325524332597) (lf 64325524332597)) (node (lf 132505178595529) (lf 9002749779680795328532) (lf 132505178595529) (lf 132505178595529)) (lf 66528305913909)) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 122606687027238) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564270233) (lf 1044925280483213348) (lf 14564270233) (lf 14564270233)) (lf 16980599027))) (node (node (node (lf 1006706695) (lf 3522863) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 7822284265248361283614) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 1098953083654176776) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 130849266139184) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112159850864772) (lf 3490139) (lf 112159850864772) (lf 112159850864772)) (node (lf 131404458746027) (lf 109963242962996) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928820162573) (lf 1071933684510556172) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452495) (lf 1098981670956924988) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509587) (lf 1144021519413788718) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 138552290541646) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728707) (lf 81371108605972) (lf 1728707) (lf 1728707)) (lf 136905641205973)) (node (node (lf 999903581552459926) (lf 98966247473176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221977629) (lf 14160429104) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728715) (lf 8781415882289246978086) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361715851) (lf 7379481348182792060968) (lf 129204361715851) (lf 129204361715851)) (node (lf 8412634141899923931268) (lf 6936615359831718608908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 127550597431344) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431687) (lf 3178869) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622097) (lf 112162400469046) (lf 35737416622097) (lf 35737416622097)) (node (lf 990906280989720716) (lf 8781388847497343172622) (lf 990906280989720716) (lf 990906280989720716)) (lf 62129856913457)) (node (node (lf 7822230218758660702340) (lf 16107044899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 122604673761288) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 747687701318516772) (lf 974937) (lf 974937)) (lf 7986798647)) (node (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (node (lf 35738356244511) (lf 14160855096) (lf 35738356244511) (lf 35738356244511)) (node (lf 138553297895628) (lf 936839987327336486) (lf 138553297895628) (lf 138553297895628)) (lf 8389599297)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 105557411708956) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691307167) (lf 666607515399782408) (lf 106115691307167) (lf 106115691307167)) (node (lf 1089999768121016514) (lf 9002812842170206535722) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7379454317793297612932) (lf 3342667) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315365937) (lf 98967723868206) (lf 7315365937) (lf 7315365937)) (node (lf 99135754527527676485861384) (lf 747674507715854348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 1071954575231909938) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 3408255) (lf 44533509398543) (lf 44533509398543)) (node (lf 133052988022930) (lf 9150503900445091135552) (lf 133052988022930) (lf 133052988022930)) (node (lf 1712209) (lf 1044913185855307790) (lf 1712209) (lf 1712209)) (lf 7852679219)) (node (node (lf 3825410069) (lf 100065222246416) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 116009482977316) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 90167201628196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905708437736))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 92369580261406) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575929) (lf 7674611221371986198536) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 97860293378096) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3473749) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810471) (lf 138550143057966) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 882782497342357516) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 134148204101688) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114358941237384) (lf 10201096216) (lf 114358941237384) (lf 114358941237384)) (node (lf 64324987297813) (lf 136352864600136) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 6567806583544469602324) (lf 114912724066449) (lf 114912724066449)) (lf 112434676557187077582389300)) (node (node (lf 10671579283) (lf 918817891967795224) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 116009885696042) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 846766897147379748) (lf 1007709) (lf 1007709)) (lf 1144052860663513322))) (node (node (node (lf 9597689991) (lf 3162419) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 846751503984590856) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820840) (lf 936852081955274800) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 8560136003903971360780) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9372026984762366017710) (lf 1071984262045859944) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 138552693194836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 801722104780570644) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 2080612377) (lf 100065759117336) (lf 2080612377) (lf 2080612377)) (node (lf 4094074909) (lf 116011227922480) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 882796790993518630) (lf 1663131) (lf 1663131)) (lf 1148555360443678942))) (node (node (node (lf 84122371432583) (lf 3506491) (lf 84122371432583) (lf 84122371432583)) (node (lf 15704875146) (lf 98967321215016) (lf 15704875146) (lf 15704875146)) (node (lf 5302198343) (lf 666609713886167052) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803273) (lf 134148204101680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 3342709) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703081) (lf 138550679928886) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 8781397854696597929998) (lf 61028197556239) (lf 61028197556239)) (lf 7584194665)) (node (node (lf 2080579607) (lf 16643981379) (lf 2080579607) (lf 2080579607)) (node (lf 135802505322663) (lf 950352989259120652) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 8560036937906308562980) (lf 581655) (lf 581655)) (lf 16712130743)) (node (node (lf 99517145063557) (lf 864777994168942620) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956087) (lf 122608163848252) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 846767996659007526) (lf 1827023) (lf 1827023)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 1035927981531660455) (lf 12885426204) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 140200551833775) (lf 6125057697579801018376) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258181) (lf 1044928579018096682) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 7315169293) (lf 11677417518) (lf 7315169293) (lf 7315169293)) (node (lf 114912455598217) (lf 765688905688498188) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194637) (lf 1044938474622779448) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 3244417) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 9150539929242110165056) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 8560136005003482988558) (lf 62127843434569) (lf 62127843434569)) (lf 16846315699)) (node (node (lf 84122774184073) (lf 105562780467216) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 122606552809508) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 6936777502612443775012) (lf 5973385241) (lf 5973385241)) (lf 136905574121688))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 98966650126366) (lf 26940786647049) (lf 26940786647049)) (node (lf 532529) (lf 936823494652854280) (lf 532529) (lf 532529)) (node (lf 15638257863) (lf 97863783039024) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167620109) (lf 3408215) (lf 5167620109) (lf 5167620109)) (node (lf 91277957943850287122169894) (lf 9371765743541136310324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 1098955282677366796) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058063) (lf 9002866895261339729980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 548892) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 116561923440716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 941365585509941392) (lf 8781415872393642328084) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641320661)) (node (node (lf 85837127663780156267462668) (lf 1134990677302804504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 950373881993625642) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608356753915930) (lf 9002947946860493013028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139105067245757))) (node (node (node (lf 13355835527) (lf 3506485) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 131951999451166) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115943859833552900) (lf 7674728314962298044424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 1098981670956531760) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789794823) (lf 3342697) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176664260750) (lf 138550545711156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 1071933684510982156) (lf 114912724082829) (lf 114912724082829)) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 1080971125838446656) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 1098959680723943444) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618513076)) (node (node (lf 4362330137) (lf 1134990677303050264) (lf 4362330137) (lf 4362330137)) (node (lf 12886450356) (lf 846774592051052594) (lf 12886450356) (lf 12886450356)) (node (lf 8389369941) (lf 1071947978161651750) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288686605) (lf 105564391079976) (lf 3288686605) (lf 3288686605)) (node (lf 13490512007) (lf 9002677717688710758412) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 936846584397103154) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446953) (lf 1135012667535654970) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929432590) (lf 8560054940210190172174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584194609)) (node (node (lf 3691175943) (lf 17047249022) (lf 3691175943) (lf 3691175943)) (node (lf 1107986125593821334) (lf 1098994316951322636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 6567806592340562624548) (lf 1827033) (lf 1827033)) (lf 17114783927)) (node (node (lf 125355601207428) (lf 783718697226534940) (lf 125355601207428) (lf 125355601207428)) (node (lf 34638576148511) (lf 1071979320820219984) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 93462246850602) (lf 942183) (lf 942183)) (lf 3293443)))) (node (node (node (node (lf 873778601320824964) (lf 3490077) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 1144019871287656622) (lf 8560027915313891016712) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443580645) (lf 7231970447087142141994) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 3408207) (lf 10403045515) (lf 10403045515)) (node (lf 11068532865973654683660) (lf 9298023799943902789678) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 128107132035209) (lf 7010528436916257636364) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574799) (lf 1071961172301299768) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398537) (lf 878307490117713936) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 138551351017536) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 738671705970737172) (lf 62127843418129) (lf 62127843418129)) (lf 64329148440629)) (node (node (lf 118757524684948) (lf 113259361976336) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524816023593) (lf 122606553235492) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 9002812838871671652388) (lf 14564368585) (lf 14564368585)) (lf 8523833403))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 9371765731446508404766) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581246) (lf 882780298319167496) (lf 1581246) (lf 1581246)) (node (lf 16577781927) (lf 104457765847088) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 3539287) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904807) (lf 105565196386356) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 9002812825677532119052) (lf 1679437) (lf 1679437)) (node (lf 132507191861423) (lf 936852083834486844) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12013756563) (lf 13087522846) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 139651667968076) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 846758097833033748) (lf 696403) (lf 696403)) (lf 134706483601589)) (node (node (lf 86441664369572064459407374) (lf 92369177608216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860085) (lf 1098994318964588586) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056413) (lf 6936741474914936373286) (lf 2056413) (lf 2056413)) (lf 1139548161054572732))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 3959808043) (lf 6641611585233067819048) (lf 3959808043) (lf 3959808043)) (node (lf 117111747289221) (lf 9002947931467330224136) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915945) (lf 107759387836464) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96216999387275) (lf 3285391) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 1144014369366425654) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 6272631653468280750094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 1080976073842098252) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 8781695095570539806740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 4362313745) (lf 112160387203096) (lf 4362313745) (lf 4362313745)) (node (lf 138551351550132) (lf 1098994319501459506) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389369885) (lf 7010564480006927826982) (lf 8389369885) (lf 8389369885)) (lf 8523817073))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315218469) (lf 113260972589096) (lf 7315218469) (lf 7315218469)) (node (lf 1646665) (lf 6567779557548658819084) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 1098976173398360114) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32439284441139) (lf 16107044922) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 846754799298150414) (lf 131405666967695) (lf 131405666967695)) (lf 7583965233)) (node (node (lf 12282175639) (lf 8855121781696298680336) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 1004392886789505044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 765702103854563364) (lf 1728711) (lf 1728711)) (lf 8121131113)) (node (node (lf 30239724216359) (lf 1135002771930857500) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 630578717843881992) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 1044928579018031146) (lf 1990885) (lf 1990885)) (lf 3178761))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 12214255644) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691372719) (lf 639585917098639368) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990891) (lf 6936777505910978658346) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3539273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288637453) (lf 138549740404776) (lf 3288637453) (lf 3288637453)) (node (lf 99135164195684672269221896) (lf 8781388846397831544844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1044932977333436466) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 3506557) (lf 1140973577) (lf 1140973577)) (node (lf 100067639189650) (lf 9150485886046581620800) (lf 100067639189650) (lf 100067639189650)) (node (lf 8781650092566125297806) (lf 6936777490517815869454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175186128)) (node (node (lf 12282159239) (lf 8855220860888101011472) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 1004393987374891044) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 855774093315014692) (lf 2023623) (lf 2023623)) (lf 136905775554793))) (node (node (node (lf 4630585349) (lf 3473695) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 17046683676) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592317) (lf 765686706665242632) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 882798992701292586) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 76969572433932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 127550597431352) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724123619464) (lf 878288798956634136) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 113263120072776) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858284177) (lf 747678905225494548) (lf 114912858284177) (lf 114912858284177)) (lf 68727329300565)) (node (node (lf 2080612379) (lf 139647641436176) (lf 2080612379) (lf 2080612379)) (node (lf 94902964506261946789871642) (lf 116009885630506) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711884953) (lf 90167201693732) (lf 16711884953) (lf 16711884953)) (lf 16980599019))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 105563719991326) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630403) (lf 7231970428395444469768) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 134148203675696) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 112162266251316) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1098955282677432332) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 1044949470007853136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 954870335466537012) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 139651802185806) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990867) (lf 1071938082557001748) (lf 1990867) (lf 1990867)) (lf 136905641205941)) (node (node (lf 999903581552459918) (lf 9150395792063801491480) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311925) (lf 14965735472) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 801731996492890150) (lf 2056403) (lf 2056403)) (lf 140204578889919))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11678343306) (lf 7600842277067709333544) (lf 11678343306) (lf 11678343306)) (node (lf 8412670170696942895236) (lf 8781289767206029213708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 1071984262045827120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 3195253) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446959) (lf 116560447045686) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 6272640660667535507470) (lf 1695823) (lf 1695823)) (lf 7584211025)) (node (node (lf 954862087049461892) (lf 16107044931) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 950340894631034892) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 747687701855387684) (lf 729111) (lf 729111)) (lf 16712130803)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 69823350956091) (lf 14966161464) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1044926379994841126) (lf 778319) (lf 778319)) (lf 8389533761)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 127004935774343) (lf 475164) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200686117039) (lf 6936642379230459625480) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 846770192461004842) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315267597) (lf 819750793585803310) (lf 7315267597) (lf 7315267597)) (node (lf 128106595147973) (lf 6936723446222775697420) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498567338) (lf 1098976173398786098) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 133053122240658) (lf 113262583201856) (lf 133053122240658) (lf 133053122240658)) (node (lf 44535523156041) (lf 1071934784022183950) (lf 44535523156041) (lf 44535523156041)) (lf 16577896691)) (node (node (lf 31337759285257) (lf 9150404794865009737744) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 122606552743972) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1071946878650023972) (lf 1777753) (lf 1777753)) (lf 136905708437720))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 9297915704756752678942) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575921) (lf 801715503818473480) (lf 4362575921) (lf 4362575921)) (node (lf 7449927719) (lf 846774590507466800) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3490133) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810447) (lf 139649654702126) (lf 61026049810447) (lf 61026049810447)) (node (lf 99740291179273090748661770) (lf 936825693676109836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090831) (lf 8560145037491505184828) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114358941221000) (lf 13087473688) (lf 114358941221000) (lf 114358941221000)) (node (lf 93089501971846011145191444) (lf 138551887888456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579089) (lf 765693304271880212) (lf 132505178579089) (lf 132505178579089)) (lf 112434528969722038816768052)) (node (node (lf 10671579275) (lf 954846689523630104) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 93464864161834) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 8781496945983028166692) (lf 1007699) (lf 1007699)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 112160789856286) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336097181701) (lf 8781496930589865377800) (lf 42336097181701) (lf 42336097181701)) (node (lf 108807456308923179341512744) (lf 1044938474622779440) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458745999) (lf 9150539922645040398388) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 846753703007846412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855513644349823500462) (lf 1099005860212736104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 1597498) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9002812830075578630164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664330421)) (node (node (lf 2080612369) (lf 9150404799263056248856) (lf 2080612369) (lf 2080612369)) (node (lf 68723570810909) (lf 127558314950704) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056347) (lf 936839987327270950) (lf 2056347) (lf 2056347)) (lf 1148555360443547838))) (node (node (node (lf 92918464454791) (lf 3522875) (lf 92918464454791) (lf 92918464454791)) (node (lf 128654538793098) (lf 819747495050919976) (lf 128654538793098) (lf 128654538793098)) (node (lf 6912811079) (lf 6567707499954620760076) (lf 6912811079) (lf 6912811079)) (node (lf 136905372803241) (lf 1099009158747635760) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477585) (lf 139650191573046) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465414) (lf 765690005200125966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129722695761)) (node (node (lf 3691192343) (lf 16644595832) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 76971384438796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 747687705345048612) (lf 974871) (lf 974871)) (lf 17114783987)) (node (node (lf 125906229469349) (lf 10603446300) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956079) (lf 1098981670956720188) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 8560226090190170095654) (lf 2089183) (lf 2089183)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487942) (lf 13422362652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 140200551833759) (lf 738665108900970504) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852630117) (lf 93465736577066) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 7315365901) (lf 1116988373153038382) (lf 7315365901) (lf 7315365901)) (node (lf 128107668906181) (lf 6567806579146423091212) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501005) (lf 103361341259832) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 3342721) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 9298113881832055013440) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 846754802519474190) (lf 44535523123217) (lf 44535523123217)) (lf 9224480056519836713138)) (node (node (lf 119307280490633) (lf 9150449830861283524624) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119913) (lf 1004406082002976804) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 7010564478907416199204) (lf 8120901705) (lf 8120901705)) (lf 2056315))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 9371756724247253647390) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953567420) (lf 1044909887320358920) (lf 12953567420) (lf 12953567420)) (node (lf 15638257831) (lf 1071954575231434800) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3424599) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 12080070708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772278987) (lf 801717703244398604) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058031) (lf 7674728343549600366652) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 131955086458956) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823360118928) (lf 9002776801278559600660) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 136905641320629)) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 1004417077522071594) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 1098968476817391652) (lf 1827037) (lf 1827037)) (lf 139104664395965))) (node (node (node (lf 11208417415) (lf 3522869) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 136350046027806) (lf 127554691580040) (lf 127554691580040)) (node (lf 117111747322053) (lf 8560226073697495678984) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404873) (lf 1044939574134423600) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863667727) (lf 3178861) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 139650057355316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 1098955282677858316) (lf 114912724033677) (lf 114912724033677)) (lf 1974385)) (node (node (lf 99516071190661) (lf 1144021520621748288) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 139654083887216) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 8781505944386189901844) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618382004)) (node (node (lf 4362330129) (lf 105563317338136) (lf 4362330129) (lf 4362330129)) (node (lf 138551351550132) (lf 846774592856358962) (lf 138551351550132) (lf 138551351550132)) (node (lf 6241820701) (lf 1098969576328527910) (lf 6241820701) (lf 6241820701)) (lf 8523849849))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267627) (lf 8855301938875533361192) (lf 7315267627) (lf 7315267627)) (node (lf 15503843527) (lf 6125057699778824273932) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 1044932977064607794) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 13690830906) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405666967755) (lf 8781415869095107444750) (lf 131405666967755) (lf 131405666967755)) (lf 62129722499121)) (node (node (lf 10268893331) (lf 1135039060579942512) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 950352989393338382) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 765702100364902436) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 1026919682362613892) (lf 11274616860) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 69823216705591) (lf 130856849883244) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 846770192460939306) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 14227767324) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019871287656606) (lf 747672308155727880) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 8560136020396645777450) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3440975) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 7231889365801174908940) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574767) (lf 1098982770468175928) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724190736521) (lf 918841536031588368) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 139650862661696) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 6567779561946705330196) (lf 62127843385361) (lf 62127843385361)) (lf 68727597867093)) (node (node (lf 972861642219094152) (lf 116557896908816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023577) (lf 1098994318561935396) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 846766893926121508) (lf 16711885013) (lf 16711885013)) (lf 8255332411))) (node (node (node (lf 13221666949) (lf 3506477) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 954849988058759198) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581244) (lf 936823494652919816) (lf 1581244) (lf 1581244)) (node (lf 15503777959) (lf 114354578456624) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 8855301945472603127860) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 846753699786588172) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485263) (lf 1044938474891575356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 116562057658446) (lf 134702322573477) (lf 134702322573477)) (node (lf 942163) (lf 855765297221992468) (lf 942163) (lf 942163)) (lf 139104933028069)) (node (node (lf 105014032031887) (lf 6715398552731947221016) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124061) (lf 116010422517808) (lf 4094124061) (lf 4094124061)) (node (lf 1810587) (lf 7010528451209908797478) (lf 1810587) (lf 1810587)) (lf 139104999932092))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959775243) (lf 6715398561528040243240) (lf 3959775243) (lf 3959775243)) (node (lf 125908377182341) (lf 6124958620587021942796) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608430249) (lf 1044949469739221040) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431691) (lf 3342703) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703087) (lf 105565330604086) (lf 7583703087) (lf 7583703087)) (node (lf 936861435992506508) (lf 738668407435853838) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856946225)) (node (node (lf 810731505810817156) (lf 1135019269370642508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 1004392885984198664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1071938082557493268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523817079)) (node (node (lf 4362280977) (lf 113259898847256) (lf 4362280977) (lf 4362280977)) (node (lf 1564735) (lf 122608163455032) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 7674647266661679644710) (lf 14832804045) (lf 14832804045)) (lf 8523817025))) (node (node (node (lf 92919001391241) (lf 3375433) (lf 92919001391241) (lf 92919001391241)) (node (lf 4093992973) (lf 116559507521576) (lf 4093992973) (lf 4093992973)) (node (lf 57729796874309) (lf 738667308461096972) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052578913616040) (lf 7010609522600271380530) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 63225878470707) (lf 16643981370) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 1044913185855242254) (lf 131405532717199) (lf 131405532717199)) (lf 111225344864161882050265136)) (node (node (lf 10671546515) (lf 9663905808) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 950352989795991572) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 9002776810074652622884) (lf 2023635) (lf 2023635)) (lf 8121131065)) (node (node (lf 30239724199943) (lf 98959939239964) (lf 30239724199943) (lf 30239724199943)) (node (lf 34638307647519) (lf 630578718380752904) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 93465736511530) (lf 1876163) (lf 1876163)) (lf 3293449))))))
set_option maxRecDepth 524288 in
private def p29252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x727a1c1a1033a00c47a14f6986be3d9e1d58f6590b63d8e48088669ec314f4226854e90b3242c42c4f5f8d823d6a7aec46d1167242c45985709eb71dbc3b9860c9eb32444450c8e311413d5e29784e09eab1e8c3e747bd8e9e17843de4ae18ec20e045704f5387a610fa7a8c2fd034515760ad855c9e9f3b6400e4f4d8a5214227a5c76d0f1d3d26330860d1e8f1e9c3dc4f458c4207ca7a1c5f108123d0c02681c89e8717c42048f0d11ce06b400e4f418bc2157242ec8f710b9204647b88109e7f1dac3b3860c9e7b1ae42814f3b8bde10443e785cf03893ce63d587a90c193cde01b815f002e030a79ac5470f521c5a799c5430bbe1572798c5430ab9156622b85589e5f148c25884dc9e5b150c2ac4f2b82720c1a048c5ef08321aec3e9408f811e00240484c358cc230d2794c6c10d8e1832793c7370e8e1832791c7690bde1ccc39f87a31e453c9617e8e7e9e471f3478dc6ad0d661832788c5a703393c362f88409030a0712616c5a718593b8e0d780db03853b6e2d1866d0f252426485890898bb178c3df48ff920223fa62dc2fd0661316624688a99152314e4808880987f169c61f48ab91ee22aa624c901121930fe0bc819c987318c43e64c358ed217bc32a860d0f561ab43e64c2d82fa0672611c5430e8a3bdc3064c118e661cfc3064829919220a240bc901102d300e0be877506e523be3b488ed8e9223a62cf878e91cf06bc0e248e58bbe115c2ad48db813218fe16086d28c7b18fc31e858c91b31dd43e747318c7e1cc246bc607027a0c32468c04f042d233e01b80c290f700dc76c80ba909318dc42440c581461742060c0c100160312426c5a30b19212e2d3819e9093014c10d48098b16067a3fcc6230ea91fc609c83411da51fbe2d186730f211fb6463887a88eb11d400e44538882153422947958c3a19e23c6c03f0aae059a398c05904311a6638883088c570b2c10d46178ff223b2307c78d0af21e5222ac63b00a63b8a1a8c6070619053e34482688053180410d4003986a000c62c8277185a17ec1478c03000b02641364003986a000c624828d18b1000e61a88f91822053c0018005003e00a40fc8c0318b209dc616834518ba0cdc61c870d187e115410e8f11186a026405d80c3020212f462c826d0d021a2462d8edb04ce0a7c398860f05f2211c3f6884d06020d441a98c53057a308a0a7c8f9182230d462c828f04ee300c6168039013207e405d80c3020212f419b8c3902620d1462e870d03ca316430b8c3f0132115410e8f11186a053c13686810d12316c76d8267053e1cc430782f9108e212442587ed0fde1fc442688d911a20c0434c83530e3e18aa307c70d03ca185c21283d90f5e1a6439688d7070e183a398c34518ba0cdc61c870d03ca30fc22a821d1e2230d447288e70fda1fbc4268849119e0c0417c8353070e18ae3158c22829f12f43868c590c2e026422a821d1e2230d413686810d123b6c133829f029e0be421283d90f5e1cc434c88e911de236a0a7c1310e1a079442388490fda1fbc426880911ce053a62acf0d05f123e601e834303f11fce2ce855c8c1f1fb4426830088ab30d422a8f1b03e911567808c5508823c4461a860f0c4a316462e828f04ee0a346018c2d189200e4790809906860cdc6088c39187e030c2a6802d097a1fcc22a47c191f221323ddc7bb0b7a1f02234c44508d123ae02c858c91bb18c433c48798c6219da43ac87911ba23aa405c00b04d91fce098870d03ca21d443c87ed0fe6213440588eb029f0c04397838d029d3c8601c81f09e3f014c10b4f1d84260854008860104dd3c5600981669e230c4461f8f1518723b4462e832b1e2120be47c882e9e23304401e81391e213c6e01c8c59051e300a78cc0410c4e07da419c7f110653c5e01c81f89e2b0c4418b831918223174789c03d0a0318940fc4055888e0154280863908f53c460fc8f0f8bfa0c32786c82f11f2211a785c18706ed3c2642688f910c53c1e19b8c569e0b1114020862708c93c0e22280410c4e119a272c17d0b42068226fc4e50b76137a780c0410c4e07d277fc03901753bf634680a504d93b4e388830c9da31894388830d001a07e2465c7f1119617da62bc307061200342fe81f88c57092c1a28c5718ba1b94309862b0c993a862638b0c9043242c41040fd8ae2209447b88b681f703ec00880fc910b2214768467f8cfe12043c18ea0910b221436d8ece9da322147684c45808e18b410148858dda1b84769467f8f061df4622467d91c6221224bc67f0bf219f2247c497091e163277dc6890d9d3736345826a9b83370415582a51bf537066e682a31b813be677281cb095306bc00e44a3895215dc2514ef78d0e1a142e846538b4a0682328c901115117ce32985f30ca1029e0d780a69deb22ac47b8818899712b426548a38972142a3fdc7fb11453bce23985089de312c426d4eef8e2a0c32369c68904dd1b4636986010da13bb63ba84209dd7169c0d04ee99052232448941a383520eec1d54199834615ec0cc4ee7814609b2772c17f035a072a771c2cd04353b8630e867487670f241d98a0e9dbf0dec1f08ae185fa0d7a559c2fd07620cc24e3c9c715662b841bf8ac0938f27644e7837b138d2ace1c8838515653b762f38b429db7316c62c86df18693b6604b809b0ba13b5e2fd8ed5807a07e2185c1390615) (ReplayFast.packedGroup 6 0x22a82dc095017541662398502a0af05f40d050559dc62332829cfc30f7116c62d884cea0a30b1c77d504f810a0662826c0810331412e2568870901315e440450498a5e1c2a823c03b08c541162d38fd72079410e3378faca083188c233503f88da3be281ec5a7207719bc3c950398cde183a076c0ed01e20072778c5211de140de61c8678a06b01fc0cc50338f4640c63b487cc9f2f01fc0d047f78aee3e5a003c7f7000d40be334860ca05b189c234502b8b160682814c1790341409e2c3850aa04b105c0e24c59889a174c62c8550a04700ec23250218b16071280fc5d502921ca42a9501d830a1dd420b8372a037172c27150198eea105c3ea5017899e225440d50158026057a809c8a1104d40467e185d0a01f00d401784dea01b00dc05d47178966136a182c771060a1c5a33ec5710cfa122a805c60d096e1abc28148a9802e057a27fc8a90a9d12ee77b84ff097540262398504a00f12d426e500588da13c2801c03508c540060418671025e04b4251803b1fff025406148f5830e23d27acc03b018513be7ac84ee915b22544564c438316310a7fec4191efd3f1e2e9844d1f8e1542629c48518a613227fdc17f00393fe62e6850a9fef223448784f48eb7188c23247578eb617f43ab4ff5895a13c209fc17f027d3fce77b86ce9fa71e8c3e847f58fea17da7d4c7750f9d3e9e10382d69f27081c1bb4f0b84163c2a246c64509193d36344826c9e93010431381f89e7b1e8c3e64ef9895a13ba622cf2d1e6205742324c238c861212559c4b10a09245e103836e921707bc0f68468920300c401a855a91f701442c648f788b63cb247ac1810039238e26484ef1136223a46fc6551e91235639a8c22919b16847e948c98b4e3f22463cfa71f5123162f88ef891871d8c7c9487386f62aca3e2c5251e7911462f68f4c860308c462241e583ca0c02101c1e304051106220845089e3179c27845538a7a154a2a7c53d0a9d06f62f581bc89eb17a43e244f38bce13d2277c5e709dd07ae2f384f283c307840f5486f90e621ba41cc8731071215e43988569177232445d488b9192222a40ec8c9103912be47d84ae90ef23ec43b489591c6225241ec8e31079223647b888c917323dc47a485391ee214a45bc901116d04ce480813291232404448485192022142438c90b1171219648588648fef21c43fb48c190e2245a45fc87111bd22f643888d490fb21c443e4805918e20123ffc8c70ffd17de46685f68b6b230c2da48bb918a16d245cc8bf0b6922de46085b48ae322e42b848b5917a15c2446c8b70ae1222e45d8570911322d42b844af911212ba403c88b095d1fde44684ae8267201c09940078fee001a102c1e304093fc6134860704ce3fbe00b830c8ab316742ef85589fdb05e40e24c398bde30e27d8c5a71f613ef62d28fbc9de714947794ed18f463e22473c5f111cd0cfe19f8ed0914717b44514461888a1182233c44508cd1c5e2a38716827f152409f45618a8615822adc5430ab5157e2a1855e8977112425d4463888a118a232c44508c914162f6850488f7111c23d45078bda141a281c5ed0a0514262f685088a1717b428547d58bde1f523e6c5ef0f991f462f787d09fd705f477541c98be207220e1c5f1038507162f881c48f9f17bc3e747d38bde1f4a7bfc7a31efd3fa62058f549e6b1dbc79a4ee58be23b927f3c17703353e163c7860f1f0a1d9c7a44fb785c63eda7f2c7ab0f521acc61a8f270c1d072e2f881ca9fc712c42704fe18b463f7e336878a838f17c40e34fdd82de0d8261cc77318713f6e3a587391e353f66319867a9faf162c0ce4fd59ec6208a7e9c19d0342054c7b54ee38be23b8a7e8c08102f2194a44bc8c9112d3f3e23684cb090e314e62988909f9b188433c4fcb82fa067a7e4c7690f1e1e4c39b8c349f8f22a424240db81b6038400e4f6f8b3617747b74f7582b63dd27e2c14103393f0e3d387a50c193f0629184da910723dc4414fbf8e861eea40fc873103d3ef60bc808103353bce35e8ef29f771e8c7dcc4191f113ede0fe8dc89f6b1cec3a68f1a9f671db4624c7430f1d219e62488669f631db43c94faf8f3a0fdc7a84fad8e86183a7d5c1790be2039c09681c300da01d40d684a89f5317bc35c87cd0fa2161c3ba841b01d63d322aec5a10ab923662f8841711b13e9e2f886b901d21f342c38f4c9de717c47794fa581720072779c0f31de5154629e85509f4711b42454fa182823d062cf8f409f3f1e4c31a858c9f3b1da43c747f5800e231c3fa455d8e9e15727cdc53102593cf62398f3c9f331694040812f025a0254061803b006e12847cbc5890335204e33e8812915f2324457489b9216226a7cac02f01753e4e2008f7a9f231e2c79a8c349f1317bc7c44f418a863d027c7c53d0b26053439285d70aa515662a1855891cb150c4724f8d8c96165c0308f8b88da145c2454f898d761f427c3c57b0b161e3a7c2c76b0caa1e2a7c1c5e30f713e0604c8ca69eff17bc3b487ce8fe7150c2f0874f0fe53d063a08f408abb150c2f0855c9efb05e42f881c30342067406d81511ed5211643988449ef707f41b0484191c621027bcc5430ab93dbe29e81471edd3dde25885d086e31ce4306436f86de162c1b84f558eea3d527bac17d1ee716840ce4f558bde3d527b8c53d1edf1c7c2a94f6d8102194a7b5c07500da)) (q (ReplayFast.packedGroup 6 0x14c10949878bde261c5ab85ef0fce2c7a4c3c7d90fb62c62065c5ed0be2261c51980cb154945ee3ec8aa896cb1f6c5574b638fae2aaa5afc35d16be2d945b18bc696bf0d7410e8b8f172a089c11f8b8722ee2d7a5b2c21d043e08cc11a8ba522ee2d925b1c221047208741ae8ba322ee2d8a8bcc04f042545de02791758c6e085a8b9c5c30b6e1efa8b8c0d714f945be0ee8980a2db075c0e8897e8e5b186c386872c94730fc41f683e7147145662c2857522b145ae10b80150c1945860239160a2d31b5438251678fc21f9c5ae4205808e08128b2c7e516b9458e02582b122c318bc101515f824a09628aec7930f1e195479348bd917a20da8acc19d22b227dc8adc1cd137945662f88a2c97c718ec78f435d86ba2f8c5e3823717292f3e32382e3071639025ccc5a70f250d761ae8bcf04762e3a1aec23304822e621adc35d0ade0d6a8abc09f057e09aa43ec4951e09200643e8800a2ab0dfc84650cd881a43328a9c2830f650dae2c587cd0f9e18ec165836b043507060e0843ca2a30c9c18b8d80a29f453c19383171b35453e6d3831d1cf1453628885151649452e2cf85e10e823cb28a4c6b508ee140a8a3c45b09b540462f19010a28b126430f803508cd22b62c888ac813b04dc04e801ca287061420481c8a2831d843258784a27f168403a8159033543866548d85052a3942620c0350c3e12642324c258c8e191453c4c1f8072030a60ec1fd0802378a60bca5721c2288a60ac1fd1ba1088e1118da51ada08b460e42238446088411c8c24844731041118de6847b188c3dd4231846208dc1158243182908c6118823d044a307a118c231182d41f6344907ca27b00c4046513b8012004c0b051398032003c061513792de19144ac513583621742899c96912b214544b051318f0632fa897c62503e5215e0f48856a25b427c33b512b8d12001288fc27b1b05215e7c7814d1162215c19a4db784ba447a6bfcd7f1b6e09dc6c84c89991236dc1478d90a1af435c4e6512985be37e2893ca8d04ba2ada892c989039e28d2891c07b00e20072890c1cf148108c61188d64a23f0b646b9511795a62bfc17e8aeaa16f06ac85b83f5222d35d66ba911f1c6a09c46cd511f84ee09f46c04e8b802e059a6bace091be60a246ba4d4f930a27e40ec89c09a97352c6a78d9d0656347a6a7c329064e353a6a5ce7d1a960cb46c94e77a23e3a2c3bf8e76a23f1e0c3be8e7ca23b447463e82711949447613d82751b01446e64b8df3050e35d288cc03702cd445e42d8f63074d44562ed80b50369444e0568990a223253c4a6908d126d443e01f801ca21b17843a587b8a21701dc09751098822036a883c70b09fa1c12882c03d0082156a881c6050c121b3a878c52121e1440642382f8a1ff12e400e48e58b3a239287ec26b0d121c1a87dc0370076156a277c6a708da12b427784f481b743a406d50dda1ba0d8287cc25d1bed036e06d84a9a1d207240e38183095143de7ad87d281c70374071801ca1eb01dc037801ca1e7025407c50f18d7212c438485030cb219942c3866a9ebf1f3c7af87d09f8f17f4184488188da3f1c2428881112206cc26550ef89b6172c7c140e588f2039428250ed851235ea875c6070eb142ae04190aaa1d306b40bf81c4a1cf14c409750e5944a1f5c513413f835a04fa871c1ab077a1e6c865486187ea05cc85b81ab10c220a40de50e1839a279a62dcd3904e234b242ac55310aa316a86fc1d91345437615384f4a1673e3c0a683bb05fa42ca86dc287052a3512327c64f00ce234e3ff88d2a00314c480050d9805e02f20f5c4ad03d5435e0ec898ca1ab27ac3ee89e4a1a726843ee89a6a1a307644cf50cf8b961f427fdc1831ff5433607381c6a1970bf41fa8f67216d432620680e70391431e2bc857b1e7543162df85bd08224084861c4110f9d430620681c89ebb179c7ae50bf8d761c1233ec5e708da19f285bc173216d42f643788b4a1770bf41fa83bd1cfd42e606b9081a10206f2456c5d3089a22b285bc3f515c142d62a990b390aa0cc2858c2c704cd423e42a908ea15719c429884a284f342ac85882791bee0a4464a50b184e20a1c1428c9a84f309e413d8ca8a15742ac6c28c7b04fe35ca855d0ab18f20a2c6bc50af84e20a241428e20a15b09e413e8e50a15709d41398c80a15303ac0964ff788da3fda853c7dd15f918d631a86330b19316e1dc8c5aa14b146462c50a38b2a16444ed50a19f86427e30e87baa13b0bf44c6509b81d2070a84ccad10fba2b5a84bc5f10bde108a84ac44d0aa1424e3af876115dd42465a587d7169d4196226906490ab22bc42a508f877a316a846c16f06bf0bf41fb87631f5e3d941af508b810a05f432950898d761f4a843c76d1db5421640e886c82d3178c26d416382d200340b14fe58ed21f3c7f287d2919718dc10d48079196201a841c0f30a15420680984f2a0ff1484383507d813209aa83dc6bd20f3148428350778892174283ac6b90a0541ce20786c90fa541c63b68f9d08161e4c3e787d30e8e41be3188f38a0db1f3c3e98f9d0f261eac3d486310c3a1832335cf390f99197e32f866b0c191b1633987928d7f1b1435f860ca0d705347e35069835e03bc0e1506788f61632456c54f115a134a832c5d3099622b42a7506390e2223a830c79b10e1417e3118460896b12d4271505d82f6) (ReplayFast.packedGroup 6 0x111c2a2858ca3ab17bc2a185e10f463b627f3c5a102a63f9a485c90b04b1474e2878a1ca3a345b44f74d7f9afe474414482711c554746736827d1c053b3e7348ecf04ee38a28e7ccb50a9a31b28e6d1cd051e09d471351cd9cba0a0c6fd51cb8bf6180433d4fd78ae616040ce4e918af23f5a218c17b00b510be29490a8885b31cc634828918d910ae2bf854708530c341ba4427884e10b421484311c91109e2138e3d085e3a42213c42b084e38ea51ec3e5147911a625384a10c3e11a227fc7a30d761f32242c53d0ba622da035c4ff090901a60ad9034800301a4000806aa0c306ac83051c982fa3e5a7c9c4150eea05f47c951c382f601cc0cd51b9824a06628b5c7a308321f3a804c527201106e62f584ad08da121443f889b116606e42785141830a104c0e4450981d61b2428450958ba6425251ec3e107ce28f20efc1df12fd43fe1c59140a16f0bf485b50cb8356432a852c591214931662c88c58974b07445d250ad82fe070a812c271215904ce2a08132895f110c25749778bde25da80fc3d31f7d0ea631183a886d7015c1b54c1f8132307a789c18520493b262ca901e8f8b17bc3e24ec78e26181c30186cf0e2a1f52751c3491e251dbe284850708f243fa25dc7730ede3ce478d87d08143174405084ba91c712b44714e9382f206847718f6a92ef151422385a70ed216324afce97197e131c749495d92ba257c34a89769bdf01fc33c495d8d2e1a4c4ae491f816a247a692c769173130de207843c96fb3a8c72f82271bdd25167638e5f0dbe3b2249ccd4b1aaa0c5469248578d9a142a2d4c5cf0f7d0d762d4858c85c71a8434e8944844710fc0078dc1238a088c03f85ff1ea607dc49f91c30c0a020433d801b003206dc1d781b105c60d7449c896f1292258c392839710ad24e630585ff0c12181462d893886bb470c30585ff1b823d4c11191c500fe1814040867b127e003c0fb8019003606dc0d882e302ce2df2171c445089215142f085a11e5a1ed41ae85d0844747146e08445001e11242a2801b003206dc11190351ea610fc0b385e10b423cb40d881a10f6a16142e84223a38a37048e1800f0c12182c30285ff002a24fc1718f5303ee44dc33d8223043230dc8b551378a6246e2171c0150c0a37048e182e3186e08642ff8677127e003c1118f5303ed30de007801b02fa101c0cc81a1086e16841e9816685c7181400a82171b8217fc33b91c712d224fc4a1913705c6390461b822d1ba1471e22284470b4a12928e1c1b71b82470c21f51c5926e073c49251c38b4e11148a5800f003600640d891c307a6059c0ce51c3889215142c2858b0f1e1ed43db85d0a383003c00c80bb018605a62978168a37f0c548ddd1111c2e0a246fa511184e209f47214b7d929e24dc0d48015003600640078bcb03f20c341d789492222258c2eb814d237624bc5be896f0eb21c947c78d371a4a22c413d91bd903e06d25bec14d208a24fc0f48d2116fa0df48d7894ca377252449b894f002a006c00c800f179607e41868d75039a0bf421e893d08122532888c4450892151400d8019229617842ad856112de15d42bc857b0b421ed449785d1073206c48618975222210241b951ad8bde15142238e1d8eea46b24a5ce4b1a260a8c70e4947888a252c8a5894682d311142248168a373111422380810b4a12828dbc529236546d622284490bc6138a64ccca7198609dc64c51b38892111c83a51b18b4e3eca8d7c5a70a8a111c3b691ad82fa16328d5c18506ed46a62058c0298b71834430896f18b6254c3f089750ed217bc4a98545088e46a42d3858d02f20c028d4c92f234f076c49b51a58e86468e2d38f9c86030c0449b4dc1925e347e0e6893698b71834430896f088a003c00d8019002a10fc21e8dc1081e101c4ba894f061e25343ec897122960f4c4b18167126e2f2c0fc8949029a0bf462d8d1e9b8321844b78019128637044b8894f04de44d6349825d22070b7c6ff4dc1888a003c00d8019002a452c1e98963126e2f2c0b38949129e097416f814d1a55218600c87e90fba25d44a9843d0822103c49e826f128637048d188609b831f744ba87e912a61f8c4b8843d081e250c00a8fe90436104449e86d70892111c8818861018e032428289250a46149c4ad8959087a103c4a184110f4617bc22284490a8a006c00c8dc1089a258c2f0913490c31fa44a987dd12ea1f8c4b8843d129e104449e8fe9129a21847a98948a347112422380c701ae142c4b0423181be12e428242238462088a1d4c55708cd0e9e1d485b3074d40be32e902ea163027c8584bd1802202ea5cbcb9723460a145e851a3a3462e3a5e8c29317a1468e1468b9ca3431adc358860ca33f10841038374a33b1f7452a519b8012002c07f5199955e2aac3ee8aa8a32b099c134800b2329465e3c18c168603074449e41e383c60c02043c04f010d2fb609280ba979709b4304801c972f2fb45e58289172d46562fd81f4a327026413351918c4200e40fa518f83a2296a8c6c1db136d462e2198435178d46265e3828f17cd20b631b82148c2f185c4165187868e1e3a8c2c621049e460e01981f4a2fb09348be5181893a022a8bfc1d513dd2e960e689d6974718dc10c4987930e2c725cacb87178e2e3c1108ba2970f2e545c3823317492e56113821f172945f631b804f04312a9631d82149467))) (q (q (ReplayFast.packedGroup 6 0x41fc06052c78a92150c0b352c58bca17428ffc40908793de674883729d3305e477181c3025a06b47b54c81835605cc1fa81bc90ef1e8c46c43718bc244341b887b890630d248ff41e38c2a078c220887710610a161428c80864716847bc431b8d1609b2189c3131b3a3a0c1918e7c86270c4c6d883151d310c4e189831b1b554b0e17e837d1bb14b062048438a5231dac3b3860d18224a42870c6b9206536962d3878e9a43013c124808c998b360c6d2822b1acd0a4669083211b550a166628291050a0a1c6674291998a32c414890e0998b0a4c14a8289195132066628c8118f60a5c8704c81851a3202662cd8d190a0a2c6d64c6398c60aa466252bf8c7a419a95ec68b04d14aee8d08704a57317843d187b8a56f04dc0af4f7b8ec20e2c7bd52b58eea1f52959c77504de1a2c3e645b38b12070a2d7c6bd251503f62d985af01fa06f2958c17903910d46006800b06a209b2957c3070612004c301821aa55b2c1428f8b189efb3df40d68e92a5571da481e51db8d1a09aa333c18706e5196e333865b1e7123de3a2859f11ed28e628891da87d70fac51c41df83b6077a87fc59721fd3e262078f88a12b164484a51c38b4a470a856c1ad21594aa62f087b889df143c277506b8b2241aa7e7c50f1f9d21863028860a40b1da490252a78d761c1a813d0270fa54a96259868ea547167c3a08f4aa54319843c8439187220dfc571529f8d7640c2640c28f19014a763b58792a537188476a5299a3421c1a94bc6c92515230e1c488c2a52b40bc12c52938b3e3cca38dc71b0e4e17da948c6610c1d1a9634d82b48a13149c28440d181a21a943fa42318a4e08c2246c44d09194a3e34b84cea0ef151483b528d8d7241e231cc6390d9d3b1627184df096214e2711cec51c4609dc72a519f82fa467a945c0eb0a464a262588506a50f08242185079896241e27bbc5ed1eed117622e855aa0f712c483d49bf8816103c4df528585ba4a0e12e8df4a503192c245527f8eea102c3e950758962148483a527d89621f1293dc52920e949e623b8450a4ef178c7ab5275877e2bc2939c0e3024d49c61ea92669e9f16040bd8f4ea4df1a6c1694ee99dd206f27edc7a3221a3f6c936cf351e3549ae0bb8151033549a60a08550a4cf1e8c62e4fb58f46493c7da87cca27b44ec89e5265828e154a92bc0a924ad1c5e3d188c68cbf3b6406144a38bc614b4041855908ae1ce425187170cbd12ee25d87cea4c7210415b526194ea07a455e525f98723b843dc525d870e0e7c4e643a9807e0ea292dc25704a219940fc502b8af240aa45fc8bf106d48760ab921c8eb7156c3ad8f30a4b300f40f840dd81ba3b6409340438b4a05640215257824e04bc063850d09e1495635d92538a5e1c1a928c22922c114262398508a49f1e8c7c1524d81d61af4228524b828240d2243c46d0a1e121a924c17d1ed93e8e8048b0e9ef705cc1ff8f7a9027064c4098fa2a103145423680d721012ace2918ab2a48f01fc0975245881610f2840c3f90d424202921c85310d1490664c8283051e37d291fc077024d242e0418671121642aa91ec04d003948ee03a8198a47314bc09741e1804a078291bc07b246b055c0cc504789ae411a919c07f04a148c603f812ca45f14bc26f519fa33e0dca916c775245710543e74751825a14a450e445b8ea2116c2b05229917621b287dc4b10a46138222cc05301e9010e22c890121f64414021503f8a1e40fa7b8c5d51ee1489e8718a06a4331aec90c5225878a284a3fcc55b0ff23cc2911c5310e1507560ea89b0a4432a347c98a6c9d37113474d521f873a0e1c53851df904205cc0d583f520c206f425591de88d311cc2938468a43b3dac0cc521b8e9a1cec30645138a26132a75bceb7098e332a23ac44708e948663ba84150fa942263ba84152111485e3ba87cc87e31aec16943eb87e20faa90ac2f105b62aa2909c2db14d148463a6873b1e51483e3a58f309da3105476850138a22035c0de901323b515a6256889b10e215a477c51e98d7247a2906c03923d9482e31e8218a41317fc302867490930944424825890af181422386090892215a903c46b23bd481620790888ee30ddc1b787710619439e04090e6a05b0104816520388c6118478280350c3e0962900c88d0b6944b661c912ca3ff00f40fb50a98a4e42a28fec25d0d2a440a8fdc1390619310e109821500ae18f22d5cefd0ba101be037820b04a1134e12c865f23f1133626685ab09a5100e20183fd07ea2bba201cb0308062b62609cc13188547e612c82510c6e3b827b8c5931ee113e627c85d0a3ef15e42bd8372a3c315ec2bc91e106e947d62fd86070ea93aae2058fa8982706340c88c1287430e844e28397137906061b7837703020c32753ce431d4e1b947554369862a35321b3c36906ce16328f9c7750fa547c62ba85d09887310c6a950618bd641828f7d0e314e547b631281f6a3d747ac1fe8405152947ae58183f9155d0e861cc83a114d947a62948506a3cf0b644c251e58f461efa8f1c6bd01d6141a8f0c20b0039477e063850a846311cc11851dd809e022a875c6250ea92b762fd90ea94870ee451ec25d07590fae1f583e515b928e651c8a3d1485476e35081ea8b6316b42d84b178cb2199479c4ac39b1a40946ff4abb95861c8438f8aba95872b0c3928b16a3b309b42fd81f8a3af) (ReplayFast.packedGroup 6 0x21a442e82fd02e632041af836306fa458a778c5e11fb24c3c3a58f2c9bd3178c7784dd99bd2359c18f8dd8a70f0994169538582fa1fc41ba43418e220d029c1c17d03424c7c468538182f606829bfc76b0caa1e4a9bec40711a1373e1a2912e9b1335ac71f8de5043e368a6b5cdcf1b12089c6b54dcf844208cc6e748c382de230a9bdc40d08794de642c8ede8eef17848a587410c1e23a4222861f0ed6414a301c6030eee4dde1868372a5830f4c96053758bc2167c3a08f84a1671c941c090b2a21f02047b68073033205dc887506d8822431c83653738c3a41ba9b8c6ad0d1d423e3a792b89d931ca40a48ec906fe423a9b7d0c70f25196e3b485a30cb61e4a11bcde7046e37229b6c34f03fa0df417e935f1bb14dae17e837d1ce94da629684e0a0df1da4977906f0f9d24063b4890117314c863b493209e2b00dc78a53679b9633f41558df69f9f11347e7535f8bde2a9462185c7206140860fe935e88c70b2c552403f807e118a6eed0e9060e37727c4c4111f1202442e790209ecf3d9c1ad5365842a2a943b98f3ca6c707240e3858b0b9e430a9b0c2151466084c302800909514d7e1f98ddca0ef21a442e835aa0b3006400d81b120ed14962929058a6bb073c4cf47538c3a1d4c301867aa6b744bc3dd4f2587c23c92469c5e123c917ce39a8f1a808b0114240806711a617ca9acc03926a60d0c06080bb09b2005c0b3815f26af16847964205826208129aac62d0c99185e30b81e0a6a70d14280535180fe3baa9a7cf010abd4d360ed8a00a6834d0484a534b9e26173c80c534981ce45023cac76d0b4e3ec43ca878ea4af11b4256925709953e4603f8126914b1da47c84845908a22929a3c7a506094d160a38550a6870fec51e5341914e226c81f5265818e071a867c5d724c9409e8679026a67f1d24949533d802202f23f7c7690fdd144e2ed80af0a254cee2f085d0a673169c7be4c598c1e36943218c58a0cb165c38f9064a18305e486052f782f23b8c97b8f6aa66f16e42c65063a0c6132a990c40f0b4e4c8299ac28f189945de347921a9bc705dc7884da187f61a9c3ce84f499eb36846f1821f1c79339e27e86d0906318944184c058fba2a0a45ec7d9150d08e610e8221047608e46738cf522ee3012326c203117a193222bc5df08ae136a812c41901e61f542e585cf0a1616240e541e5863207927a7c0850ca538760bb81511e213166748902b0282017462c4dad85fa0dfc1848e70980f0c547474bfd82f2070a58ac10702062ff2560c5ef1c3923ee0bd88fa95770a0c6b9449195762c8c58a872915810146248805108f5078630d81e0909b301c0878c608c73163477b86388cf305f40bc841a89f305dc7a741bf837e13e2319d2bd029e1f32247c6330c6a123c233859f092d19de33c86770eda21326bccd79215e40946fb4d799b0a36b413b8d78a66703a48a15085815a4212998c1d913094cbe0d781c2a65b03042f18ed8a6570734518512d8f4644b26cad32b06320ca46ca532b9b3e0c7c7385329946207344e04eef88161dd46018eef0f9d3c265cc861d23451b162d386c4874b1c0448041e5874a3c240f253278eda0dca992cc2d1fd600c40b350b988da42e296dc41102f23fb496d81c8a647103421b52d9a5b20722990c7d31f3a1f3c3c986c70c3a3ce298fc407087928f60d483bf14790f063cd83c114794c763cd83c303520eaa98dc8d92633173c78953178e320d3298ac059042d240661a87a9206101ce0bd80730ca50ee61dc90b68eb724043ad52ef8ed21f4a976c2bf0c6e3c7a43acb19163e1f6458e472f8c3e119a229c54d08a621d439752eba5de4bac97687dd163d4c4e398821900ae1632988c95312e21f944b7530f89324c0a986caad15561f9454c51d18dd21bf437a8ecaa2df02ec04b81c293db27b48b68a15039e26524f6c9ed22de291a4f6d1d113d94c2e008800b01154c264d387d71349079638681e4840b0d4c1025307830a4ad4982c5cf03954c0e30f867aa43b43a490e80daa60303a42948e98a5ff0a9c1ad52fd8ec605cc0d583b90f3a0bf47b452fb9ea2421684281b4a5f305e40d08e9325ef048c803c1ad038511d60bd80e10385010e04085a50bbe115c472852d008612840a98475016e401a82ec19d20ba066297ac97b03ba275a979c98903ba2af284ec991213a262205fc019001e02fa311c62320450d061a0830aa5e312dc28552ef96362d4c3f08b5aa5db2c64975c7df0fd22d5a8e1c0090026059c8e152e9a37a22c2973c3071e5604ec0cd52e5826e06c2430c86112d14b8e04f826ea5c31f8c57452138fc629523e0c423087917d612c8253009e086a174c2e92425081641787c1040a17d40f248018c2a1204000880108814b7e3eb87e316ad2ad63af876115694b76208843c9e7705e43b48f3aa5b73cec2bc809ca5b3169c04ec1a1033a0134018809ca5af00cc96ac62103ed4b26964843ca5a70f6c21c52c9882210341ef80c725921a6c56b875f156e2a343ce84f5121a24447b1884125a64b5412e82baa5ab0a8421f83af075a06a450052d384ba0ada964d1ff25914b4604f8266a5934b2421f52cf87164b360fe82d91b914b2e81a807f11f20942964c3af0822426420683df156e2a348498ad70f3a28040d4825d075a3d8c48684f50d4e2b2c07480ef1312099c05682dd192a)) (q (ReplayFast.packedGroup 6 0x6a46f285a7088a468c3078f870f1e353c4ba864303421d744b1805d0a7a16442748173127a4e9c206825d0d4e0b6436a8e0089d311b42f3867d1116223448985b509d213d2882c93f001e17fc4a481f7258542f62d3876d185a4e0c9c28f4aa143169c81e858b1f2d379649b85dd0bae37927b9cf871e213a662e787b88993176429e844d0b22418444788a709921ec42a7456b8ad60c0273ec141262d15ae8d389611cd224bc71f89750f3a17c48d7894d12d205e42f38937076a06a473e895b095a176c74c89491f5e0dec436835f0ad622ea74cc5db13ea3c444b181410a7a21c440a91149cfb39dc3ed89709cef47048da4e698c12182c30285ff18b538fe0bc89769bcb11144b8914b12c502463b480909bbf167c3b691d69b571d246a7c5a1272132ae17e8e7c9273352c49c8317063a36aa606c24f25ad2ffe3b685f1030a475a03cc0b900f204ba5eccbd9050e09ec6fc4bd9995609c464e45a98b7e16a25becaaf07c62c0a535ca6b16b52a3e85087be95171b9c37486db1cc129ae8b28b1e94cf17847a38f2d088a1832532c5e11e592986720877f1cd129763c18e46902300f41a181f0900f0cdc8ec435586aa0d04206841122f62aba1aac341081a2aa41aa840d08221f74557435586aa1034556840d0eee2aaa1aac341081a2aa42068411155e1f741aa8409081a10445488a95130a2ab45558f53151a0bf440389c102f2169c78890291e5600c44fc8167002e02b417980bb1949201e7a98189102115c6236846f100d15b62f384ad10e2495a24ccc330913042c6044341881a2a542b88179068210242068411155e2aac4fc84890fae2ab2244ca9114ba2a9c2d0855d0bc22a341c08faf05fa0eec1af88690ace15b4429888314c21c643be8f311e5a3cac22581a11cee017424c8489153d29861c08fc5066129768598e99151927d60ad8f7290232a449d28aae8ae30d542068d4e86830d54204840d08220f7c5488a95155e26143ce8763068210fc1d783d313f22ab40568571102a2064484881109ea1a6c382866f0cda20b452e8a6913820bac0bc85a71e2206840ab8343261602ec4a0cc8b194e088463d4571835217740da814103b230fc4e04341882210345578a950f3a0d544c2894308122a441ef8a8d0ae227040bc8f11087e05041a083af13f206a47a8886d103a4c3c34d8941155a4dd455385d7015a06d24a0ca9513f206a41d78a8d05fa17740da81151c5a0df4534880f8cde1c122b8c40d152a10245488a8d08224e8455743558812103420883df06aa15c45488a95155e25044fa8aab27462a543b185e90f3a05bc21f89f914c2299c407890d09ea1a6c52e860f0e121d2429885290a5e2a9c54f8aa3154216541ab4a5d83520ebc0b7866f0cda29a454f838900c616647b48a6503260bec0a0814714ba0d32533c1a90bba0ebc40b8f6311fe4c741d687b305f61c6430790390cda29a454f838900c629941a68141036a09d488f4a65868646148c88c0d03662ffa530c763152a1e743d88697154214bc3858707273219b434d814f14d22a7c27a83890b32243492086512322433c6bf8a5d8e922a9a4fac411081a2abc3eb857092831034554840d08222abc3ec857090ab179c1ab4571881a1044557840d152a0d542048a91155a27e48aa8f5315190d5e287846d0a7a174c2268889116615c4448887f114244121aac355081a27021aac40d08222abc206835715563a641aa435786aa10344a1933886ab4ea42a581790812103420893ab26a2169c7888f6d10aa0684795807522f2250453092f9273e03a41aa835714bd0d561aa8a5d06af362496a91ed0c1d0d5629e82fd26d6377c5ec8e7514ca299c4fa8a6b06ae0d542c8846d217a3eba530c01b02cd25060bc81a122f201d454789411516298497c837d1b1238fc6f292d504562df29d5c40d152a10242068a912756103455553ab881a2a349d490b3081a27e29d4c1791dc610344a188cd154d4e9e206894326722aac2088aaf1d331f5c7a98aac90ab05e47b68ee30812103428693a9274e2a444a18a95153e2a8c74c88cd0a1e038408f8aa7154206640d08591017205042d389f9003a2aac2eb8151151a0e043928854a75314340bc80e9038617340d685050aee111c74953a78a1a10349d380e912863a629d3c50d02f23db4771840d12862a7c55188cd0a2a143c0978aa9154201d4824872f09bd3f1e7e381f6a74b27049d1ca8d274345544fc4d51a29e354a607d3a11aa2064460753a1831a062c61d42d78be2039c86690c905ae17240d7857b0b164c4c300863b04da0b5216bc0e7219a0b4416b81af1e994e7e97c8e98919709444658258a6a305e49a8539d8bc63dda9cdcf830f4a237c82453998cde1c2a9cbc911114240fa92fc7a324bd41ee079907aa72b088472053478e764d1a81dc76d20754e4e00581f8a45b105c0c281c50b9e48b29c8c15b0abd4e3e24b8e5ea563106407392b0a71b056c99f538ba0be118430f860ea71305e40428eeaa4af223c2675105890e017492b50038ec61004277403f807e400c0cc4de7a20a1402686cde71a1a0aac70a500b8b0e1d9c80552bf91d64afa035c591089a143c236806aa5870df417e92c31b26087c716530f8ec61e747d7886790ce13d21a0d1fb06821d9c6d243638f3a0fdc3b18f511ec6243427a886d1052) (ReplayFast.packedGroup 6 0x2e5c5e58267002a03c42544bd980162f625f9c09917b34dec1334bb78bc60f6a4b0c0991273258449c4ba59a3a31a41478d22972f002c00c809f0951202e0f981f10bf6202a5bdd2d104ce06bc0e34b7998e231d418c8c6e826304c421e41e58b4a01f40cd413186aa1034204826925a2099c0a785fb0c0e002c00b81af01320c3c0e1817912c224e49a981f907a6079452481311ba529265248df1055233aa524c2a7054a34620f2c1e5051e292415382a518cd292664982a918bd07960988d27191637246eb81b3031a1ec44da413183ca0ac47228d471c6e04c473741e599b233ec67c8d030263063409883530efe07924b0c96105120a546458cb3056231824b0c9611ba639ac1588d0092c30a1c64882a719a924e649c8961148b35946c782b119bd25861478c77054e321a49ccd8d1ade0a94671492986a63292493c1850ee1247e5258a450e3e29220eac91f174a075450a491f93de4634523491b88321b24079902692331b240bc841901e640940e585871ff121862d390288b6b059c00e817b11991676556936d150d13be2ce897082d305a44b844eb815a247a242c5310cf5032e065894e86031d840b788b281ef24640ed891a8197032c07b896e84df17bc27540f781ee182443041698e3e258a07bc30112c2179c07b8937125e06a40e681d9127a24940b4895b095a176c49392dd12ea1e743af84ef04de258c29e84850b6a24344558da11f1e250c4a483d32645249e4b8892f039a249c49e416982d225c4493d2dd0b3b1f5c4ba44ef87ee0fec4a69349128509be137859d0af6256486484ef128513ae96e84ea8b3b1674137c5e1088a003c00d855b124e3cb207ec179219103de18080f7226e258449b895908da165c49c826f129a2de44ba8c37127a05cc1fa8761126e25842f3894301ae320407e892910452de649c893d04461f5c4b8426f92c20c0407b8937127224f430480190c0a005421e840b080e25d413780ff12861b5406b86a704ba33da49cd1ff02f243244a192dd129a0fcc3b089750f3a368448689299ec628f207bc3010c16006c4928325127225d4494830f129a03dc5bc4929864a24a41804b799a9e0c0249cc019002a24e2533c4111fd924e62088f8901f24d8a494c4091a9d14de0fe82d91b7113c66028a888603254c18084f1126e076c49781d11fa224f2180c60b0bfe182430283010a6d249e3a7815e8ca3039c5fe456b8832039c16a44f192a624940ee89368603254c06589610c12182c00c86050bfe0054493830112de1f7c988895912ea3eec43b893704de250c10d894d076a06a40ed81dd125e249403f817902d2256c278889d102e214444886510ad606cc84a89630b42299c3a7871910e625222b5c5db0a1e06d42658141089a066c2d0896289e3143c256846d207e15ac27843018602254a493c0cb12de249c06585ff0c0a19ec4a987df12b224fc4ba864b073a42fc30480190c0a00541378943042e03fc6864927819617fc302867b12a600544b787df2622256449f89751f7621dc3258943042e25341708c14922314ac22b456b85620aa41578db889d71e8c82c43418356420215dc417260d0a4620b88d9030a4c120b0c2cd01f103de08089610c120064302801506aa103406686a70daa03e410d8b78819705844ba8937019603dc49781cd25ba24f211cc9391a960c6418f829082c315ac4a9823902c224f4155c355087908e60658dc082c31f0c06589610c12181414f86a70daa058411c82ab018e47fc35383fb0c16006c18789290ec63684488884104ba182400c829f04de0aec1a08e0a8557182400c829f04de182c00d8605002a450c187892904362de41558e0b1b8a0d061a98e1885570aac1518dd48473032c6e0892682c31f0c3028609053e1b544b080cb02c2370449e41618d4e0fec11c85f1001e006c0c284091bbe3a740b0818d1aad08e64a687631b4224347b183fb0f3a28f449b40cb8472249407b84eb1e76006c30580cb069e0c3c11c89610c120064302801512ba353c9bd8341043603e436a80cd16f21a9c4ba4b799a12343c1a98cec92bb182430586050bfe14de62d896889d708e4192d1c512790c4e5ec8d871af609d464142e386260c946ca40f78ad6254a065c56b12a608e42d389610c12151422380190c0a00545cb84eb129a2b048d7876d17fe101c81e80f704de1b5417185392266032a171c0850ce6471a065cbf516f22edc17182af019513ae11c8b97129a169c4b08445001e1124304860b0a8a006c22380190c0a00540be8ac1235e1db45ff837306ee16dc07b830d040e312436a80bb207a138c29b895d17ee2dec2758bf29a9f006400a817926f603e40e44b97929a353c007860b003617fc0be91af0eda0dcc18681f5172e0ce46164d4f8c16006c302801502fa46bc3b68c2d080e085c1ba830d06720cf45cb488b868e10fa11cc9610ad6254c6f28e69001e1824305801b003218142ff8015126e25a40d4913712b210fc21e83df214224fc85e830f129a08648828f5312e209b40fa879b11161d241a389631e223a440cc8c3f0a7a16440b58b9900ba24f432184e912ea481407f894301ae097416c8cdf047233c2274c76309d1222e4b0856b12a618147348969087a428485e801b0c160c3c4a68015043244147a989710f36182400c826d127e0f7c89b8959126e)))) (q (q (q (ReplayFast.packedGroup 6 0x27444c8837b1fda169c9a88419188629cc54a81fd1bc1196e2e283c70f4610941eb87a90b9e196c789830903b624047928fed139924060ed87a90b9e3c4c18483c713c61f242e78f1305fa27344a687e712022ba232dc5c50f4610941eb81d5127a196c4ffc7fd0f92189a32dc3c70f520c2432d8a3a93c710d471749c3884a07524ddc149136126e603f88d08ff316843fc442787be1e8c21283d7084d263e2e78fec92fb47ec61647fd8f52169c315c17d180647ec0ce45c58c5617143d1878183a229622e2c5c50f462c022e2c62b0f52173c78983090f46171421283d70f020bf457647818b9e3c4c3d18aed0f561e8c3cb837b07c23d4473f88690f92106442e8e8106b62ab4386c2b1055a341c9718e068cb70dec252462b8f462892313c7a90f56171c2f7817d0b4e3ec432d8901205e18d43ca45c5876248921dbc3cb076e27fa253c37b076e129617e8e70892b40d40ea448385864b4223fc79b035248a41d64453857e4b421d1c2c5029d081631d82c1031f085c0b2c0110da5043631d862a8047321c00e40219a422e2401091851a422e245d8802102ca2ef40c7802317662ee45d385430afe15cc5d6879104821e04086834316fe15344cf8a8100fe06344f1410d9a422e245d88165177a2ee45d687810ae615fc3c8810d16da008c5d985c50b722eec2718863098e2ea418c8ac882cb151c2a1857f0ae618941a28164831f04345b68115174d05963c98758821b00845d38d1916ee0594085810c82cb34845c4802100662ec49a98bbd00462ecc5dc85430afe15cc6a58b7f175a1e442a6832b0f022b3a086cd21171200840198bb126a62ef45dc8023176618542a1831106860cdc5d68b7f17521e042a6802d0e1a267c229812508fe2ed2011cbb91a422e24010803317622e9c2a1857f0b0215cc7818627092a2ed40b28d191e2e07d49a98b77066e09240418bbd0f22043401141658a8634845c48f030042125481685c50b721382011cbad17520dd45d0878106a6263a010cbad16c22ec46908b890b0215cc0b28b7f033e063c0108bb9004608145b68039094a120c9a989c306562ef2102c02117722d846908b89176205945bf818f0ae616040cf8ba70a8615f40888205205a3c0c253852b0a5a2eec378897c840b2e9c5b0811100422ee46908b89176205945bf818f047e2ecc40084c71775008e0108bb916c234845c48bb102ca2dfc0c785730b02067c5d385430afe0d145de87910f02278c2a68bb31e0612945b6828f177500865b08d2117122ec40b28b7f031e15cc2c0819f174e08fc2e285430b72008c5b68021049626ec1028345177a15345d9902d1e06124c270420596da34845c485c50b723c645d984e31776131c4dc41658a8615242c08573007a0d0c0b240219742011c0108ba7022208fc0c780650ffa0e8c4318ba9062e0812431c5470a920c321d1cba7047e2ec46908b8906220cdc1028ba8804734845c4862116c22e9c11f8bb1007246440fc88f904960c4419b8b7f17422ea4011818f040a011c1a987fd10c6019417783a29a9f16042b981a0894b150c2be8573094a129c26b902c97632e9c5d8828d177505960d0816499f30a9c92844838a86120a535ca6b19f22c6a0f1c48103c52c1e2408b06890711f424084831766411c5da4d4b806e4b1a693c5470a920cec1864d2197760a245d34d19805e15142a480952479343e2b991f08d5722fc3554d0d84e6333a684c28d04ee326c47c8c6a84ff09fc6848c95050232a2684c297050637da13fccb11bfe09fc7284c99a482326413a8e169a0749047214c85990a0a1c14782751af9321663c8c8504e2328263cc277051231e25cdc287051e2e6a603c329180d34062fc85fb0d9929ae3bc8a6a81eb005400c80f494d729ac67c87d716392c962c88f608a3b2c9428e899899f7161c3e5850299f329ac3ef87db16b133de59d87e5161133b620d9217084133ae776841a85cb33ac17282f7155133ae4c282e71341338e0ef89d7132a076450a41df83be4bd44d84cada39e32b266fccdf1cce1bb47354cdf8db61b847324cd98d7e40ca0b0c095024213f4029816083c7009c0f14801804e200266ac3f525f9123628c848c998b39dc7da40798a5a01e2035c5d300d532e61fb930e99271eac9b84c9188224d8a643c071250d320e2ca934498ef1dd4319472d863e1cb263ac7691e1110ae2a4842a900f0d444034c6f8b2a433a634c0331a410d4619b835090af215c06540a5814a476a47bc5df11ed319e8d980ca98c346dc06546a3857e3c7c300915681a31a8c06844d3a52a134a0dcc50f0371204e2cc8812891b164c2464c5f9fd249c22b4c5e70ad130562ec928e8857160421548eba12e086c02b88ea980b18dc126937d22f92ffe3b5863717312fde0bc913f01b52fd6017905a97db00bc04c8bec97c7373c9a74bd9859a2f8a09ec33b027a3b4a46bc8d71ded2e5e4d281d9144925864d089e503b2288245ece311b2e0a1c65c445d8bbe117211dca83117a2a2211bc0e725a1070611381319b4e0a3c63f40f181e216fc09881c703820712112c237044a3314113822f1b1508de4b08237046608ec6e849619ace35941208d6c844b087c1129394826304c410e8355081a4b44133814f232a2582078cefd0be22f64078840d257a4b4413381af0ba216040e140f1a1d2) (ReplayFast.packedGroup 6 0x7ac0d183bd07860edc3d4834f06121c842d3876902f20d3c2e78fed0f56171c2f787c909211c860f581a3077a0f0c3d4834f06121e8c1eb859d05fa2f5c5ea8335035217741db85cb0f2e291c1fa90bb13da254c7a887c9083621b474088291176320406384ed161e47a4804928b0a0e142c58c8b051612143423584770dc241ac3908f388e1b17bc8d789fe897f1c341db85cf097d1c863b485bd11aa2c4a386c7a9069e0c240f581a3077a1e8c1eb859d076e0f0c45089d6866b0edc55e870d066a0edc3d485cf06120d3c25f470d866a1e8c1eb81eb03460ef41e183b70b9e12fc17e88a11ce20e044ec44bf83aa3c4c56f43cf801622a219ac3cf0b7a1e8c3d487f923f605042d0859d07ae07ac0d183bd078606a41db8797097e27b458d8721148e438c56f87e323922c6453a9089072e2a641fc9261066a213c4328a42897f0f0c3d585cf0b8e17bc0bc8f131fda1f243e384918832189c56f8a9905fa3a043868dda879f16743d183d703d6068c1de83c303520edc3d485cf0b961e5c2de84910eae2fc45f784bf1e260c241e78e82897f27b458d85dd16261f8c0a68f8f1632229c45888ab10e2207c48181b50f6602a425f8f5719ed16761db8abc879f0bf456f43bd876e2bc41de8afd079e1da40f587a9129e30d45cc89d1039a167452048d58b3e23521e7c1a303d62adc1e78755839a24421e7caff13a21c841e785dd0b9e172c3cb85bd14ce29042f581a70eaa2bec29e814d1f1e229c45888ab10e2207c48181cf036a1ecc4c880a9097e3d5c57b47558b9e299c2de8a41034e253c3d487a30b421fe40a081531dde2b643b0838102e6073c4c88755152a0ffc4e381bd10462094428885d066a3dec1b081e714e607ec91949c78b96031c06b91e915f11d563d585bd081e1d524c7c1cf13211d5635d8a0921ed03d622380cb18c203d435c850a877b2adc1db8af1129e1d544c781eb0f521eac0e689d11a4a169c99083bd205e20b454a8ad914e60df47db498f876e2bc4488d2dd148123564e987450f151d560d1862b8fc62bfa253c1cd13a107ae50785cf094e07ac53387a90c560c2450081a30f561d5446a8d250b4e4bbc2078937140e27e4817936d13ed2356511922713dd07ae0f589b08eab273c253462ba48a129a1dec7a9081618aa0f5ca0103460edc0f58a0d077a1e8c1eb81890f52173c0ea8f131b5a28120f5ca0103461ea43cb8c37141e0ef4922830903d61f24208875491430dfc252475587be27e450389ef06fe0bf40d58e7b075621a4716885d25fd07ae92281eb1402283c3b481a30bde4bbc49b8a0711aa3b2450f459d88221e8c96941eb9402068c3d481eb1446283c39083990b3a4c641848cab140d16762ce87a90f4643ac25381eb141e104498c8309140e0bf41f98e851b2e0a24718459d8f521e8c3aa861d0346288c4fc90bf0ff907ae25381a30f521e8c51189ef141e05b48718a070b3a263c3aa861d03d61ff2413c1d312fd07ae50781ab0b96422493f89f90d361ae41fc8a1d01ae06f441388a10e16143485c81eb142e244450c498f894e068c5078a2313de438c503840b07321c843f18a21211227e41fc8e9e8ffb1f8c510459d894e068c5078a2313de438c503840b0e4206243d181630eae287c0a48d590fc60fe4510908913f1129e1db8a14878f0e640a487251aa90e462bd84a71f0d068e3d18a250b9e0e442ce8a67078e0edc3d18af507760f5c1c8859d02f21ff43d487ab0f2e171c2f7934b06122b8c17e8e81131e0f7c3e3841903462a7438688691bb62174313835b0b4e0e04591498f8b3a263c1c8459d87221ff41e383b70f462c743d487ab0f461e5c93f8309138e2bb458089711a4a169c990902f0b39282638289d38c3e187479643918722274c3d189e3839a29621c8c9d3078e0edc3d189e307ae2bd41dd87a315ea1ea42e78f1306122b8c1c884a493c70f1c3fe89d30f46173c3cb841125de2c045ac83bb03520e644f190cd1e2607145568aed02d60fcc17e87611ed1278e3d18b9693a71e8c4f448d58b9e16f42cf88e90f2618c446a49cf8f9210f24e3cb0114b22d6457683bb21951ff63e483b70f4610f458e464d8b0e1f4a1e3c7a315a90ede3d183c715aa0f1c1db864d0fce1f945688a8d01222b4a326c3c70cb628021dbc7e50fce0f1c326829f0ffa0edc3d1842507ae171c2f78ad115622b4c95585a7188629b40fe82e11b951ff61e389c5078e4d32326c5cf1e2619341e387fd0fca280a3fec3c70cb7074451a464d884a173c789864d0f92278c0ea464d8b9e3c4c3fe81d48c4f18f447545c5809618b4152864c894f18743c9442794e20bf453943c78b8a1f943d1842507ae171421386270cb60f1c3d485cf1e260c2450884a714110f1e3d485cf1e260c241e387ab0f2e1f944e38fed0f9210645558aff15d6445c1bd8f511d021c3483b49c7884a271c73881db13a60bf44e7465b8b8a1f94313865b1203074452b465b8c4e17143f28a228c4f17141e387a3084a0f5c3d4865b1502283c0ea86270ffa0c247928a068c4f24dc21281d50b8a1e8c1eb87a90f92189c18489009503196c50787a90b9e3c4c184865b0b8a1e8c21283d71203129c503465b8b8a1e8c21283d7150206dc32d89009503074432d8a4093c717bc8d786269203076c2e78f13078e171c2f781dd15b2)) (q (ReplayFast.packedGroup 6 0x1dac4e990529d9305e496e8e8507a63ba4764835503924b245694ec99d9247fc5584ec987f605e414f8e8b1d913ba696e8ee787a62b5a764c76315a61e7412e92c9213228044a48a3d1ec624346d084f515961a6c98090791312030474fc2dd1d3b02b464a4e8b84ce4b4405181c29d0b0f4c55b4e8380664614280860e9bcf17847a48de714c93a062f085609c1b0a3c6f94d379a6e34bc70d83211c0934de7408d37062e3832740c32b063234b273fc3191cdd39ee6998e719a560a3c6354e6f9c06328c1478e2a98e7096c64c8317197609dc6524c6d98da09d41418d4498db31b413b8c729cd33c5c6ef8f0e9bab23e42fe91fa9b5b09a41338d038bf64e4a1a8cdad06a207e264ccc991a0531ee13d8abb98f60a5455d4c7b98f609f464a4d879baa361a72cce4323760a547c082669aaf46ec6ab4da7973a09dc5c54d518fe235426abcd7704ee369a691ccab04ee348a6a8d1fb02721c54954911897cf09c48dd82890652355c7154bc187a61edc2f08dd104712dae72c8bc116d52f6e144914f06d30da46a84bc7851232ec18a8cc297832f041448bdb062a2f9a5e0cbc7062a2f0272cd1891cb22e741478b8e9cb30c5414a8bda9c5f08e40b183cf0bc20c6c3dc4e198f4a3fbc18d4e0b89664042703cd1d174a348c89582771a3537c631e8635044937966f28df11a760c747164df1864e0c5469c4de59b06454468e4ddf802e003405d4dd798f6329c18a8329064e329465a87f118d9375672c827d1bf137460058e8a97230c645c84dc58062057a6e0c28f178932c64318cb09a43096c1388d209b670a3c6d34da9864e35241448d60865b1dfc6d4832d1a760a246a94da99b0636a46d3828f04ee31fc8958d769b5b17ec2fe8fef04d9365e12e83fb22511cb631088f88c2f185c3964d958eee058a6c8c7330e7e19bc95d4d8b9b1636cc1388e249b1709dc8764d7b8c4a3c5a6aacefd04d2099c56e80a31aa935be77e80c5818a099a6b6c24b1e89359e01981f09acb169c7a54d5986120c1c303801704d9170e2db85c30f71355e0f38e17064e0c5465587f11ae935562a185d09a43341c1938d2b1a3309f46a24d07a22237d267bcd83171a34745c79151196304f42e84cab9a6634ac1448d1a990f34ec6a982771a5d00ee01d872e8ca718dc468865298931c647c1465382fa3fac32984968ccf0dbc31d866697e31dd40c2837717df4d2c5ec81c89147056c0cc44f189e22a12077c0ef1145199e10a82170eea199a53cca7914592f5e01e91fb0bfa07da0c0c1811f512f560f58a86924f43a40c281c9124e180c78f4bb58ed21c343e74a7993ee073c4c147c98b961f24285493f82f24b647f646bfa5ba07ae0f58a2c8abf21bc45841eb94e629c43d781b703d627dc542855f22b61f5c54487e31506074453a83c30bba0fd40d5879b02e624fc35f88fd0f66073c61b898314d21a5c1e08a7b10da14bc414870719021ae48b846bf87ea06ac43286be927f1d843cd87190e3e1dfc53f8f6902b60bec1a5c5a106951afe61b83c114d107ae5388a7313ee1ebc5da915b03d61afc445c3db087d1afe3d7823b07ea1e6c2ee86bf1b4a183c7c386430cc219b453c893f0b4e4dfc3b3860d0b0e2a240d38173036e073c70e89f51d2240ac4c18a7f02ae017429e8591087a13a42118a7d2342038c97846bf87861e6c3a48a7f17aa29ec44586be97ab1c642ee81cf13061a5c21f87b3068e241c82688af164a29e235fc93f0d7e073c70e8e910332260c5cc8bbd9ed602dc8a2922e9777183c7c3834d0cc2460c42546bf9b561d2499f860f1f0e310442541eba3461c6463a83f50f3624fc9908a69177629b43868f51206221b44148c8101ae29f435f873514fe05340f54bbb927e4c8453491a30e320f0c1fa879b034e17744648a8317730f04349886511fa1eca1a5c34b17c60d325dac9f703a229d22afca6d14e22a1c8f78a2c896b177c25a446588ca157a5d9c07f2596094431082569763140c282869b018e3ba427a44dd86121a643898da483db00240f688ca806b17342df80b90a4603a426e803502512eb6074812a975312c47e04ab99e462c8a508d123033109ee6428d8d1bfe09ec6584a03a57e0dd21d8ca03078a0ec45084a0394060ed455c4427884e29b25d3cc3704d12e8677385aa9713279c0ed8a2296ff3b644674b6d96da2dfc71c83151b212dfe19483191b012dde652831919692db67238d83063e38b25b0c5e1241d2c8e2d187691fbd2bd6817860e95c73bd484a4acf8b4e3122163c2c7009a13f4091809f01f101960c5806495932cac2268b48953b17bc2f686d09503178c2704a4395322aa43f48aaa941b1f9c5564a098bbe3dda502c789266d27fe6d281d493b31efc2f180bc939f092c5ec46778c762a9410b80590ced271e2e585bd228d23563d487ab1e5243da454c9e511431f8c4f34853839a28ea248c491136d06063d48775030249fc31d82170026061c9bb47f9839a29523e3c7a90f563c6c87b4757a0b6002487947218cde17d2386c1a3087e1e8c1ed43bd877a28d22cec009202912fe0e68491839e25ea1dec1cd13890ede0ec8980866b053485a433387e607f47b341eb878606a42ee82fd07ea0eac434886d10ca214c40e88fd066606d414a87b283470cd425f83b703461c3456f41a38b3a0cd425f87a307ae) (ReplayFast.packedGroup 6 0x14c42948ac7158a2b2c1ab8acd0bc2274c5bfcfc306e1160621e83d315a60ef42fd87a70e0e14bc2988529158e2b1433d8acb0b2e40d45d98f9706ae0b242c08585159a3e442f08b7e946f0f4c11183bd0f86169c21e937508ee4dfc566853d146e2ac421187630d621c1c382852f0a6214a43218ac7158a2b2c2268591037128de2d391c921791e56602837488ef169c9bf8c11252236921b3cd1b00520f4c89240799a3600a41e9912507a62b441e98e850052115468d83bd0f3a1f0c51a83fd00f20a7c12e8a3d05be28dc34f886b1ec6108c420890d02fa492415a82b709ea1f740fd80d70eba2b4c2158bb315960dd42d387950bda11dc1b340799a360f4c03c8a8c9273492421e84070906053c8c982690e0a3e4430090bd2395189e61b843d1fd2120c5d3814f2326099c6d686010022086c49c445587a631ec500436b887a30dc7f487a30bde0f4c81a807f176640ac1b58f3d0c4e115408685a11e2a3e4263dcc7b1dcd322e1e98029146931ee01483d3191631ec1de4c8b9fd20f4c5584c7b887a30dc7f487a300523a141e99125151a097463d8c8b206a01fc5d9902b06d63cf47cb810d0b42004c0048166991729b49b2853698f730dc21e8fe90906053c8c98dad1f224d9449c4b618b4e3d2c0be8c2d0fe24c9a55ac14d0bae4ba47c74a659c5a364c1448e78946f0fec6cb82df0d3e053c72d4949a3d6290248bc0ed0951208e99987718196036a3adcd071b051b869a482d701ce48fa311c037007208e2288c1e905da360a268c5a11bcd09ee0be8917040e1dc41bb81391d2101e6742802907a630dc1de912500f2178c2f08acd0a221b82094cd8b1b0d01e61e98029224a04a44a48a35077a3a140d483af04f6492404080430b4a01e42968ab1025a2b348e1812f02e60fd406380950bae02a40de801d104605dc40b819b028206d213dc02907a6449409483bd0dae3a140d48ac509a22b5c13d80a9087a188c2918acb08da1a743ad8f911766120c1648a8d224e339c16f8e008eb70f4c7428029146a0ff4311850d087a0ebc53682ed0c921c843ad8c7a92531744471cdd125c91d6e3ce825b09060eb409388691ec60174441890d0916159427a472183e2204491d4623887a0f4c097812b00fe01d42418a6d03e20bb463d44d180520f4c8928a35077a3a147f4843d186e2ac4546912702e60d0456584b10a4633ec0728f3d021a053c5d98e9c84f70f4c014912502522b1436b827b0a1a14545658fe300520f4c89283bd0962039405c8949016e00740bb854921322b4c2d38f1103424b9408f8f770a0a1ed42c3878e84f700a41e99125077a1b5c13d80b70172134484c8ad289a325242d3843d0c4629b479082ed0c921c840cc84d103411c860928e5f180a3622311c5a71f2e40d4268c1770b6909ee742802907a6449451a8ad707fa13442918caf04f6334a268c02907a62b5c1de86d7224a2b2c34e909915a610f413d8cb3194e1b44165840719162ac426e892884f70ef416f82ed151a29b47c882c9176504a60148e8507a604a41de8ac704f62b342688a8d186e14463118ac7159a1a545628519016a22b438c855b111e2b5c3ce80eb03521442311c5271f31156e28c844d0999144656b85e9159a14f456385db077a1b5c43884ab20122b1428c909918b22b4a268c695016a3a140d4802907a60ebc12e82df053620ec41f8865103a22bc88a814109a21ee43cb87a30e4228f2268c5db00520f4c1de8719164a238a13dc3d300522b1c34a80b5077a17b474281a9075e150c2d0827b151a097416f829b107e207488a81411e823cc42ad87b51aaa328476c8f5884f7168434a80b50bb63a140d4802907a60ebc075827b1e6229940a0844b222a206c44a84d1099a12ac28c9009158909ee07583d30b42379c2a185ed0f6a4164288815316fe09ec0938ba104ca3daa288c5a10ab61444040875a8a2303ac8548623024d04a61e98ac700520f4c37083bd15963a140d483af0bb602d434a8511095a04a42678899103e44540a088e28253146423e8695016a176c36b84ad099e223c44c889b103e401488a80c702820ef42998acd0b422d842ad875b204604a2370c5d71d0a06a401483d3075e0ef45658ac70a2202d434a84ad099e226440f911502821b84471d04d15891b86288859108da175c34a84ad089a314c37088e28e430fe41fd8a3680530f4c0148ad31d0a346c1e992dd0e4210f420689c506aa097420483df156a3ba43ce8ec9147a2ac47b1838d121a37d46d08e8b04ce053c565858901dd3b2655a879d147a2ac44348f6302de0e3442e890d21b9346e1e98a0080530f4c390877702c600a468d80f1087a10342048e8b1b5a3c740c188ca9a3700a41e987210eee3a1421e835504ba058c4e28c0b9816062c0c68c289817302c0c88d2e80530f4c390877702c64b740148d1b15ad00a6078804f087a1034204802904d1346e742879d0e421ddc1e983af087a3a0c1ef835504ba058c5008acd138a06a451e85d7028e21b46958d1b103a0a1c0da4947805e2fd48b747219d0a0f4c0bc8ec9087a0d54206825d1d1630fc43080310b4e05e44a38167200e218421e835508121034390917915623a7629b8a6c990b321463d47219d06169c9a88bf51d3a2b449bf87209d3b0b7c5008e9d1311251e3bc854b0bc21d0447489470c1e))) (q (q (ReplayFast.packedGroup 6 0x12cc563450386321d6a111c43f07a625240298f4918ae140c1118f4510224124911862c8c9f335c1908cba844710fc1e98f492156140c0298c571292088c019803d247218b6014862d18da39ea316cc99031a193c8e681b3135a26ac316844d229626ba327cc99062e31cc64b462d93520e044d94223887e0f4c281805318ae25240fc85010bf217ec2fe85ff0c421c143858af50a52088c96e8fdb0c5a058c32742238e0a1b541d782230051193e0148d3704ea31cc636462d8c5a298460b462da32e3262281c43f07a6014c01c8f211e2e1884382870b209204940618011087a043492d442b8a021eea14bc0090022030a149c0470c5a193a022c02700890a36224842a8503111c2248503019509ce6bc8293050209cc1468d7c850336341408d72852735e4857829315850a2e570828b194e0a34661428b852e0a2c7214ae19c7632fc1478e9692932c945b78053087e10f41d783d31ab22f9c2418b7f02c61c144a4802915c219bc41b843f00520ebc21e82391e46088c2114b25888e1124065852916492f9e21f8b6f00a60ebc1e9877700522b865f3843d0906356412d8c6306fe2b845078af7044602d40a78dad23262fcc54a4c6397ce10f42418a0715ca2bac11180b50732053c6d6919315222fce6318dd695c310f41ef816f05fa0dfc68283a71c5a21a442e822315c20d6c1528aaa97cf35644e689d1136227744e289e705fa02d41118381232632da5bfc14f058a10f20c3c099030d2dbe2978efd0e0e44ac93b4b258a0642c435e80a50a092b2e60f8126958b1c1c858912b02552526029823701e245f45f981268d0f174c592461f839a294a2c0c7070c621c2a215c447094e032a214c6bd0196468213fc94923d628c41fd8a5a841719647e140a184fe028410582751a19082e0508e2105163282050c28d051e09dc64d40539fd210f42038f5300a6028441b820b00ee46140fc870b0e0a17e42fd85290da9082e09681270a523c5c2fc85fb0c4245a2050c43f0052028421e8f53080e082c7f8919304ce053c95e8e2f16d62f04382866f1aa9082e050843d087e3d4c0298409190a47041058163079e3cdc6a892e51a9600dc2f088f50a5e412409687070cca19646028ac706ea160c77b420b990a47043ad8029065a082c19383170f6e1ed46ba8d2706ca04f4388825104a6049433286590e0e18343438ef71b4e33da050c43d087e3d4c02984070b0200a4050812d024e14bc79b875b04160cb418b8d751da60e8600b800d01850cb66558d2101bd082e6bf842b0656037e6918d1c814310f420484070b023d4c050875b0742305a050c0a1087e10f401484070b023d4c951816301be1d6a0c3c02f0185037e2158c851afe04941958e070e0d028621e8409080e16047a9875b190a0494017870b180a0e8460b876d210e023400981871da60dd2037c2a51b79014e21f843d0812101c050820b09063fa419680ff002601bc0298187190a048438587070c62037c36a876d0c0e10a2196c0951909037e21e8409080e02848cd820b09063fa464281210e1632143188fff0daa2edc25985fb0c0e472c7a384570eb1028621e820b0906102429480df087e028401491070e0e3214330861d0c3e1a6c60b8d7f1bd2233c19646af93ee26f40e68a2c814314a42f6843d0416120c21f802901422b148e08fff176e12c43ad870722921abc5638fc31f0632c46f28d7517ce0c5c7034ac796fe058a562c43d04162a362418c84814310f410584830142047c64240a1887a120c1058529087e00a454680df081200340d8800f025e02e401b80a088570ca46d440a18bda1d6c88387070c622f647e1842b01421edc6bf832b0652381a546c07704a204bc1b28037041b37943ad8d7517ce0c5c691420b880e10247f4843f07a62a341058529041a3c5c88581f8841b1884883420ba33607e43108a8d0e0a1c2c09182570416083407f8d030da92a367a281f30e0a441c2fc85fb0da928de2a1933a9183294c429c1cd13c120de79081f10066049a2c7d32913f116068c9826725a204ac0938011001614c404644e987f60fcc57744a78a521412111cc37084a10f49bd84070446115650784a71481088e111836793d6296c0e68a2684471b5c3d7822313de281c4d8837f19a9088e111915510a5088e3ce89b7139a0d8c86587eb118220da03cc5311f3100a61e98e85005211543ce8d1b00f20d9c64583fd146e2b4c3af8223151a28f47b1890d09ea368434d8acb077b14a4383422388aa0f4c68d8c8b00f20d9c0148a3715a61d7c74283fd077a06a43ce85e9087a101c558817316de088c2c785a10b4a2b34562853d0bae2b1c2038ab10b02190c38382cf0d7a04b4565805d09d12b1e2978529158e0d5c5654b6f9916346c1e9807906ce10f42038ab102e611540148a3715a61d7c1de8e8503521e742f486010d6e1c1438386590cae14bc2948a6d0e422b145638acb0716165c2ed80b508da12b43ad9201000a2dba111c07906ce11541e98d1b191600a451b8ad30ebe3a141fe879d044616068248ac724461c2c3828ac50a521a6c565939709e9088e6458d1b07a601e41b3843d080e2ac40b98455005228dc569875f04460ef42f48581059e0b2c162870102562ecc7908a6d174f0e2c3adcd570eb516061e98ad30b021c1c5d385310b2e2b125d3c7070a5e) (ReplayFast.packedGroup 6 0xd5449f49a995f6258c9909033154e053c16f825d1be5222e429809d15f6287c4b187af135232845738bb9169e2ef41fb8a53127e222c61f8355133e050464dc3c30bba06a484283c0977b32845dc8b4f15ce2bec4b18173177a2b341af81cf06fa267c53f852f27312ef60db8ca11c3a073c4cf852f177a1d1c39b92990f812ef66d2860f177a40aa5dccae70b4e2bec4b193211f924aac5538ceb159926a64298afb143e0f0c2ee809d0352258c5a487d9169e3cec99091a314a62a9c38c83f90d7f1e6c5dc409d90a6287c57d8b4b0d7e2d3464d8b4f0fba2d24021899f1a0a294c04e8ae7077e02b47a98acd07023ebc17e886b107a4dec553825d05ba0a640f389a914c934165a58c9b169e1f745a4804326b9326e2f18afb25ba3fa461b8a5315ce2a9c1df825d216e00a48f246bf95f62d2c3f18b490fae2d3c3d788530d7e10fa429c9e1143e346c6838d1b1a0a287c57d89e112c61e6c4298a531a1a2d3c868852f19360fec51e88691ec62174486870923fe2b9a384c76311861c2427a485390a6287a68dcd0513c2287c5a48d1b169a187c57d8d1da3fe4b745738b4f22aa3d4c5664d1b943e258c3ec8b4f0c3e34363b4906c9a0f014c5a64d0593c2287c6828d0700a7014c8684d0796962d343eb8b4f13c234144b181cd14a64344884852f0172403c91c4d0596962d24681c7dd19f62d3a384c69b14fe19bc3844c9b954e0d5464d403b8e16136c01d84e099d713749b68a7e8f8f287c02192dd19ed1afe50f8963169a0f6c3cd88c9248a30dc96d8b4b15ce2a9c5298c8910d221b40e7885d1052267c7bd8c810a5e33ac35f44bb8f8e12ea67dd2dd0c3d33de9ae8a5296c34af4818479582fa169c7f5876d185a2e643c787f10f2a2d82445d339111533ae063923099cf17c48d7933898f739dc63d4cd387aa37da62fced11916317a01ac1ad006a007204ecf0d0b9e10240bc81c921d239dc9608f83013a3b4c8fb4cb38b4e46c47a58b610e66101c6594cbf810237ba5f9c5a7235a2fca659c76d1f6205f42d391c91e22194c8fd8374806330fc43080310b4e4dfc2f885e31cee407c9638167035a3e1423b873f1c1532c665087c0995f3f0c62e4ca19f6219bc2d3937f2179326e29785af0196036c073842696a31e743cd8b50958f178c73b93470e862b1a645d24f0e761d343d185ef1cee178c66284bb1e3615fc7ad8ceb09664a942e881af04cd32261f98a3c98fb1c646d24c7b88ee1e9c2d38be718e70f5462e4c638e1a40c2603c52f1f551fde20b87751e1605e40e588c50b9201ec0ab87f715812fce20585a720e22ed25f3c5e317831d0c7c24b7f842e23440048167033d2dbe28580ca958f237c30749ad816e3e92363c76925de1f3c36386c10f5226b24d9c411176926b67938af492933f945da493980fe40a235ac159247518d60ac85b48c5b1ad493c45b380724b52272ca270fb62892228cc110f75109e096802f02550dae552873108a1088e69d8e47064238b20e0caaf0fbe2aaa0cbc6b9032b03a4294850708a217342d9405187424462021c43f00a22dbc31690490e5a014c7a98c851aa235d46a580290a5e16043838e770bc6010c21e875b063235fc1d484db1bd212cc23b822306d62eca028c62d0086014c7a9843d129200a42728939135a101c7958ac7158a2c9416285290e0a2b844d98b6b00ea06540cb92c70c6a01442c68b7f04da472c3c38b6d174229946ec842703d207025d0cba1135e0a246034ba1862a0c646444b7f832e09946e884771de12b8604c88ce958f3cac642875b1aea47041d0803722323ffc18c842726ea0b4c6bf82250c621d2c33d49ad80a63d4c316843d1292139449c8029135a32143ad91c10742233c6a58d5122322f046ba85a123aa0c647498d7f08461ed40be83750b063b624d6c4e51ea6010c3168949087a053c134826723261c148e58dd1136631048a54939958e2b84642893913592b861d082972232084c10b85a10b02049482b4ac7880e0b2c15e8705190a2b0e14b8ba289cb014c7a9862d129210f403f8bb304b218dc33289b323820e84467911909ca3f0c04c809b05961a3c1b849b3951a049a272c3a1052e4464272821a9293014c21e862d1ea61cb447c8721007a3b5c38587050bf22ecc963852906d70b2c1b586d48c5b18b43828b7f129126be63e8d81051e366a4a4c94900a63d4c81a8721135d18b64a48053206a3d4c7a2862d127226be0cc8125190918b60298f53206a3d144a487010a52032c0218029135218b411c91b900523d4c81a8f450f6a1edc21e81991fae3a445b592f717423cf421182652396378c7b5462d80a63d4c81a8f450c5a26a66ac8699135232124a4c053206a010c3858581158a2524111867b0bfa3d4c7a2843d03323a4460289af02fa0dd418683a1190926be7a283090c5925267a98f45185a1374316c20d0051088e2f1867b26061874877404380a602040cc805321ce088c7a980b90086059c0bb8f6c844701e4029c2231292014c642432da23a446a029c053087e0f4c19689a90052088c4a485039afe140c6ba432d887e00a411183d31292014c34c8d750c5a1d6c18b832c935b28cc8bc8126935326a418449ab81960a342f680e920b126a618387a5002e00347c180c28c5b10fc3db87b523820f4c0b18f370aae443429784db0b02)) (q (ReplayFast.packedGroup 6 0x1eea07bc0f7138503d622480f4860b183c32a8661186a3ce418240f780fa11a407b83af1f7e076c1dd4469882e4d2c4a482e58d72032a07bc07d01ee01f43a1903305ca053c87080cb0f76183c81c866124da3c1c19c875b08d2159e4de8383139911a60a38385073632ac537825d14bd03de07b82e50ed2076c4f489c1139a27447e481a90f3615dc2bd84690e8e1cdc3c48f1b2062203c2e78f39038628cc32044698c1e40e461a89bd1e6a0e0c17d833281ef318407b42f783b627a2172c4250122075215dc6f31c9909e636480cb1e5105d60bc85ef05760dda03ec17500fa08460ee89a080fb05d423484250b5a27b403e82e5084a068c2d3876902f2084420b92b518060ddc7bf8567043a10941eb832f03464ad42a58e4905ee053469e8dd10272059c88c86d3007a09e217bd22107c62ada108c5a7084a175c0ee92f3132226340a683c506f6159438c8f9c80fb01f421289ec80fb10942a58ffd08320cbc1eb807d03ba4bcc8748991131a0c1c792407d9ffa10941eb8769034610643ea89191c7e05e42d385ef1f26300c1bb82f71792084416082cd257e2314772807d033e44645eb82788c370e0c1bd8a6c8663053439483308b5b05d423491a503ba1f9c4d242bb8ace406415d85c70c7a3c7a2b3c41702f218ec5ec8217039601642e48ac085ef0bdc17a898282eb05d423484250c36068c56885670f8e0b9a2b3c14d15fa0ed42eb8b5503a21ca452a935126362a0c574838f0ac90b9e0e88a5482eb16b423485a70ed217bc212854b0c36068c5da90310cf225dc0ba87eb08363ec46b28c390e661cfc65f8cd9033e1fc432d870906ea0b9c2b386770a922dfa2b3c5a70d8a092c95f8bc5177e0c545c6456585fa21cc85a884f0ace15949bc47eb884a068c3e3d1a30e7e4d442d387690f263f4481b417588d216b430d8425065e0f5c3f38ad5029a1e0456a8b01155a169c9a8931b26be2a1c0ba82fd03fa376c7958d288c3711a43b48acf0c36169c71f8f7c8e13074451845ad88d210d40e892b10e1216b45208a3b146a0dec17e879f89ba38b2384c769159e186e0e882628b5b17bc7d891af082a4dcc6b244e983d628ba250c42519c511a623489c288e7097469844698866076c16a89e51ffa270417389d11ffa270412e9033029e37d21e1c0e915650eee1da83cb13a90cbe1e283cb15a90b564f287e713d1098e52c87e714a905d657487e715d905c65a482d5169500ae1da81a907d20bf476f8f51065e21cc1ad83a702e205d42d6879f0f42186c1008263036a00ac3fa405ba39215dc81a807f02fa3b8c91b815101b6478400e836501c2016a16ac7e900622c4a118c0311626076c4f040318062287a029c08108d100c657d805304620b541e191ff00622cd4021899f015e4b740d485db169e1e7457383f708e62d2c61f8141203e2b341dd92fa88e70b541e192dd169e08c48ff8ae707ee1e740188b350086267c05781a90bb64dec5538473159a0eec1c082fd1ea232e4434886d10ba20741ad81b5087e07ec15382ad028203c46fa44739ea60f0e239805304620b5496e8031166a0f0c9bd8c3f02822d445a68b4f15ce2a9c27484a11936267a250c96302f23db49808b2920062cfa1e1c2d525ba0f0a239d1ff05a90f0e8488b4c85ab08c416a804319ed0b5657d8cf7169a014c1188473169e2d4416a8031166a1f5c5298b4b07fa10fc650843d15ce108c25083db0e12176c05a869707863052384c4ab095a2cfc2d8c52923c50f0e1e1888f113222544108865103e2414640931d036a1ecc06382fb02821c642d88bba894300c459a850d0e1619b4594850f167e1af43834473969a294c0298231186e00c459a83c3248a0b542ed8bb90f8e2b9c5538b4b016a0f04434886d10ba20747bd81b5249629fa118cb4915f6014c118847325ba2d3c3ee8b4b12c647fc49f8ae706aa1a7c65c901f159911ce239823125ba2d3a21cc075246908c667b8b4915f6294c02984a104621f0c3848aa70d3e1fac659842315ce10e465c80288fd71f745a5470980a600c459a87dd16964c7c7a98ae709ba2b3466a8cb905fa02d41be86e914fe329402890348b6340d47c8814101520efc0da44a1969208c4239c7d9169908c657d8cf71692294c5a788530fd60b540188b35154e10f41ef8fe912c62b9c0b99013167e08c405a83bf0d2a097416f829b107620fc43288970b623222118c05300622cd428687090b4a02042398231221e1282429cafb0fd62d3c5a4805305aa00c459a92450bb62d3455387c707861f8c5a585a71f3a20ce38c86be8fd730dc5a747c794a60fd457347098a322ca230fc00926790b560d381a9147d02760758efd05a9014e50f89e115f6014c68e88c080a72bec4f08053169a027457381cd14a6187c5a48709159a45544d98b4e8e132b9c0e68a530f36258c3e38b4f07ee1d8c0ec937b133e2a9c51e88691ec6217448687091b4214a459f47c788223f9230fc9630fb234345a7409d93c247fc30f4053943e02745a58b4d13c2340c02943638e1a3aaa029c0531691027650f8b4b0fae2d3c67d89e08063214c50f842515f602743bc888b169a1e54573901f159a26a45a487eb00621f1c48a8a53169e20cc1b149a98f2a2b9c57d8963203e2b3417e84dd13522d3c65c869b0d3a1a7c59f8aa72516267c0e78a53177b) (q (ReplayFast.packedGroup 6 0x844230878114763eb48218acf1d2240ac5168fbf068645f41c18cf488c31f6c1e543ed8a162d121e5c1d1000201d452d41ff9e7e45720efc9c300eb084400081df03fe077403a41338c3629c41c78ab081f31134660407580ea04cc07c81790b4e17c42a5842507960fb463d876d1aca3b6c81e871920be175c4c48615133626644c1814d0b2211341c790b517c20bec10043ed884a0fb426e841d213a26344c4837b1ce50f2e03a80f902f2169c2f883cb0eda104c6b28edb06e60ddc7698863257e03cc77243cba13a26344c4837b086a1e7a1dac4290892420c065407581f2152c212807485ef02d44cd413381f20bdc1da407582f2169c0ce902900ea059c00d813285ef1cac07cc5a71f6603e42d3874302f23874788815706ae24941e58f8483ff077c00081ff03ba152c21282f712e22694099c0b302650bde17b87db076b152c4ba8aaf134e02cc3f542f78fb610944ba87a1134d03e60bc8f1102ae169c8148e1d084a10740e488e7009a03e40748925003903e617b80f883ff07fc0ef87db12e24ce409c43578b4e40a40bc80e71dc60a347b541ff8002077c4ba933903fd0bde065933883bf084400082f703b610942398357076a1d0c4e2814d03be1e2c2a5816313ba276c82f844d086a35021dac76d13ba152c21290391fc226f44ed844d03be4d244e082e1269227043b68fe1030a2744745860f04ba19842308dfa86af076c4e883b50bae27342b3842503b618f44e8847303be27343b183e70bd240e43b883570f1719b49114771937a27344e889c1083a09740fe936116f636fa1abc9dd125e039c1ab87098f72129e2e787a50386237c2bd858b0f150d5e07389db214616ec2df81c302d616241ab84a713bd11ce0ed89d1076a152c2128709030a2b1c0b189c5029a077c9a48ee31382099c1ea84728e130ed42eb89cd0e12159e38c87430ace2712384c5e3125e10947c187a511be41240ef42f780020bda32ac69b032a277a1f7c3ef07ce2a5217bc1db05ee17de3ed89ea8423195400085f70e120b9c4b4854b0ee202cc10847718ee22b441e28b5715d20dec57e81a90f3a0bf40ee833313424d4454147718ee20b9a384c5f70ec919562fb8655155117de00085f70fc2463a2fbc5f70e12195400087e10faa152c4ba87eb016607fa3f5cb0315ae17c42d38425083a2bbc17e81dd1fda43a44d385c9060e4d44621902115111f563f08aae816705e42f885a71d2602cc0d6909a8bef1c242d3800103ba074470e87e10bed080610083748e13000438447c78fc227aa3d7c5e320a5195632a800105ce1d94212896903ba26843d0d34902651dc60ee89a112d24ce23b2c1db13c919560ee80010fc21954384872b934e463c4ba85a70a961c760bc80e703863b8c0d68f6b033644643b847098fc218f232ac63d134e25d499c918e8c7b076c4f54615876a0f1455b45f7934e25d47498a5a87db0fb41f3898a8adf05ec03681a0814f049c053807721ea3fec80345658bc63cba1e5c5bf01da070a198d32f003908062c6863d262907fe0ee89a6827307744d241338b4e40a403a80db25f23eac20e40b382f2169c3b68ce7185a4c947e885490272280a03ed16716aa1f6c5ab400180fa240403e8001005707744d140018e120f2c38688d900fa2bac1bd896f078a053419886550bae10949588aab0c2a2bfc0d485650e321c7439584351f062ce400081b5005602a45a990e70ee21ca44638b2d018e229c5a180ab88da143c44d8ff48003445c57f810115d625ac4b6814d0312205440c885910ca22ac1ad8f51212a08040fe87a1165a17dc2d280810ffe4b9c0008c2e805701f41e5870d066219542eb8709078a2364575837b029a2bfc2b287191f062ce4395871d0352445c9588615155625bc4b5896d0a7a06d405480b301561dc406380e91dba2d0c51c84ad113a227c45b88511ec621743d0802b06b615bc3b281ff02651dc60bc8ee3038606b47b581268e9b19c4911413382661fd2384c3cb00fa2b4a198c33103ba1c22198c07d066224041e5873f8e1a2362198c07d12020f2c32a807d256218541d88aff0866445c5698b590662490c98e470980fa268a1e5c1dd00fa268c1e5865500fa240433bc17d082e16b40e48bef01d2032c02d46178e9a3e0a1e5c07d1202195403e83cb03ba268c57f83b508664ac45558aff16b22bac0bc8e8b04ba383c30b8a8526ca07f46dd46178622087403f903518520d0c19c83471aee381430b8e1a85cb0b947e943cb8caa05e403e8425079607744d192b10cee1c22394c5d7036a425405490e716591c265558aff0f5e0f6474590f88cef0b6c555465b8bf219942fa46158c2a2b6c1f48a968cab01f45c4464181d21dc230ac3e307c22a4a2d6c775082e46aa1eec419123643a4065891684e71f4c3e8858b260903de30a85c480fb01f413980f68777251c43d819a865f0eec1834273865e068e3b48425034640c435686bb0d724aac5cc8661019611dc13943bb802605dc833427387ba07cc139907d05090cbe19788c918c20c92197ce3f119103de0ee80f7176a1094197841703a90cbe07b807d0bae0cbc0ed83bb0e3227144e689d10acf159c0a685648acf27141bd89cc8777076c21281a320621aec2a58163207227144e089bd0ace05341708d3a865f10940d190310d72032c1d7832f1e46) (ReplayFast.packedGroup 6 0xc8e2ef8322865f175c000859307260cba247c7e90fca2d52230c393070e2ac219ac7e51349067e21281d500021f7c0cf432f8e4a0cd20cfc3c9033e10944f5841710ee48b41ec89c113a20b6c1f18e48833f13e40cf4231816a1a5414d419f8792128421289eb13ca27344e883e10462039c20c8fbb0d76067c4f483d91d66096c77e85dd17d62fa468885b1091e11fa118c9d1139a000492e892f094210944e0825d0fca065c4f489df0f46159c64589dd016a156480089db0462227481f832f0d36031c3e6858b0ee6070c74585cd08c108c628780b50bb62244265844d211e08c22b3c9d1000210941ea89c511a642cc1184559938227349b289bd03fa36ec8c98c8c89f31fa4000448f89da277a01dd2530076160435885cb091d12e62eb85db1669123e90d87b888d30a043b74465882e2fc2221c33d1ba90fbe55d83d7851e31e21e2c81117c50b5e20682d680fb01f443a43b580861c5a16ac44705a90e9e19c8f2a823f047c5fa43918b160e421c7c5d7190502463bc809081ab1acc35686b901961832068c0d501a10dee221857086c317e4247435f8ed6402a1adc58509f106fe2f681be8603166c18042d7a6920b5a1abc3ef16f90cce287906485eb23941a3855882eb05e44fa415d82ba1172000c1dd0122268c048890105ea0004048817516950cbe256879e85eb02445c442e78bc214bc7c189c70b02414a0d1c7630f3a2164432890906c20eb40d184f485ab17fc30583b485731dd479e86b30d5a1e8c1b8426388321aec0738272833f1aec2b5417592de04e60bc90548267111c2248b6e80ab4d2c39f877502fa105c2a185a1158246b40ad819f02ea021402a87f6816723547af409184c6074400084250572169c04889ed14a61cac0598139084204cc51d876d02fa30b47f591c906ee054c30188d0826707443958a350166296c5208425026627b209cc1d114821cac51a83c50166296c2a1893d084a27b42d3813314761db40be8feb23921d1489f93751eda23340368a2d03ee0f5c1c78bdf0b1a37c423d84b90b6104ce1f38425069e0dec1af82fd083e10d40b58e31227e1192059c93d084a1fac16a8bb51aca106a048c1dd03b602cc0998091124a4dd43ed8138812304cc3e1809102f217c42128ee3227e159c20e8fed21d207242df85cf01c226ac00e41338e56150c2f885a703ba04cc4d389250ed211a463185f305ce1ae4359832e826702440bc85f10b4e1094771913f0ace11940998e3f05cf0b544524133883a25d45fb409183ba04cc49280910fb604e43a08f410bc218f438441338ca206b41ab40918e56185404881790b4e269c4ba8ad716062fdc7d593512692039c60381a907be1434298852925ee04cc5778b3d16622d1c0cd812705fa176c2368141015206d440a885910ca226c1ad83a71df2068e0fd825b24dd02ce2d3842512c6267c059933926a22b9c5668a7f0e3a2a9c1f481fd03462bec20e82fd26c2377215cc26303b600044f0892f0572076c2fb859f125e3e7416ac7690e8a1d2439a8f1b18c50ae69ba89e884c700040e881dd03b60b5415c81d105ea0b9c13187e114b5098e0e882f50762098a17ac2f5066605e477187e112d22332199c1dd0fc2268217ac17903ba0bd44ba9055134d0bd61d8833305e9119639585a706121a649738f2b0bfa02049498464866705e47718e3f11990bd60ee87d485732d24529899f01660ae43f08b4e8573258c99c8acd078a4d4453f82f502662b9c0bc92b115f62a9c0d483e105fa07f4199835b0f36217c5a6884120664d9434d82b9018e070c0d683071b8d0b560ed89e10eca076c3e381db07620b523f5c70d253d186e4f2861b16ad17ce3b48c630be62c8a3eac9a50fce26822f9c7450be51e86065852905011d162cf874525411e7e28790048e571d247c3872a8f233c9c81c4781969e1f6c5a6477185821b52395c74902b636ac9c6884b1882183a394cf3504f118f60a9815901d9186e5748ad1211a2bf2059c963016627822b3d1af119914161348d7889bb2ba455481fd150511de5508ae503fa29ea239c50501950f2e581825d155d0ec62cf87411f3908463b688ec83bf40d40a8807f246e10bc09680758196038a015c5e72095000603a890100ea00ac56981df15fe1f6c5ac879d035205344b785e9076200042eb853d084a07745c489a325d610d410883cb167211cc43884ad26022d0a239c815114e1ca21e5caab15fe31cc95e83d521f100ae03a890100ea0f2c01544618b7e173c8bb87b8879701d400083cb030a10cc21a9349038201d457f8e8b25050fae5a1869b03290f2e0ef85e900ea00042eb842512de07745c48901134605e477192eb15fe06a43ce8211083a4872108c96f0a7a3eac60380e70a1a14a429892f71672049c5a18b2d095a02a4226906283bf01d40008b5a80eb11841e581df00ea084400081d10ace0fac6b287191f6219842d3937f0eda3b6c21284dd145a05f42f485d70a7a28d4520893d149a11cc0a681a90f3a11dc7e1859105f6154c1b98375114e108416582bd10e212ac34745678fb6296226ec76d0b4e19bc8cf87910e2225f21f5c425083e0fac51a8a411476053417e84351c623cac69f44738bae28d4526814d078a0e3c2c890b488c3077c230876d159e01d41e587db0f0111860e8807500020fac212841f03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec471d877f16b10956142812504a916062b887830b0102f600c8e770179203e3f48a148fbf288c3ef8a268fef1eec3a186310b664b54050800f0fc91fd63a191ec8fd74d6c6bc47e58d1211423eac6c11af2001414247c98d92032c162906e894b0044005808c82231cd447440038222000a0e0c1c11531127e019849f0c1e3c9c8f6449f80664b54252849f1e4e3e723e3c7e3163914166bc86890a091bf637a86fd1d791ef631088788f5b1bd437c8ebe85df0bbc16e82eb14c51dc65828b1326822c3a21ac70b0a6a441c21a899502161dc23cfccc9020a344a3b9cf2724191dc608a8c648c2b1e0c75042a38c2a2652037c06f19e60a84674406f854601ba08ecc09054630aa088c11d0222332a2fac2530c7617d23a2c6890c761dc2043c033010d123e58c848f16a5080647a82008d531d145844433887e1aa471d8433142916362c68a748c5f25d44a987df12dd080e3178202808300e402084e28b8f15fc2e387cc8edf33441538c8e8ecb10548f94459813e1162272c4e514291d1659e87db16751cfe8728a228233300462684c7188d000e600811900051aa621f86a88e3b4cd46004717a612268a384c08b011e169c47d46ab8d56180c1218ec08d6730ac13b8c4c8d57180c3d882431d7d1aa621a8a148d17089c61d4651847e378231ecaaf16c62ab231acb5325be2d522c6c58d150918a660482431a2918564d287e51345180e62687b118a117de2fb8c4b047e3a522fbc243048230ea244c11b091117ce75a87b11d6116363f28a868b033a5c13b8e0e8ae3387c13b8ebe8ad7306c1448c4c88b30afc22c4065a2c620d43ff80c1119e04040328d3c85f318bc3559160821307ec2b58d1714923b0c08482f922c515ae1448daf19c233e4153810905f320bc423843505f113e627c8d688acf1bd43748ec28ab33f0c4ec44f99b960a246f6424d8c4a10a2017c04f049a00ba26ec3a108d112e681687bd1e91124e2498f04805f00bc0929180894b18c41278fcc89232b7c54c81fd14e912162c8885488ef13f4828447596121186589844d160909ce20c86bb04e5109635c87c90f990fa68a68b270a322cca1e4c51913350ede5818aef07e62aba1cecaff04ba2aaa1bcc37916aa1a5459d435786ae12421c9c68b0f5909c6780919109bd037e06f8cab04e234621bcc6930d2e2cda1abc1cd076d0cd60e68a5a865f0a1c6d942e980520f6a170cd6703e200f40cc42b9839e269212cc315194907be00080ad016a264a0f2c0b7119a05dc0bd89ac83bb1a5c45641db82f23d0a0e8c1cf1345067e0e7898c81bb073c4d34091898e3ae202ac74102c500060ed80010fbe074404881e503ba015452d89810f461dd49158055000207bc12c87a300aa24f421282b9076a317c90b8a5314a2293c34d86b30d5a067c51a93471216486c06a920301b9067e02a819f029a4d048458a4c83df01545188001145a0e741708a41146231dc941409183a2024206ec1ef0cca18a2048c1e503ba01540cf800114b62604174809104b201fc81584fe812301540cf81e50122157452985d70002296c0ee898105d228b43f48a550d7649541da8a4f14a21c1c29884a1149902460f2805514b607744c082e90f4617bc51d893d033e000451a809100fe29048598a530a86178406e807f1fce18d481a409180aa28d40f28a5b03ba260417487a3147600040488a412166294c3f48a550d7613fc8868773217e121438342e98002015451d8387084a28c41f4841b05b638f212cc7e914a9079602a800103a21f9452c405580021f7c02a41cb82ae07920cbc0cb01d20a3442b405580aa067c0cb81dd256200040e58fbb0725072e00092b10669065e1e48179000225d40ee89a71dc6194407385cd035a3dac0cb8139169e175c0118a890fd22d5c60385b11f362cf42ac8b46804719440d680e702f23b8c49c92370aee008a0cbc651035a00049a48aef070e2c0c2128ad707aa0c1c252405b835e072a02ac19f02f202442b8805b032e0ba412c84170cee01540e4832f1805096690a819f032e05e474583c90002024412c8df709720e1c71d425980fe05e4771842507aa0f6491b90351e9e05441a182592412497c00e85bf08e90ba62b8805b07920004212931b09f20f5423084351c75080e10188bf0d51065e0cf81790122065c17484170eea19dc02a81c917de0de4197c32f02e10ba6048800102f20f241ab921f05d24d9423b44b99522097456c44779eda372424b84dd184a39021abc42505d23a2c25c4197833e00041e4931b0ace05e47458357032e15ac9b2855d0002487c17484251eda372464584768ad7000490f82e91be9159e17481791d160f240008091084a12e61ec856b1bed11de25c800108ee159c5348aa3154e128454f456784ba2b640fe8a7286af0ba421283d50acd016e55782db07960d5c4ba81791d160f2421285810b1a016c669458d80022a241ce8df48b0310746fc457183ba05e400089a70ae22614745899107c609746fc8417131a0e1c6fa4573823e025477f82508ae30b6c177898485ef02b417b456b8fca4c3412e8b008acf487c71d432f85f643a42128615061a0cbc76380e925e515662508b3089f340d40a889390ae601fc91b81791dc617c4630801d08ea03842df85cf024e04b4297865e8943164c325844d0a1e22021c9c7e91341) (ReplayFast.packedGroup 6 0x316c38787cf058a3bec804806f821e265200fc003043e007c0378027045608cc127865d0cd235e43448c5b0c161f9403e87d50a0901be00f8003043e0224013822b04660904318866900ca048432880bd0a463c5c0658fbf00fa3ce43e786cf00de215436084191e4e27fa05ec21f046619cc334822b0c62090421980010a66307c03780bd18b6182c228807d0d92215205ec6c31531022600f80030866000410f8027045608cc12086730a7213f4025c04b132901963c387690459011e023804b89121262013c0031075007e001801f004e0494120883a804f087c12b801f0006123c97587a30f7e178c3dd8c39213e3b840138039183e012c11582410242149c03780cb14861b0437e404b8f461efc2f18c1f0bc21eec01c843302e216ec054800112aa131457981a9156a2afc90d873b1ffe1a3c13c806f0525009e6bc883b04561a2462d870f0f9e0b1483e401f8006123c97587a30f7e178c06040038866087c10e86d7003e028414280030e9a012c3bc866f27321c1429785290d123c14065802700fe01dc09190390c4a3cfc3c9857b00ca044c1478ebf1a2e03dc75d406583aa06cc0e18349256d009e080822f2162009a025c003003e0a1436b84330002087c10e804b049e1c2c297812310fa02f4089800105160a3c05a81c11d7d012e10f804b04ad009e013871d051e02d475f8d171d760a940f14027999a333c60080271991012e001801f2472007c142821f00061d3408086d70866000410e8f05025e1c040258065051e0224761882f054e4402032c76f18aa0192044c0650e3a0a3c67c8ec280cb300467c8cd0809710cc0008e511952392c2638b088007007c14280a10dae10cc10f821d00061c2c382868900ca00cc163804b20721894081852b0a42032c79f8793207a167c044913b0366044c08a804682070a1410e804b2072189438280a10e160b1c34486d70866000443e81030226041479f891d015e2542082cedb0869040e21980011ca232a467e8e4b098e040c4c9404b8e0a028438582c70dae10cc00081090a42012c4ca8113020a345468581ef8f062c6a089cccd199e319489886110b89012e7288e3b1c9e33f430887830096265c9aa80cd162104261428433000221f405e81090f3e044c08280af1a2a342c0e0c7831619044e6668c65226203da084c993132e02464af87831d7e024466640bd9ca238ec7278ca90c2a392a032c0030dd9011e00089948007087c00f8285049e19c433786650cb21b5c219821d00061c040328521019632bc53582a30f862c5c3e680ad1eb632a46008cd10d021dbc023820280cb07bc29a8ca9199e300466884e70ede1a0c17c4003850a093c33784330002044c001891d0546220410584b90982264a00fc0bd003e1c2c09286ec803f007c05e821f0cde019404ac0990452307a032c01f230a087c3378659007202f421980010d660194061852f0e0e02541f881090542383c0c88b1b13ae1dfc81a8ea31c4504263378e3b10320644751903513ad02568e0823c80cb087c33786590072006404a809b00de019416983f10d621bf2032d30d0382324c37e401f817a087c00f82550e15007e05e8d79164a026410f866f04520e8489590f50e0e04846bc8099043a15ac0848cfd008e030c00f80651ca508a6297887504521c1a05ec0bd0d1600e4382870b043e030405d905b0a56004400c809900de1bb404482bb0d621adc37e83f10f223a0a37ec7bb243610aa376c257043d1ace3598c328d17094c10f40bd843e02f43454573843e02f601c80bc87e329ac35d930c817b19bc32c80c10ae602ec05e809914d601bc1f8930c8d1735e404c8f950ca3094410f44898912041c67e456b8ad630ca2b3c7bb0c1e123a262ca2100022c8215dc2bb24ce4aac98642bb906a07047d6842a852727ec0008a9a84831bf415d8e5080df01bc9b342338f5a1bb4728422f9ca230cc7278e4b004f18442408027052508ae2b3822b1ca1042614286d70e0e048408440bda13e02f4657421f843e10fc42b8432845b1eec03e41b3836634f2115c6db1ca5087e10f8dcb045637ac1208de0845708ac10f9185046508ae10f8dcb0ca23082114d0fd0d7629aa10fc229043e08b411582271d2a46146cf422d843e08b46c241b3836632a2116d185045d044e21980011ca230cc7268ca9022613141518881132508a61148c33045a38ea114c2290d1508ce6e58d690466378210fc221043e38ea087c10f18ca041c60047c78f8e2aa23fac7f50f7522762de901a9137000458c488b83320752440cc5d0b962a0243cc7bb0e864d6a41dcb190002288228fd2eb225a123e28f848e8c6b20ec31a48758636317211eccaf18ba178c11e85cb09b521ce54c800113f121664fb8857800229d23d5cf3d213e3f623d4c7ab0f52316a42aca0d1531063e31d818e90a7188446e485193d21f644f5483b90762d6c3ec8b5890771f743f18b5c8fcf268c3f189a48f8f2aac3f18aac8a3f147c58d87e716b1147e3f487c68a3b147c28e47db90762c12261ca8714ea1f6c544420ba13e082a087c103021e3022260c4c11d7a130c667484fa57a1f32423d2bd0fa120ee59787db166120d654c8b6515591e06230844d0f01130e2618eba89833adc26284c119911b3e34486310c421f2436746ed8dda393a117ce4f045e38ea40cce511caa)) (q (ReplayFast.packedGroup 6 0x1f43c7873704f1011e00182c11af20b2c31d80270866000453b895500961fd403e86c10166127c31080468097000c1608d79004e1ef424792eb0ace48443f540478bee393c71d82451865011621f8027045620ea017c2cb0875009e21f8003005e01643858027009614bc02290b1008e09245654047804e0164385804b22be0a12022c0590e16012c2979223020200bc02386b901961ab4013821d000618ec36b8433000235e4050824900723c140b0806f008a021c3c885012071021e1f88087129501160228c32810f15c42c08b07023901be001802f014235e401c80470d72032c3568086808b33f471d8e4b1c9e1e0c022404b805e011c35d80030c76012c85889ed0522059410d4047804e01643858003005e18ec2198001008e01bc29492230a5e1d146bc80a1049200e47828161011229ac41a86a92072252c23087490b3e40ec3c9821b2056004c4eb815f181d022603780590e16000c01785290e8a0284911852f1af200e401380470c761b5434286070bf61eec2d487bf0b6e16e42f080891f7e10aa044c2490eb20d2414b9035043611ec09781d480df000c017804b008e42c4013843300020414124808900dd0416282802e8097009c02c870b005e10cc00080031af2028412481610095011e01380590e1600bc34d84330002000c16086b10d7a35e40658249008e488c2978f05020a29ac35490390c4a093439a8f3f08c21dc481e8c470316275a082c02f00060b040508d7900721af406586b1010f18ec37e40478006009c01782c11af20924166810e804f01643858003005e18ec5ec80270d76085c10a818f052202844f6852f052d009e001802f17b20164385863b0866000401380a105821d14468852900dd009e02c870b000600bc31d802705821d1410b85210a52187a013c003005e2f6402c870b0c7635e401c80270a52488c29781251e0a011c10b82150daa015c2fd81f7010e29ac41a87db0d5208443c0894a810f35e43dd85a91062070c445404780b2009c9118d790e1614bc7828003005e2f641468125007210cc00082cb0952011c31287bb09861f6c3598087048618a43558eaf0376292a043ce4b0902393a023c02f0d62000c5ec8027051a01646bc8039008d009e6bc8039000600bc5ec80590e1618ec2198001010e234410b8011002a187c29086d50bf615640138835023a30ca043c003005e2f6402c863b020a18943dd8a6b021e013c0438fb10431041601786bd01961ac401c800300b2011e31d81f70852011c53587730c1d016601780590006092c07bcd790582141202cc02f0006016410280a080b300bc00188db232235e2023c73b0f7500be00187050e0e00bc05082850496188407b80470a6214bc2498859020a000c142824b0c6e188433d88790fb601643544105849618dc310867b22fa30346348c2d0692359202cc003050a10cc000811900c6275c2d38621049607d4004803d1f962e8a023c00301420a1412592ed08660004037824b093a00cc8ee402f80061c14383802f0226011c3d0852f183e01640828665162e12ec90b82bd052e232a082c059022602643828003020a4acc4164105808e1e843828707000601641d285310f56163408980f70c3a14bc60f8121005e10cc00082bd04e61f4c3e885790b7a274c58e86030be604143d8891f0376345a082ce55046a36c202cc1130e0e011c29781210a6214a43d0809900061c14017863700b219bc53585a9151e16dc2dc85e102120a5c4678105043611ec097410981320af40e38105919e125202cc70502461c1c02381210a621e84001802f0c6e10cc000867b10b204148ba882d00b2015c3b68feb02121f6c41a89d700c630cc62782a9181104263dd9173140a2a3a082c0030e0a1c1c0918637008e14c433d802f02124d24082410980061c1438380470a5e2b0a023c1130132000c3828707005e0224023810902220afc959884881ef4bb409986371e7212ec90b82bd1059011e08980890132000c3828707005e18dc2198123021219bc3388a6b0c5e16a48b98a8f01ee15642dc85e10a6a00dc02382bf08b2212427d812f830a07140cc836d06b9048e84f866114d50426089800308660004382870725da00bc0254027804e14ac26181091329044e00187051af2092c8c841118e0a000c383802f021f011c219410980c21f6a082cfeb03a9040e03e87f525d503de2f18a8e817b0a444f6409580122f42048c29103a9000e21f80031bda372c04a80031bda372c37a883b01ee02440018ded0e1604943458089017903de37680918006087c0488ded1b961bd4337883a817b372c13b8dbc812310fc0018433000202446f581ef1bc102460488003043e093c27c4091843e095c0018ded1b96024404ac28f191d02460018ded1b961bd4219889b043e09440018ded1b9615cc13b80951b79022604c8efe804f39dc6574003887e000a00fcb170f99000e10f8003003e0a14013824f046620ea013c003003e022414280a10866000410f8027045608cc12086890c6219a4032847718b6151c305811108a201f44c386cf1e721f2427b80910bca148c03740918ba2028c3694089850a10cc000821f25d6123c3d187bf0bc617848168089049e08cc262809116150226219848f25d61e8c3df85bb050a1eec31280a1000220ec115823304821a2431884770cea) (ReplayFast.packedGroup 6 0x7c38240cd833201744c08c3714620b749228a3b127a164c38f854f0896033452690ff145a43c472c8a510f063e2a066ca311476260493e852b209e294407d84df09d203348c9838b19e1016608e80590872052c20881790c8207220aec3f30d7d052e0a2921280b307740a2811d00b200c44fa81792425016602c81411d22484c20887e30f9e29542e78a6680b306a42ee83af1ee2016445880ad2379051608e815d028a263c21e83df186e491456c8a9502e606dc0a0815b029600c20dbca9515b240d40cc8a7322f24b3a0a5c1a7075e3dc445388b11042207c0de9115018e035c57b928d15f105160db811d0bde05149228c370296150c0ad85a100d2413462181eb078a08948e58269040a2e9c548420584ba0b646db8df5044236e20a5c15d023a051421e83df186e49143cd81a70bd606dc2ee83af006214f42c9871f029605cc3b081f50282413481a81eb03ee2a7c87f88f102ca22cc7ae84ab08d649ec55141f799123d947bd41f58e3e1e6c2ee8f71114e22c44558865103e240c1d691530369052e018871f0f3617741d78a9104ba28f44348865115623f47b887b302821a5c826903515ca07ac29782d90e162b143a98e02828b1e6c0ae811d248a30dc0cf81450062056c4fa8e910b12073c4c28c8910da20a464080c701ae2674212843c828b0fd43cd85eb0bba0ebc29e871f039e2484491898504ba322423f886910da2194455882911fa3dc464087b3028a052c06980d7019e1a5c003c691000d05760ae81dd8fc62bf20aec11d02ba30dc3cd87e30f8e49145748c8910d222ac42e8f7b150640d403481411ee200c20aec1cf00b104760ae81dd045226d408e89f303ea10445098f89263627f45bd81f7141507d62088a1312762e5c884820513fa2dec12e81f514164074232833900ef01dc605420592764424514821f040a1a5405c8a1a845305744d881dd02ba08a496e89f0845308a40ee815d141e27bc2088f89263627e45bd81f7140d08a60ae8a2302ba1ff210fc2d7040a01dc01b8c1283bb05740ee89b084070fe41e041dd82ba28940ae8a0f03ba0574101879b035605b42f783af186e27e412e83f9075a21b441481bd018e035c50e85290d724a348f4812b084e171c2dd85cb0cbd080e3fe8a2283bb209c0aec15d13d205740ee8203043e4b744db421f93a21e6c0d483af186e270412e83f9075a21b4414821f248a273210fcc8101ae277c29486b90e0d080e454815d82ba080a10ad1fd15d1081620786e107b9080e0e692dd14b105763aa82030d2e05742ee81dd075e06a43cd8215043e205447e91150f66305c0a081470e320814018421f90ca087c55581cd1912295c98d8aea843f098c0e68a56842b1e6c0d482030d2e02d42ee83af039a10f41ef840f081610442c78a3b04ba28f40b7838d0ec221ac43688651ed220f440e88fd05f60a7488a87b30417079c73e4205a18a431c798420383ba057410181cd25ba295a101c7550b3631843cd81cd040614bc953843d07be102c2088a3b0b1e05bc1c687611912097443488ab10ba3dbc089803103fa0bd42748a4d21e229442f3846d111a2b145d54203a5ba293a0aec20502ba07743cd82030d2e1f8c3fc84112636324497080e7046e1f1c12e83f31c4905760ae82058c562bf20aec1dd0f360574101cb53182e4c6c6488aeb018e039c0748aab073a2d0c16f8c8907e61a84931886a82bb080c3cd87e312d21fe4884931b218e3244970815d01ce2d243e38f6f0abe3222101c7e3166d078e19c91f683bb080c0ee84bd0182078c05a89d106ae3e2498d84111382043c10289cc83c7080c4f4820313ca080c45041dd840625ec10181dd13ba02b44e8835708223e2498d8c9103c6270408789cd0eae081612e83f31939080e0ee81d9134626441ab84111f124c6c4c2810f131a07de12e81f5871a0fcc70841ef8bbe116a0f1c6b90c9a41d20eec96103ba22844f441dd83b201620e3cc6f00610716364876483833f5464041b384ba0ee20c7c75b031a037a0c5c1fd1ba505c6333927e821f053c423410783561afa057c5db016a445434a9016815711342c880af021e144c08380ab111d05963cd81a910e105863b18da0825f02d4097413b90ce28f2097c50f0056223c2654123889a051c1c78ef522290486256850f099104761e98a2a823702c40ee40b3882a02ca08ac79d0759042e0858b151099042e08d810b022a2fea08cd0e9122d044e3b08fdc82230ce41b9410f8ba63f3a084c7f91441041600087e91445040e4eb838d15bd03de2528126817b04ec183409180860302045c447089211ca044c00d060d021e337866d011501be00080658fc2289a02cc7e71341012e86a89e6808b2c142878b0e807327ac0ec8a26805f269c4d087d91349009e86989a2800710fc0178027000600e411582330482011412589cf0c42147c42987f70a4e01f4065906f0596118c3298090808b000c01c80f7045500be001802f01420a14022843f0071011e102927f1e390116115823304960812017c43f005e000c022824b046600e2022c0450006236c6bc4039804e20ea017c003008a18ec0178095042d00be01c8003005e011201cc003008a2f6431d802700722a9410b8009031e35e405e81028073011400182c11af200e401380470466090428f86210b66214c03287f70936))) (q (q (ReplayFast.packedGroup 6 0x1cac0ae8b4915d214f43b18173039e268421c8e1d00a607b4595859101de243448789131ec603ec4468829036e0454236846f08e2320412f826101b2200c40284af0e360162077cb2b15fa295457481cf13421d8c5a4853d0b4e17741fe89690f3217a427a869b0f82038c0bf888f03822d0494580ee83db41347b681dd868e3e1a0e0c1730a7a06ac2c8846d111a480441284ed190105fe34d8ae903560ff43cc85e9075e2084432887119020454276825b16820b4c8ef85891f2e1cc2029c1cf13421d8c5a4853d0bba06ac1fe87990bd223f4483882110ca24244388897190206dc27a80c715521a6c2768b412516014c077c46906f22cdc28680b515921332053c7d910761f640538afd144203bc3eb8b5281df25a461f9339127e050408e89a0814f01f43ec89e5003e258431a8afd144206a44b48799003e0ebc9bd8aa904ba0fec08a88691ec6217448691ff15d21d8c4618da109ea08ec5a0869b01d2029c2c4817f1f0e03bc97890f50e6e0d1426940a781d23b8c74581c30b9a06b428380a721ea148c0f680c283774cc44e0418b881210e4411415d9aca0d1c616411d87be326c1aa4107935a04aa03ec07d003f04741ec801f2346349479d8c7517e60d1c61b810714822b645078a95129e41bc4648199180a263c57e82df16021a4c81a818b14e5041e08e83d9003e468c61b872b00620d1c3b485a70382041c81e8edb03764172083cf3b17e6468c38c83af02ba289450389ef144227e42ea83f5020d05762eb81a902ba0ae40d483af033e073c1fa89a10d7e26120aec3af14b2295451d815d1461070608e83d9003e468c61b8345068e2fcc79d8439206a41347888e1d03322f540bd81c11a4a2fcc4168c750ed232fc46e8605109e32143ad8205024a047c4d68d6b155211a41f441c181ea23220ddc00f1191063e6a28e5d0a9a39b20b8c79b0d2631f43d9411d831e0f6408e81bb240a4b7407a81c1060a102c19d817083830f6496e845507b204740dd920525ba07040c78bd503ba26c44e689c1136e07f40e7825d05b236e44bd8a3306d633bc06b89de83bb2f5408e920503821da476d88ef0b1e09740e2c2d9032337d40c8818d184e44f469541bb8376071422a41bb87b249141ec818f075e071461b858f037626c44f489cd13ca26f42ee81a90d260fcc41981dc8377083c0848c370b1e04744778031075e07ac2ea879b0d26077438c87b311fa21940dd81b71475077608e8c370b1e09747ce860f0b4620b40ee814f10a6385c6e182211af9077608e8b610411071696e83d88383053c5b0418f831e49141ec41b78356080a059c0b3038a032a0c7c3d9023a07740e08455023a06dc0ee860f03821d1c39b8719075e063c4d889e9139a26dc4e085dd03520fd435f81ef13c9063e08e81b703ba183c1a28347031d07be06a8704831f17d45b0818e83bb04740f7811d0cde19a432e81b703ba40c40a78455041308244f489e5226a2702104c58f04ba0424104820f93c62892104c693220507be33786690cba1da486181dd9e721ea44b441c18ed24dba0ddc79b10ca06ec4fc89ef07fe06ac1e041bb90ca322499541b78ed241cc20780cb0d8d04a658e8001144903ee29e85d5116d03360a78e8b0b16213a02cc6970bb21eca023c7190e3e016200fc01f16b2007c0238a2480e740d403f83431092232c0968127002214bc4674047803e0474580897100e64b6c52c81cf134a491461b8aed155a0974023903500fe2ecc19c8347068640ac4658f350cb6083c06a866a808f2ab4543838b05b207f46e480471be901ce00f8971023a2d5406684392212296407d8aed02522ab416f81b7206a01fc5568aed02e62c041a1884911963e44096801100e6233c2918b2f06822d120dbcaad15da2a1c1c581fd179e20b46e44129960210e44b8910914b20fd45aa840f036e2a1c81a8151068604a20dbc2ed071638f2094c07f17660824939801d013204a207dc01f023a10e44b8910914b22d54580840b249246a43ba817d02222cbc18190350c8a2a1c24b82ed1cae0fe40dd8aad01c633fa066c97105724b6c52c401f803e288c00f8aff019a007c07d811c82971694873808100e649ac4d640fb835225bc96d8a57039e268c21c9245087a30dc57583df15560f0443688291902031c06b8b430a521ae494684dd0255033600f8aff0f36007c08e8b5312de1a4c06689a30872442452b924501f62baa0a2c3af02820d0c0da80a9062503ee1fa8b53075e30dc3e3839d05be3224435886d107a2104414829b046232040548b39018e035c7c88b43150a148c0fe86a52511033600f896f023a073c96d8a56803f047400f80cd141e24dc96d89ef035603ec922843d186e281c1ef89f9078221a4436885d10523dec64089f7018e035c03f875081f724dc96d89ef248a25fc50380fb01930fd40d580c903820f0207dcc3713f103363fe801f828a24440a2811d003e4b749228c370f3617bc51d8a31191221a445c88ab019a00c42a1815b0b4201a47488c4309d20f143198204819b28ec38f8f710282413481a8a4d21fe13a200fd2dd003d01661918030803f047402c92450f3605142ee83af127a260451d80ad186e28c412e82dd19120fcc434886b193622e444188ab107a050414d82991d221a5c52780cd006216840f78f3308ba0bd482e873d01aa) (ReplayFast.packedGroup 6 0x2360b08007140e26c40dd89ef005e007c81c860f13ee19b41c480cf011a1d8c0b68a0f075e0ff43cc81ab207227dc1c48f6905f6183c3368a1700c616643308643126e287406980310b3e0f140ff834d0d620504929881323a62862069c3fd0f3217540e0408d8a524934075842f084e11e404640cf93ee281c21189f9105a3072003c161136206ec4f7802f126a24cc50783af0422421c0188a1701ee1c64003931f13f1001e2ca85d50a7a0ff40d5816d0f3217a40db886910da21944558829117623f4343854f0aa606f43d9802d0286033c06b80d3000d03de84382111362283c81c89f7263e27e412e82d903224b44133919301ed06ee017937b23fe27e450380ef068a064e0c989f70cde17d4382419387120b6472c8d8281df283c4fc825d140e40e43078f8701de27da0b2c69b0d4e0654587416187b200bc0b081650f320d5c86b937b0ec606ec200819303b226449a1886911562174461898320721c643a481c683271e641d789d112f609749a180ad05ba21ac7b1883d121a0a6c6d084f50d2e277c34d907f13b905960b091ff06ad05860178799003e0ebc21e83df02ca07340b08a410352071451d84230ec605bc0c980310e92167c47690390c1e161c3b381eb078a190c330866d249a10a41c48a4d14a2494c7b48063149e0bec287834d0282204a0c9ca4103520ebc0a381930e321cdc3a38c6f085222c4929881f222a293a0c9c1470b2a14f451d816f148206a41d790390c1e07ac3368389149a048c0318a4f032616bc4068f5d14a107160e68a4103520ebc1089087263e294c5268a31024609749a18a4f10d214bc4558ac518de1c6481c81c5145905860b2802f087a0f7c3cc85f126f647fc1aa81610062150c3a4859f11da40e47c38c430eba0f147458201268608147b1890d09ea368434d819514f9058621e835523fe4dec1ef85dd0f320ebc0b08ad90ec6080438c8c6f114e22ac484890309ea016434d925315ed080656c90390c1e29cc416821682c3051c2a5843d06aa47fc9bd83af035209749a1886910da3d8c455881d121a31bc0da8719015240e43078f87043e19b4745819105b229c40b08a7c82cb00bc21e85dd0f32007c1d7892b125a27440d48221136e05940188749042223b430789cd0846161c3b386430cc219b4926842913b6277c929846d13ba1a5c05a84ad0a1e30542b6888f112a158c29f8541104215a44828c531902016430c844f01a105960178799044226dc4e881a9087a0f7c2ee85e9003e0ebc29e8201139a108c11487190e6e1d1c214925313ba016447e8165005612ac2d889de845324bc30786610cda428c4ed81c113be14a41af924d0aee1e3a0e0c1730ec614f42f481c11fed080629e802f0f3208844e8892f087a0f7c2ee85e9075e1db4843931f2146163c12e934308fe21a443284ab115623f41148719067601642a789dd089614bc562922f27321c2c26d8021017202dc3c485b7040108a63cc89d1268621ac41e825d005e0ebc81c89bd05b208a44ee8697016a0a6a114c02f207226f416c89d104ba14bc5628e030f6237fa110c9d1087a0f7c8ff8355139a4d0c3b18f63121a13d46d08654843f14a45d641078a5e041a10bc3892599021e1a283430c1e3e1c8c2884a809b218461f8203009a055c043420f832e4ce2104c19906862122101cb990c1e0d1c74841ef8b4e40ac8c3819883c705f40a883031ef107760be8343066e3de20bfc17d205604440cc417b82fa0d0c19b8e9106e905c660282170c761c120aed1c903c640d209dc179128e40340cc40fb86de0ddc19c8e9080b74b4402d826681df20b406cce8b0a6d02768ff83d88127220c611860e80a71af404e85b0805f00bc580802f0252007c31a802f003e014c4f4809315da2d745aa8a2500fa036452c81cf134a00bc02989e91c3a1cac5a6853d0b4e024c576801f16ba0fdc5aa8a2500fa036452c8173155a1d8c0d48971087207b4071843d165e164407d80ef1f2e077481a40ef805e2cbc5aa801f0476192407740fb8bd20ebc12d8efd058a0454434888d08d611b41f640ef8b4e03bc2c5817b072203ec3c940ef805e2cbc70e85a716aa25c478881a102820d0c02e8f6b214a2cec05b8c8481b325c45de8634812700bc02989e9003e057431a4053805e28944f1802f003e2d745aa8a2500a62bb403e937b155901f61fb87630f3a1a7c09d4053805e28948ff89e2805f007c0298b03003e014c06c801f0c6a014c00f8a270bba2d5c349807d0f3625cc4ba83af0e5605742d38b4f15de00bc52d8403039e269c21c81ed1c3a2cc43e080e3012605c43d9858b0ece40ac38c8f97061e01b4307823b17460bb47218dd306a638d2049c1ed02e617ac29e85a7035217743cd83af11fa241c47f882110ca418440e88af19024c741d6809305fe096c13080ef206a0674748817b07222e6407dcba311ba0b4a077c5910a7a17741d78141068e154c88a8da50e4e1d741bd8888805f30fc99c893f177a050401783df193501f600f805300fa036658f80a78002289a03ec053003e27ac5138335003e18d4029801f144e17745ab879b0d2601f41d787b30e323e1c9bd8aaf07963a2c881407d803e289c47e886523fe4dec5778c89155d014e03e801f0c6a1f64053810913ca2bf452a81ab07fa28844b289670f3217a400f83af0b4e)) (q (ReplayFast.packedGroup 6 0x7c5ae879d144a4d0c435883d0072269416e83af015a0a640f3886d039e296414d881d03522e5c4f4817902ea3a2c5a685d7036a05040cc894707dd00e60178007003e2d74580879d144a2ab49a18f63121a0fec01c8a59039a27a46588b590ebe13d46d0869b077a2d1201cc007003e2d74580879d144a2ab49a18f63121a00bc01c8763013a2bb201cc3fb0f3a13d46d0869b032a2d12003c01f000e029c003801f144e00e452d80dd000e007c0468b5b163e01cc513802f00b201ac0b88b47008e2cf403c80b5095a2cc4199859708da143c0188c1500d2228c4498a8900ba220c9404047803e001c0178b1f00b201cc0358171168e00e452d8aef02e602345ad9093080617ac51385dd160606a43cd8975075e011c297814b03be2cc4544859708da43fc1c588f111e6219445988ff075a2f0c13b87b280d7016400f8007163e01cc21c802f011a2d6c4ba84071eea05fc92481e302ba014c5a7806d1662038c5448b470e3e192c03581071679016600f8007163e01cc017808d16b600e452d8a27160606a43cd83af155e09fc06981b7169e219438f81f511fa01640a08b3d209a40d42978ac50e1609c43a98d7e811b01cc003801f0072296c58f8a2712ea00bc0e789a7011e0232039c007003e0d9c01cc007003e2c7c0678b5b00e600e40ba8b4f0e3e4dec0bc8a27134e02b45818975155e0f2c74582dd01a20edc0a140d182f210240ed817f23ee251c19d8ca28073001c00f8b1f00e600e44d34073800e007c0678b5b16061e6c513802f26f62abc068818b1fa205d4577807316622d3c6448a890e3e21a445c90fe81a3007c003937b07962abc0678b5b144e2c0c0d4879b075e27ac8ff8aef21260edc1c6816f19123da4435886d10ca0bec41e881d11fa034459e80b50d2e016488a820b05390346017937b000e007c8ff89eb15de0edc0678b5b071a2c0c5138aaf0f363224434885d022622ac7b7803110de05bc849859b079614bc17a8ac5166237d45d78bab054a22d4678846d01d22d1a067c007003e289c581802f01a2269c067803881a300bc2f8801f000e25d49bd91ff26722abc1e58aef13d6034401885430e92167c81c8f871886036454440d1800e007c5818a2715de1e6c5578c8910da207443488ab005e17740d483af028e0e3c88a81b508962cf4016c0a9245d001e016801f000e29aa016c007003e1f5c39f80ef14ae00b40e78716805b1f5c00380ef14ae2bfc00f873f035217744b5896d0f3200bc1d78c17087a04742038aeb02da01e459c8b2d016a1a5c0b88b43024212b4236850f006230542b688a3111e224c44c88950ac614fc2a0805d104215a4441881f120a122c2438c81036a0164309802d01a105c621785b1249a03ac35e807f1dfa1cc4169416d88720ff44b7852f0b5e052c5a18b2d02c200c40f289f5025605dc07141618b22070208ec43d000e1f5c57f81a90bba1e6400f83af0c7a0e74211934310d621b441e881d023a2ce405a8697222a0a6c0a082d9206a2a1208ec02f087a2bfc0d483af0a5e2b1408e8141068606d40549239248e01b4542817104090476017843d15fe40d40cc8a8500da05c40bd820481df001c3eb8aff003e1cfc3cc802f023a1c5c05680ef02f24dec745863d073a0fec16e8143993605040cc8947192903be3eb80ee823b4dec31e83fb26863d8c48691ff15d61d8c27a8da107d5045e0e88a5681df437c4f340d3803e3dd43e040c982f238741984007800e0f62043c9370002254a026cadf0002281a003c007005e0134507894f010e0a7c5de8a41131e023e2d38439087a38742b7820303de301433080c8810f01344a7802f000e3284507801f152a023c4c882dd2242283c8898087194221840bc820322fa251c337894114e5023e2d3843d1efa108a026c11d005e001c04780ef009a1cac01880871942169c00f8e1d040607bc21e866f0cda45f498581eb064a3e540d88b9502860bac4a080ad022e02c450b89ef1b1228642c880d30a4228720a1c66d0cc226044cc81ff0b22034c30386b1133a12dc54682d325e241e41c9857d258904760178007011e03bc0268ca101ef03dc503404d809a4302077c5a7087210f470e856f040607bc602866101de16c407586bd1dfa0b4a077c0cb0193007407181ff0d624e1a047c007011a00bc650808f023a281c4fc80c913de30fc1a380ee823b00bc003808d011e1cac01885d50a7a32843cc85e9003e0ebc05680cf04fe03dc3b181cf14620b7412e9343193611fc4358f63028212ac41e890d0536368427a869714a21a6c52781ef1d2241147eb85ed0a4a1484807870881ef067c51d40cf987e05e40268141023a0722047c72b0062175429e8ca10f3217a41d7897f130a26340d4934307f609743b1886910da3d8c23f881d105224342558da109ea267434d852513321644047898102e63204903888c811f25fc1d78c3f009a050483c9115133502360178ca1003e10f4107842280bf4d846df4007800e007c0b084e4800f058401789b1000e25fc0678a0700be0d14046937b13f2064c503405f92fe26c481c860f13ee19b41c482eb00be023c61840cf92fe26c48ff808d83a627ba003c1611362283c0178799003e0ebc0dd89ef0356001c04687190e6e1d1c3a480310a7a17543e0842924a6286402c88fd20c200ac25585b11439) (ReplayFast.packedGroup 6 0x1c1e9883b003e075467180cd13ae2bc4439825d004600ac58988ef1636040c16f8df48057000400383d3160a275c578887304ba20ec16f81a9075e048c584802b1636040c6fa402b800e178c3d187430f71008e00383d3010e1dd420b81850b5a036c088807717dd007e00383d300022bc40438b1f0f3a00ec56f83f7003e00b42ae8b130bae008c52389ed083e00ac04e8b0f00b20584582402b8002001c1e9804f1636157458985d715e22b7c1fb879d035221cc9a181f710da29d440e903500fe05141049193024d008e00383d3000200b42ae8b130bae14f400f8b1f15e200ec56f879d03520ebc0bc805f00460184584808f160a16947798b0f005620547e29114811f001c1e98001163e00ec56f801f005a017c0118061161226540bc855d1626021c0558b0f0d7a03cc83481c30b9a06b4285857708f200740ab819c80c3001c1e98001132a02b40bc855d1626013c58d85930bae14f43b18af107ee1e742f481a9010e0ebc2f180610b4a14ac7a78a750716023c479890d09ea1a6c38186430cae198c3c28fc31891023e0bc8817116e06d4255814109c2251c0cd40618002001c1e9907b161e26540bc855d1626013c58d85930a7a1d8c57883f70f3a06a404383af160a018453a92370232023c0e182c301da416c0a88c85066e04fa047c5e30b9a173c0d78f830276410427140618a2e0e2c7c6864b00c20bac43f88870cfa219441c83ab06b2091a011c01f005a017c000800707a6013c58d855d1626175c0438fd1180e023c0118b0516122c3c2508a7480bf05e4000800707a6013c58d8129163d013e00383d3000215745898af10352021c1d78acf0b4e3a445f380d102822c245828ae3222900b600f8001000e0f4c58f803b15be1d8c57883f703520ebc0ea8ce313ae05bc0278b1b0206017c439808f01ce2c3c0d18815111e229c0168b130e9e17840498b090bb602d488a81410ac21fcc22580450995024e003874f07a6021c173402d8002175c0a3838f222a06d4225802d1611017e3ce8001023a4d0a027c00707a6000456f816f163e2bc41fb81a9010e0ebc0539043161229d41c4804f01ce1e2c0d18b05102a048c88a8fa11625013e58f8af115be0fdc439841d09222dec12e805e803f001c1e992eb000e0f4c000801f0aba2c4c2eb8b1f00762b7c578883b00fa21cc1fb879d010e1d0c2d38e1d009e291c4f681ed0ade2c140b08b0f01262c2428c8c588127178c4d690fa809f38742d3800707a620ec000808702f24ce4814819d132a251c0ab8343015a0bcc07680c9009e01c44a08a74803f001c1e9883b00022c7c01d8adf03aa338c975800707a6000457889d70ec60fdc3ce81a9075e03ec5898f4122960504225801f161202d434a9115102a206c484889509ea1b9c266401f800e452c2258f4102aa0f4c2f0874313ae1d8c57883f70f3a021c17a8b050b32007c587869d0a2a11b427a8093121d03ee00383d300022bc403e887301ce1e742f481a9075e14f42eb814701f62c240919115160a2054438802b09563e8a07dc00707a60004578807d10e6039c00385e30e863e1c74c81c28077001c1e9800115e22c7c3ce81a9020e2c6c3af8113024215740be8b130a7a175c07d807313da02747b68b0f160a00ec5848475025d00ee00383d3010e178c297803a80e74d2403940fb800e0f4c0008af1163e041c58d875f022604842ae8b130bae14f40be879d0bd206a4439934310da3d8c45d890d09563684587812913da1084294817f01f645244dc4129800221cc3af8af10f3a4d0c7b1890d1b422c3c1fd84f504ba3a2c0b29069132a04ec74f41218f3a00040ea8ce3269221cc9a183fb023b05944334113800e0f4c9758107800e0f4c0008af10352021c1d7876d020e421c5639375159e2c145848b130246275a083c0072362001c1e9883b0eda00045788b1f0f3a06a41d781d519c6275c0c29349042221cc7458b1305be4d0c34f825d07f6175c0a3886910d621b47d988ab108220742d1838f056a06d4225847503f602a42b283750da20ce469a40ef9eaa001a074c45f1d01038e91b83dc81b32f346b78df8814f1d0c05340d3800e493c1a38e91198903463368fac819f001c73b85e30b4e2f02053c5e32735014e07385f1249a16c435e862d00a615dc2c3857d1dfa0b4c2099312813b17b42d7924d0a5216c4075857d0b76172c09584270cbd023e35e8194811b07242c5916a80f314f4242867d1432190c824407382f2104c8a0817f01f607742298947190901ae4048f3c80d31e8c6768fd2808f05e477181c3035a3dac00387a30c2e3df42bb85791e7a06640ab8347003a10c431d87ae80730adc42284f2805f0694932401f8962148c87d80e51359001e0038129000e00e400f8a25134a073c9bd8a58803f001c580801f16ba00bc01c937b14b20ff43ce8a2512e207344f4804715da05c45a28059165e01a45a685d702c101a6003802f007225c4512937b14b207344f4808f16b201645978597008e2bb40b9801f16ba1d7c21c8b0107fa06a43ce83af02b627d40348177150e038c1c5864b03463da447882fb0f0a1c641a54059829601e2023c007005e00e44b88a2526f629640e689e9011e2d6421c840724923dd40bf805303c605745978b4d00da2d140718a870bae12840838b3a8073001c5808aad04ba)))) (q (q (q (ReplayFast.packedGroup 6 0x287406b82b722da210c7b687fb207e285a01ac02b000e009400f802f234a288c50783d3142a21dc7dd804d10e60e1c16d825d1f7600d2012c01f000e0094017c01f000e26c41e98a1522fe007c4d8802f000e0f4c0158877009a007c50a83851f76001c00f8a0f07a621cc12e8a1505b600ac01ac0cd1be900be00f800713620f4c50a883b020a007c00383d310762854178802b0f46283c8198ffd11b2053c439804d04ba0e146fa402b803e001c1e98a150fbe007c003802f0aba287c015803b141e0f4c50a8a2707ce008c50c9043236227dc068804d083e0e0c50b938b1d3500be003802b07a60752015c03b000e007c1e98a1500462864017897f018202c401a802b009a1f7c00f80070aba287c0118a1907a6285482189f701a20e0c50b938b01f100ae01a8073005500d6003802f07a6338a015c01f000e008c50c802f12fe02c40608a0f07a6285451383e710e600ac12e8179006a107402d8c9c806b00ac00383d3003e28548d887de805f001c00f83d3142a021c0178007003e0f4c50a87df003e001c4d883d3007e01340b78a270ec600d4073803b00462864043874320861e2c4fb8053142e018c50e859923a601e450f85e10b3e129c8868c44807f4d2401ac007003e0f4c50a8087005600be99c87de8057001c00f8a0f07a621cc12e8a1505b600ec51383e7075e26c43ef904313ee00d4026841d118607f442d885f1ec62104015802f056500d600f800713620f4c50a904313ee0e6c507887304ba008c50c8211210e287c50b938b089a018c61e8e13094a099a011c00707a6008c01a87a319163ee492a89ec806b001c00f83d3142a008c01a8ce3019e1f7a01ac023000e007c1e98a15010e029c3ef40258076469451183d3101e20ea011c03b000e0f4c41d801f142a00d400383d303aa007c00389b10076008c1e98a1510760bc450784191ffa288c1cf8025009a0f8471e40258046009401dc00707a6007c50a80651075008e00383d3003e285441d82f10bc6462c507887307c609743f08a270f46008c4bf80d919c600ec503841703ae27ba01dc01f000e0f4c50a8a0f10e61f8451391a514461e8c12e82f123160e1c6fa8bc51add008e003801f07a6285441d87e1144e008c01ad1a5020900862f18efd0041008e00f800713620f4c50a8a0f10e61f84513825d03aa0334011804d000e0f4c00f8a15070a007c00383d3142a283c439825d05e237d2016c4b10a4603947bb81af006900ae1fd8114804b1064077402184d2099c8c980a309c617ec0058a3708cd007e000800707a6007c3d180250aba00840168fb909fe27b4069858b1eda2c2423a802a805b007c0038021004a1e8c1e9800115e221cc645803904ba2c2405a803b1eda3d3c4ca89ed01820bbc016403b800e0f4c000801f0042322c58480b515e221cc12e80250aba11d4015899513da030416e802d819a3252015c001000e0f4c58280b5004200942ae8b13003e469458d85930bae0ed458780450942132c53a8893206a22ac9344021804a007c00383d3010e0084015802d13da05e420c81cb023100b60158021000e0f4c41d8001004a157458985d7003e469458d87a315e206a41d785091eda0204587858b0f9e3cf434d82cf025a049c286852d01522c2434a84ad015e133c0a08891206a238453a82ed0c8e1bfa015c021000e0f4c41d8001003e00948d28b1b160a1914015899513da0bcc956891901c614e49c7402b800e0f4c41d8001003e00948d28b1b160a1914010855d1626164c2eb853d2562291c0158b0908ea02d434a85190ab622b4449877b110622ac0dc848d0aa22c3c02e81410d9201aa015c00707a64ac452391a5163619142ae8b130b2614f43d192970c2e2c3c059851515be1d840b9867d00ba001c0cc902b068e0ce43948f3c8043001c1e9883b0002007c012855d0f462bc4439825d004227b401680391eda00ac2f18b0908ea1a5401f8e268073162c33c87ce8057001c1e98af110e6097441d82df234a2c6c582925f0c8a00aa016cc770836043a015c02d1c2a40d43bf83471c51008600383d300022bc4439825d10760b7c012855d1626175c00f81a9075e03340108b09016a1a54118883f103a225c0da855b02822c147de80c11929008600383d300022bc4439825d003e0334010802502f220ec16f87a30bde178c01585a51eda265405683bb192900ae00383d300022bc4439825d003e0334010883b05be00943d185ef160a00ac4ca80ad192a4cb409d402d892e37f2015c00707a600045788025003e19dc56f83f304ba0b7c0438f7d0aee0f0c58786a108da145401c80c7008d009600f800707a6000457881a9010e0ebc0ea8ce313ae009443b8fbb191621cc0668b0904ba00ac5898123160a2ae48008b1b09224d940818dba8057423c0034025800e0f4c67181d5003e009420c80e70119009600383d3107600044eb8af103520ebc43982df04ba00ac0128b090bb602d4118883f103a06d40a081470fe62c4a012c02b000e0f4c0008af110e6007c0ea8ce313ae033412e802315be12f417a8b13005a001c1e98ce30106087429e847d0002007c0ea89d700462b7c080831118160d1c1a187ef1636040c5d78e1b185235dc391802503c220ac3f687ff0882019c1c780490602229a016caf110e6097441d82df14ea0e246fa402b8002) (ReplayFast.packedGroup 6 0x2d40248053087a028404d80071e2e030460f85fb0bfa40d457a804b1fd226fc4e48215139502d60078049014202cc031809b000e0d3c62b80b51e2e030460f85fb0bfa188481a8d3715ea012c13b92dd019e305a05ac00701360d3c62b8113006201240508063021605345bc80b505ee40d44ee410b800e026c7a480b30142044c018808b1b5a30dc21e848302163a0c04e410b8216049c0cc8978822305241bf8c87183e0442089c0a1000e026c7a48e8100a5022e0898e6f01161534738411384ee0a0c65640498136001c0f8800d03e617f40249259014202cc031880b061a32640898d36823302cc08bcb390d2a2d4a050c00f01363a8c9a9800b1b9e001c0068a11006635ec08b8dad053e10f41aa84830141045e04d8ea3000e02cc19f8d7b0c4a018c920803b8226045418b803b1a5504567068c96822731b413b8283062e3292088cd3b051e31c2059c00f013602cc75193530016373c003800d142200cc6bd8063067e304c21e81070906042c093897a816710f40888063000e026c7a480f918ae0424205840701663a0401881130162466404e825d029a34ca089c0070136018c08880f918ae101c0848e830f2a304c4e089d113ca47f44ee40b38c6a3a0c6b28c130165044604d8063007a001c029810f0186110c76b826d0209043e6e8805d079d04160828c98820f3264081831701f503e607c81071cf20c847564109800e0d42083c0f906560c5c747410582060c647368cd704ea38aa081ce35197609d470440fb98da34ca07ccd611a9a0c646a940a3935e38d41438cba8137018c02cc0590146026c003805307420c3476987150f72178402880f581be35fc195875a80b3028c04d80050c0e0e8402c40a3800e026c6428d59014610f2079d0db085903be8c48b728147101c7f8409b8146321405180071aea1d6c8df8319062e35fc06f8051119e014c04b809b0f6a28dc076cb8b173a09dc5c740eb81d60c74193914f04fa3812075c36904fa34bc18a8d2c81ab1b6c6c740a3887a035477e80530f6e1ed407680ef014603a41d09193030e026415e840d033209440d880eb0ba22e1c8ac40eb97262e1411386ae81d326bc0758ba4814703b477e8ae116d603a405140ef9dfa2e345c78de50147174405192e5081a099a076c0ed15c203bc079829504b2329a079ce35062a390a077c287178d03b65ed8de481d70c5c09840e9971a2e6c5b440d584722b84065cb6d174229941978cc7063e31fa05fcd991b6a0c646d140a1824e029a046cd950471022e8e68c9e810f17c42e8405784d203c4745860100ae086a041c075042501b6036801b033101d681a807f00360054465821b0bf23b52023c0471579019e014843e808f0004500401b801e0044023401985be09747a48dad1ada37ec61391fd100237f200ac25725360942007c95d002a032c2f6860b0a8a17fc07585e1001e006c3d180d505ca023482c400f81d639dc02180bf001d0056302860b0bfe182462d8019002a032c224844712de258c4b8816912d213bc93d87c520ea319c492895912b6143408d406180a6019a00cc95d00c2021c96e801880c324dc4ae801b0062010c73b84eb002a25bc4a783bf03522ad4035401b802a18ba00ccc3701e900560309139001f003c00d8019002a2f2c0504061810e018404180cb001e182400d86050a46022c14080750d9a03ac2f1826e80c3111c0658083249a31840cb80611a3e24f2030c061088e032c041924d18c2065c07489311962255a074c061088e032c041924d128631840cb85290bda1124497893d12a646bc2028043129a03a44b8893702e61e640d38bb08107257404180ed05aa029a076c609003209ac00780bb0143003c2ff80a1190a001c0fc4083810e03ac192800f187e3d4c04140eb80e6021a074c94d0ec625d206ec0dd01c503960728d63055e336a072c2b1055a337203bc0771cbe399436e8e6680ef01dc37786e31cd501de03b8e6081c7251437586f71d99037637286fb1d95036637486f51d99008e203802304f5008695e8020813f027c0528dcd0ba1035e7a4852f245e1c2c3328f1681a7005402340d18bbe4d5a03ac0eb00e90196032899907922682067ca610efa2972013c027039e024a058c0b115fd01960328b2b0a362cda066c3090d321c4c3c740c98cba4a72038c0712701031e06e8a5a816721444f240b1a14e2c0a044c0891f8d02be08b8a22814f029c25f8827136102ae08489e48153073c4d040a786ae27ba04eca23144e1f74510409394ae467452d408f80c610fa046c0cb18ce06fc099401f809e007a041c01b088a452c0b34081862201aa03cc40d0231011e0048013008d01de36c8e6280e7014c21f406b80c6007a034c5431411019e1e8800280770a3c01d406582021472031c00705d10186000893680bf1d2c074405d8aba134202dc007176d0166003830c80a7001c1ed404f800e0f52026c0071a9501260038f20808f16d40af4045800e20da01fc0070e4100ee68483d680731dac7cf403588160602017c86311ad00ae7d382071e9a0b42012d19326d20082011c007086d007e1df8002800f001c1e9801f00462864015802f0aba287c012803513de00e43d19219009a05cc27f875d0b1628548b68f6d076a285c2428a1c8073283c50a89ef07ca1e8c439806900720b6c12e869b0d72)) (q (ReplayFast.packedGroup 6 0x6e03e801b00ea2b846ba4075816e136426a80751aea04dc040c31b0ba101f680680c11ba20f3c26b80d080ef2e845b64063862a0ca45b682891d1d01463dc8f830bc20142030ca8b23a239146c783151c6d017e02f80611c8638d418b8d4480c3018403183171a8e1b646a140639c821b6472240619c6e1b64719405f80be1b7c3788d5d1d120c5c754405f9d4e017c18b8d5b0dca357a02fce870dca3a3202bce751b460c7c752402f800e3562011c61d0e222a74318802f004500760a9801c808f001c0318046808b0ecc93a8a14803f007c578403f9cde39b41418cb4806b01dc06e86f101c5008630084b300910066510801900c22d5200cc021003220ea010cafd00422884040883a80432b4451083cd000600d441d8a2100422d5c2088044804320ec57e803500122884568805715d200fc8aa838113ca2d4c00a89a1015a073c52a85f1081a0d5461f93890042097416e807d1929015e41d8409008b29540e689e5002a02a201fcafd0f3a1f0c0d483df10762b441e68ae90c3633543b182fd1ed2005452a816b134210341aa8e8b250900d621e883a805326ec5004009800e00a401a80091e023c840f981f124b244bc405808900be022c0184009807e010c00a8035001200a435780450a2202aa022c37d072a273201fc035001200a453c81e901ee0df46c182eb05b225fc4c08985186e031a01ac0090052001c01a8a79014e07a41708795087a02bc20383971b060bac8f34035808600f400480150d5e001c1b18029263e163c01a8f011e421594022403585b207a46c1839513d627944e8869f1b6e053c6c7402d89c600f2004c0570022002421e4011812200f2004c35500ae001c790808f26f6024c014801100124b7402d802d1bbe0054021803506121a643d287b8806b001c09f81630eee012c27883950eb500b6790830700ea01f46f282d905ba260a004d2dd000e00a40048013012a0a5c0c18307002a010c01f80e100b616741aa81c31bca17242e7802d01d61b4401a4011811e001c7908213255e004404a80d30419024e003840926f6249a047d193000a026400782d70c024034004808f01e1015e014800700ae3c040f981f124b244bc4058e810bfa0034018830d0117022c0c7810301f6193c19082751cdd015e0038c8526f64b441338e8b2286002c00b817902be015a047c6a322860862041c32d117a0b0c133407d9bbe00dc806905b02be025c5fe407981e62e92007c00f00f100b6007802c80eb003c4d64073801e3642036c00f0f5d01ae007835a80cf003c1b8405d801e128a02cc00f205d01260079010807f003c06d4039801e3f0a012c00f1821008e007860c803b003c00e4019807a10fa00ac08f00e610fc188803f008600e403f9035002a00940c48101007a10f402485a10b4a00c46e880591fd2008c1b2826700ba1cb447c8f491a020064751810a80332d4c57f8019155501768fc850280b300e481a8311008600f421e80490b4237442d2857500da0f7c02d803f00fe00546a7902b021a0e9c03a8f3d251603f415e82c925ca3e4409684d509ae17443cb87b500b235b428140598062042c018809d012602c457585d716b62cb40b08b428093003c01c806d00fe40d400a91c91f2e01d40bb82c9135a3e4201fc03900fe40d400a8d4f2056169c3ca8eeb087a1e4c6d28bff02ee35b43a088eb22320af46424039819e0094039803914e21e547f484f0807300940678073150600fc53482df13ee00e4018834f009229cc035825d05fa0c448598a850c4e169c0668df2809300940678a83151201f4539403f804a033c0398a8313ee4c7c61b843f14e22a24033804914e632e434d869d251629f201cc00f00e600940678067027200e401f805d0d6a003c1e6854300060164278874111ee452c05a8f870c1e0d843d7403f986e3fa41d88a2d14e629a453881b3150900e601289f6806b03946b882a519c9009621f821d007e033c04d80530bc600a421e8007006a3bf401c92bd16be009201cc1e9080e0b146ac803915d20df453282fd15f900e617680d51b1900d60078053005207a4003806d087a087401f80cf013632143ad89ad072e0df42a48177006a101c5758ae90b4e0bb40d08b8f1b1a049490586f31b1100d60298029043a00fc3ad839703d2001c06780390f2a00d48cc8db715fd00e6007821d007e2d7c067809b000e01b464289ad02ee3db42a4805300521d6c1be81e5017207a42f18ae901060bb41128d8d092e1cbc36d85a71e2200e45d48d8f026e3fca022c1f123360112067c0b3087d031e06381cf19aa2642061c0c317222e7a061c31506522f7205ac5750b061e3a059c04300a5028664c811504ee0a0c5bb403d80a6003c04d80b511f217f401e872d000e3b5c02480a10166018c0878af523b2030c067805d0062045c64c87250f063b3a085c7251d9e19fc4428b2a819f003c003809b016a23e42fe80491dae028457a80cf02c64ae402540cf816a001c0c483cf01363b5c136809b016a062400381631e6e02cc0318f4919320e641bc914b023102d60078049014202cc031809b000e044c01880b5078e052408880cf1e2e17ec2fe8af50231033e21e80071e92022c6d6810907464c7c5bc8ae9051e1b6c6a340b5822600c405080b3000e026c7a480b5019e022c6d6931f15d21a5457240cf801e) (ReplayFast.packedGroup 5 0x160c00f804700fe021403d80212072183c334824f00da015c29d801a8043160c2bf80070f0e1d043db802502ce04dc77b80210e0a14ec01a400b80a61b142d3878f075240f400f800722961edc01287b51ba2002c88c804d006e01ac09b8eeb00fe01947bb84b30a72136a005c5a70f1e1ed400f8007004a1edc36283a9229640f4005807f00f6018c76292c702ce321401e81370d1a021c4f6400b8d8a169c3c783a92296001c6e887b70b4e3bac6a790290b0a002c64288e31dfa0202038cbed09b501be03a80f8807700b401d8046803b00742d08070807701bc084803a807f04140508c9900e60c64147803e80eb01d413b8d3681070024029401d82b20072032c07f21b1006e032801b062a02fa03bc19d02fa02f2037c0f900de0a3c03ac077044500ee0168047193200ec03a407d80fa3792037c06f16f1015e023853b00ca015a03ec0e9050e0a246618315014501de03b832b062e38e203bcd49063234e203ac03f065631b46954073993204145bb82771cfe0452037c06f197a0c5c663406f86560c8465b403b805a011c01d807318da09dc0378cd680e700b401d80471cde31ac037c32b193100ee0238275051e0c44715806f1a663b542fe8c99063200ec704406f8656385a01ac0350031000603780011429007e2d380c88003000400f4063981a1e4a02fc07500c6017c5b3832b16e9018e03a8b8306562fe202fc28f00ea2e041958bd280b3188478b403b867a47ea019c0a5257a0312010c5fb004100ae203802a805b014c005c7b7001a00cc9a9800b000e3d246bd8dcf008e3a8c19f804f020e01cc77e802c801b014c01993530016001c6bd80471d460cfc0068106806700ec029806326a6002c4038dcf008e3a8c0398033049618fc02f80188067018c9a98dcf0066016412b4063a6a6002c00693530016001c8fa826c801b099c136829f001900ee03180071af6011c7518625067e00ea006c7b726a6002c18d800d000e1a3456e8de71a1e013c15581b080b31edc9a9800b1b9e1ccc03980590d1a010401e804e80c74d4c00580071af6326418d80ef00ea018c02987b70b5501d65b88dc117c901ce039866f0da61c12031c04f26a60034005806304ce4dec0d84063800e35ec64c401b8036013c171401b8622006c031808d00a60b8a031c06300ea08e200dc0630472006c03ac01500ea26ba00dc0630036367411c8311087a0f3c6e283df0efe305c856811f0105006e171804f00c6006c03b89af04720c4460c8b6d0c4635d4570823f018600540b192b70bbe04b404f82bf01ce09443574077847201dc03ad00d013235d200dc311018608e400d8063135d))) (q (q (ReplayFast.packedGroup 4 0x58c01e86690cba017c0244005800e10f400285fb1e2e464c006931f005e0af477e80990636014c0418777002200943db825104a64514038400d80a6020c003843d001a178c00e80330056005c00d8ed31c321ee200dc047000e032c00d807c8057014c00685e31dfa020c21e803309c6001c00e8483008e0c6c133802b04da3e0c01785fb0c0e1d642ab807c8067001c02985e3003a3bf404c80052256464c18d85fb0c02181c15e8f8304a609443ac8bed0e0e115c770401d9dfa3d2402084e301324762006c053087a120c0418efd007a0044021800d003a101c20682c5005e1c1438386650cb219c401c85350bda142c2be80330e5a00ea019c053008e001c065807d0f6e24a200ec053000e09a47f892bd1b5a2b74012400d80a6004402380070a8617840068ff11b5a2dac019400d80a6178401e8043002210f40418047080e1034162802f0e0a199432c80390f72019c006826500fa00740534035800e01643074025808e08e4003805101950086004800700aa014a00fcc851aea1d6c43d831501d9006e00b8dd10f1a12d2004c00900a500060008018801716fc74c400980160024027400b80163dcc02780150016169c0238007005a014c3da80771e2206647eb807d0b0a01ec99680ba8017002c815805300161d9c003876d0616) (ReplayFast.packedGroup 3 0x2c3da875b0026037c01b804d00421fc400f80150086058c0af92b70e961ce42aa855700ba01a409a91f9023e04940e184db182e02ac2e0839900c2012c13c87cb0c71004e0028053009e002c3ad87b5001a004402d843d0106011c0038317064e06346ba8863027a1a647698f0d273a101c1b28013002e377c129825101fe00540218023024a27044f291d11489002e002804701ea00340298005008e001c028800b0a0500360028c8480171e948fd400999be1be406c4005809e002c002800d005a0024023800700a600843bb807900620534014400b800a00340048007008e3bf402980830eee170c00590390c1e)) (q (ReplayFast.packedGroup 2 0x2c016800d00750046003870d0016013c0168005007a3e0c029400d8e5a183a002c00b005a0014023804f001a00ec0378007001602cc734400d809e001c0058f490e5a2044385800d26b2005406b8f36801b002c01688f90bfa001c002804723f600fa005c005000e011c027808300a610f4006801100b6) (q (ReplayFast.packedGroup 1 0x44000800b005a001c7a48005007a004400686350bc63e0c00c809d0b961e9c44e804100b23c5c00485f91a021b2c0078ba9004d0036005802d006a) (ReplayFast.packedGroup 0 0x1008a000a000c001087d000e0018001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29252 : (runProg 6 (evenMask 217) (s29252,get4 s29252 0) p29252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,(R (R (R Z5122 u48 48) u78 78) u112 112),Z954,Z954⟩,⟨Z1590,Z6722,Z1590,Z1590⟩,⟨(R u113 Z2511 113),(R Z7575 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3653,Z185,Z185⟩,⟨(R u22 Z1104 22),Z5405,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,Z6937,Z1853,Z1853⟩,⟨Z2681,Z7702,Z2681,Z2681⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1278,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1278,Z1278⟩,⟨Z2041,(R (R Z7114 u88 88) u118 118),Z2041,Z2041⟩,Z2872⟩,⟨⟨(R u107 Z554 107),(R (R Z4779 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1417,(R Z6186 u88 88),Z1417,Z1417⟩,⟨(R u107 Z2234 107),(R Z7423 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R (R (R Z5183 u48 48) u78 78) u112 112),Z991,Z991⟩,⟨(R Z1622 u93 93),Z6797,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2552 113),(R Z7601 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,(R (R Z5561 u48 48) u112 112),Z1149,Z1149⟩,⟨Z1885,(R Z6967 u118 118),Z1885,Z1885⟩,⟨Z2797,(R Z7752 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z383,(R (R Z4029 u48 48) u112 112),Z383,Z383⟩,⟨Z1317,Z5783,Z1317,Z1317⟩,⟨Z2078,(R Z7192 u92 92),Z2078,Z2078⟩,Z2959⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4894 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1433,Z6350,Z1433,Z1433⟩,⟨(R u107 Z2272 107),(R Z7445 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1007,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6843 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R (R Z7647 u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3735,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1187,Z5614,Z1187,Z1187⟩,⟨Z1955,(R Z6994 u92 92),Z1955,Z1955⟩,⟨Z2828,Z7789,Z2828,Z2828⟩⟩,⟨⟨Z459,(R Z4380 u93 93),Z459,Z459⟩,⟨Z1343,(R (R Z5843 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7231 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2984⟩,⟨⟨Z767,(R (R Z4974 u48 48) u112 112),Z767,Z767⟩,⟨(R u22 Z1528 22),(R Z6452 u88 88),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2319 109),Z7494,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨⟨Z160,Z3578,Z160,Z160⟩,⟨(R u22 Z1051 22),(R Z5329 u93 93),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1778,(R Z6889 u88 88),Z1778,Z1778⟩,⟨Z2665,(R (R Z7674 u88 88) u118 118),Z2665,Z2665⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨Z1206,Z5669,Z1206,Z1206⟩,⟨(R Z1993 u118 118),Z7073,(R Z1993 u118 118),(R Z1993 u118 118)⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z4656 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,Z5978,Z1385,Z1385⟩,⟨Z2206,(R Z7288 u118 118),Z2206,Z2206⟩,(R u43 Z3009 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5042 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,(R Z6542 u92 92),Z1573,Z1573⟩,⟨(R u109 Z2361 109),(R Z7522 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,(R Z5135 u78 78),Z968,Z968⟩,⟨Z1604,Z6739,Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R Z7584 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3663,Z189,Z189⟩,⟨(R u22 Z1108 22),(R (R Z5411 u48 48) u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1861,Z6944,Z1861,Z1861⟩,⟨(R u113 Z2720 113),Z7724,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3880,Z359,Z359⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5763 u48 48) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2047,Z7125,Z2047,Z2047⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z565,(R (R Z4833 u48 48) u112 112),Z565,Z565⟩,⟨Z1421,Z6298,Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z7428 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R Z5188 u78 78),Z995,Z995⟩,⟨(R u16 Z1631 16),(R Z6808 u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2574 u118 118),Z7625,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1158,(R (R Z5577 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1889,(R Z6973 u88 88),Z1889,Z1889⟩,⟨Z2809,(R Z7760 u92 92),Z2809,Z2809⟩⟩,⟨⟨(R Z401 u80 80),Z4076,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R (R Z5802 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2085,Z7206,Z2085,Z2085⟩,Z2965⟩,⟨⟨(R u45 Z628 45),(R Z4909 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1488,Z6406,Z1488,Z1488⟩,⟨(R Z2294 u112 112),(R Z7450 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5274,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6850,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R Z7652 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,⟨Z1191,Z5629,Z1191,Z1191⟩,⟨Z1964,Z7002,Z1964,Z1964⟩,⟨Z2833,Z7834,Z2833,Z2833⟩⟩,⟨⟨Z475,(R (R Z4452 u48 48) u112 112),Z475,Z475⟩,⟨Z1353,(R (R Z5853 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2988⟩,⟨⟨(R Z775 u80 80),(R Z4991 u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u22 Z1533 22),(R Z6458 u88 88),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 Z2324 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3252⟩⟩,⟨⟨⟨Z166,Z3593,Z166,Z166⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z5335 u48 48) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1782,Z6902,Z1782,Z1782⟩,⟨Z2669,(R Z7680 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z335,Z3845,Z335,Z335⟩,⟨(R u22 Z1212 22),(R (R Z5698 u48 48) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1999,Z7086,Z1999,Z1999⟩,(R u64 Z2849 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z4696 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,Z6042,Z1399,Z1399⟩,⟨(R u43 Z2216 43),Z7402,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u22 Z894 22),(R (R Z5049 u48 48) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1577,Z6569,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7529 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5145 u78 78) u93 93),Z979,Z979⟩,⟨Z1608,Z6758,Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z7589 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,Z3672,Z193,Z193⟩,⟨(R u22 Z1112 22),(R (R Z5527 u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1870,(R Z6955 u118 118),Z1870,Z1870⟩,⟨(R u22 Z2743 22),(R Z7733 u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z365,Z3884,Z365,Z365⟩,⟨Z1307,Z5771,Z1307,Z1307⟩,⟨Z2052,Z7137,Z2052,Z2052⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1425,Z6306,Z1425,Z1425⟩,⟨(R u43 Z2244 43),(R Z7432 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z5230 u48 48) u112 112),Z999,Z999⟩,⟨(R u16 Z1642 16),(R (R Z6819 u88 88) u92 92),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2602 113),(R Z7635 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3715,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1167,(R (R Z5593 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u109 Z1918 109),(R (R Z6978 u88 88) u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2817,(R Z7772 u118 118),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R (R Z5810 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2094,Z7218,Z2094,Z2094⟩,Z2971⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4916 u48 48) u78 78) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1520,Z6414,Z1520,Z1520⟩,⟨(R u45 Z2309 45),Z7459,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5293 u48 48) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1754,Z6854,Z1754,Z1754⟩,⟨Z2653,(R (R Z7656 u88 88) u118 118),Z2653,Z2653⟩⟩,⟨⟨Z315,Z3795,Z315,Z315⟩,⟨(R Z1195 u88 88),(R (R Z5643 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z7006,Z1968,Z1968⟩,⟨Z2837,Z7846,Z2837,Z2837⟩⟩,⟨⟨Z488,Z4560,Z488,Z488⟩,⟨Z1361,Z5862,Z1361,Z1361⟩,⟨Z2177,(R Z7248 u92 92),Z2177,Z2177⟩,Z2992⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1539 22),(R (R Z6480 u88 88) u118 118),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2328 109),(R Z7507 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R u22 Z1096 22),(R (R Z5358 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z1793 43),(R Z6907 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2673,(R Z7688 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨(R u22 Z1216 22),(R (R (R Z5712 u48 48) u93 93) u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2018,(R Z7097 u92 92),Z2018,Z2018⟩,Z2853⟩,⟨⟨(R u43 Z528 43),(R (R Z4704 u48 48) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1408 u92 92),(R Z6062 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),Z7408,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z5070 u78 78),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1582,Z6595,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7561 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z986 u81 81),(R (R (R Z5167 u48 48) u78 78) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1618,Z6782,Z1618,Z1618⟩,⟨(R u49 Z2530 49),(R Z7594 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1116 22),(R (R Z5546 u48 48) u112 112),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1879,(R Z6961 u92 92),Z1879,Z1879⟩,⟨Z2755,(R Z7739 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z369,Z3976,Z369,Z369⟩,⟨Z1311,(R (R Z5779 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2061,(R Z7167 u118 118),Z2061,Z2061⟩,Z2946⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4871 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1429,Z6332,Z1429,Z1429⟩,⟨(R u43 Z2251 43),Z7438,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5247 u93 93),Z1003,Z1003⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z6833,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7641 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3721,Z286,Z286⟩,⟨Z1173,(R Z5605 u93 93),Z1173,Z1173⟩,⟨(R u109 Z1931 109),Z6984,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2821,Z7777,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z440 65),(R Z4176 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1339,(R (R Z5829 u48 48) u112 112),Z1339,Z1339⟩,⟨(R Z2100 u112 112),(R Z7227 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2978⟩,⟨⟨(R u16 Z729 16),Z4944,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u22 Z1524 22),Z6430,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2314 109),(R Z7489 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5305 u48 48) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1772,(R Z6870 u118 118),Z1772,Z1772⟩,⟨Z2661,(R (R Z7663 u88 88) u118 118),Z2661,Z2661⟩⟩,⟨⟨Z323,Z3811,Z323,Z323⟩,⟨(R u22 Z1202 22),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z1984,(R Z7041 u88 88),Z1984,Z1984⟩,Z2841⟩,⟨⟨Z500,(R (R Z4604 u48 48) u112 112),Z500,Z500⟩,⟨Z1374,(R (R Z5866 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2202,Z7270,Z2202,Z2202⟩,Z2996⟩,⟨⟨(R u16 Z788 16),Z5018,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z6511,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2337 45),(R Z7512 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z180,Z3637,Z180,Z180⟩,⟨(R u22 Z1100 22),(R (R Z5385 u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u107 Z1828 107),Z6933,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2677,(R (R Z7693 u92 92) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z349,Z3866,Z349,Z349⟩,⟨Z1226,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1226,Z1226⟩,⟨Z2026,(R Z7107 u88 88),Z2026,Z2026⟩,(R u64 Z2858 64)⟩,⟨⟨(R u107 Z545 107),(R Z4733 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z6148,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z7414,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3052⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R (R Z5110 u48 48) u78 78) u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1586,(R Z6694 u118 118),Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R Z7570 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z959,(R Z5124 u78 78),Z959,Z959⟩,⟨Z1591,Z6725,Z1591,Z1591⟩,⟨(R u113 Z2512 113),(R Z7576 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3654,Z186,Z186⟩,⟨(R u22 Z1105 22),(R (R Z5408 u48 48) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1856,Z6938,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7703,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3876,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1283,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1283,Z1283⟩,⟨Z2043,(R Z7116 u88 88),Z2043,Z2043⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z4794 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,(R Z6218 u118 118),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R (R Z7424 u88 88) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R (R Z5184 u48 48) u78 78) u112 112),Z992,Z992⟩,⟨(R Z1624 u93 93),Z6800,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2556 113),Z7603,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1151,(R (R Z5567 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1886,Z6969,Z1886,Z1886⟩,⟨Z2801,(R Z7754 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z386,(R (R Z4031 u48 48) u112 112),Z386,Z386⟩,⟨Z1318,Z5786,Z1318,Z1318⟩,⟨Z2079,(R Z7198 u118 118),Z2079,Z2079⟩,Z2960⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4895 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1434,(R Z6356 u88 88),Z1434,Z1434⟩,⟨(R u107 Z2276 107),(R Z7447 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z87,Z3542,Z87,Z87⟩,⟨Z1008,(R Z5267 u93 93),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6844 u92 92) u118 118),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,(R (R (R Z7648 u88 88) u92 92) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3737,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1188,Z5615,Z1188,Z1188⟩,⟨Z1956,(R (R Z6997 u92 92) u118 118),Z1956,Z1956⟩,⟨Z2829,(R Z7791 u118 118),Z2829,Z2829⟩⟩,⟨⟨Z463,(R (R Z4404 u48 48) u112 112),Z463,Z463⟩,⟨Z1350,(R (R Z5844 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7233 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2985⟩,⟨⟨(R Z772 u80 80),Z4982,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1529,(R (R Z6453 u88 88) u92 92),Z1529,Z1529⟩,⟨(R u109 Z2320 109),(R Z7497 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩⟩,⟨⟨⟨Z161,Z3581,Z161,Z161⟩,⟨Z1056,Z5330,Z1056,Z1056⟩,⟨Z1779,(R Z6891 u92 92),Z1779,Z1779⟩,⟨Z2666,(R Z7675 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨Z1208,Z5670,Z1208,Z1208⟩,⟨(R Z1994 u118 118),(R Z7078 u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,Z2846⟩,⟨⟨(R Z508 u78 78),(R (R Z4676 u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1386,(R Z5984 u88 88),Z1386,Z1386⟩,⟨(R u43 Z2210 43),Z7398,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5044,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,(R Z6552 u92 92),Z1574,Z1574⟩,⟨(R u109 Z2363 109),(R Z7523 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5136 u78 78),Z970,Z970⟩,⟨Z1605,Z6751,Z1605,Z1605⟩,⟨(R u113 Z2518 113),Z7585,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z190,Z3665,Z190,Z190⟩,⟨(R u22 Z1109 22),(R Z5510 u93 93),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1862,(R Z6947 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z7725,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3881,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1304 u81 81),Z5764,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2048,(R Z7128 u92 92),Z2048,Z2048⟩,(R (R (R Z2892 u88 88) u118 118) u128 128)⟩,⟨⟨(R u16 Z576 16),(R Z4838 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1422,Z6300,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R Z7429 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R Z5190 u78 78),Z996,Z996⟩,⟨(R u16 Z1633 16),Z6809,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2576 49),(R Z7628 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3710,Z256,Z256⟩,⟨Z1160,(R (R Z5578 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1890,(R Z6974 u88 88),Z1890,Z1890⟩,⟨Z2810,(R (R Z7763 u92 92) u118 118),Z2810,Z2810⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4101 u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,(R (R Z5807 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2087,(R Z7215 u88 88),Z2087,Z2087⟩,Z2966⟩,⟨⟨(R u45 Z634 45),(R Z4912 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,(R Z6409 u92 92),Z1489,Z1489⟩,⟨(R u45 Z2299 45),(R Z7451 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,Z5275,Z1019,Z1019⟩,⟨Z1731,Z6851,Z1731,Z1731⟩,⟨Z2648,(R Z7653 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z309,Z3769,Z309,Z309⟩,⟨Z1192,(R (R Z5633 u48 48) u112 112),Z1192,Z1192⟩,⟨Z1965,Z7003,Z1965,Z1965⟩,⟨Z2834,(R Z7837 u118 118),Z2834,Z2834⟩⟩,⟨⟨Z477,Z4460,Z477,Z477⟩,⟨(R Z1356 u92 92),(R (R Z5854 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,(R Z7238 u92 92),Z2155,Z2155⟩,Z2989⟩,⟨⟨Z776,Z4994,Z776,Z776⟩,⟨Z1535,(R Z6460 u88 88),Z1535,Z1535⟩,⟨(R u109 Z2325 109),(R Z7503 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3255⟩⟩,⟨⟨⟨Z167,Z3594,Z167,Z167⟩,⟨(R (R Z1091 u81 81) u86 86),Z5339,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1784,Z6904,Z1784,Z1784⟩,⟨Z2670,(R (R Z7682 u88 88) u118 118),Z2670,Z2670⟩⟩,⟨⟨Z336,Z3847,Z336,Z336⟩,⟨(R u22 Z1213 22),(R (R Z5699 u48 48) u112 112),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2006,(R Z7091 u118 118),Z2006,Z2006⟩,Z2850⟩,⟨⟨Z512,(R (R Z4697 u48 48) u112 112),Z512,Z512⟩,⟨Z1403,Z6044,Z1403,Z1403⟩,⟨(R u43 Z2218 43),Z7405,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z907,(R (R Z5050 u48 48) u112 112),Z907,Z907⟩,⟨Z1578,Z6571,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7534,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u64 (R Z3290 u48 48) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z983 u81 81),(R (R Z5146 u78 78) u93 93),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1615,(R Z6760 u118 118),Z1615,Z1615⟩,⟨(R u49 Z2524 49),(R Z7590 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3674,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1113 22),Z5529,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1875,Z6956,Z1875,Z1875⟩,⟨(R u22 Z2749 22),(R Z7734 u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1308,(R (R Z5774 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2053,Z7138,Z2053,Z2053⟩,(R u113 Z2934 113)⟩,⟨⟨Z589,Z4860,Z589,Z589⟩,⟨Z1426,(R Z6310 u92 92),Z1426,Z1426⟩,⟨(R u43 Z2245 43),(R Z7434 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,Z5231,Z1000,Z1000⟩,⟨(R u64 (R u16 Z1644 16) 64),(R Z6820 u88 88),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u113 Z2603 113),(R Z7638 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨Z1169,Z5595,Z1169,Z1169⟩,⟨(R u109 Z1924 109),(R Z6979 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2818,Z7773,Z2818,Z2818⟩⟩,⟨⟨Z429,(R (R (R Z4169 u48 48) u78 78) u112 112),Z429,Z429⟩,⟨Z1332,(R (R Z5818 u48 48) u112 112),Z1332,Z1332⟩,⟨(R Z2096 u112 112),(R Z7223 u118 118),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2973⟩,⟨⟨(R u16 Z682 16),(R Z4918 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u22 Z1521 22),Z6422,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2311 45),(R Z7464 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5298 u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1755,Z6857,Z1755,Z1755⟩,⟨Z2654,(R Z7657 u88 88),Z2654,Z2654⟩⟩,⟨⟨Z317,Z3799,Z317,Z317⟩,⟨(R Z1197 u88 88),(R (R Z5644 u48 48) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z7010,Z1969,Z1969⟩,⟨Z2838,(R Z7849 u118 118),Z2838,Z2838⟩⟩,⟨⟨Z489,(R (R Z4572 u48 48) u112 112),Z489,Z489⟩,⟨Z1362,(R (R Z5863 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2178,(R (R Z7253 u92 92) u118 118),Z2178,Z2178⟩,Z2993⟩,⟨⟨(R u16 Z782 16),(R Z5009 u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1558,(R Z6486 u88 88),Z1558,Z1558⟩,⟨(R u45 Z2334 45),(R (R Z7508 u88 88) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z176,Z3620,Z176,Z176⟩,⟨(R u22 Z1097 22),(R (R (R Z5368 u48 48) u93 93) u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u107 Z1815 107),(R Z6913 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R Z7689 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z346,Z3859,Z346,Z346⟩,⟨(R u22 Z1217 22),(R Z5713 u93 93),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2020,Z7098,Z2020,Z2020⟩,(R u64 Z2854 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z4705 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R Z6064 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),(R Z7411 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z5071 u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1583,(R Z6660 u118 118),Z1583,Z1583⟩,⟨(R u49 Z2490 49),(R Z7567 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u81 81),(R Z5170 u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1619 u93 93),Z6784,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2531 49),(R Z7595 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1119 22),Z5547,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1880,Z6962,Z1880,Z1880⟩,⟨Z2787,(R Z7741 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z370 16),(R Z3980 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1312,(R (R Z5780 u48 48) u112 112),Z1312,Z1312⟩,⟨Z2062,Z7189,Z2062,Z2062⟩,Z2952⟩,⟨⟨(R Z613 u80 80),(R (R Z4878 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R Z6334 u118 118),Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R Z7440 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z5253 u48 48) u112 112),Z1004,Z1004⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R Z6839 u92 92),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2614 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3722,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1174,Z5611,Z1174,Z1174⟩,⟨Z1939,(R Z6988 u118 118),Z1939,Z1939⟩,⟨Z2822,(R Z7778 u118 118),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),(R Z4184 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,(R (R Z5830 u48 48) u112 112),Z1340,Z1340⟩,⟨(R Z2101 u112 112),(R (R Z7228 u88 88) u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2979⟩,⟨⟨(R u16 Z732 16),Z4946,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1525,(R Z6434 u118 118),Z1525,Z1525⟩,⟨(R u109 Z2315 109),(R Z7491 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨Z1042,(R (R Z5306 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1774,Z6871,Z1774,Z1774⟩,⟨Z2662,(R Z7664 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨(R u22 Z1203 22),(R Z5660 u93 93),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z1990 u118 118),Z7068,(R Z1990 u118 118),(R Z1990 u118 118)⟩,(R u64 Z2842 64)⟩,⟨⟨Z501,(R (R Z4632 u48 48) u112 112),Z501,Z501⟩,⟨Z1381,(R (R Z5867 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2203,(R Z7283 u118 118),Z2203,Z2203⟩,Z2998⟩,⟨⟨(R u16 Z789 16),(R (R Z5024 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z6520 u118 118),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2338 45),Z7513,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z181,Z3639,Z181,Z181⟩,⟨(R u22 Z1101 22),(R (R Z5392 u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1833,(R Z6934 u88 88),Z1833,Z1833⟩,⟨Z2678,(R Z7694 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z350,Z3868,Z350,Z350⟩,⟨Z1254,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1254,Z1254⟩,⟨Z2029,(R (R Z7108 u88 88) u92 92),Z2029,Z2029⟩,Z2859⟩,⟨⟨(R u107 Z547 107),(R (R Z4746 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R Z6156 u118 118),Z1414,Z1414⟩,⟨(R u107 Z2230 107),Z7415,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3053 64)⟩,⟨⟨Z936,(R Z5111 u78 78),Z936,Z936⟩,⟨Z1587,Z6713,Z1587,Z1587⟩,⟨(R u113 Z2507 113),(R Z7571 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,(R Z5128 u78 78),Z960,Z960⟩,⟨Z1592,Z6735,Z1592,Z1592⟩,⟨(R u113 Z2513 113),(R Z7578 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3656,Z187,Z187⟩,⟨(R u22 Z1106 22),(R (R Z5409 u48 48) u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1858,(R Z6942 u118 118),Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R Z7708 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨Z1284,(R (R Z5756 u48 48) u112 112),Z1284,Z1284⟩,⟨Z2044,(R Z7118 u92 92),Z2044,Z2044⟩,(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z4821 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,Z6294,Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R Z7425 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R (R (R Z5185 u48 48) u78 78) u112 112),Z993,Z993⟩,⟨Z1625,Z6801,Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R Z7608 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z5568,Z1154,Z1154⟩,⟨Z1887,(R Z6971 u88 88),Z1887,Z1887⟩,⟨Z2804,(R Z7757 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z392,(R (R Z4032 u48 48) u112 112),Z392,Z392⟩,⟨Z1320,(R (R Z5791 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2081,Z7200,Z2081,Z2081⟩,Z2962⟩,⟨⟨Z618,(R (R Z4896 u48 48) u112 112),Z618,Z618⟩,⟨Z1437,(R Z6364 u92 92),Z1437,Z1437⟩,⟨(R u107 Z2277 107),(R Z7448 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,Z5271,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6846 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2645,(R (R Z7649 u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3739,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1189,(R (R Z5620 u48 48) u112 112),Z1189,Z1189⟩,⟨Z1959,(R Z6998 u92 92),Z1959,Z1959⟩,⟨Z2830,(R Z7792 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z466,Z4420,Z466,Z466⟩,⟨Z1351,(R (R Z5845 u48 48) u112 112),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7234 u88 88) u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2986⟩,⟨⟨(R Z773 u80 80),(R (R Z4986 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1531,(R (R Z6454 u88 88) u92 92),Z1531,Z1531⟩,⟨(R u109 Z2322 109),Z7498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩⟩,⟨⟨⟨Z162,Z3589,Z162,Z162⟩,⟨Z1084,Z5331,Z1084,Z1084⟩,⟨Z1780,Z6892,Z1780,Z1780⟩,⟨Z2667,(R (R Z7678 u88 88) u118 118),Z2667,Z2667⟩⟩,⟨⟨Z333,Z3842,Z333,Z333⟩,⟨Z1209,(R (R Z5682 u48 48) u112 112),Z1209,Z1209⟩,⟨(R Z1995 u118 118),Z7079,(R Z1995 u118 118),(R Z1995 u118 118)⟩,Z2847⟩,⟨⟨Z509,(R (R Z4693 u48 48) u112 112),Z509,Z509⟩,⟨Z1397,(R Z5992 u92 92),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7399 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5047 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,(R (R Z6554 u92 92) u118 118),Z1575,Z1575⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7525 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5138 u78 78) u93 93),Z971,Z971⟩,⟨Z1606,(R Z6754 u92 92),Z1606,Z1606⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7586,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z191,Z3670,Z191,Z191⟩,⟨(R u22 Z1110 22),(R (R Z5516 u48 48) u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1863,(R Z6949 u92 92),Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z7727 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3882,Z363,Z363⟩,⟨(R (R Z1305 u81 81) u93 93),Z5765,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2049,(R Z7132 u92 92),Z2049,Z2049⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z577 16),(R (R Z4844 u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1423,(R Z6302 u88 88),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R Z7430 u88 88) u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R (R Z5203 u48 48) u112 112),Z997,Z997⟩,⟨(R u16 Z1637 16),Z6812,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2579 49),(R (R Z7633 u88 88) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3712,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1161,(R (R Z5579 u48 48) u112 112),Z1161,Z1161⟩,⟨(R u45 Z1892 45),(R Z6975 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2815,(R (R Z7764 u92 92) u118 118),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4103 u48 48) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1327,(R (R Z5808 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2088,Z7216,Z2088,Z2088⟩,Z2968⟩,⟨⟨(R u109 Z657 109),(R Z4913 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R Z6410 u92 92),Z1490,Z1490⟩,⟨(R u45 Z2300 45),(R Z7457 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z5280 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1742,(R Z6852 u118 118),Z1742,Z1742⟩,⟨Z2650,(R Z7654 u88 88),Z2650,Z2650⟩⟩,⟨⟨Z310,Z3773,Z310,Z310⟩,⟨Z1193,(R (R Z5638 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1966,Z7004,Z1966,Z1966⟩,⟨Z2835,(R Z7843 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z478,(R (R Z4496 u48 48) u112 112),Z478,Z478⟩,⟨(R Z1357 u92 92),(R (R Z5855 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,(R Z7244 u118 118),Z2175,Z2175⟩,Z2990⟩,⟨⟨(R u16 Z778 16),(R (R Z4997 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u22 Z1536 22),(R Z6462 u88 88),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2326 109),(R Z7505 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z172,Z3595,Z172,Z172⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5347 u48 48) u112 112),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u43 Z1789 43),(R Z6905 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2671,(R (R Z7683 u88 88) u118 118),Z2671,Z2671⟩⟩,⟨⟨Z340,Z3849,Z340,Z340⟩,⟨(R u22 Z1214 22),(R (R Z5700 u48 48) u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2012,Z7092,Z2012,Z2012⟩,(R u64 Z2851 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z4699 u48 48) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1404,Z6050,Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z7406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z923,(R Z5063 u78 78),Z923,Z923⟩,⟨Z1579,(R Z6588 u118 118),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7535 u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z984 u81 81),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1616,Z6779,Z1616,Z1616⟩,⟨(R u49 Z2525 49),(R Z7592 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5537 u48 48) u93 93) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1876,(R Z6959 u88 88),Z1876,Z1876⟩,⟨(R u22 Z2750 22),(R Z7736 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u16 Z367 16),Z3889,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1309,Z5776,Z1309,Z1309⟩,⟨Z2055,Z7140,Z2055,Z2055⟩,(R u113 Z2937 113)⟩,⟨⟨Z593,(R (R Z4863 u48 48) u112 112),Z593,Z593⟩,⟨Z1427,(R Z6312 u92 92),Z1427,Z1427⟩,⟨(R u43 Z2246 43),Z7435,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R (R Z5242 u48 48) u112 112),Z1001,Z1001⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z6823 u88 88),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2604 113),(R (R Z7639 u88 88) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3718,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1170,Z5597,Z1170,Z1170⟩,⟨(R u109 Z1925 109),(R Z6980 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2819,Z7774,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4171 u48 48) u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R (R Z5823 u48 48) u112 112),Z1333,Z1333⟩,⟨(R Z2097 u112 112),Z7224,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2975⟩,⟨⟨Z696,(R Z4919 u78 78),Z696,Z696⟩,⟨Z1522,Z6426,Z1522,Z1522⟩,⟨(R u45 Z2312 45),Z7477,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R (R Z5303 u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1756,Z6863,Z1756,Z1756⟩,⟨Z2659,(R Z7658 u88 88),Z2659,Z2659⟩⟩,⟨⟨Z318,Z3800,Z318,Z318⟩,⟨(R Z1198 u88 88),(R (R Z5645 u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R Z7031 u118 118),Z1973,Z1973⟩,Z2839⟩,⟨⟨Z495,Z4576,Z495,Z495⟩,⟨Z1368,(R (R Z5864 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2197,(R Z7255 u92 92),Z2197,Z2197⟩,Z2994⟩,⟨⟨(R u16 Z783 16),(R Z5010 u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z6497,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2335 45),(R Z7509 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩⟩,⟨⟨⟨Z178,Z3632,Z178,Z178⟩,⟨(R u22 Z1098 22),(R (R Z5377 u48 48) u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u107 Z1819 107),Z6915,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2675,(R Z7691 u92 92),Z2675,Z2675⟩⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,⟨Z1219,(R Z5715 u93 93),Z1219,Z1219⟩,⟨Z2021,Z7102,Z2021,Z2021⟩,(R u64 Z2855 64)⟩,⟨⟨(R u43 Z532 43),(R (R Z4708 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1410 u92 92),Z6094,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z7412,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z5074 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1584,Z6664,Z1584,Z1584⟩,⟨(R u49 Z2496 49),(R (R Z7568 u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3456,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z989,(R (R (R Z5173 u48 48) u78 78) u112 112),Z989,Z989⟩,⟨(R Z1620 u93 93),Z6788,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2550 113),Z7598,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3682,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1120 22),Z5549,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1882,Z6963,Z1882,Z1882⟩,⟨Z2795,(R Z7745 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z372,Z4012,Z372,Z372⟩,⟨Z1315,(R (R Z5781 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2065,(R Z7190 u88 88),Z2065,Z2065⟩,Z2956⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4884 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1431,(R Z6336 u118 118),Z1431,Z1431⟩,⟨(R u107 Z2270 107),Z7442,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z5257,Z1005,Z1005⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R Z6841 u92 92),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z7644 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3724,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1185,(R (R Z5612 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1943,Z6990,Z1943,Z1943⟩,⟨Z2823,(R Z7783 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4236 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5831 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7229 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2982⟩,⟨⟨Z750,(R (R Z4947 u48 48) u112 112),Z750,Z750⟩,⟨Z1526,Z6442,Z1526,Z1526⟩,⟨(R u109 Z2316 109),Z7492,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R u22 Z1044 22),Z5327,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1775,Z6872,Z1775,Z1775⟩,⟨Z2663,(R (R Z7669 u88 88) u118 118),Z2663,Z2663⟩⟩,⟨⟨Z329,Z3823,Z329,Z329⟩,⟨(R u22 Z1204 22),(R Z5662 u93 93),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1991,Z7069,Z1991,Z1991⟩,Z2843⟩,⟨⟨Z505,Z4636,Z505,Z505⟩,⟨Z1382,(R (R Z5868 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2204,Z7284,Z2204,Z2204⟩,Z2999⟩,⟨⟨(R u16 Z791 16),(R (R Z5031 u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1571 u78 78) u86 86),Z6526,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2339 45),Z7514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R u22 Z1102 22),(R (R Z5398 u48 48) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1837,Z6935,Z1837,Z1837⟩,⟨Z2679,(R Z7695 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z351,Z3873,Z351,Z351⟩,⟨Z1255,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1255,Z1255⟩,⟨Z2032,(R Z7109 u88 88),Z2032,Z2032⟩,(R u64 Z2860 64)⟩,⟨⟨(R u107 Z548 107),Z4747,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,Z6176,Z1415,Z1415⟩,⟨(R u107 Z2232 107),(R Z7419 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3063 64)⟩,⟨⟨Z941,(R Z5113 u78 78),Z941,Z941⟩,⟨Z1588,(R Z6719 u88 88),Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R Z7573 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R (R Z5133 u48 48) u78 78) u112 112),Z967,Z967⟩,⟨Z1603,(R Z6736 u88 88),Z1603,Z1603⟩,⟨(R u113 Z2515 113),Z7579,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3660,Z188,Z188⟩,⟨(R u22 Z1107 22),(R (R Z5410 u48 48) u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1859,Z6943,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7723 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3878,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5758,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2046,Z7119,Z2046,Z2046⟩,(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4822,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1420,Z6296,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z7426 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z994,(R (R (R Z5186 u48 48) u78 78) u112 112),Z994,Z994⟩,⟨(R u16 Z1628 16),(R Z6806 u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2558 113),(R Z7614 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3707,Z244,Z244⟩,⟨Z1155,(R (R Z5572 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1888,(R (R Z6972 u88 88) u92 92),Z1888,Z1888⟩,⟨Z2807,(R (R Z7759 u92 92) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4056,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,(R (R Z5797 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2082,(R Z7203 u88 88),Z2082,Z2082⟩,Z2963⟩,⟨⟨(R u45 Z622 45),(R (R Z4897 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1487,(R Z6402 u88 88),Z1487,Z1487⟩,⟨(R u107 Z2278 107),(R (R Z7449 u92 92) u118 118),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1014,(R (R Z5272 u48 48) u112 112),Z1014,Z1014⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6849,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2646,(R (R Z7650 u88 88) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1190,(R (R Z5627 u48 48) u112 112),Z1190,Z1190⟩,⟨Z1962,(R Z6999 u92 92),Z1962,Z1962⟩,⟨Z2831,(R Z7833 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z472,Z4448,Z472,Z472⟩,⟨Z1352,(R (R Z5846 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7235 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2987⟩,⟨⟨(R Z774 u80 80),Z4988,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1532,(R (R Z6456 u88 88) u92 92),Z1532,Z1532⟩,⟨(R u109 Z2323 109),(R Z7501 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3250⟩⟩,⟨⟨⟨Z164,Z3591,Z164,Z164⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),Z5333,(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1781,Z6898,Z1781,Z1781⟩,⟨Z2668,(R Z7679 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3843,Z334,Z334⟩,⟨Z1210,(R (R Z5693 u48 48) u112 112),Z1210,Z1210⟩,⟨Z1996,Z7082,Z1996,Z1996⟩,(R u64 Z2848 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4695 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,Z6034,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z7401 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z883,(R (R Z5048 u48 48) u112 112),Z883,Z883⟩,⟨Z1576,(R (R Z6556 u92 92) u118 118),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7526 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z972,Z972⟩,⟨Z1607,Z6755,Z1607,Z1607⟩,⟨Z2522,(R Z7588 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z192,Z3671,Z192,Z192⟩,⟨(R u22 Z1111 22),(R Z5521 u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1866,Z6950,Z1866,Z1866⟩,⟨(R Z2731 u118 118),(R Z7728 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u16 Z364 16),Z3883,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5769 u48 48) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2050,(R Z7134 u92 92),Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨Z579,Z4846,Z579,Z579⟩,⟨Z1424,(R Z6304 u88 88),Z1424,Z1424⟩,⟨Z2242,(R Z7431 u88 88),Z2242,Z2242⟩,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z5206,Z998,Z998⟩,⟨(R u16 Z1639 16),(R Z6818 u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2588 49),(R Z7634 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3713,Z262,Z262⟩,⟨Z1164,(R (R Z5580 u48 48) u112 112),Z1164,Z1164⟩,⟨Z1913,(R Z6976 u88 88),Z1913,Z1913⟩,⟨Z2816,Z7771,Z2816,Z2816⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4104 u48 48) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1328,(R (R Z5809 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2091,(R Z7217 u92 92),Z2091,Z2091⟩,Z2970⟩,⟨⟨(R u109 Z659 109),(R Z4915 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z6411 u92 92),Z1519,Z1519⟩,⟨(R u45 Z2307 45),Z7458,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5287 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1744,Z6853,Z1744,Z1744⟩,⟨Z2651,(R Z7655 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨Z1194,Z5640,Z1194,Z1194⟩,⟨Z1967,(R Z7005 u118 118),Z1967,Z1967⟩,⟨Z2836,(R Z7844 u118 118),Z2836,Z2836⟩⟩,⟨⟨Z483,(R (R (R Z4536 u48 48) u93 93) u112 112),Z483,Z483⟩,⟨Z1360,(R (R Z5856 u48 48) u112 112),Z1360,Z1360⟩,⟨Z2176,Z7246,Z2176,Z2176⟩,Z2991⟩,⟨⟨(R u16 Z779 16),Z4999,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1538,(R Z6476 u88 88),Z1538,Z1538⟩,⟨(R u109 Z2327 109),(R Z7506 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z173,Z3596,Z173,Z173⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5352 u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u43 Z1792 43),Z6906,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2672,(R Z7685 u88 88),Z2672,Z2672⟩⟩,⟨⟨Z341,Z3854,Z341,Z341⟩,⟨(R u22 Z1215 22),(R (R Z5701 u48 48) u112 112),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2017,(R Z7095 u88 88),Z2017,Z2017⟩,Z2852⟩,⟨⟨(R u43 Z522 43),(R (R Z4700 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),(R Z6061 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),(R Z7407 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z924,(R (R (R Z5068 u48 48) u78 78) u112 112),Z924,Z924⟩,⟨Z1581,Z6593,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7552,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u81 81),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1617,(R Z6781 u88 88),Z1617,Z1617⟩,⟨(R u49 Z2527 49),(R (R Z7593 u92 92) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3677,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1115 22),(R Z5539 u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1877,Z6960,Z1877,Z1877⟩,⟨(R u22 Z2754 22),(R (R Z7737 u92 92) u118 118),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u16 Z368 16),Z3892,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1310,Z5777,Z1310,Z1310⟩,⟨Z2056,(R Z7141 u118 118),Z2056,Z2056⟩,Z2942⟩,⟨⟨Z606,Z4865,Z606,Z606⟩,⟨Z1428,Z6316,Z1428,Z1428⟩,⟨(R u43 Z2250 43),Z7436,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,Z5246,Z1002,Z1002⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z6824 u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R Z7640 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3719,Z277,Z277⟩,⟨Z1172,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1172,Z1172⟩,⟨(R u109 Z1930 109),(R Z6982 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2820,Z7776,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1338,(R (R Z5828 u48 48) u112 112),Z1338,Z1338⟩,⟨(R Z2099 u112 112),Z7225,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2976⟩,⟨⟨Z724,(R (R Z4932 u48 48) u112 112),Z724,Z724⟩,⟨Z1523,Z6428,Z1523,Z1523⟩,⟨(R u109 Z2313 109),(R Z7484 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5304 u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1768,Z6869,Z1768,Z1768⟩,⟨Z2660,(R Z7662 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z320,Z3810,Z320,Z320⟩,⟨(R Z1199 u88 88),(R (R Z5646 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1982,(R Z7032 u118 118),Z1982,Z1982⟩,Z2840⟩,⟨⟨Z499,Z4588,Z499,Z499⟩,⟨Z1369,(R (R Z5865 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2201,Z7269,Z2201,Z2201⟩,Z2995⟩,⟨⟨(R u16 Z785 16),(R (R Z5016 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6499,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2336 45),(R Z7510 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z179,Z3633,Z179,Z179⟩,⟨(R u22 Z1099 22),Z5378,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1827 107),Z6932,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2676,(R Z7692 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z348,Z3861,Z348,Z348⟩,⟨Z1221,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1221,Z1221⟩,⟨Z2025,Z7104,Z2025,Z2025⟩,Z2856⟩,⟨⟨(R u107 Z542 107),Z4716,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),Z6118,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),(R Z7413 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z933 u81 81),(R (R (R Z5083 u48 48) u78 78) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1585,(R Z6692 u118 118),Z1585,Z1585⟩,⟨(R u49 Z2505 49),(R Z7569 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨Z990,(R (R (R Z5178 u48 48) u78 78) u112 112),Z990,Z990⟩,⟨(R Z1621 u93 93),(R Z6794 u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2551 113),Z7600,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5554 u48 48) u112 112),Z1148,Z1148⟩,⟨Z1883,Z6964,Z1883,Z1883⟩,⟨Z2796,(R Z7746 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z380,Z4020,Z380,Z380⟩,⟨Z1316,(R (R Z5782 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2068,Z7191,Z2068,Z2068⟩,Z2958⟩,⟨⟨(R Z615 u92 92),(R (R Z4889 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1432,Z6342,Z1432,Z1432⟩,⟨(R u107 Z2271 107),(R Z7444 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,(R Z5262 u93 93),Z1006,Z1006⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R Z6842 u92 92),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2617 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3733,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1186,Z5613,Z1186,Z1186⟩,⟨Z1953,(R Z6992 u92 92),Z1953,Z1953⟩,⟨Z2827,(R Z7787 u118 118),Z2827,Z2827⟩⟩,⟨⟨Z455,(R (R Z4296 u48 48) u112 112),Z455,Z455⟩,⟨Z1342,(R (R Z5838 u48 48) u112 112),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7230 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2983⟩,⟨⟨Z764,Z4967,Z764,Z764⟩,⟨(R u22 Z1527 22),(R Z6450 u88 88),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2317 109),Z7493,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨⟨Z158,Z3577,Z158,Z158⟩,⟨(R u22 Z1050 22),Z5328,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1777,Z6887,Z1777,Z1777⟩,⟨Z2664,(R Z7673 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z330,Z3825,Z330,Z330⟩,⟨(R u22 Z1205 22),(R (R Z5667 u48 48) u112 112),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R Z1992 u118 118),(R Z7070 u88 88),(R Z1992 u118 118),(R Z1992 u118 118)⟩,Z2844⟩,⟨⟨(R Z506 u78 78),Z4644,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,Z5972,Z1383,Z1383⟩,⟨Z2205,(R Z7287 u118 118),Z2205,Z2205⟩,(R u43 Z3005 43)⟩,⟨⟨(R u16 Z794 16),(R (R Z5037 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1572,(R Z6536 u92 92),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z7516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z184,Z3652,Z184,Z184⟩,⟨(R u22 Z1103 22),(R (R Z5403 u48 48) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1849,(R Z6936 u92 92),Z1849,Z1849⟩,⟨Z2680,Z7697,Z2680,Z2680⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨Z1267,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1267,Z1267⟩,⟨Z2038,(R Z7113 u88 88),Z2038,Z2038⟩,Z2863⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,Z6182,Z1416,Z1416⟩,⟨(R u107 Z2233 107),Z7421,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3065 64)⟩,⟨⟨Z953,(R (R Z5116 u78 78) u93 93),Z953,Z953⟩,⟨Z1589,(R Z6721 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2509 113),(R (R Z7574 u88 88) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29252 ok29252)
