import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s19329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 950356288330924052) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 130857722298476) (lf 15772278987) (lf 15772278987)) (lf 136904835915977)) (node (node (lf 10268844169) (lf 109960827043856) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 1728568) (lf 95119232770189) (lf 95119232770189)) (lf 114912858317001) (lf 62129856913489)) (node (node (lf 10035389090457605750796) (lf 113261241024556) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098977826827436180) (lf 129751768203276) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 5973385289) (lf 13872496543863466164280)) (node (node (lf 12282159251) (lf 8265069198701746569292) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 96768029491236) (lf 1581121) (lf 1581121)) (lf 123709622460577) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 1826976) (lf 12282290311) (lf 12282290311)) (lf 121510062301325) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 100065759117336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381414416) (lf 1099005866588143720) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 123709085524113) (lf 132506789224625)) (node (node (lf 114909770817677) (lf 1572928) (lf 114909770817677) (lf 114909770817677)) (node (lf 855784546461073558) (lf 90169885884436) (lf 855784546461073558) (lf 855784546461073558)) (lf 16711885001) (lf 2056435)) (node (node (lf 119307817394325) (lf 1004380791356112904) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747322053) (lf 96768432144426) (lf 117111747322053) (lf 117111747322053)) (lf 1990887) (lf 3195179))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 127554490237064) (lf 1004410480452206634) (lf 127554490237064) (lf 127554490237064)) (lf 100949364644899552838074382) (lf 132507057873069)) (node (node (lf 774698310208405636) (lf 112160387203096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1378131176279400466) (lf 96766150443016) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 102762974726248130400632900) (lf 13724918087124272316468)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 90170691354660) (lf 12819259563) (lf 12819259563)) (lf 2056415) (lf 3227907)) (node (node (lf 1269899) (lf 950350790235832332) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 8707908134668730171440) (lf 15503794375) (lf 15503794375)) (lf 15638241445) (lf 3211577))) (node (node (node (lf 40133315338245) (lf 100065222246416) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926672416811) (lf 1062965522348212272) (lf 59926672416811) (lf 59926672416811)) (lf 44535523155985) (lf 140203907735787)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171315) (lf 6494019602851450667020) (lf 7852171315) (lf 7852171315)) (lf 1777875) (lf 8121147447)) (node (node (lf 954862087250813074) (lf 123157516910646) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 173727132581932) (lf 104464342564920) (lf 173727132581932) (lf 173727132581932)) (lf 14832804045) (lf 3358995)) (node (node (lf 88521357598865) (lf 14966423564) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035271) (lf 129755123646526) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831) (lf 3408201)))) (node (node (node (node (lf 1161938600137375748) (lf 3440993) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106070263537668) (lf 1044957719029415956) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 59928820162629) (lf 16712016101)) (node (node (lf 7379382255801213173892) (lf 9150503874056812068880) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 1062972120760156228) (lf 130304007577765) (lf 130304007577765)) (lf 123709085573321) (lf 62129722695729)) (node (node (lf 88520417992845) (lf 116560312827956) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638441930803) (lf 93468018163726) (lf 34638441930803) (lf 34638441930803)) (lf 8120967257) (lf 1121531563521933528)) (node (node (lf 6715326495144419672198) (lf 139651667968076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047669808) (lf 104464611000356) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1013431976714698912) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1062965521542905892) (lf 11879637157) (lf 11879637157)) (lf 130306960629901) (lf 16846282987)) (node (node (lf 3020038157) (lf 136349643374616) (lf 3020038157) (lf 3020038157)) (node (lf 12953460909) (lf 1071986468652433516) (lf 12953460909) (lf 12953460909)) (lf 8265082710607389065360) (lf 1085498367650955440)) (node (node (lf 114910844690577) (lf 1687630) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107989974220062870) (lf 96766955749396) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1007709) (lf 14093884496544902398014)) (node (node (lf 7969714099905612644488) (lf 950356287525617672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377182341) (lf 8707800044979138199594) (lf 125908377182341) (lf 125908377182341)) (lf 7315726437) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 163830185680906) (lf 1071979318270083114) (lf 163830185680906) (lf 163830185680906)) (lf 131405666967695) (lf 132507057627309)) (node (node (lf 918828891447050372) (lf 9150593950447406153752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 129751499767816) (lf 12282405043) (lf 12282405043)) (lf 134704470204565) (lf 136905641205973)) (node (node (lf 5704458261) (lf 112162266251316) (lf 5704458261) (lf 5704458261)) (node (lf 16845889707) (lf 936842191719497770) (lf 16845889707) (lf 16845889707)) (lf 1728667) (lf 3326211)) (node (node (lf 1302559) (lf 950357387305697292) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 9003074054247129382960) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16443547845) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 139647641436176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 1098994319367241776) (lf 59926403964941) (lf 59926403964941)) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 927820697673220230) (lf 98966650126366) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852204085) (lf 7231916387398939181068) (lf 7852204085) (lf 7852204085)) (lf 1777815) (lf 16712130791)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 12751994942) (lf 69823350956063) (lf 69823350956063)) (lf 778271) (lf 3375385)) (node (node (lf 123705863954577) (lf 1004399483456716814) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107668971721) (lf 127556503011396) (lf 128107668971721) (lf 128107668971721)) (lf 16577781927) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 122607358967856) (lf 12148056197) (lf 12148056197)) (lf 100344237589254090412032012) (lf 16175145161)) (node (node (lf 9597722763) (lf 123154966773776) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907620) (lf 1062965524495695952) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 132505178595473) (lf 13577312605488242360368)) (node (node (lf 97316511015049) (lf 139650057355316) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 8707908115977032499214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8120901657) (lf 136905708339416)) (node (node (lf 10330428896601853558792) (lf 123159530176596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953567392) (lf 114360215797796) (lf 12953567392) (lf 12953567392)) (lf 942181) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 950356289538883622) (lf 15637815463) (lf 15637815463)) (lf 8707854107422429315212) (lf 15772246187)) (node (node (lf 5167751181) (lf 8264952076524132401176) (lf 5167751181) (lf 5167751181)) (node (lf 132504104607917) (lf 15839518828) (lf 132504104607917) (lf 132504104607917)) (lf 8855446076609772716176) (lf 8255332403)) (node (node (lf 7674638256168252833928) (lf 1835104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737953558553) (lf 9932570644) (lf 35737953558553) (lf 35737953558553)) (lf 614427) (lf 140204578889919)) (node (node (lf 972865490711117960) (lf 1062972116733624328) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276696404100) (lf 130853293113386) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7315693637) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 950357389721616432) (lf 11611234443) (lf 11611234443)) (lf 8781650092566125297862) (lf 8855504637150434525356)) (node (node (lf 17043571204103) (lf 139648178307096) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 81373255860236) (lf 16308936883) (lf 16308936883)) (lf 9002984002601856041108) (lf 1117027414004498644)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (node (lf 137451705614506) (lf 882802294725836848) (lf 137451705614506) (lf 137451705614506)) (lf 9224371956932425629850) (lf 3211529)) (node (node (lf 10551960982613777367054) (lf 1044951121422778380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 11945836594) (lf 57729259986953) (lf 57729259986953)) (lf 7449944167) (lf 3506497))) (node (node (node (lf 9731907719) (lf 98965710602256) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 1004410480989077554) (lf 59926672416781) (lf 59926672416781)) (lf 62127843418185) (lf 1080995317913796814)) (node (node (lf 1187857) (lf 112160789856286) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 9395699724) (lf 7852171285) (lf 7852171285)) (lf 1827015) (lf 17114783975)) (node (node (lf 3691175955) (lf 8855355999663247949896) (lf 3691175955) (lf 3691175955)) (node (lf 17114341567) (lf 1071986464424575084) (lf 17114341567) (lf 17114341567)) (lf 1826975) (lf 3522841)) (node (node (lf 123708011454617) (lf 1044957718626762766) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 8781695128555888640080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66528037642343) (lf 3539279)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 129757338665068) (lf 1368103) (lf 1368103)) (lf 130305886871693) (lf 7449976939)) (node (node (lf 10403045515) (lf 86871619387416) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 14966980688) (lf 1450033) (lf 1450033)) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 88520417976457) (lf 136351656640566) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841239) (lf 1098966279941685268) (lf 105015642841239) (lf 105015642841239)) (lf 14564368537) (lf 8523833451)) (node (node (lf 10330573028832560971784) (lf 139653010145376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613893) (lf 96768163708966) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 1044957720237375526) (lf 15637717129) (lf 15637717129)) (lf 100949364644900102929465414) (lf 62129722466349)) (node (node (lf 95117487743109) (lf 105563317338136) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686353) (lf 76974940848136) (lf 16174686353) (lf 16174686353)) (lf 1990867) (lf 2007157)) (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 114359142055956) (lf 66524279119897) (lf 66524279119897)) (lf 1810643) (lf 1148555359906676926)) (node (node (lf 10671579283) (lf 1004380791624548364) (lf 10671579283) (lf 10671579283)) (node (lf 4899528711) (lf 8560226095687728234544) (lf 4899528711) (lf 4899528711)) (lf 6778560549) (lf 3359031))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 950367285326413872) (lf 1417261) (lf 1417261)) (lf 8781650092016033906830) (lf 1957999)) (node (node (lf 113809185431691) (lf 109961766567966) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639475) (lf 6493992581253686394892) (lf 3825639475) (lf 3825639475)) (lf 974919) (lf 1103514964915290292)) (node (node (lf 117110136316053) (lf 105565330604086) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372394033306) (lf 1071953479075741744) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 761941) (lf 3375377)) (node (node (lf 8191210140627843104918) (lf 1071979316256817164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 1062963868517138488) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 6912794663) (lf 3293509))) (node (node (node (lf 84122371432581) (lf 105562780467216) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 122609505796152) (lf 7315234829) (lf 7315234829)) (lf 62128917192777) (lf 1974385)) (node (node (lf 44533509398543) (lf 131951999451166) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322458773) (lf 8707800028486463782924) (lf 134702322458773) (lf 134702322458773)) (lf 1630359) (lf 2039929)) (node (node (lf 10671562903) (lf 113263120072776) (lf 10671562903) (lf 10671562903)) (node (lf 12819292319) (lf 7674611236765148987428) (lf 12819292319) (lf 12819292319)) (lf 1585320401457348696) (lf 3522845)) (node (node (lf 1008911880453079192) (lf 1098994317085540366) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 130855843250256) (lf 5302231115) (lf 5302231115)) (lf 13282160193960349040712) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1315079681447600132) (lf 116008409301012) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13893197963) (lf 134156257230956) (lf 13893197963) (lf 13893197963)) (lf 16712016103)) (node (node (lf 110511187435657) (lf 7600977371862391160848) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 1826872) (lf 130303739125925) (lf 130303739125925)) (lf 123709085573325) (lf 62129856913457)) (node (node (lf 10035389090457605750792) (lf 1409068) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 134149814779916) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8120901717) (lf 13872496543863466033208)) (node (node (lf 10671546503) (lf 8855365009061525962828) (lf 10671546503) (lf 10671546503)) (node (lf 4362592313) (lf 97867541135396) (lf 4362592313) (lf 4362592313)) (lf 1013431976714764496) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 950356289404665892) (lf 15503646887) (lf 15503646887)) (lf 130306155323533) (lf 16846266603)) (node (node (lf 1155085) (lf 113259898847256) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154988) (lf 1099005867393450088) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 132505178546321) (lf 1085498367919587504)) (node (node (lf 114910844559501) (lf 139650862661696) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107989974220161190) (lf 91269397528596) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14564270233) (lf 2056427)) (node (node (lf 119307280490633) (lf 1004384089891045384) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377215173) (lf 11408965674) (lf 125908377215173) (lf 125908377215173)) (lf 1990891) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 127555161342088) (lf 950373881993625642) (lf 127555161342088) (lf 127555161342088)) (lf 114912858300559) (lf 130307900154029)) (node (node (lf 918813498284261508) (lf 8855364980474223640600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1378164161762459699) (lf 97865662087176) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 102762089264516544363790356) (lf 136905641320661)) (node (node (lf 1677893651) (lf 7527136372163099492404) (lf 1677893651) (lf 1677893651)) (node (lf 12819259547) (lf 936838893184614436) (lf 12819259547) (lf 12819259547)) (lf 1826971) (lf 3252619)) (node (node (lf 221197) (lf 1004393985764278284) (lf 221197) (lf 221197)) (node (lf 13490512007) (lf 8781695110963702595632) (lf 13490512007) (lf 13490512007)) (lf 16443613413) (lf 3277113))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251173) (lf 1062972119417978928) (lf 3020251173) (lf 3020251173)) (lf 53331750412361) (lf 132507192090831)) (node (node (lf 113810124955783) (lf 136350046027806) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 7674611223571009454092) (lf 64324987412501) (lf 64324987412501)) (lf 1827033) (lf 8523800631)) (node (node (lf 954862087049461892) (lf 136351656640566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 127554087092280) (lf 1564735) (lf 1564735)) (lf 794719) (lf 3391763)) (node (node (lf 106113677910169) (lf 122606285078542) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 130854635290686) (lf 128107132035269) (lf 128107132035269)) (lf 16577847527) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1062972117538930708) (lf 12148121765) (lf 12148121765)) (lf 44535388872717) (lf 15638241481)) (node (node (lf 1138699) (lf 112159850332176) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 1098994320709419076) (lf 130304007577741) (lf 130304007577741)) (lf 114912858284177) (lf 62129722499121)) (node (node (lf 97316511015053) (lf 131953475846196) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 96766553096206) (lf 31339772796967) (lf 31339772796967)) (lf 6510288921) (lf 136905708437736)) (node (node (lf 1253401) (lf 8855446074954330406990) (lf 1253401) (lf 1253401)) (node (lf 106115691323553) (lf 7674728330355460833316) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976446263456) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1062972118612672548) (lf 11208532105) (lf 11208532105)) (lf 8707854109071898132676) (lf 16040943819)) (node (node (lf 5167521805) (lf 1245208) (lf 5167521805) (lf 5167521805)) (node (lf 11879686289) (lf 1099008065611399276) (lf 11879686289) (lf 11879686289)) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 6493974569610265067656) (lf 139651802185806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 97866467393556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761883) (lf 14093884496544365527102)) (node (node (lf 972865490711134356) (lf 122604673761288) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026937276964864197) (lf 114360618450986) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852597349) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 163834346438699) (lf 1099000916034355242) (lf 163834346438699) (lf 163834346438699)) (lf 131405532717255) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 123155503644696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 78074720927756) (lf 100617462112403) (lf 100617462112403)) (lf 9003002018649834406084) (lf 136905641205941)) (node (node (lf 5704425477) (lf 113261777895476) (lf 5704425477) (lf 5704425477)) (node (lf 12013887643) (lf 11409817642) (lf 12013887643) (lf 12013887643)) (lf 2056395) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 116007872430092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 129754184122416) (lf 1646665) (lf 1646665)) (lf 16443547813) (lf 3375425))) (node (node (node (lf 9740205143287027277830) (lf 6715425569931664982032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288703013) (lf 11811840048) (lf 3288703013) (lf 3288703013)) (lf 53331750412305) (lf 140203773485263)) (node (node (lf 927828394321764490) (lf 100066161770526) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638464533) (lf 8707655913298387664908) (lf 31339638464533) (lf 31339638464533)) (lf 1728711) (lf 16712130743)) (node (node (lf 1677910023) (lf 131954281152576) (lf 1677910023) (lf 1677910023)) (node (lf 69823216672799) (lf 1062977066146562152) (lf 69823216672799) (lf 69823216672799)) (lf 1843423) (lf 3408153)) (node (node (lf 123708011454623) (lf 122605076414478) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 129755526299716) (lf 128107132035209) (lf 128107132035209)) (lf 15503777959) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 14966587448) (lf 15369412773) (lf 15369412773)) (lf 130306155323595) (lf 16712016073)) (node (node (lf 10403029131) (lf 131951059927056) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 1062972121565462608) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709085556937) (lf 13577312604388730732592)) (node (node (lf 97317584773263) (lf 105565330604086) (lf 97317584773263) (lf 97317584773263)) (node (lf 93696104703966975552176150) (lf 129751902421006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101272277) (lf 136905574121688)) (node (node (lf 10330573011789929414664) (lf 136353669906516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624206496) (lf 129753378816036) (lf 106115624206496) (lf 106115624206496)) (lf 876647) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 1004399485067329574) (lf 15637733513) (lf 15637733513)) (lf 1695823) (lf 9224444023324234301610)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030833297) (lf 15973736558) (lf 132503030833297) (lf 132503030833297)) (lf 696403) (lf 16443662515)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 104463537258516) (lf 66524816023607) (lf 66524816023607)) (lf 1007643) (lf 140204310388927)) (node (node (lf 1269787) (lf 1071979315988381704) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839556) (lf 134151828045866) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315693605) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 116010288349232) (lf 15772000427) (lf 15772000427)) (lf 8191291231262545068174) (lf 1080994218401956012)) (node (node (lf 43432789811215) (lf 98966650126366) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953267) (lf 87970325921804) (lf 16308953267) (lf 16308953267)) (lf 9003002017000365523092) (lf 1117027414004498612)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451705614490) (lf 936845490254381104) (lf 137451705614490) (lf 137451705614490)) (lf 6510321749) (lf 3293449)) (node (node (lf 88521357615247) (lf 1044957718492545036) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120437257) (lf 127555295051826) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535) (lf 3547567))) (node (node (node (lf 10268778631) (lf 9371756716550672252944) (lf 10268778631) (lf 10268778631)) (node (lf 3020201997) (lf 1062965522482430002) (lf 3020201997) (lf 3020201997)) (lf 44535388905489) (lf 1144046262788374734)) (node (node (lf 9346855575561) (lf 113260301500446) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 104463000387596) (lf 99517816152213) (lf 99517816152213)) (lf 2023647) (lf 17114783927)) (node (node (lf 3691241495) (lf 112163608428616) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 15839002732) (lf 106115691372703) (lf 106115691372703)) (lf 1843297) (lf 3375389)) (node (node (lf 123708011454609) (lf 1062965520066510862) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 127557308317776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66527500738633) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 161631833481222) (lf 130856850292846) (lf 161631833481222) (lf 161631833481222)) (lf 121510062301381) (lf 7315742763)) (node (node (lf 11476787339) (lf 9150296712871999160344) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 1062977069569114216) (lf 35737416605713) (lf 35737416605713)) (lf 123709085556881) (lf 132507192074417)) (node (node (lf 97316510998665) (lf 1490998) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322675) (lf 10738630676) (lf 135802505322675) (lf 135802505322675)) (lf 15101272265) (lf 17114816755)) (node (node (lf 88520954929301) (lf 139654083887216) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 97867675353126) (lf 46734412161093) (lf 46734412161093)) (lf 1925349) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 15637815433) (lf 1062965521677123622) (lf 15637815433) (lf 15637815433)) (lf 100948774286038799349235726) (lf 13429734148749317144620)) (node (node (lf 112709673787525) (lf 7600959361861928157208) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607889) (lf 81372987424776) (lf 132504104607889) (lf 132504104607889)) (lf 1728659) (lf 66528306159701)) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 127553281785876) (lf 66524816023577) (lf 66524816023577)) (lf 1810635) (lf 1148553160883421374)) (node (node (lf 10671579275) (lf 950340894631034892) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 8707800048277673082928) (lf 6912860231) (lf 6912860231)) (lf 15906709733) (lf 3424567))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 950373882396278832) (lf 26941055131685) (lf 26941055131685)) (lf 1712209) (lf 69826572574823)) (node (node (lf 87420906365063) (lf 112160789856286) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 8707601870102859120652) (lf 31339638579221) (lf 31339638579221)) (lf 581655) (lf 1117027413064843444)) (node (node (lf 117110136283269) (lf 109963377180726) (lf 117110136283269) (lf 117110136283269)) (node (lf 532533) (lf 11812470832) (lf 532533) (lf 532533)) (lf 761933) (lf 3440913)) (node (node (lf 8191210140627843104910) (lf 1098994316951322636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135164195684672269221896) (lf 13959299128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040927463) (lf 3342661))) (node (node (node (lf 9731907717) (lf 7527172381168909221904) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292645) (lf 129756532932664) (lf 97318390292645) (lf 97318390292645)) (lf 53331750363153) (lf 62129856946281)) (node (node (lf 26939175837705) (lf 136350046027806) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517749035156) (lf 114358605185036) (lf 99517749035156) (lf 99517749035156)) (lf 2023575) (lf 66528440393785)) (node (node (lf 10268893319) (lf 123158724870216) (lf 10268893319) (lf 10268893319)) (node (lf 17114325175) (lf 8707628904894762926116) (lf 17114325175) (lf 17114325175)) (lf 1585320401457348688) (lf 3359007)) (node (node (lf 1008911880453079184) (lf 14966439950) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893214411) (lf 8781713156148537688168) (lf 13893214411) (lf 13893214411)) (lf 13282196222757368004680) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 1315106070263595045) (lf 1004410478975811604) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1053955576194228362) (lf 134156391448686) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15638257865)) (node (node (lf 13490069641) (lf 8265060158517142978576) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 14966833214) (lf 130303739125901) (lf 130303739125901)) (lf 132505178595533) (lf 62129856716849)) (node (node (lf 10035389090457605734408) (lf 100067638165556) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134152566636692) (lf 81373390077966) (lf 134152566636692) (lf 134152566636692)) (lf 5973385241) (lf 13872496543862660726840)) (node (node (lf 12282224791) (lf 123158993305676) (lf 12282224791) (lf 12282224791)) (node (lf 4362592305) (lf 936838887815708708) (lf 4362592305) (lf 4362592305)) (lf 8302034753247350751392) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 950373881590972452) (lf 15503515783) (lf 15503515783)) (lf 130306960629957) (lf 15906726091)) (node (node (lf 5167489035) (lf 123155503644696) (lf 5167489035) (lf 5167489035)) (node (lf 1369155862660481040) (lf 15570985064) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 97317584773257) (lf 1638472) (lf 97317584773257) (lf 97317584773257)) (node (lf 1107989974220161174) (lf 93468420816916) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16711884953) (lf 2089087)) (node (node (lf 119307817394313) (lf 1004393985495842824) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 104465013653546) (lf 125908377247941) (lf 125908377247941)) (lf 133056612319460) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 127555161325704) (lf 1004417077522071594) (lf 127555161325704) (lf 127555161325704)) (lf 131405666967751) (lf 132507057823949)) (node (node (lf 7527046280383705464964) (lf 113259898847256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11289920813158069854226) (lf 107761266884616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 102762974726248130400632852) (lf 136905641320629)) (node (node (lf 5704425491) (lf 105565196386356) (lf 5704425491) (lf 5704425491)) (node (lf 16845889715) (lf 11007164452) (lf 16845889715) (lf 16845889715)) (lf 1728715) (lf 3285391)) (node (node (lf 172045) (lf 950356287794053132) (lf 172045) (lf 172045)) (node (lf 15503843527) (lf 127555160834096) (lf 15503843527) (lf 15503843527)) (lf 15906676933) (lf 3244349))) (node (node (node (lf 9739988966106397196292) (lf 136349106503696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 1071972721602969648) (lf 3020251149) (lf 3020251149)) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 711647915559436422) (lf 1294366) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825639461) (lf 8707628891700623392780) (lf 3825639461) (lf 3825639461)) (lf 1777863) (lf 16712130803)) (node (node (lf 954862087250813060) (lf 139650191573046) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356211743) (lf 134151156957240) (lf 35738356211743) (lf 35738356211743)) (lf 778319) (lf 3424531)) (node (node (lf 123705863954585) (lf 950349690858405902) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 8707800059272789360708) (lf 114912455598217) (lf 114912455598217)) (lf 16040911047) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 1098994317488193556) (lf 11611185285) (lf 11611185285)) (lf 59928820162573) (lf 136905372803273)) (node (node (lf 1006739467) (lf 8855364976076177129488) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 1099000917779185732) (lf 130303739076749) (lf 130303739076749)) (lf 132506252353743) (lf 62129454063665)) (node (node (lf 114908697059469) (lf 136351522422836) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 9529917454) (lf 34638441930791) (lf 34638441930791)) (lf 8120901705) (lf 136905708437720)) (node (node (lf 31337759301641) (lf 131955220676686) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115624206496) (lf 107763145932836) (lf 106115624206496) (lf 106115624206496)) (lf 843877) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 14161313828) (lf 15637733541) (lf 15637733541)) (lf 8117504253868195217548) (lf 16040943787)) (node (node (lf 42334217707533) (lf 139648178307096) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 1099008066416705644) (lf 16174686381) (lf 16174686381)) (lf 8855446076609906966672) (lf 8255348851)) (node (node (lf 7674638247921714299016) (lf 1736788) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772813337) (lf 855765297222058004) (lf 31339772813337) (lf 31339772813337)) (lf 1007699) (lf 14093884494345342271550)) (node (node (lf 972861642219094152) (lf 1004417075240370184) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 954875284611965060) (lf 127554758180906) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047258181) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966025822218) (lf 14161362986) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 131405532717199) (lf 1080994218402152652)) (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 6493920523659648335884) (lf 133602945179827) (lf 133602945179827)) (lf 8117540287063797563540) (lf 136905641074869)) (node (node (lf 5704687637) (lf 116560312827956) (lf 5704687637) (lf 5704687637)) (node (lf 16845791403) (lf 96767761121328) (lf 16845791403) (lf 16845791403)) (lf 1663131) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 950367282910494732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259987013) (lf 130853695766576) (lf 57729259987013) (lf 57729259987013)) (lf 15369543845) (lf 3408193))) (node (node (node (lf 9740205143287027277828) (lf 7084360451406527102992) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288702989) (lf 14161412144) (lf 3288702989) (lf 3288702989)) (lf 62127843434513) (lf 140203773452495)) (node (node (lf 927828394321764486) (lf 105563719991326) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557072917) (lf 9002803818478277361676) (lf 3557072917) (lf 3557072917)) (lf 2023635) (lf 17114783987)) (node (node (lf 3691192343) (lf 136352327729216) (lf 3691192343) (lf 3691192343)) (node (lf 12953575607) (lf 1071984265401319528) (lf 12953575607) (lf 12953575607)) (lf 1827023) (lf 3424537)) (node (node (lf 106113677861009) (lf 1004410478573158414) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769540) (lf 130855037943876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9076870068535266164902) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 116011631378500) (lf 99517413499013) (lf 99517413499013)) (lf 114912724082829) (lf 9150666052579048063176)) (node (node (lf 11476770955) (lf 136349106503696) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1071972723750453328) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 114909770817679) (lf 123157516910646) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407757334) (lf 130851414065166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564368585) (lf 2056315)) (node (node (lf 10330573028832560988180) (lf 139652204838996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624206496) (lf 134151425392676) (lf 106115624206496) (lf 106115624206496)) (lf 942183) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1004410480183771174) (lf 11879620745) (lf 11879620745)) (lf 61028331806795) (lf 1941613)) (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460881) (lf 16376291444) (lf 12953460881) (lf 12953460881)) (lf 679955) (lf 16846315699)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 107762072190996) (lf 66524279136281) (lf 66524279136281)) (lf 104576584825608356753915930) (lf 1148555360443678942)) (node (node (lf 253979) (lf 1099000913752653832) (lf 253979) (lf 253979)) (node (lf 5302198343) (lf 8707746005082144538672) (lf 5302198343) (lf 5302198343)) (lf 7852564549) (lf 3277107))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (node (lf 15771984011) (lf 122607358115888) (lf 15771984011) (lf 15771984011)) (lf 8781650092566125297806) (lf 1067481769849749676)) (node (node (lf 9961593089371192508422) (lf 100066161770526) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089971177462849682) (lf 10738565132) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 974937) (lf 1117027414004367540)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (node (lf 137451705548954) (lf 1044931881311469616) (lf 137451705548954) (lf 137451705548954)) (lf 794717) (lf 3326217)) (node (node (lf 105014166282383) (lf 1062965519932293132) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259970569) (lf 129754318340146) (lf 57729259970569) (lf 57729259970569)) (lf 7449927751) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 9150404794865009737744) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234853) (lf 122608297689144) (lf 7315234853) (lf 7315234853)) (lf 53331750395921) (lf 1144046262788341966)) (node (node (lf 26939175854093) (lf 116558836432926) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 8707745985290935238668) (lf 134702322573477) (lf 134702322573477)) (lf 1826967) (lf 16577781943)) (node (node (lf 3691175943) (lf 8265069196502723313736) (lf 3691175943) (lf 3691175943)) (node (lf 140200686117047) (lf 15973220462) (lf 140200686117047) (lf 140200686117047)) (lf 12986944728738600517712) (lf 3391773)) (node (node (lf 864779649745617040) (lf 1062972117136277518) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443769480) (lf 8781713142954398154832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528037642313) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 161635054706694) (lf 134154579869812) (lf 161635054706694) (lf 161635054706694)) (lf 130306155323589) (lf 8255299691)) (node (node (lf 13624270987) (lf 86871619387416) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 1062977070374420584) (lf 62125695672337) (lf 62125695672337)) (lf 132505178579089) (lf 132507057856721)) (node (node (lf 114908697043081) (lf 139650191573046) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 738671706507608084) (lf 105015642742935) (lf 105015642742935)) (lf 16711950553) (lf 17114816747)) (node (node (lf 84122774184073) (lf 139654620758136) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940561512800755716) (lf 129753513033766) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1990885) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 1071979318001647654) (lf 96768164659336) (lf 96768164659336)) (lf 100949364644900102929465358) (lf 110016382146554406048989228)) (node (node (lf 112711552868493) (lf 8855337958876459368472) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564863632) (lf 10738532360) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1744981) (lf 66528306045013)) (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617616408) (lf 129752305074196) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 2056413) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 1004384090159480844) (lf 1302683) (lf 1302683)) (node (lf 12027736546106405347334) (lf 8781587024572645507120) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16443580645) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 94567664025616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 1004417077924724784) (lf 3288703019) (lf 3288703019)) (lf 44535523156041) (lf 69826572574799)) (node (node (lf 113809185431687) (lf 113260301500446) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557187621) (lf 90169349013516) (lf 3557187621) (lf 3557187621)) (lf 974871) (lf 2023543)) (node (node (lf 810731505810817156) (lf 112162400469046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532525) (lf 97867272749106) (lf 532525) (lf 532525)) (lf 15101305045) (lf 3457297)) (node (node (lf 8191210140627843072142) (lf 1099000914021089292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 15838576696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577798375) (lf 3162439))) (node (node (node (lf 10268778629) (lf 7600959357463881646096) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 130856849883192) (lf 97318390292621) (lf 97318390292621)) (lf 62127843385361) (lf 62129856946257)) (node (node (lf 44533509398541) (lf 139648580960286) (lf 44533509398541) (lf 44533509398541)) (node (lf 134152566751396) (lf 127552744914956) (lf 134152566751396) (lf 134152566751396)) (lf 9076798002143725928598) (lf 66528306077753)) (node (node (lf 12282175639) (lf 131954818023496) (lf 12282175639) (lf 12282175639)) (node (lf 17114325151) (lf 93469494558756) (lf 17114325151) (lf 17114325151)) (lf 1585320401457315920) (lf 3408159)) (node (node (lf 8265006124671624741008) (lf 116009215361044) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15772262603) (lf 129757942218856) (lf 15772262603) (lf 15772262603)) (lf 136905372803303) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 1315106069726666756) (lf 1044951121959649300) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1679437) (lf 16175145189)) (node (node (lf 13490135177) (lf 8855355968876922372112) (lf 13490135177) (lf 13490135177)) (node (lf 97318390243469) (lf 1044951125180874820) (lf 97318390243469) (lf 97318390243469)) (lf 114912858316945) (lf 62129722695761)) (node (node (lf 79724190736521) (lf 105565196386356) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 8560054940210190172174) (lf 1499191) (lf 1499191)) (lf 6510288969) (lf 13872496542763149099064)) (node (node (lf 12282159239) (lf 131955086458956) (lf 12282159239) (lf 12282159239)) (node (lf 4362543153) (lf 1098968476816965668) (lf 4362543153) (lf 4362543153)) (lf 1013431976714764448) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 1004417077119418404) (lf 126456052375686) (lf 126456052375686)) (lf 130305886822541) (lf 15906726059)) (node (node (lf 1140957189) (lf 131951596797976) (lf 1140957189) (lf 1140957189)) (node (lf 11216124835161333661712) (lf 1071986467847127148) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 8855446076609906966728) (lf 1085498367919390896)) (node (node (lf 114909770817673) (lf 1671244) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986125593821334) (lf 8707655917696434176020) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761931) (lf 14093884496544902529118)) (node (node (lf 720660063086346376) (lf 1004396184519131144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289221) (lf 107763548586026) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 1044957720505810986) (lf 1400875) (lf 1400875)) (lf 114912858267791) (lf 132507057823917)) (node (node (lf 918828891648401546) (lf 116558433779736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378164161628233746) (lf 8707800026287440527368) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 134704738771141) (lf 134706483601589)) (node (node (lf 3556974613) (lf 109963242962996) (lf 3556974613) (lf 3556974613)) (node (lf 12819194011) (lf 11141382182) (lf 12819194011) (lf 12819194011)) (lf 2056403) (lf 3293443)) (node (node (lf 1279072873453092876) (lf 1004399483322499084) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13893165191) (lf 8781713125362212110384) (lf 13893165191) (lf 13893165191)) (lf 15906676901) (lf 3277117))) (node (node (node (lf 9740205138888510980100) (lf 1179664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234859) (lf 1071979318672736304) (lf 7315234859) (lf 7315234859)) (lf 44535523123217) (lf 132507192058063)) (node (node (lf 7600770206283894702214) (lf 139648580960286) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639445) (lf 93467883945996) (lf 3825639445) (lf 3825639445)) (lf 2023641) (lf 17114800375)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1310776) (lf 69823350956087) (lf 69823350956087)) (lf 1040479) (lf 3522835)) (node (node (lf 106113677910161) (lf 950356287928270862) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595131529) (lf 114362363281476) (lf 128106595131529) (lf 128106595131529)) (lf 16040911015) (lf 3440973)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 14161182740) (lf 15369347237) (lf 15369347237)) (lf 59928551661581) (lf 16712081641)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 792728653582860428) (lf 14161576004) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085573265) (lf 13577312605488510795824)) (node (node (lf 88520417992841) (lf 1474612) (lf 88520417992841) (lf 88520417992841)) (node (lf 65425170178103) (lf 114358739402766) (lf 65425170178103) (lf 65425170178103)) (lf 5973286937) (lf 1121531563521933528)) (node (node (lf 31337759285257) (lf 139651802185806) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953567408) (lf 8707800041680603316260) (lf 12953567408) (lf 12953567408)) (lf 876645) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3178869) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 14966620196) (lf 11879637129) (lf 11879637129)) (lf 8707854109071898132620) (lf 16846250155)) (node (node (lf 5167489029) (lf 7084360455804573614104) (lf 5167489029) (lf 5167489029)) (node (lf 106114751766673) (lf 15839420524) (lf 106114751766673) (lf 106114751766673)) (lf 8855446076609906933904) (lf 7852679219)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 66524279136309) (lf 1098959680723943444) (lf 66524279136309) (lf 66524279136309)) (lf 1007691) (lf 115457101795695841518534718)) (node (node (lf 972865490711134344) (lf 1044957718224109576) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026932878649892996) (lf 129753781469226) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047258149) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966025822218) (lf 14966669354) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 131405532684431) (lf 1080994218402152620)) (node (node (lf 17043571204107) (lf 136349643374616) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 8707529812508821061644) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834406036) (lf 134705544077493)) (node (node (lf 99516071190675) (lf 9150593965840568942644) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465551409306) (lf 855780696961564720) (lf 104465551409306) (lf 104465551409306)) (lf 2056347) (lf 3178761)) (node (node (lf 10551960982613777399822) (lf 1004410478438940684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 134152230699056) (lf 40136939708425) (lf 40136939708425)) (lf 1892455) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 8855247882485865283600) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315267629) (lf 14966718512) (lf 7315267629) (lf 7315267629)) (lf 53331750395977) (lf 1144046262788374758)) (node (node (lf 927828394254614662) (lf 109961766567966) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 96766418878476) (lf 7852171301) (lf 7852171301)) (lf 1728663) (lf 16577880247)) (node (node (lf 2080563219) (lf 7600977402648716738632) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 15570567272) (lf 12953575583) (lf 12953575583)) (lf 2089183) (lf 3490073)) (node (node (lf 123705863905425) (lf 1004417075643023374) (lf 123705863905425) (lf 123705863905425)) (node (lf 7969930299079227113608) (lf 8707908152260916215888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1908841) (lf 3457359)))) (node (node (node (node (lf 80273610948740) (lf 3260771) (lf 80273610948740) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 122608701145156) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 130305886871749) (lf 1925227)) (node (node (lf 13624254603) (lf 139647641436176) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 1071979320820219984) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 114912724066449) (lf 132507192107217)) (node (node (lf 114910844559503) (lf 131953610063926) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730988573316399126) (lf 87970862792724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16711885013) (lf 8523833459)) (node (node (lf 10330573028832560988168) (lf 136354475212896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953452704) (lf 93469628776486) (lf 12953452704) (lf 12953452704)) (lf 1594336947366314084) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 1004417077253636134) (lf 15637815461) (lf 15637815461)) (lf 61028331806735) (lf 62129722712109)) (node (node (lf 112711552835723) (lf 7822284261949826400280) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174817457) (lf 630578718380752904) (lf 16174817457) (lf 16174817457)) (lf 1745107) (lf 9224480056519836713138)) (node (node (lf 82814444134824463330082835) (lf 1966192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 8707800032884510294036) (lf 35737953542169) (lf 35737953542169)) (lf 1827037) (lf 1148555360443547838)) (node (node (lf 2080595987) (lf 950337596096102412) (lf 2080595987) (lf 2080595987)) (node (lf 6912811079) (lf 107763951239216) (lf 6912811079) (lf 6912811079)) (lf 7852564517) (lf 3309875))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (node (lf 128654404575370) (lf 1004407182319927344) (lf 128654404575370) (lf 128654404575370)) (lf 8781650092566125265038) (lf 1080994217999302828)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 6272631652368769122316) (lf 1482805) (lf 1482805)) (lf 729111) (lf 9150688575524852891828)) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (node (lf 137450900242586) (lf 1062946279820984368) (lf 137450900242586) (lf 137450900242586)) (lf 6241820749) (lf 3244303)) (node (node (lf 8191075032088930599054) (lf 1062972117002059788) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 134152364916786) (lf 57729796874249) (lf 57729796874249)) (lf 7449927719) (lf 3195205))) (node (node (node (lf 13490004103) (lf 100065222246416) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 114354779979832) (lf 59926403915789) (lf 59926403915789)) (lf 62127843418129) (lf 1144045712696983758)) (node (node (lf 26939175854089) (lf 123155906297886) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 107761535320076) (lf 134702322573461) (lf 134702322573461)) (lf 2023623) (lf 9372063017957968363702)) (node (node (lf 10268893331) (lf 8855365006862502707272) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 6494019616045590200356) (lf 140200686117023) (lf 140200686117023)) (lf 12986944728738600517712) (lf 3440925)) (node (node (lf 1008894837821472912) (lf 1071979316391034894) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443753096) (lf 129756331606096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13282196226605860044900) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140550) (lf 1728672) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 114912724033677) (lf 7449960491)) (node (node (lf 13624500363) (lf 98966247473176) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 1071984269629177960) (lf 62126769446929) (lf 62126769446929)) (lf 132506252353737) (lf 132507057856689)) (node (node (lf 97317584773261) (lf 136352327729216) (lf 97317584773261) (lf 97317584773261)) (node (lf 135802505322663) (lf 9002749779680795328532) (lf 135802505322663) (lf 135802505322663)) (lf 15101272217) (lf 2089211)) (node (node (lf 88520954912905) (lf 1004379691844468744) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940565910847266820) (lf 8707655929791062081578) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1925351) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127555161342116) (lf 122606955462698) (lf 127555161342116) (lf 127555161342116)) (lf 100949364644900102929432590) (lf 132507057873101)) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 93467615510536) (lf 1466419) (lf 1466419)) (lf 64327135043605) (lf 66528305913909)) (node (node (lf 7748434236364146507923) (lf 8264961099116549947444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242387992) (lf 130851816718356) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 1810587) (lf 3162371)) (node (node (lf 1269907) (lf 1004392886252634124) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 114361021104176) (lf 13893181639) (lf 13893181639)) (lf 15638241477) (lf 3178809))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1044951123838697520) (lf 26941055131661) (lf 26941055131661)) (lf 62127843434573) (lf 13503521126143666995278)) (node (node (lf 113810124972175) (lf 123155906297886) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187605) (lf 91268860657676) (lf 3557187605) (lf 3557187605)) (lf 103367511432038938879508502) (lf 8523817079)) (node (node (lf 954846693886673028) (lf 116560447045686) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 434221) (lf 11946688562) (lf 434221) (lf 434221)) (lf 15101305037) (lf 3522833)) (node (node (lf 8191210140077751713934) (lf 14161117196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 15972810808) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257863) (lf 3342663))) (node (node (node (lf 13490004101) (lf 8855337954478412857360) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577771) (lf 134154579509304) (lf 130304007577771) (lf 130304007577771)) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 44533509398537) (lf 105564659515436) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152566751380) (lf 9003074034455920082956) (lf 134152566751380) (lf 134152566751380)) (lf 6510288981) (lf 13872496543863466164312)) (node (node (lf 10671546515) (lf 139651399532616) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 8707655926492527198244) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 123709890896033) (lf 3440927)) (node (node (lf 1008911880453030032) (lf 1004396185324437524) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13758980235) (lf 130857453863016) (lf 13758980235) (lf 13758980235)) (lf 16175145191) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p19329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1a687c37b1a1d348e2aa81b519b315a466c4d218b76169264ec16903291b762b486dd09ba32741924d1f85920bf2606c56906d63032641c56f19053476259814109891d7e3e9875e8fd7212c3f54d1b805603023adc56b03ca147c2c341998eb6040a0c8c19909ae064268cc4d709aa0c5268bc4b30a06053435f85590989132e25b84ca9a2b02ac2308100991312dc6444d13806e0302415c82d1055344627484fb0e19343e1648c948fa3158c3e84d0d8f960e22677c50519dd342e0bc857103c2075c0d781ab01ae053c03747d18fa233b2267c4b7099d21462b38850864714441914837906e1c0a0a9c15b02a6005a684c571030a06f40ef4d078156071a682c3fb0aa10c8e0ca8c7f0e050c8619084fb0645214642881cc9a0705f428c81aa9a0314f429f8352996315c46584c8386f6320a64cc1cd19320e22224c44901d533fe1bd8cb699fb15ac6754837986e20da037c07900de005a67dc2bb072d1ee642587b88ffb212c3fe84de99f31bb437885a48fa31f441c44cf78a6632ca67ac56b093e146c2c14cf3909e1fbe41687ee99e3018c0cb4cef82920652676c5090aaa15e2675c4a50b11305e2b8837d182d133e0ac84ce99d31434673c5f50e0915d628384790ae93396164832699c712e42a84ce18ce6286a66fc6eb0e1933762af84990b05336e2b8836f182d32be2aa8cae98fb12dc63e4cd9995e05a440881cd0f0b1f4c3c24cd785de2e0a3ddc83b0f7533562aa850b195e0654669c8090edb20ec3b64cc38dd21b942d24c97992e21223bdc56f06ee07642a787368e3b330c3bd471b8e3a1c6c2d24cd189721c6c35b4ccf896e15842674ccd896e133a265c3a109952d862dd864e969f2d841c38b4e999712dc2654c2198420652664c6c50d961692663c2c9069d199616483528cc3198433285a4998b14940d54cc390962012655c525193d203e0dd80d703ad203628284b319551f46406880f0fa13306290860d0e2132fe4028cbd9096212265dc0f3038d32e63758185196f0b241924cb58ace1b8c1b387289967159c371836b0e5132c61bc8185182d32be28585788feb0efc1fa47e187be1fd442387e08fef20ec3fb4cad8ab212cc27f84c51872303a655c4c5032a32a63fa88470ed5329e38f86e7194b15bc1b8873699471fd4423877c9943176c39a4c9f82fa06aa3c1c80f0f0532761b181cc8eeb211c3ba4c9b901a203c41f4c998ef6325e42587ca992b05f43798324992705e460b46578ad6195a648c6e7191f1b34646c5170e19322e0148206991315841d084cc990f0cec28881968f27025443f45eb80ce1e4c421874e8bd317ac2f484fc990b18b43374c838e3e1bcc39b4c818b6618f263fc83f0edf203c3b74825812a0302085c10b0181032e15088250f11031e063800d0195314e27d81ac8f43172436945938c3e023a2c6c0490f4208742c68593040a31dc04747a18f261e5442188450f0e1e84102858f011d1f1e27284e718a51f0641387c6849b1e2442287c0811f023c1264c7d8aba133a63dc5210c261c3a63cc09b04ad31de3cf87868fb3200c3ec47c58f8a0d8263ac03302b90e7e25f839e8493023c1244c738c3e092a389c5b705de0812124c25b049118ae01d862a8e171c2c273871298e31884327487d838206fc00b47438f461d0c43e473f8e7e002207ac0f5054131be0df835298db171c327462f8c5e1542635c831108a2072634c4270765109621284170aa11ebe42187ae8ee3065c3a6c74d0ee1319e02d84fc904b21143d5474b8e9620923cbc8430f251d0e3a187969037165c3a5881a889f016422785e50791319630d824a98c71934630c6230c4a15424c1c5cb0d66085c00782d492ef1e5442287a092e3189c12b47b582660b023a2c7450f6925be01e85cd075d223601e85cd07611e7e421879e910f1e543d8c8450f61220e29183f49047208c3c5c8330f1521fe31682568caf157428985848ca7194c2cd865690fb012410e487b90961dea076c4df0efe20ec3ff40eb81d60044076445f88be220c43d847108ba223222fc88710f621fc22f887c910f221c4b8846112ed221e23b846d12dd220e23e847308ce260a43dc883110e119443d4c5f808a174c10e4c5d8c2a08dc2dd829498b7027c2a84c598d6616f43684c578bce188433b4c55871220e441d87ce98a715ac2c087350a9611423f2c82d0fc931462b584b70a2613f2627c56b0a3a161a626c56b09060fec2294c4b8186157c0fd4c49812a09f40604c478c5a19c2622c62f04ad310e1ab8c418e461c842d24c3f983a077c1fbc1bb002d0fc61fb84e507e118ae26485c9076518a631586290aa130f629181ac9877148c0d74c39900e30de42387f4986b156426181c718671fdc41d8776986315540e38577185f1dd44238806985b0fe42084c2b8ade13f43988550985305640d64c278ada0efc1fd848108a5309638f8738984715ac249855f0b0519d61b888e68ce719d42cf867298431dec4258768983f14940d748518e520d463c1880f10a106c63188550834f06c427481a6869f0d442a7834e983b05fc0dc81de983716f430a4c19853e11dc0558100982315a40da8c10982f06f40ec4c1589ee139c04383f29827144419a870298230d946064c0f8ac613fc2a98578981b05cc0e64c0b8126025c2a84c09827a0b52603c0330185) (ReplayFast.packedGroup 6 0x16ec3854d8386e6360a636c62718d937e61b68df7856a0e3a6fac22d05f937ce29d85829be30cb40ca4def812a095a6f6cd85100937ae01883b29bd3172c3684de7856e0e3a6f2c5530aed378e38e8c0e86a30d443964de189f6077a6efc71b0e693776318809f04ad1ef627484e706da32da3c1c7bd0f761e0c67bc84d19ed376e01a82169bb31b7c3814dd78c0a182c2d24dd58b8618842d24dd38592374638f83529b43034c6d0843c9b9f184c3884dcd90121db440287b902da06540cb814100be0bfc12182bf04320c4a336cbb7097e2ca2335c66d0cd616926e5c5c5075d30b639a87370cb20d8c6e5843e8377005c070c1bb01c2075a606c1b518191fa60da81cc8aaf0f2427e44c18aae30b43f484c09b971fc43c281ce983716f460d8dc98b421b4a6e3c5c9075530be61785789b8b02440604dc382fa06ba1ecc7c90fc60f626e0c5251b7a36fe27d81aa9b7b14946ddc60f0e2111be2a984ff08de0e6c6ae4db981ba005a6dbc60f0e15357e6af84c49b6b0ec42e2842e9b6702040d34db18dce1cd26d7c081035d1ade16986b69b5b139427c81ac9b5718242d24da987f611626d3c525035936962e683b298b30bec62c83049b4705e40d74da18a62072a6cfc6210ca13676028823e9b371dd40e34d9982da0cd4677484f8fde213c39647e18736155c3f084c2906f20dc262456582d2034c0c9876d0ac935de27d81d8987f30fc26243db8a1e1ae4269839907be35dc1ed4d9784461bd42f64d95809a02226c9c37d1b231c7c39b4d1d8d7234726c7c4f70e21363621580370761344e21580911a25362e01980c0859b1bbc16686b69b1314bc3934d878a661ca26c2c87b197a33de67b8c0c9053144c41446638b4a100433184509b0706f41648d0906a60d3c3918c789b031b7c3934d7f837a077a6bec02d011135ee2d086d0859706041654d79813621fa2b2c77f0fda159263fcd7118fe304a6bbc4db0dfa065a6bac4db07b535ce36f87289a6b1ae469a444d8c5211342024d2f866a34ba6b8c16d066a065a21dc3b508751d9e3b3881c9adf00c41d64d6d8b86193a6b5c3fd0aa135a604880c89acf14742c54827830e209a6b2c51d0b05358e0b481b5039535862aa8579036a201443d81ca9abf30dc40385788fd31fa43fc4d5d898630dc40385769ab705fc00b4d59837a075a423c5210c26211c1f94d5780be064a165c2cb027d35562e483ae8db70fec22846d58db6167436a4d538bce089a6a4c96f060920ee2ad814919de0e6c41d47dd8e8e1f72694c3d10ff933b62df83ae99ab1db43e485111a5233ba61fcca903250f661ec86fe986b1f2461a8c3f07321ae42694c8b807a173410b43d989b20f6261fc5f50e0d30d63f187c90bea0f6426c870498630fe421c4c2985e608b4193484b85920c82423c4f70e1d21166658ccd02b60eba421c03b075d20ee65484c29073197421c48338dd61c3a418c02d00621332416c3a5199520a62ae8582904f060400b45658aca3522410c56319a920662b88c3e902f12cc61a48158ac630c2409c5b919151f4e2b18cec8ceb1464614456986de19d20e7c569039d15f62b1857c8877159421d44c589661312260c4b3098115ee2b1857a8e53159c39441cb8ad2072a0e8c56903a11cae2b3872a8e4f159c393472f8ace1cba220c565088110fe2b2843e8873159421c443d8aca10f209bc7d3026d1d0641987408ecf21143b34803908a20c23ebc8450fad1e2642287888fd320b43f4475d905a1d7226fc83b09bd1d8e41d87628f9320ec41c4749908e1d2229ac84b0a691d8642587608ecb1f243b248018f9220a23ffc7c910411f6e3e487da8ea7200c3a947c3904e1f0a3efc8430fbd0ef642183bc8e7f210c39f4597902e165a3efc8130b2d1f7640c85968ecf20542cb4535900214d226fc7ff09bd0ef63ee83bc8ecb1f7c1de41378ece04da3b1c765026d1d863b081368e931d8c09b40098e9200223a0c741001135462e9821e8aeb158c2ba4d4f82e607362b481cc8aef158c2bb44cb8a2a1584265472d8ace1cb2609c6e1182532862b78ca09a6314946984cfd83e633f24c1c2f5130530962b78c248d6f12e435b413f897604fa2c4c56b0b11161e2b585868b0b15ac2c245838ad6160a269c4b709a5133625b84cc89a312dc26844538ada114a2c5c56b0b1511562b6845488a315b422844578ada115a22cc56d08b11cf62b7873c8e6b15bc39a47398ade1ce26a6c17d183d07762b881dc83af15c40eb41d98ae207620edc57103b51cde2b787368e7715bc39d4d418a363502684c3791a1133463768cd09847146c6114c1d8ae230726a5c1770351077e2b881de9a93072c298843a9a8f0fec21747718ee22042650c6f11941203e2b8880e9a8b0de40c283249a8712fc5344d418ad6157c249858499bb15ac66e4d3f82fa06b2657c563195d34f606b80db002d34ee0bc8c168af3158c2bc4d3983ca32c2649c56b03ca324a681c1591a0534de2b481690399325e64b83889a6b050466647e390761f8a699ccd303211de63e987789093212c2b388490e511ece41987b29a631bac3884ceb8ad607a46754d2f8dc21c1205dc0bb002d130e25984c2901b051c2ac86bf101934b625281f49a5705244064c998ad23262694c4dd0e09341e2ad8d069a4f14943864d258dce1c323a3c0091006)) (q (ReplayFast.packedGroup 6 0x31dc1014005948e164400245a78b5e1a0c2e88e510409163e1e582d7003a080c3c787910ea61ffc2c785af0d0617442fc458f8b1e291c2c8c3e3148a1a1407f82a48b1f0f2c01b824f0116001c03380f101850f9e2b685711482164c12789ed0116001c75d8e971469092e01b8427075e092c002c9a707ce291a001c5b70b5e16e42c8858f0b4e0b5c00c8003000a007401287c1049e1e8c3d9862b140a2a3417b82c714e118ae21383af0f5218ac5518b6d13691ea64d183e714111e2e12c87ad0f521e2c3cf881304060814001801d004a169c2c785af0b6e16cc3c68285049e1f0652089ff1496109c2648cbe8f1b282c54e428b94de0a2c13e89e086c3012475d428b94de0d8454282d71d6a0a2c3c3879f0ada15bc2b886b1055e0ac41c580eb19c20964527859313f51ac62b785711d4e0dfa0dbc10701d504d63588135036e21421b0ceb50416096416b85430a8215bc2b8836306aa0d4c16488d7138e0a1453185b3040a1e343e088e7123a23541b4836091cf15b42b788e706d624ac5088a55061a28cc74c8eb313d2299c75c8437133d239e16b856f0ae2239c1b3836091af09fc13e856f0ae2273c4de88e706ce235a4dec36b06ca26f24e7c56f0ae2247446a8e1d06d2244a46bce1d11ad26f670e8922933f048452e428b84b2204c1018205003a00942d785b70b663afc505828b139e267c4de8ec113b9282e4d88a0b155a2a24760c4c91d093afe54e828b13a53af607589fa9d77175c10e46958ada15bc34a86729d7315b42b7857111ce24ac06988689d6f190c2d24eb5841628ba759c56d0ade3a963168ea49d6306d42aa81c69d5f06b40fc4ead85ea0d5a755c0eb13dd3a9e2a185411d4d3aa61b183549d4f0b241ab4ea58bce19da751c2f306ad3a863ff879c9d3f01340734e9d8ada15bc74dc6790ce5008601082029d3315b42b8809b1d2f015c0774e958a3e161a749c17306d61e0c18b4e918a4a1c4209cc19d0271208e17e84c905f518f6313827f18f1081e2d98207104618f2103c021040d3a3e28f81f103553a3635982d49ccb00ac0838e649d17188432642eb966e2e3c1758bd89d13199c1e284509d0f15841fd84850c8a0e942154e8587ce16fc01883b09d0713146198d069d03015c39e43d98a1a17d41ec484f8cba20e4371884e8353146403c815703512dc6304870e96db00c42df83e7075d194631385c7050619425accb7116b21a245b640c9850200d40644e7f8232049c216468f8a1215f4347880a9cfb39f45c0827315dd39f6135826d15b939ee5728b7d04e62b9a572c26504c62b7256dcadb04ca09cc5bd4adb95ca098c56d4ae384ce2b8a73cc00d002a057a73bc00b0026057a0e9c1d30132039273ac2a9071d39ce3af881082cb13fc0b24e718906160a737cc0b1b1509c65c08add04e22e4a736c07d00e6005a735c03302c51bde2ee86f69cd313a46654e67806e399604880c29cc7025406147678ece17e270fc039007a133239ec2270de2179c39e4ded82e61b84284836b1c3e34d66f6857899132efc0908aee8a2b1f243b68d34864714542658c890d720504191468f90561a3a6cdc77d0156156c6cd4e618a22065272fc5130aba161a69ac5111a6a304a21cc52f087134d669a819486471b841914e5d8b861b4a01dcccb0076333272dc1bd03ed39666668ccb027a00ee01d815c9caf14f429f835486a30dac1a88c0c9a7b17a411343f7983a0fdc0ef88190a9a0f1c22943f789f2060c22981dd8806005a0edc033006e13320bfc17f1a7a01ee0bf81dd03b6060c1fb407180f601c400b4e2b806a38aa72ac09101d1394e2858578994b1c7c6524e518bf21ffc3c84e4f83ce39361b783929c9718443544e4986de06f41a94e47837a076a722c4e909f20fca6f1cde31a9d390e6098c9b195d03761e380dd08a539062e483f282ff06e40bf81d89abf154c6af4e3f894604c26f8c1691be120860b688209c7b06fc16a4d5b8306356a41cc47107f20ed441c4e358abe38d26bbc1490a0a06d4610477b9aee161c27384e90ef535de29f853d06ee35dc1bb87369c37157c70d4e3b8942021428d83f49c73146c250858a9a5715640b68d2a9c6f06d469b4e3589361622610c1731842353a2b2c3b50ac92b8637086df12c92b6656c826b04c609cc5704ad99c6a2b641328b769c6b09741368ad6827304e40c44e33807238c62e582169c5f05a46108d36997f00ec1d9456580c615921f4c72d197e15da1f0c3e907c213f266bc5df0bba13f25ebc26304d62e825cacb9505c2335a5cacbd7172938b63718849909215da715c5c7051a085a714c16d0329389e28887c90eda1c1426e81949c4b0d4c622834e9c4712342c44e21850a25c270fc52b0a5221425ebc2dd17ad38761548296864705b41914e1b8932162270cc51b0b0d385e043817d187538566f583ec9be3051c4104de586d6348a68bc1471be130e628e86eb1b75212642488048e3b30e468b41658e3a37920b0c165001e0582709c2bb1bf938461b7838e902b11d405588149c1f05244104e0d86e2379a705c5e1044d38261b78de69c0f0b4c16486d89977003404447fb8a3a337a3bcc169036a14140a48559187e13143f987fb10f61de465d81ca9947073465184c49c0b051c19c88209c0700d40604e018136005a6ffc077002d37f61b6838e9bf7) (q (ReplayFast.packedGroup 6 0xe2c1a0800301ee23fc11482fd0232047c12d86270b860ae4327425b84fe26fc13a89d6840f2ac413a8a2e81ef288407b82068497025471042058dc63a4a07bc0f7023e081210fca6f04d628ba102c381023103ee5178a4f04b629ba07bca21043e03ec1c082850546092c15280f714ae0e1c53a40f78a8615042b7857101ee0bcc1ab8e99040a0dfa07bc0f70d610a8e4f5838713d10a161c0811901f60a1210fc0fb1442087c2b58571070207ec142c11313f5049608980ea81f703ec10340fd94de278412f8a4e81f728841c080fb024a046409480fd0702000c151856d13c228bc5598a9904e60a12092c119024a0a94179822900490a962b584f50ae2138c75742a38a82150c1ab8eb3004909fe139827e85430b241bf40fb81f62a12145c7530f1d0a1621b890084ff09e4515424b821e0462102c4f309ea0ca419380fd86821ac207dc383150503d649e893701cf197449440cb8ade15c449e88e506d6246a014c36906d6244a010c5430a821992003c38b1441000e06583810006028c12c82d704163874154828f040a039c51780210f121eac07a89f713d200a44f882a10ada15ac07880fb01fa26844f7869d000d00a61c08683054e03c401442498086019a07aca2f00421e243d5838101ea29ba073ce990136039c11e40f7813603da0dbc53709c60bcc17a8ccc81ef15b42b88e99047a043c74f40cb81ee000c051820b036e0a3c1a080cb150a087e1c2838314a906de0db86b10a8615041aa41b78416000c12c856d0ade09fc510811902520acc33981b6840b1a54759823e8197000c1058a2102320aac07880ca81ef000c1058a2102320aac07880f70197096416b8a6f145e032c01040f78a86150410280f706a5081627984f5064a1ac451084f309ea0c9c7598119040a081e541838714dd0816105800304b209fc09481b7953228bc5588ab3081a19f430c8206823315ac2b881fa81ef15bc2b8837e804b150c2a084f30ade13d42b88353064e0dfa002c0451d75000e12c828b0006001416b8eb5003a080c3c487ab004903be022821e804b00941528e9d156500962b6857101e203dc75e400580060a2c14c8eb504160b5c0028291051e09640128a491366096407789f70b1a28f41198a9f0b5e08143c3879f049103be2b68571036d00962b685710d2a009452389af01de06dc4f840ef8d2a15b42b7858d18ae28e2012c56d0ade16bc10287890f5600944d380ef1342163462b89a481df15b42b78e9b0ada15c415280f101d500962b68571004a092c0db85af040a1e243d5811901de0a8a125c56d0ad6108c34b811d095904662d782050f121eac1e982a501df1a3452289ef0b1a28da012c56d0ade315a002c0031d6a096416b8005050a276434a89d30b5e08143c38797004a3acc4e140258ada15c42e9821d008201244dc809b01dd0016001828b05323ad4105825905ae0a5c01287890f560012073c56d0ae20134077400584b2001407882a51d3a26cc08c8a1a800b09642b6856b000a0a8c33c8e9d13662aa4344868b153e2a5c003c3eb095d00161c28571070213cc2b784f5070e29d41bf834114fa3acc193400384b23ad414589e105ae1e2c0018285000a092c00380e6804b204c10182050e2600942d785b30f190f4e1c38a7901f227aa003c0f1023a001c15240e784b20a2c16b8eb513c21e2c0018285000a039c125c9b10cfe0a8c1c389aa81cf096475a828b13c20b5c3c58003050a092c07382a2849715b42b586790cfe1a0c00384af07d62a72073c28b0ad615c41c0838703f6284a002c28505ae1e2c12c856d0ae2001400382a501e203dc07f8eaa800f1a1433f8a92800b0b5c12c801d04061e443a5878f0ea61f6404a82850f1600141e5800701ce03c408682a500ce19fc02189f481cf15b42b584ad0cf20a9407b80298ada15c475e4007803a09642b68571080e02f420f8007054a019c33f8041008600a2003c01d0ada15ac2b880f7000e07ec0fb838103160a8c034867f008200a607389f4800f286450b85b30739001612c856d0ad615c40028407017a12bc33c82a3070207ec50c8619190100162b6856b095213c4253400385ae3ad414589e10f160a6410582590522000c3c3878f0f2e1e7c3ec8753000a092c2dc802907ce11842c883d3000e108c2c740078ada15c4522861f0b26093c4f7808b000e3aec74b8a368b2315b42b8839d080e163c2c880f101ee03fc4f7809101ce010402b8ebb146d164615280670d0a001c522861f049d163e2b6856b094e16dc278c67901e20a92230c05f0ada13c42b584e307960fbc1f984230d3a12b40788121021a019c02189e287cf096412580290b721e2c23083cb0b4e0f9a230c25908c20e742e886850b1e108c05e85908ba30964230856d0ad60a9407885b70b22119c23d898b0c9226022dbc56d0ad6108c25445918ada15c42c844618ada15ac2b884070b1e0a9407884a908c2164652289ad0c3e164c12789ef01163a7a230c56d0ad611d4230847312e9163e2b6856b0ae219e434284a7148a26b430f8593049e27bc04581071d3d0f9e63989a7148e0fac522868505460e1c51f424b87ce187c520400580060b5c01b84270b8a0ebc1e5858f0b4e0012001c2d70406000c10240058b8a00dc21383af000a187c3c3879f0495163e16b83cb0b4e001430f801d0b1e) (ReplayFast.packedGroup 6 0x1b7c16b82c916be04d43db87af0e8a1d4c3c38799070e2d6c00086df1262219c49689250a1211ec6078553100a212465e87d90a661cb406780d102ca0d840b78b470e8e08bc0308abc800303c40408abd07660004118822916de2d142f9801d04112ac65588b6697e3223c440839b11152fbe35c82a695db05cc48d42c189aa1c941c081c906d22bb209fc1bf027d04d6160813505852e7e6da842c947f28fc43344d589aa0ccc559891a970f020415581af048a08f40bd8e0a969f01f40aa81a689ab2acc0da84d5105e246a26aca7d05322a341ae89030416246c370817318221dfc3e487bb06220c5415f8219054e08fc35c85ef09a920be1b2817319311f7e3ef882e95db0dfc5b44acd951a348a559cc8312792ac619d88aa955b24a4069886695530dfc6804aa38282389a54fcb6f0dfa2d9a2c2c55f09321612549c2c905f6082c15e47e180ae03920edc1db01851f1e3e38669091a14ec29e845109ee1cd212dc50906d21b7c0b487e104b6201454988508f67157c24187b30db52a7624185849533128432b43a5874a163a54bc09102612a4e2958578951b0d9448d4a898abe3a52542c33b19391e8626687a119992a0e641891a94fb0d6c487489f8292227a53cc333067622d253ac6bf121d031614080c48a47148c043820b1b5a16bc1828c591c811cee379837b0e7529c62e283aa942f0acc50b4a67810e30f2451c0d31145298e35c84d494bb146c2448582948f25bc52383ae8c63315438144058c62101252bcc410aa1295616482a6949f17d43c54a4b8a2631f2524c2531885291e2e28290948b144c0ed89e8948312241df851b1c2a1fd251fc29f126d28f63e7838893ef0cec28886df06d227da3e3c669091a388c3e3858294731bcc39a4a37891e0372443c5bb0c290f9e3e782c786761f243b687bb0f16304c1f38c8706220c543578133058e221c62f47cb860a170c2d747b18f2a1ec416342a186ae0a841aa42e38dc214443e587cf0f721f243b6831118260b8c0ca4a35810a0fd2519c5991b9128be1768b869457089c1e285e708b1271e2cc89c69443335c30a48378a0620da50dc091143301340724a17810638fa508c2a9072d282e65e872c941300f46d24a0586720cd44a049ff8c721a4a4fdc78306d60c424fbc703106a21ec65e8d871a6d27d601c89ae93e3082c18249ef812203924f6c97500ee09124f5c6f5064d27a62898c7d1aaa0a124f1c26b172527761058e1c93b30f8c67649d78b8a189432649d38c4e19324e7c5bb0c2a271e2cf864c85630ac41cb49c389ce13a419243c3878601dc1f946d38b36168c36949b3936639724dfc59b0b461b42028c23f00a209124dec27d018926ae4d989aa86330c6c18c84fc9373138c2a849b58d6624724d9c59d0b4619324d8c3c307e9268612889a0935f171c10b48d786d6235a062c0950189036606c8db8935b09441aa49ab8b861b42035c311062a0b1c2ec806a934f1dfc67b49a5866a1b843e487bb18260c4435c82bf05fd268e5d0826b16f926861108016933f0dc4612497592ea09124c5c95b00c621da320c6410b4926061f5820b12eb3674044494586e20e42495c371071d0a961df82a4923b172c36949018ade1c7c62d835480a3014411348ff84260c12473c00b001a03923fac51b09121fd2409c1690dbe204c3f0c87b197a1f8246bc16d032a30843b48533197a32ca409c33b0a2220d43b4870305e20f9a018cdd70a3612241df83ed07ea00c46ff47e186d235cc2998d368fb321ec65e81cf0a6635ca3c7c51106761c12383cb7f04c62e7a380c9450d7e259a05cc20b047902ce05980b9002d054628c81511a9504fe167813e8b2f2bb425f8acc827f05dc09f459189ce36fa1d9c17d0b2206ba036c3f507de16fc1d9406b8e8a165a000c06b000201b226ac70109aa1c1a238c4710bea1e3a3e0c17d1b5d1ece27285848f5b159c65e87fd0a5a35ca3d5c48f0b0a139427484530a9a075a3d4c5551a691e8e0b68d168f3f144463f47918a0e339a3c7c5010fc11e361bd8dd28f17144469744b58a2235c209bc4b5026d1d8e25a87628e9312d43a44761896a1d823bdc55f1ce104e6027813881930254064471b8a3a3492389c4ff0aa63572315c1790c550a1628982848d6307ac3bd469585f238ca332c2d119a1192632e84390e55077622b8455078e07721e9c2c9042608441e9462b83c6336a30cc6f10dda1c6c33087388897112c338444d8aa2027422645d18de633fa2dbc17d010e19d22d7c30505f61acc36845a783c205e40d7880f00dd164e5a78383070a2d322c8c4e7064d163e289855d199506760ce84fc8b1b2fbc5dc867f17e1150e29183f28a6f13740e644f1856e183c12144ad855e0e5a100c20104ea2b6a254c3470aa1100e2ac840288c31bcc23044a78a2e1332230c17d09f910360bc8cc482cb05940e64403829a06d465143eb84160aa412243e7867639821e9c3210442088c43e831398820d4a153c20b05f90a9606c840308a50a8e745864d0c461cd2142c55d099909fe3018daa84b714a42998cd88233000c08c8902843f1444370816d1a5e0cd441a87b906250466003821e819700dc2e28c68804b29bc12e8a4e8043098c52240078a8615040108ea900422a1400386b08043009408c802101950466542802594420e2c1a080251442)))) (q (q (ReplayFast.packedGroup 6 0x2762099c027073d03be09980ee9ab301146a84b5b811217de00880c08093174c02485f68217024408548898fb61d54034439d80d21d443aa87d70ffe0e7431c85f890a7168c36c44ab815202c444443e787ba2b545ad825f16950f7612c80c685c7020460f41ab83560f9a000c1ef000106ee1ee8b20835705b4171414f82f22d3c61d81af035612ac039814f03751e160f48cb08a2b05b428a443d8f0a214c3c087ef01a6197421e4d5583fe07ec0bc8d7e9a9b0d941988d7682570ad4040812a94eb29d44864a3194a629441858a309a9705242614a0b86d2348a0b5ca0b195d010e021816b032534de0de85509a670abc727480d8ab22032697c6cd1841349601580891a2f00440614d0b8ab205240e34d058c261482681c6e718f533fe3738d9283b306f40bc81e103b133de0bc81e11ab101f603e81ac99e71b342674a3d8eda28f2384c5bf0e11148629083f4965f16b459745f7843a3a842fb4cf18dbe1cb263fc6eb0a4a34c438685bd18fd30ee0438c3a99db34cc2bc40f381e6064a673c141149520be0da882e92db024c06144618ade1182117c599045d1c06380896c94eb29d44964cb986f232e2647c6eb191d077e0ef8ce386fa06f438f835499c31bac6de4b1d8a3e07bc3e044038a0a05a40da814d1c5e0ba42014a2f963a0bc451749ad90fa26b25f2c1e11a75113e29286e702f215c40f28e950a7214f429f84fd1b62113c0eb4b8b83ca162a2dcc5251b9d04960ea81248b6716cc5c785b1171516ce2dc85b317c930c63f58cbd186213643934cdf8dd60c9265bc17d06492a762af8a9c86270db465b817d10961bac16487bd19be0e4438886cb1cb617841894cdb99563534016816299b31b946044cd39ad6169255ec483157932de3758cb68f4b05ec03a8c3a832b05b419a81948e8f1d1c3d24b6589de13840d647438c8a169205fc55d106227a205bc0b7017e005a047c743011d2c665b28b1705d22c625b2c2e705e22d92668c61b011d162e28f858a95b735641bf4ad795b609e41338ad681df0c2c0774ccf866238a265fc1e91c712e0e3348cf91bbd1286250851b0b052cae0f78e949643143c67849fb83e23a52220c48f08810bb60bd81e101b6075a16fc6e313f50b7616e8b2105be2e0a16ec2ed05ba2caa659c2f71811328e009801501d1300634186891801156e2ad8984993715547588775100e15ea162c1ed09590406739810083bf0df40de8d91184a13ec6bc81de81df1e5c3d780ef0b2a0b122bac5090bea15d464d86fe993f12ec25b816298bf2a9454086fd15692bae5758bc50d022efa575c6850d062fca39ec043003603cc03345318b5a317c1ce87d70f29135e00680e884e314c4138444d889a37821eec4d709b60f720c1c73d1d02060c0ef418d8a1e136c0c683dc899f146426747ab86da0f4c164834f06420bec17e82230442054c36786c704aa16921e9c36d07a51cbe68781f48aaf114422a83c701c914c6135827504e62baa295c5e90aad0c56371831482bb04ec0ae4527896e12e436c44dd83ca05e46ac446b8c2610fe04387f4887b10fc21e84d91b11110606f87ab03d214ec29f845309f2075a0e5c46b0a4e201429581ca83a307440e784db09ba14c4299844119e61cba64cc71f0e692cbe1ea839c963b2cbc1778b1c8b4f12946b341b99a1606e42d34c798dce36f25afc62718f1295e0a48e2e93af05a4702482d96be0bfa2bec36d07210f6e0a0818f07b5149e3f5887b14ad072e2bd857d0a4e072a364c6c90a2e20b23d5c1e90f551ade37786b6882f105c4eb4515866a1452643c5591d050c8e19a83229077141441d4c3f8a0a30fa640c2f518ff1acc36c4c7789ca363a614c17318511f8604d87e08397135c0e5452b8a5615ea0e5c0d3039610f2395cd8518ed14de43d8cbd0e561cb4299853698fb1ba43884c77900a15ea10bc039042d31ce669819298d3170c36c4c5b8e421c8c13f8c410dd21c3a62ac99d1bca258a61ac4bb09720b523efc7df0d81192639684d90c9130be35c8cac98531b8c4284c218a2e333a245c6eb05fa1c2c38684e918510a9624582a4818b00d40624c1384160bea5b7c19f04852d7e6f482fa9417282c4024a4384c6290a5a8c0731a7d2d1e03a8c3c957b0fec22a488f8e4e19643544485896e15b41fd84851d12223a558c56d1a090e9e1d384cc95472f741338ba2951314242fa85f308f220245518c3494af034c52b49ff853a27fa52bcda109b610fa349c29d0d25224e15b8e4a911f3a1c52b485d8b4a310467148498242047c35548178aaa30bc758471d8e3a303a406c149098920060b4833910191fc619a8515134d186630c87368fbb2d2c1338b728f6f04f43c3c03902c51d161558b5a8be711e42be45c5870e2d6a2a9c8010f3913561ad8910827f053c09f447b86b62412238c1b5028e38ba216c14b0fb90ece0e28ad482a3054400b42cd8b8a170c66542c18066057a0e5c7f10f0a072a000c001124108be2cf864e82df0e9c21641658d8e0b3209ac04d002d04c624e813080030004160406182d205cc45a400194fa2d9c5588d03169e385c000851f193e370c3e0814100be2a241d6838700c22204447888b17e214340da847116a2205c44980b1055a2172030c927125a2494055839b0a0606d440b40019562385c53e8d0316ce0cec18384d506d2) (ReplayFast.packedGroup 6 0x74221806d03aa044c00988e70ada0e2c0fa81fb091a147c2bf848309120af407282a109da12a404c837f06361bbc18f82e50482041c0cf8295017e20b44d580c312190b9628f8235041625bc48e8d3f0b1e058a04cc1d5071604942b68447022607ec2bf84ed03ea147c22184fb0952123415e844900da026439881d300ae01cc151c2410512083c3198cf885430754089801d08920e2c1508c9906fd0a860ea838b00da044c0fa8125003a07ec246851f01ca120c22384490026239c2b6817d0a8213f46288a390a920a2c0b1890d1a7e08d436a80c285170e2c08982bd03aa239c150820b0c7a26f41c58113057a075414a87e10716044c15e806d052a159412040e596ae1c4200ec01d00da075408988e7071604940fa81fb0f8e20a428f877b087e0eb40728b571d21039649b8925127217d45f48bf308fa2fc200ec11303aa0e2c0fa81d507160dfc03681250ada044c698817d03f620a428f877b0b0614e429e853f003a06b42b280e5077e0c641ab40e5820e35bc11a837f06ae0b2436a80c3013b36f4020c28b129100761c5811303aa07ec28f85830a7e14f429d81250ef620a41bf806d0316004c4738163033e0b243fa801d00b2039404d8356803b0dfc00988e702c60b2416b845106ae26f447383ad06ae026c31e8d7901ca096413d8041003a0274493401d97ce2b145f48b8d07ae007204ec09d17ee102c580409d8812103c57d406d8716049408981d5046201b434f86a10d3607d40fd87c71052147c1bf85830a76114427b817d064e0b2430785ff0c0e1b5404e855708020a8a04ec09b013a310431982a39706169435b837e8027004c00a80e48517253411dc39b128d030e51782e705ca0ba458f40999856110c2c1406d8716044c11b823b057a04940ea81f503f6147c03681ad09de01540e980e50122026c04e82950b7625dc151406d8716044c0ea81f503f6147c11b823b057a239c092806d0122026c04c809d052a16ec4bb82a30a8e2d641508c9e80db0e2c08981d503ea066c0fd851f046204945b5815900da13b45ac8ce506fd01b60ea811301ca01641c581f503f6147c11d82bd11ce04942b684fd19ae2d5c061853b0afe157c625845100da1ccc6428c5c81872d5c15e88e70185007600e8203051601a25b5c0e500b2004c15e88e70ada058c64f8c510aba335c5ab80c38b0615b42218483091212a40618c5c96b3151c27685390716044c0ea81f503f6147c39a84490b050a8e0fa81fb0a3e1dec0fd81f50ada318c29e857f0aba11442ab84f71b5a003400a82a30542058a4bbc5bb08922d642c1421b843625dc6324b598abe3a2a5abc6eb0dce0dfa254c34909512ba609e815e8b2f165c5744709837a37421d5c3ab1b8e1c2250dc0df03ce0dbc7234531803e14c250cc4ff1abd065628881948acb026c50c450f8a1e1592095c1ed025520362828d4a817f144c05f426184c23342364c28318d9041e0838a1a8ab7141440641338b6a04ca202c5550ab5027e04f840489b71584364406b89b601aa549c36d152526960b689a493030aa44c047c18f822e1a4f6c00b13d91eb636f87ac93ff11dc4ff42df82e60b7a480c1c1120117ce28385f2948b157452245a18b32168437486031ae21b6235bc7210d6d2d560158095023a03021d3c561074d19b63368bce90a719f448b42778b36214a0e3cb59038e19fc3418b6a838f2d5c33d8b5482972bec5fb82771721029e2ac80a70296071a62cc20b18b115962338564980b147c0fa4bed980a38145f647ed89f6364a21cc7ed109a10e270acccb05f21332269c2f305ea134a705c4bf15a1357e0a48d5e9c0b12fc59f4d559aaa391a6ffc1b5039d313e2af81e9189d1c9e32e86e30e4d37ae1b187e89bd30e0c70744a78ac2129a6f0c149199d377e1ae89029bab0dbc73a4dd383e6397a6e7c1e91c692b5e14286950b1d08061008ad685c707841714dc98a3a3372697c6cd1a5d36e628c84cc9a5f14646974d9b83ce36e22bbc1b51b361fa22a0c5470a8213f2080c1010aed08ce11981ae9b87157c2c140c78242031a320c6470c8136fe6308b609b7b2cd40e28af69903172c6404a1983aa286226bc1630016135a40dc5d7103536ee11e8e0b04890e3615a838c85c705e41714db986de0e426dac2b90c1e1aaa6c0c16d1b0136c61b3816d16421eb43b44d8180c6143c1988a3d032d343614f83670c9234320d5c33502da1b841b381ab071111960b08b3088730ed4232865d087236020ddc0630bea11f4674883d107e1f943b781ba9b5f19cc5e64dab901a352c3efc5b50fbd111622286729a5305b4370878b1a5212d2697c15909a120be199882e8fe305a43f84cc182b234ba60fc1730f060c52236c51d1b75074623681d08c9332f43f5865d08da192221ec087183d07461b4865d087a034c0e847678d7a1aec3b345a783d2169a2e4c51d19ea127c3068cc10aba1c2c27b85c893f7157c4fd4da5891e162a6d0ce1f1c61319e19d8a568b930fb429085c91bd5198e27b86e50cc514ae633852a9b3b0cc46954cb3856a0e5a0d8c1b106b11ace3598cb29b1f1ba42fe87109b131aac6ea86a89b0f08dc17e4b2f803e2cba6bbc33514ad35c628b871094af06d42828a56890b1584242458b83de162a6b3c1b51c5d34b672f8d2d1051357624f882893b3155c075439f883e)) (q (ReplayFast.packedGroup 6 0x6bc5b381110b891d763ae891a8f831c646d5475d9bc222aa192c6eb02fa31fc1924735897a0584484871b96722cfc3428b288dcf147c0f787c08c97192c75b469183ca34ea335c5990c0e014203ec15500f904f609e89388b470ab45b5453d8ab233bc654880c898b037c3788c46889f1fb40ff811305ed0f861be8c2485ef364c1be84fb1afd04f609e8c7916f504f65bd813d089e242c17b83e10e361b1437384c51a1e326448b866b18221e043ae871f036a03c451f898d155a34545538987184625f21f0c3e111c10bde25e86e705ee1c7c39a84c50b4621ba17bc2f710c5113e5bd813d089e1a4464186e70a4a1c442f786e70e3e1cd432c853c889f113c1f08b828b471494373871b0e221f0c2d14691898a1b9c227871f0e6a149425e871b0e221f0c2c585a39b4a168c36c458b86b621c229ec53d1235113e687891b0a4a0f8437387110bde113c4728c990cb214f6608878110560a7c292869108b611dc23e8dc30b7225ca227c86705ef1b9c29287110e3607bc2c58b2b091e14f429f8735194202040d382f7188e0d5a1f0c5250dce15bc0bc844f17161d6c29c83e090df0d6c437413d9262234c5bd838119fe07ec5e784bd171a32ac66d813d06f632525e7cd0f1719242e1ad890a91a72dec49886e717ca320c5e784ff0ab215e4402887b0a4a1c3435c8cad029a241460888d2979f343c5f28b8d89fe15642bc880510f622f64728c1112350f861f0871088c7118c45e45a38b4619c25bdccff16f52e1e24d8dc297070d6c4744b7f82d237a46914b7b91ca22ac6a68a8296ef0d6c45940e181c2038e071801696d7191c30386aa96b30df46aa445188a238625abc1e90fd92d1e0f88390965b183c1058050846308c46984afb9cc60a4254bc17b035d04be54b812e80f3055403c47c184161f02565cb1f1b750f061f683c10ced03e65778acb01f22bea58fc00b1a2d2b661b88e74958b152c2a68352954f034c1da8467185904ae066812a8e8718fc3a140b984160ab405c823f033e316254dce7d152b092c4d147b183da32ca19bc147066e2cb205dc49d14ed02d605a80ba832f116427c8d7e82d732d40b58197062a050c18887170f620012118c23106511fb63f68c16889b1c7c0de857106fa364c2268c2493a732d41988c968a570a5c14782cd13a50c7e04f84a8863b0c7418f852a952325bc70a465f8aba144c60d84fd0cbd2a26073893c9367144c4d982cd0cbd28e62af8ab0945f0a1420f882893d315c416a8c350d6a34da4dec50b19d924360f68db28347068c4868ba09347268c5eb825d17011c1e38389bd04ba09bc5bd49bd96fe099c5bb470784d609d438349b9859e31ba4d5c5ff0b4926960b4855b0fe60e3c43d8dea92ef1444238491d8d4e176c355490d84ca2bba0d1c25d04da2b9a0cec1a3193e0672484c89f12110e561b98394916f36846654843810e184c122400f802a003c060482d8b3235ea03cc1ed00f2069a3f0c17b168d1f0e38f8ca08f33158428b8cca89a30ebc26846198e3e186226bcca309ad1e1e73681a68e671bac693473186ce38b2384cda7034e05e40fd46ef8a3a1dea36ac76d134a1a860a081948d3f058457482fc8d37095c6ee81c10aa11136276844c8cdf09fc385465f8b1e210c525440d83ca103231ec37d0e1103a604d80e88bf308d420e888d046e0fd22dfc1bf0aa116ee3678ccc87b711e41ed8a888adb35b432785c717291596289803a8aaf37140058e548aa702f4217453b84460ca2298c14d028e22da195c5e9065513f62df85bd19951316373851d0e3616f43884451894207d2223c28f15b2240a221c48307f636346a3443f85d20b9c656440f881e19fc3458a94881f2a9c3428a908817082c481440995362aac37e8a7a88030c2c48b436189720d821dfc545096e14e4504888d07c610ba1d6c4b90c4e171c2d243618c4e348218dc7c30f310c660e28a0e85cb15242a38ea285471c4436b42a1896e13ac27083f307ea107c504428b897e25320fec4b709761e1a0eac5d30bf1074e1ea8530834b188433841358066327a083c4b7097600b40834125805612ec0488134820f067c0af40e5896e12ec160409d9402063c4d4409989c226e2036c5d706c2015e2a9865e80ab0714262404d8b32166c337401d83aa044c092856d07160074224844300aa0dfc38f8c9909da01340e985510afe07ea026c1d50716044c0fd804d00ae07541c5805506fe044c00e8449193213b438f8125088601b42b6848d0afe0af425482a280ab049400e8443088e15b4089809d01ca15fc2c0805509721bbc2a884fd030e074a02ac1d5071604942b6806d003a111c22180990df20274089844901ca15fc2418489091a0af402a8a39020e154414586d518bd041e089801311ce074c02b804d020e07d202ac1130026239c25b855103a6015c026805503ea3144377810785ca0902072c1d50716044c0fd409d813a01b40ea8113003a112409284471b2e0e2c620820f057a12340fd409d824a0074223806d013a0394120831d063e1502072c1d5022600741c5858103f5027600e81d50226239c1c58125009a03940d281d5022604941c588e7003a01340728087033e151c29e80990df2111c2b6831905f607ec24189e9075a1b545ca809c81cb07f42448088813b332c0ea8107033e021c04e4099824a) (q (ReplayFast.packedGroup 6 0x2b3446688b5182221ec40285f31a0622fa180c83305920dec2e88321030e08b4180815b10fa1e32171cd1105c509fe6648db6824700a40918325125a15743ad892d04fe29f43668db7197222ac51f86cd0b1e292c0a088670706246c1b3833113a60e2429987cd0eea341c49343838742246c1b38d8112490cde6518c1c864b00a4496832502f20b8c53e432582460e040ff8cb1123609fc498832506b605ac5bb432585ae05ac455431786b605ac46342e38d9a05646978cc11b4e2db438542cd96da1c3a155c4b709b61584127cc4119a5071e3748cc3188235aa091c02904fe093c3c285a70e4a0e044968123122e11ec2b885a70a3a15740de8c4f057207a432b8a99088219cc3c286cd108a163c27e83a9038e05fc08b8adb09f62dc2091c1e91532313c22085a706ce048c1ad8953129625244278946824707a42b885a70a3a15740de8c4f0572195c54c84b708821b3454888450b1e0ea40bf831f1bbe291c0918294849f00a449682ab06b622ac127890e844b141c492416b995e20243b68805197a1ee428586e306ce0cc40b6816b04490aae014892d12620d6c6ef890f195e20243b68cb90d9a082c18281410556246a15cc4b7059a318a155c50b199d09fe67f893c849f05e40f08159198908ee014892c844b0cc4410420598c2193a0ebc0811b4500a6014893882eb0e0c17e4029805229f2020c08309461482014c02902ea01020b8c155042a0bea09ec4ff01171ea448d40298116010409e81d7005205c413f80410052093c0b8cc39126100a609e80410116075c112813d0082022c0eb8029027a0104045817103af08140eb823b133109fe13f8a0b16ed09fe04588e4849f0b244558a190d72093a112c57304fe22d450588ea840b15cc1554029897a0584020808b027a0e041bf8029044a14746e485c91b6e11b46c786b90dca08146ce83371281093e1538dde82e3010404582250a3a05c2102c60f040a129415c8d88844b09fc4b041d798722662070c0b11109022e0708041097a022c0ba817903ca1d6c29f81d7171612342d384d71b8105d6670852502e3363c1a88dde8117038404584bd19720de4192408b94fa0b8c0708041027a24f44988c0f100e30dc3ba8805197a1ee427f813f02f214942b8807d10ce246c30785590dc60d9c65a835d0a661c6448180a704160ab4245823f165a0afc10c82250bd20c5c00b817102ea022c1288a4d0e8e093a1a8c2ad16590b8e17180e0840b08145bb423b9b92044410140e181c222aa102cdc90a3a183c6db86b90d961c446c788c110ae22fc0558501073611cc26088c5091a198a070c04101c2372410285c9097a32e40b08cb91b920d441ad81491b921bac25e851d075632e411d8b3486a30d6c4a442058292010407085a71b92156410286b91b3a156c3fc87e512ba172443b85051316256c61f839b08e635d2102cdb70081080e39a8964822337242e440e194fa038465c891a81c322ac0b683311c1e24c2014c38106ce00a446a40558dc60d42020c93714fa04f40208055022214740708ddf12361bac0be82c900fa0c9c153822304421b2c664887d14910386433893d01c20b5c2ac84b307020c1c1b386e31bbe0dfc12c820b11ca06d44d38d8506a21fdc3b980e7014e11ac492850101da122c1dc82bf040a3aec3ca878904062e22081c55f0885038609f851d192613740bc81e5081a0d8c6d1815500be10f414f80cd124a038423e8929020619243ac448b84160a9c1c1cd1d05f508ce24186da822322ac53e80410222219c65c82c91bbe23945f78778822304f425981111336233448b856702da1414371875d0ed21ff41b383310f720c542ec8d9d06221abc3b58c37197a15641ad87c1196904464558041027a24f4088829f12360d9c3ae8331147904462b385590966215c43b85050eba05b41988d9d06ce1b8c30e4055808212f41c081110a4a01543758d310e6616f40be8e071a8a0c9c0fd823280ab24dc53e81110706010449888670916246c14f8c0f1022156423f880706ba240c3af8c37100a32f427f82d707021b8c398872d0e321c5c32d820b00aa050465687df0985122e1b3891a870704f449e40558ab21c24182805f0d7201540824111808204441c081ff0d6e2d9c16485c507062da4549814109161ae465689308d6f12f40b08b1b029a227a155c8d113322dfc47e41118082044213fc3670e5206d46a68de3119504461c081ff16ce246c19888aa808304443738b1d02221b9c09e851d127a1f0c6ef8369055622ac1ad81b50dd6156425e81490a0a05a471b877d0efe1dd461b876d1a1620342ad819301460e6435c805f108e1adc387827f04a6111c149820b0c8601023e1c1110dce1e1447240ed8dc6159c606817301d91cd64c488d10e6a25fa373c1110f860d6c1ae890f0dce240a3e1c13d127a246c49b813d02221f0c3948d4d11551f0e371836708822a24396884d0eda22ac3aec5051bc11ca637183670ace1564259889d0a0a05b46ce8de1066218763b4876b06b61ee465e87fd186e0c5418887290e5a1764357861d1b551cd60b683311075044609e811112621cd4292817d0e661ae46568141010206b239ac9310e6a23945bf88aa8e6b0d6c6848cb11972037c08a811312a619cc39a4111926213fc6078805101221ec3b6875d117a149467b81e102f2) (ReplayFast.packedGroup 6 0xd9c6cc8d2b02da04a43b4874d0f5a14f442687b9108235cc67883150e0a1c642eb83cd0ecd07be45580e998ce06c2018c1b1006207bc1c08001044100c60188ab3036a075c5468061039a1dfc3b688ab0362140c0a48a848063080c01880e8840700c444b88fd0f0a00c40eb889711fa07a465f8e3504050886018886683df00c449e80e990ce2d5c472403181d200c40e480f1127a28fc3e380eb155a0e1c58640e9806224f4641809f123500c60eb893d11ca320c0f7837d0d22338c31e89371236377c128825301e206c41ad86e10666243c16882cf115606ec0b6853d124a0e64018851b1bae0f0c07480171afe01fc72241ef8fda364c2738cdd089a15fc1be86190b46377a0ebc05b125907461b58c1e833304246e240ef85b603ba0b7c7d10361059617a89b482b715644064157806e0e7a0a7c7d3036100a637c8028822f045c224406b89b201aa094c16d058d03fe2888d2881a7075c0a7409f905e06c2041c55d0a260a5c148809503b5016e72f809f14fa0564142855d099e1b1c36781b100b6144c0418333123605f469f88310b6e2d4406983ae810703fc04f8a7d02b20a140418ddf0416208c15f82c905be246a07fc09f03ca2392069c2c90aba144c2b584b710fa04a4242824f063a27aa05fcc0b03b5027e04f81b111560cec04180bf11c9027e0d888ab067629f40f4809f01fe249c684855d0a26219c06980ab0d9e16ec2c7815b1cce0e8c4928d9500c62ada07fc31701a5027e48d81e90362020c455833b00b6157428983670a2a1f3c3bb884d0fce0e2465a85330a5214bc433809f124e02ac6838141050a292c1cc86b9082203fc3cf409f8dbe144419d8381013e0c8c4948925076a36c2041c083127904a616483210446088443e824e81a706f42ae85130ad612dc164818506f201043908164817f06c428881b513ee0da435c8ce71c5d027e242854f037a05bc0fa406d886e01b2020c0410dea0caa041c05b0aba144c25b8cdd1aba020c548809f099e056436786c7148a02fc33087c719ba15ac18f8c990de2377c32082948107016c41484a51aba1f1c2898cdd013e079464188e5151a2ab46ff835b0f02251c4a589490fde020a04fc05b0f8e144c66e8381013e34b205fc5130aba16ec30c405b926e04a40f281ef0aba06c402d80bf01a60a7c0ab84cf0d720b4c14f8ae111fa23ac19983671a1a18c4479850d14ba23ba0abc55d03de0794069829f0362055c417847a81a706c444b885b10ee162c6c28333105e015426788350d06298a05fc1b100b620a422d812903ca07bc2ae851302fa219c14f8199036a29f426781590d720a140d6839900be0f9405f877b01a607444bc82c90649034e4bf80d3131d06660be882908b606c42ae851311fa2e0c26781590d720a140d6839907ca02fc477877b07b210e447940d381a60f640cc43258bea14341ec83df0efe1f9436e883d0dfd016e09481e503de016c192829f03620b4c47243258362216c43b8a3f105d0b4e417891a82af07945c1405b836204a437c83810e3e07940f7855d0a2615ac25b872f0e760dec379846102fa179465b82d30f42055c194805b10fa1544314844a825304a41928937115606c419d893d0dbe06ec414833109122492198c67315122f7a192c381025203c40fa855d03621be4192844c813f06f438f837d013d0c960fa832506b104a619888671052157428981e9170e1284247812902420d9454883830ca609c448143838aba144c295436583621be42ae865f136619cc1b2895311f2266c40988cc86cb2a245e68c0117fd0c961be81bd0e3e157425b832515620cda198c33110cd0d660fa837d0e3e06f42b5855d096e154455883fd066e1594519867107c10cc60f48a831156157428981b10a2a1dfc60888e4813f157425b856b0aa2027c1aa43258ad6157425b81bd0e3e15441fe83ff06fa144c0968d5b002e35fc02c8c5119f20c5e36783a486230d2c2a841bf89fa1852096c15b074d02d605a812c82df126c2ae84b707f628e451b81bf016a05bc43e408387f2020a171c91d0d4e19dc316872306b10b364678d2311f508ee1218607135506c60148938830f30842684123830e08841934041988206c42d24029805208ec020855d19e629f2020ca7d047600a409186cd1496056c2c7855d0a3a0e0472f882908a207d45c3812102522a446e582971bbd00a653e80410052323c496404194fa048c1c0804103f600a417182cd12590b8e16b83650e4a0c940da836900c2073443d8805062e145c36683110aaa282c2bc857b10ae141c23a82e3117d0c4603081b506d207343bf87bb0eda1c941c088911196258419886e316420c444bd82bf099626142bb81411552333218bc991062e257a192c32511ed0d961c1892d192223441b28998870723f464888f485c7132c46042cd8a4a1b340ac8cc11a5e069c2c882cc8083010453e408388ba10ea020c23b191e08ec36682e3070605646608d2f1a92020c3068dad00810e0e11d8123070624c41d0836511550e8616b83250707324453e42e385c629f2180c34f1c7a0d52171c23b0d9a0b8c49885550476048c1c081f90602323c1c1836511a2233445a80550e560d74342874512050d965058d2306ca25921c1cc8f05ae0c9644e88eb02d623f2180c123126208ec47283250d9a145c18043258d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x142c2b184790bea33a40c681e880c7018c6ea890281eb0dcc73a406380c624dc14c829d06de0e4c0f3886680c724dc10180f504b2360c1b788ab0a1632bc408875f10ce02a423f8101020a03340318e47123632bc404876d127224947218d99066a1ae44968bdb15e2132c06341318c2604c2101c0f5126e0dbc455850b195e20443af8867015211fc0808105019a018c6bf84fb040631ec49242038d721b3450c892c82031554054847f020103d60f38a1b0ce603d45ba41ef87f612046138d131a8d07a6259814902b61ff41e7819283cb127435386a90bfa1d0a0f0cb27176a12fc5e441d98412093419f41d78d9a145c41941d191f223ac52788ee839b354c1214153905224b2044c4ab1601014e25e80010292054a027c089009e014c62841bb940a06ea0e1cac7031e2cda0ddc8b3065e22d20dcc36f03ed06c618d833c8357171c14686548353004465d41838b8637ea0c0c00b0bed05e612c825682df02541408e0282d7253c19a88b082ab0964060401b808a006a0a7cddd0ce632146bc814e82a714c4457415181da267a0a7c5e508a504c663b8d0482572ab447241298d86323208ac5a10e15044e11f85e700a1035e06b8244821f08cc272877a8037006c03340f794120f8c41440578bae015c002408f8c3609a404740ed8c5a03a613e8dee81cf0a043c940e387c625ba070c6971b3d037e1868d50816302a4058888a81bb163c20e865681b7096415e402b80562d6a06bc02b12e900ee72c803b0302337a05fc0a3025502e61b58c28816b12dc05f40ab8002248204fc001120d016e055886c8097000448f40418002248a01fc6f50a7500060008dde805307fc65840018096027c00081b10052010455940018096027c01f8a7d00020e040a78805197a06c42aa85630052062c02d82c906f206f46848cb106a607fc38a8113022a037c0848673016a0e146b98be31512266a05acaef14d636bc5df81c3151214d421a898c807f00fc641804a807f027c0d88029007e24f4020c25b11c900fe025809f14fa00041c0814f10121f244028cbd036200a40c5803f0dbe1e3c2f782c906f206f46848cb106a607fc38a82b3022a223a01fc04b013e29f407b80010702053c4038c37101206c42aa80290676062c01f8d09196224b40ff814919aa056c08a810f137a17bc1cc83d507e225fa01fc185096e0b240de8d0919620de41a981ff022634046638721022a037c06d80d7021e042417181530c8e0a0c16580410606005c263803e8167083c335404b923602cc04f814f10121db4402887b009600a40d8818b00020e047218c11096a1ae402f80b506c6239438f866519c606f402d82530306113c11d40b58052053c40486d5036102ce04f891b029e20243b68029036214443d1890e80970d6c04f891b005205ac49e40299bbe29f404f804b029e201443d8c1112360b244558807186e15540d885090052304c0ac892c80fb0fec24380dd0169012e02588e480df083c14b404b915602e404f81b100960ccc53e835d120601f448d404b81ce012c1b181d910cd012e07380e3053229f409f81bd0362053c40487c90a121b7c38285ef100a32f467886590d0605e44338ddf126e078440782ed00de038402580b30d46005c50b8a7102aa085401f40e781c606c40a788090f9214246ec86b90dbe1c142f78a7d05360a6448189f1041609140cf8b6681c706c40a788090f9214246ec86b914fa05bc1b3835d12360b24153890280fb05e409f82c906f2270c190834f00fa2682070c1a902a1034e05480e08173027c45580b91906053c40381b10aaa142426a8ddf059230dc609848b02b2265205cc09f115624f40698a7d00020e045f28b591bbe338c12882530171034e53e81bd0e3e0df40c1814f10121f240d885091bbe246c37083330e0a17bc156820b047d02e638f837d027e05e439c8d9309ce1bc403e80e30ce1027e000893080b71fb417b8d9307c2338c26281fe80970acc05e81308063013408140298592122a000c03101a606c41c0802900020da402d81ef125900a6433803101a60da40d881b503ae15646ef8503005229f4164848b054e304c3f986b9028214dc3ec8c870cb203345568abd124d00a601880d306d206d40d886df00b60e040148001009500a648d80310e4a034c0e4838106fe016c07381b100520ccc0e8809f043229f46ef8299147e02e42c940e786d206d40d886df009724b403084b30a0603a442881cd116a1c6438b877f066601540e880ed0f9217540258703043a1af440d879c81a70d6c073851f01a623940dc890e81a7039c28f835b0252239448781e517161d6c2af80d28253039c43388e51a72147c0f28585124e02ac0bc81b11236137419981af1cca2b4a073c0310e4a06ac09488e5126e11040f4867301ce2dd2094c1ab00b624b42ac81b10a0600c436f835b0cf22394455844103d2052419d8929106e32c448d83671b3205b409487690e9a1eb44268841076a0eec6b9878b0e321d9a0d5c1b100621b7c1ad82030356219c472890f115624dc19d81bb124a06f468483790592308c06683531a02249c38a8a5d183211dc49480e718621d620d5ca3f036222ac0d5891a8407016c4968559036200c436f835b0406243c4558149067620dc35c8a551bbd080e33c81b100b624b428180310dbe0d6c455891b0676) (ReplayFast.packedGroup 6 0x1fe10582a90a3601fc0538c230aba15ac041808d0a5501fe10582a9184601fc1058c590c1639e4603806680ff0fac03f80510b3220b434f85ae82271a8c1498d25163e073207acab5151e12fc50740e399ea146c24f8c230aba224c3558a410226188450483c081bb3494565407780ee26c2045c2a900e707c41cb402d855207c4158851f00e6038c016820f041a08e443e81a7035e05dc00b816304a2022c5198e8d1885022e06e8656805b15ac154892b03e2147c158808b0c5601cc0718dbb005a021c0bb81390f0e0944148828f016e273a071c20b027e2d3c6dd8087002e0944148828f016e273c4e3805080e701cc54b40dd8b1e055c07180dd052500b60f882b10a3e15ac1548e8f187606bc0168073033a177c1e48887153a03d2045c4fb09da1bdc61d859d144101be037808a825f07dc1cb412d8a3a363c080c1290c8103ce1b5893c81b324cc1b588de81a31c7c43e8354819f0dc438f80ce814f085400685130aba04b405340cf802200344d640cd98aa233a05fc23b113a051c41088ea814f076c295408d92da0ae2045c293052e0944129820d0b4a209c01f40818a1605a43b88e5280f3017400b4067851e0a5c129864c808f142c0b48c731ca500ee1b682c906421b346fa81d68047145c01d4009925a00240a684ff04fa008c2aa8579008e32b435f86b9115624e449684ff194e1ccc03c4009921e008c11d80810012267c32c866911ca072c4944009925a13fc0118081194e019c687827d011610cc0da84b30aaa158c2bc8805100e202c3ba882b014e02fc0b98d61127224dc06680d1019e1b843fe808d124a309c493881502820514291800912061d942f889fe811b05cc49684ff0aaa008c2bc88050966158c37087fd1ac2033c06881b51bc6201c3ba80a710121f2440880010bea15d43c883b70d721af435d8309011a240c4f88141026e08fa046c47f09fe15542bc880b105602a434988170c6e0882045c0f1155a2bb46b04081925a13fc0f4807d847615544728079923634d449e406784fa24b460784ff004622ac023c8090eda201c3ba880510f606d40a481691ac603cc6854023925a011c01180670e3a2192011c27d008e008c496823b0aaa15cc03c814d195a10fc35c82e102c209146938b3119b22f4203ccca709fe15cc4398d3510d60db43758dfd0afa07dc0be823080cf011c011885e808f011c033892d0e3a24e2033c047125a008c03380790282243203cc023008e24b444f806794ea32b2023c023125a011c0a68cad087e0bbc170846503da2d745a087b7162d011e6fc8ca7125a09f401184ff12221ea448240238046383449680470aaa01e46078807186e019c43484ff02d9019e27f806680f3093c023c02301160aec495892d04fa303c402887b09fe01f403c827d125a303c404876d0aaa011c09e88ad029206544b2407984fa24b427f8555008e24ec3d48918808f01e4496402390ce011c0458081004501f60f681b500f902060f6892d0102303c402887b036a023405fc1e9123502361468d4e8047022c0f482b50046245c49a8203114d008e0458047056a07a40408023011a080c455408d925a303c40482d7114209a412b40238116011c0f4892d0102303c404876d100e30dc3ba880510f606d427f856312c605cc6a78d6111520524685815b1c1e064c0218023011a0c24187876104b61cf439f874e810302040f68569071902060f482b5053608ec1268203113901e616484ff02e9011e045892d09fe011c0da8c0f100a21ec03c81ed00fb24341c6814106c6205c05f81ce80f307a449684ff0f52245c16b84ff0f52246445082570dbe0402023c1e9125a08ec2aa8047027e235447086e303da01e4040890d056a0e340a0836309fe01f446c87a5002e0a9409788dd08b619741f4407d89fe11e423783e911b6197446e80d900f9011e49684ff0aaa07a42bc88090eda0b5c11d88990536366402341e9925a13fc2aa82c902eb0db44258c0f100e30dc0ba8229071d05b63d48860811709f44968ca7127a155427f8c0f0116201c61b806785920f4c0ba4047995e201c61b815b10121db40a484ff02da064c00f8a190b6a201465e84b30476158c37181e90ffa011c033874f0ea2200c36085950d5a0ef439388e0853708ec46a416182c207dc58d428d86c60e4213ec23b11c9095e60788090eda201c61b8775100a21ec0da84ff029228640b48d631a16056c0ca825684d317d450c81010df6335212dc16903d1095e35d81930086023439e80230e9e1ebc39f82c30e91093e11d8858849b08ec4714245985e1cca11fc7410f8908ee01480aa84430514216421d82b21b346978cc11a9103d657d8296813f19ec5de406387662c6a014c62b0002018c04f88ab195e00a4285821c805315cc11080630051027e04f806380c622ac4878caf06be240c404876d0a161e8c07a891a846708cc23484628467230c23c88ba843b20243b6821c8443366c055409f80c6027a10ec7a31225018e0558e0900c508266be8dba83bf080c48d406383be018c1bb8e74840732bc28586e11c861ae410141df83be018a101c8090f920cd43c585ef1b9904563018114831b13b40c640f781ee25ba094c6e5025106de0db8118838f13b40e3419d805a06720c6c4e10e2104162fc8a08820332bc404876d0fc61f244038c37100a)) (q (ReplayFast.packedGroup 6 0x240a093c2590c9d04561b68cc681ab0bd417980d481830604060887d012a0d52089ca4d04ba098c51140ff9c2a002a05dcabf04ca2ae205cc92d017209b41378af515fe12fc56740b983c209e42cb40818c5a1692021c04300e30444498406b836a05a428886df0ace0cd41b580b91b0a269c3c18d670a5a1c6438b88350286137c38187050b5601aa021cd9b02221ec4040804300e102060898043127a020419a891a81031f4c404876d0f92201400485090dbe159c38187050d72132c04088ef11d6074407f84b5093a0f5c53b408180121f4c40487c90a121b7c38186b909961c143b687e30ac220142aa85671bca05a40408c9d12b60f5c1e883db0ffa02ec48b41139312044408a89850476044a08ac7b11181044e4c288f1008637944ae4111856a07cc1cb410180062a6c48140f7800637ba079c0031cfa240a06eca591a86280206bcba117561a145d840d58cda033c12f8b031c162bda067cbb3164a12fc5d340cd949a02fe536825f13bd02f627184f30e1902d600180b5120502ce0598add04f22e4a059c275016502d65a28263169502ce1398b00815f245c31c895c814f28945138550814b0a443838902813f000c4d18902811b09d45c0408b8a4a314c748407380e62e841338bca8107108c6e1407f852a0804481407d87fa318421540518532014402a407384ba09bc5d7406f80de2e4c1338b7c80df098c13a8bae80cf2bac5e68bff0d1a2fe2030c06117722f0433e8bc280c301843438681178d018604f8bba80ab1634342868b17f50146341868d17e9013e139826516f9011e13c8bca808700fc3d58008807f000c487835f1205008e13888250e0d002e64588b68007008c6ea803f0006002c00486cd1b6d002e00582af000624ac50881ed0aaa384c016893d0a12246c69a88e4807f008c48780550006010c08a803f02020022021cdd511ca24e44eb88aa807f000c0058cfb0c1e0abc4958db510921a8c093849105263a94278403b82d624fa001c00b1a66008c472803f00a2284400581ed03e6000c00488ab0a161ea4021803b1235010e0b48caf100a21ec6b181b510121db440387750fd6142c202800b01e2243c4938937028e37c40238eb100860b6405780a50ec61d0439f87570e9e035441c873c807f0144653893c8007000c011c00b142207cc49840038046002c05e8051001212dc28b86cd0ac2136c3cc800300160abc10589dd054e316c14784170621008e0058a1103e624c400582af017a28440f6805100121584455850b195e20243b6890f028e1e8c48d836d00461b0c037864b007e088c0b38d57009d014602a805100c2002c1578067125a374c4cb8dfd0059019e02884bd0012019a02fc55f085d014602f800b055e0e3c1b6800b055e01841c7836300a2002c16282af00e201f403988f680fb348c4984071919622d44688ded11390186030893880cf017c497406180c20dd473a406180c2014403383710e3e26e400582af019e082c03883eb047a17bc10c807d00be245203ec78b043e20fc15f876f0d42304a033c05f00160abc1cb81ed11490186028806700c101ce10188d480cf002c15781de80c3002c157839703da22aa02fc00b03e612b202ac2c50015014600582af071e0e5c0f981ed00a20d8c4a888b31a4623a2028c00b055e0e3c1b1839703e607b402882cd132d014600582af071e0e5c0f981ed12620db4455833913ae02fa027c603048500a64648029113500b606688fa80170aa4016800b009e01f403980a70ff6323c35c892d11562694472404f809e002c016820b055201f428e8050809f0aa4039800b005a082c1548843043a0024498400b855237f402f8055005a082c154804f125602cc03f808d0a261574041800b106236ea02fc08b00ab0154154812e80ab00b406e813f06da0b24663884b02e22682028c0671ce900b6487807d055204e447282a900fa00b41c783631bfa0e5c0f8856b1156100c49684b70aba20a40288dc90222183c096848d063e044a028c02d00fa0aa41cb81f1071e0d8c6fe80611156100c49681290aba12dc0a387e90efe1eec3b681150a3a15ac02880d7041e083448d85a518821e8c1968253016a34640c882930432017c631824302ba03dc142402d855237f4154807d027224ac016805501e622cc4a0895511d228141b58a57026d03ce03e82a9125604e40168055127223940dd88ab028e144446b891a80ab25944ce895711a223f4197851101e611c2016c2a900fa04e449581f1005a0ac4487893d126e246c4728939065e2d8c02a8683169904e60f58e4c826f24b4289855d0fe101f61548dfd055201f4097ce11025d01f656c80dd1262002409b822500f904de30985b9010e305438584fb0992369a06ec93115b201f42848938814f07ac1ca408390521574289820b0552337467a80830d3a2602033c0e306a2014628e80e300a2184c05380dd00cd029e28e80e3014e370a071c60318f9035e09482a9071e24ac2b586ef09b619cc155864b188216942a683470c65019e028860900cd029e2af856b00a218240538297051e0d8420984a8814f157c2b58423082a0a44129834710b9023604685ae80ff1844071404f84160aa403f80d70a2615740538981037e17742f0804f0479035e10582a9026e0fac4f680d71afa1f2c4ee413784163164046ce770411) (q (ReplayFast.packedGroup 6 0x46e08d802e824b00bc18c807509d613841f983ef00a602e407889d5023709bc20540f18d3a1942029c5470a9200bc756800181e2000402980b9149a049453440f180a601d427584e1046e050c1f9811b07b900060298075079605cc06e8a0114b204cc01387db0eaa00041ee80f10356021408689a90492279a000c003000105ce02980b9149a0496017825d081502e603a80c880a7014c02dc4b71259014e0e28319137612fc4e64001896e00044b3402f896e049413081fd04d600bc029817302da02e2029c26b047212e425b84ed09c2014c2e582a280a704940fe800304d601d425b8087010a29f449682711286014c02d89ba84d709cc001826a84e7138427583f30b8207f4130812500ea12e425b80bf0c22184c52686d70ca202e2135c4e109d60fcc2e0852704d509c61388a0d05ce29fa138c2e905e2280a135c12503fa138425b84ed00020714386870084d315242a384b909760d541ab837905a9071650681c513b5098627584e104b504d611b83f2824b13ac2708135024a096e11b820b846a0fca092c07509d61384092800302ee1704094c3f3010a0f72092c4eb09c204941f985c10c2612dc25c86d7096e03d449641259c5601d427584e1047204941f6811d018a29341ee81290a4e12dc27684e104c2096c387820b14fa1c02105ca8b155616c4105425b896e280406e825a84c312dc5038aa1150e0bc4145420b95561a2410589f884b729a4178894c8417186c13087a70e9618ea03ac075035612542a284eb0a721384105843104b60fcc11a80bf0d92293212dc237017e2934107c6050759082e03a81ab092e108c105823702de08c2105c1ab084600d403a84bb09d613841f98235046202541e18016816f2abc1378a6c809313b4277832713b627344e589c5139227044e889b70b6a0c2c37e8049053a21d203ac0b703fa151429c8075086212dc25c80b718d2082c25b8a15143a083c4fe40b78a8a14e403a8431027e0b9405b420b8356125c0018493041607ea12cca01038a271205bc31913bd01d625d84ef016e096403a8c3d028a15242a384b709763a8c7354259800606ac249849703a307fc50f41ab89d613841f7823907d904e611b871081ab092c12c406d80da000c15b8138818f0354223406d800601b406381a2826f08dc1c740c780da000c3138139026e0adc2e380f280db000c1ee80a304b6032401a81d1056a09a433c81ab0c2e18841cb80c70d5208b4135825d19122f345cc806d161509ae5cb8b09175601b45d842698272000a12fc2f51885096e12580031346000c1ee811f0169096652682631459095e0ac8db881870c14061403189061ecc32b80308187030c487425385fa243a128c25108fe11f44bd4251910211e4448424f90fa1542126c3d5165e007c44441b1861a06c406f42459692098c5a1407989de13ac25d8078847f2f6413a8b84844b0894133827516f108965d48263171d088e57c82651751013e0278002843f309439b816909da240210bc175095108261338b00809f013c5728ae6809f013c00141538c4e054a0e3c1c7134507a60f4859d1811011e0238aee838f082403941878a2e061a0a9c179000504b627981c680d709c40964041843e372410b8895042e01040008225043e126443c8cdd02a6088c42d806b100221dc3de8870842f157c67e80aa80d70dac19a897700d5010610f82170abe225c67e8040843f087c11180aa847b060440c4231949a09741338a60844707ac70d421f81e2157c24c821f07f6308c111800319ba20a42728c4d11ce08c2111c0f1044508c60b38b9e843f087c07880eb0abe12644948cf5161e119c492421f81e204aa10bccdd1c36147c10f8217070207d466e84e71b2508be4518898842f1264414855f19ea1f1c4968225029208bc10b86b1124a24a428788e4842f337424c821f09ce157c6c98216845f337410f84e7194a21e2112ccdd0a3e22aa111ccdd0a3e07d470d422185e605aa10fc21f093220a466e851f000224b42af8ceb19fa139c45c88ed1b22320c1b18d7712b1087e6e480010abe33f448f421d9816072a10cc219144609bc514421984d609d453042178b0630142c4417188ae11542728df28137026c0b8421590fa0d5a040c5db0101083e25f892c83ab16a40ea420d8b8e049a102c5c7040901866e78d9b041501564ef826d14d9014603080510d120152105c001047625a2104ce2b0345030612c80c081ff096407f420584b231c2101c5531205002e12c800a8047096401140b7816e240a001c003120507be12c81ee80570964015420184b208ba0f6c2591a35053e12c814e830309640c041e984b2085a0f0c2591b15038612c80e083bf192c48141db84b208120ebc25912e1074612c8d68839f096473741cd84b22b5a0e5c2591c0506fe12c869a801f096400741bb84b22d820ccc259033106d612c856c834f09642ab419d84b22d520cac2591b7d031e12c80c6832709645af419184b2367a085c259021505f612c8c8a82ef09646ed417584b237720b9c2591c6105c612c8e2482db09644d7416b84b227d20b4c25910fd059e12c8dc482c3096434a415d84b21e4a0adc2591305055e12c8c44829b190c48141478512240a0a2c2811205050e1438902827f0a0c481413d84f6240a09cc2590ca504de12c8654825b0a5c4814129841e) (ReplayFast.packedGroup 6 0x1142f58d588173047c3ee40b784da09bc580400b8ac2002a00dc3d50ba6006c2fd40a18a4a038a04ec55b1866342a043c4fb09ce07b40f081ac810b0b7417d890e80f3099c5d98bad0dfa01e2040cbe104ce2e9203fca2d04ea2aba03cc267019e264a03bcbdd04f22bc203ac09503c2030a02ec79d0ffe1e543eb83d5165e18e40ea401b87aa207440f87d70ea62cbc056801a80b705bc0394017994a139c378801700da01043bd81a5133d005e02d8003002e1c7c1b8838f00ba054410f8d0102ca02ca02ec05d00a5016e02d8ca50de61bb427680030ade01d438f8371133e2d1c03b807f1cae0c040e7830480ef1c7c10f81690aba340400a8e79060a0b5203acca50de61bb4001871f06e2267c5a3805d0c5a05e410f8cf9001a00542ae8d0102be23fc16a405d86e20e3c4cf871f194a1bcc37684f709f6139c35883011cae160c08b8229046a084402e80d080b707cc4a2405380de000a025cb1104ce2c1a024c22f10a900e6551802f98061bf45fe4017994e02aa000c05b143e005c0a385c70972000431085a50d320802000c017028e0124006803503ae00bc00b81470b8e12dc000888d0a92151c25c84ed09c229341ab803905ea04e436b403984ca273401c89ba8093005c11a802f16ca051c2a4854709d613b42708237045217b41d6835507160074024811f03fe020c1ee402f805e005a024c5490a8a012a017c4ed028e05ac1798229046e15242a384eb06ae0eb42f686990d91005e25b84bb002e00bc024404b814201e2024c017096e0004446804905ea03d2024c4b70092320400b404984e2243a01cc4bf13b500be01c82f302c5005e55782290a92151c03a84ed09de0c9c2a28539096e00044468017086200bc024804b061609e425b8001111a27344ae839b12b5012e13c89ca809309e44e4402f84f2270200bc143006a15242a384bb09d613bc1ab8229012a005c11a810b00b9000625b8001141217342a284b909de14e4270802f00963a141f1804900061b6436882f90c02369c6e181df04060742024c00102fa021417a8237009202dc530404b805e12dc00085cd097213b427087110da100be0178077010213b4270870f0096014c5408aa5156a1bf4174840b12a9014e00084b7141205f417980c500a62934118823505420492029c001096e28242a2853902de10bc24a805302de13b427782290652036c031c38b00c5012e03b802f0002012c164817c809713ac2708081000212dc504841d07ea13b43878003027e102c04382690172012c54f8a1c810301dc040802e810b13ac25b84e10002041410780be810300041f184b71412151425c853909c20b240be80030102375c134814d1b86080c0fd8a1e80ef00bc61a8077081502060a2813f077d01de0178c3505e613bc00084b7010a3a1461e83e3097217343088605046e01dc04e80bf075a0d04040840f071e0e1c4b540bf896e293411880cb017d027604e88aa80ef01dc5294085805e30d417984ed09de13843878a67010a2a0203bc4b704de01dc0658a7a818b13ac2708497146902e60fa8e3b03f1021600084b7141224b4042804b0012308c4cb4085800212dc5048a79010a002405c81491846232a05cca0d0dfa281a042c959066a22e2017c02f000602aa017c02f010a01261378048810b00040be82ff005e0a6401e84b7141212ec27584e10196107405f8a4d075a18141fa808702bd01de13689ca8093000414c803d096e28242e684b9097613b42708a7b14e608c405c89d5083e025400b812300ee184411680811476103c200402f800212dc27584ed09de1384017804902fa31ec04281051b0e08a453d8a7308120c9c0628a3a810b0004017804902fa0b5c1e584b714d2294c5288a610d5e032c05f8a4d075a173c3028a5f0dfa16ac2fd8c6b0d8101262a48547010a05cc530402f9502000427684ef005e05f463d80b71b0e08d411482a1064e09e44ed89c913a201244e040c58616258a05bc0010c6a00f425b8a090b9a12e425d84ed09c208c405c89c5083e025452d8017024601dc308822d010228c44298a64805f151c2a4807514d900060178001081502162a4854700eb04f41ab404986161bf44b14001805e000417c82f30092361c27584e10415014e05c89d504de2712024c4ed09c200bc00082f9016e1c3c27583ed07e6014c05f8a4d05e600e403a84bb04260f0c042822b1c02012405c8133075902e6136827914c102de02980bf149a01d427584e104720fbc07880b680a7000401c807509d6138402980b90462031404a81ab021a047403c822d07e502e603a84eb09c208dc094405389d6138412d800100ea13ac270805307e60fb4083811d018a0f9a029c001005e0bcc03a85490a8e18443288356800300bc2a4854700020bd405c805309c213ac07083ef07e6046c03a8135138a02fc13c8a4d01e2298209ac0e109c213ac09a412584ce09944ea4053805e000417a85490a8e014c05cc0b906ad014e08d8053027a0962070c02f00020bd42a48547024a03840b9c13f06ad0386017800105ea04942e580750a9213ac27684e1047208ac1f680e10bda0eb462141258236049411a8a61046209e405c89c4824b102c017411b805e000417a85490a8e0d5c09283190002172c03a84eb09da138405c811b13aa0eb409f823907da08ac099c0e10bd9)))) (q (q (ReplayFast.packedGroup 6 0x23400080130006068c1a483470c4e037400ac1a302ea12dc2b08551016209b44f0401380da0232000cde7126e00540018013002e00f400d80ad04260e3c003822900020d3c3648391158a34041e98211003a153c620809b005207dc03b806301a602bc5804029871e0a64001862b0142017c32c814f00ee00bc031845b019e02bc3478088803b00540018013002e00f400d80ad071e001c11a823700020d3c1c88ac51a02084410981bf1c920d4c12a862d03ee21f402f817b00b2276433a84b11412150a00ac0030026005c01e801b002a24da00dcd01069e1c7c10f40158026005c0568213000600f41a786c907220f4c03b801503c639240de8c41013635fc27480e300b900560018017002602b41c78229007a0d3c364821300ee018c0178d01158a10c41cc842f08b600040038015046a08dc1c883d304220b5c1c081f7019e062c19e87bf0f5e006c004867502f6380402f801d0f6a2e6c5618bd3008a06c200dc14102b21c4c4964017926e000c00d8137002e0f7200dc03501821c8c106401782de005c00180730036000c007803502ce395c060834f002608d41c881f7005207746d4841f09ca36b407f82f31cd500a638f8e57069e000c026817707a60bd426780810012033a00dce57000607bc0078181006a059c06087230a960d3c35a8013039201ec0f1806907ee27a40cb802b02b628ac20f82f30cde090c06880390052023c00e818f1545005e001803502de030438f854b1cae0d3c00b807b00d20cdc4f486730332084c08d8d7f0452310427c84fb0bd9005e01a800301821c7c33980eb0199004e001856b007e005c49b821304220f4c1c8838f03e207ac0008237002606640b781cb07ba0d3c72b81c118460bcc0ad81db145e24b444681030ce6045c0248bec802700fc1c881f103d6006c00982110006084c075838f046e08d43fa804b075e07340af811c803700fc1c78235046e0f4c001801b00da308c06d834f05e6056c525888d0175006e01f838f046a08dc000839103d607c41e982110426005c49b856b0006006c2c0857f0246000c0ba801500be111464281690c5a178c00881bf0312150202fc0cd08b20f141e38c41049d006e00b80030246053c0ba817100be20a450483f10006117c08282470035012e2af877b09060fec2898b9e809324dc0a48049009619ec58940cd82562a2458a40c783422dbc0cd85e8816329b453781be80c700bc1868124807b000c056806300ee03b4164803d0c56017611d805c807b018c001812306820e44023803d056a07da01ec0630006011c11a87b100c6000c0918341008e08a405682c9005e01dc01e80b116022b7c18682b7015d00f605682f31b5a018c0018123069a0d2c0238001000e031c01e85cd046e05d42a885610836220c1d840c78006018c06f804680c702b417985c7018e001c07a80631cae03ba063c06d00060e3c1a08343068a033407e8425018d03d615b86c881df03bc08e839105ea03d46fb84cf1cb5047611a8237017503d61c882f3007a0ec46fb887d0fc2396a077c5c71cae000400182b703b5034e11d80d281db000c05682f501ea0e3c1a081a2815b02b40018235046e05f405d800302d603b205dc229056e000c00d824704ca047c05d8145027e2b7c5788ad100da01140c7811c81db02b4001823502fa037e08f82b70035030e1af890e815b000c046816d001a054c0e3408f80062afc1338ac8811b011c001407980e6000a01cc03900f22a8a034c0030332079c0c2823c80bb25844658335132d00c6137808c805f2f8413c8af2803f35040208030803b007c5928237045208d45988b3b16462aec2e98045005e051c0a18b3d15a2023c582805d1666007458d405d861a086a017c229164608d455d82371676007c592826704ca2cf456886990b8e0644203842703a62cd200fc0ed0c5a04f45688279167a1a64106401b800608dc114801b00ee017406f827915922fac5fe8b9d005e007c1ea804502c209340348b3d015a1d3c07780c317aa0c1c0ad40df95ee2c0457e8ab915be16c41ea801f008a174c1ce405d8006053413c8af715fa2ae456f804500ba2b5406f838b15e50536564802f031e058459e401b800601b42e38407016e02ec5738ba717462e5c09f8b2f008a006c3ea824d0f2e0cd46ac414595ee09945d3413f975a099457e40db8b8e02da032cbb704ba2e9a02bcbbf04ba2eaa002c0050f361d4c30f804500d20194233847d00ad02fe0c080cb02de072c01a82151816036c0b280bf01b1029e0b08e7d02c22a52010c6250c4e188c0538a430042318209ccb49048a097411b8b52826b2e441318baa826701bc0ae80b280eb01bc03a80b282532e54129412595be09e45ce4123823e2ebc13c8ae6823f0994104407b82fe01ea017cac917d62ff45808b9d005e006a08ec4070499046e08d8bff17fa19fc5e2411b98022f2c33d86891799045e59e8b3f0cf62cea086c2751721042e2e180b6820f01b4211855f0b11005600a817502ae16fa05bc627024d011e05b8046820b088c13c8ae281eb08dc38540f1894e1e643668c7481c30dbc1a7407b82ce01ea06ec0091121036e17987b681b3293412e80dc818f000c06880c7125903462b084d2819f03644b0403b801200ea016c02d132d006e2d6801a8197000410e40c58d4a24da061c01f07aa) (ReplayFast.packedGroup 5 0x24c00d819f0336068400e838b1345007608a811900da10a400180d51bce34f40ca8240803707dc73c836f01c235fc3598e68801f01b400084230852000c01f89fb1aca20a43e5800f0581006600c803113c500660188bca800f001c036800100320adc0018183016e08046208021009e109c214870b031a006c00e800f030203c413b81190626302c11381ed04810086003800300320adc0c180b7000239ec00c801b000e01b400182b7003a060c05b80010852108c309893704a2008472d81388037001c036800300320adc0c180b70002006c309801f084624dc1288134803f0004027401b80060adc1008183188202dc0368001031a3a442798e7b0852073c60581ed01150066003806d0032183c322863f025e330c7484019872e001c03680010036396c01184470852007a003c001000e02940358095000606040f68dfd1b75001e00080030056006401480070ae206f40ba80b300fe03a4210862e800f00ac0148007000605d400c82b7000204cc059820700fe03a404a842103020674254859f03c227bc11382410722184c0fb84af1b5a36a200cc2b70002000c00c806f0166025449b81ed0262094200cc6f9000600040a58225012a08fc1c081ed1892078400c80370b6604341758b8f03860762015c00307ba002a014c00100a5007e001801f00da092c2118427003a044c07d807c803f111c00f806a803b060c093401b8002006c00e806b0047000c00fc183016d007600d85250002000c1ee8095010e07840aa83a7071e0d0407b870d05f609da00dc001013d004e0428129014e01ac01980228017000c00080b2800f000c18980c28003001c1cb801302de000400380788003004c03684290002092c21385c71c56002c1b78007000607dc0e58257012624b400d812d0142149412f870c803710a42138e2b04ae10642e3801b0c7e00940e58093017e21742a383450bfe031c41682fe803708343118025017d002e00980030ad600fc10981cb07ba024c2af80410016020c27081da8017000c009805b000f001c01f821300020e2c00981070ad608a415b823706e2000c1ee855f003e161c065867309ca139c2f68c40800f00041c58013000605bc1ee800708521f72003c00106da000c009816f0396070400d835702b6025c1ee838b046a08dc065809909ea13cc0038a13035e1c44005803b03d22c6200dc0010026000c0b7838b056e1c8c10687dc8027000400980178716000c56a827904ca2dcc07a8b4a8027000400980170ad6157c00181a302ea015425440178026023400b801b126202b400180a90012158428c8e15083a068c0c980f880370e5c0dc8000802f)) (q (ReplayFast.packedGroup 4 0x9740d9802717322b045e6809d0009007600082b500da18fc0f2827f09e2199c62b401b800e38ac03684290002109c2e380350f62000c3cc82ff1b6e02f40af80e50276076a00cc001000e01b40088e2b07a601842038043001b003400087b10059004e0008007056a01b42138e2b083210a4001822105ea134c1c7892d06860d1406c80250aa100461b8800f9bee0002003c001056a001a006c1110001002e00084070085001e0808019000500060008003001a01bc0008003000e0e3c1a08012800f000c0058175001a000403a8007016602541ee80e903c2055c4df86d3010a12dc0db85610621002e0068001000601bc006802b007e15ac00680010006157c005809502ba05d40ab810f001e00441c881eb03c2069c17d834b0aa204ac4f9827513c900462b580030716085c2708586801f000c1c78219042d002e005800d801a0e5c15b800d0722003c00080031cf6189c1a0810b036a094a006c06d0002000c01f801b0c4e0074100810b03760c1417e8d1f0002000c0bc8011001a089c120819f15d2132c0d4401d801e0adc00080f28037007c007c03f0002092c05a800f00020464003806d084e1064214800300360c1417d87cb0b8612dc12b84cd1cb602640ed83451bcd006e007824b022a01b400084270852000c0f081810122) (q (ReplayFast.packedGroup 3 0x1c0028003001a0004364801703450006006800f000a000400182bb0c7e068c1a38349002a0024038400d800a000c005c047056a0002002c00700020014073824b056a0e5c090800b00a20312005c0070006001404a81790b3605dc01a80e70192000415a839702420424005817508aa0184051860f0c26003400486cd030e050400087b111ca326c40b850b0465003603880008017000400383d300c2267c005800c800b00040018005017201e4002c0110146001c000800300da171c21484191c56109c21182b5072e39fc009801900361ae40b086c50d9a24b400e8205040224dc03380d71886019402b871b045a) (ReplayFast.packedGroup 0 0x2ac0008005000601b40054001801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19329 : (runProg 6 (evenMask 217) (s19329,get4 s19329 0) p19329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have good : Claims4 f s19329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z6186,Z883,Z883⟩,⟨(R u109 Z1930 109),(R (R Z7850 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2662⟩,⟨⟨(R u84 Z184 84),(R (R Z4874 u62 62) u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1127,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1127,Z1127⟩,Z2076,Z2846⟩,⟨⟨(R Z377 u16 16),(R (R Z5424 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z7033 u64 64) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u43 Z2244 43),(R Z3074 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5818,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1625,(R (R Z7433 u64 64) u128 128),Z1625,Z1625⟩,Z2479,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1984,(R u113 Z2708 113)⟩,⟨⟨Z244,(R (R Z4967 u23 23) u87 87),Z244,Z244⟩,⟨(R (R Z1222 u20 20) u23 23),Z6682,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,Z2093,Z2885⟩,⟨⟨Z394,(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),Z394,Z394⟩,⟨(R Z1407 u92 92),(R (R Z7201 u64 64) u128 128),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2276 107),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z604,Z5960,Z604,Z604⟩,⟨Z1768,(R (R Z7577 u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2512 113),Z3519⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R (R u84 Z1039 84) u92 92),Z6424,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,Z2022,Z2764⟩,⟨⟨(R Z294 u78 78),(R (R Z5034 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1275 u17 17) u29 29),(R (R Z6828 u64 64) u128 128),(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,Z2176,(R Z2968 u62 62)⟩,⟨⟨Z459,(R (R Z5596 u62 62) u126 126),Z459,Z459⟩,⟨(R u93 Z1503 93),(R (R Z7297 u16 16) u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u109 Z2320 109),Z3321⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6046,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1818 107),Z7678,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2552 113),Z3582⟩⟩,⟨⟨⟨Z154,(R (R Z4814 u23 23) u87 87),Z154,Z154⟩,⟨Z1099,Z6478,Z1099,Z1099⟩,Z2053,Z2815⟩,⟨⟨Z341,(R (R Z5231 u23 23) u87 87),Z341,Z341⟩,⟨(R u30 Z1314 30),Z6959,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2226 107),(R u43 Z3009 43)⟩,⟨⟨(R Z508 u78 78),(R (R Z5700 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R Z7354 u16 16) u92 92),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,(R u109 Z2360 109),Z3401⟩,⟨⟨Z808,(R (R Z6100 u64 64) u128 128),Z808,Z808⟩,⟨Z1869,(R (R Z7814 u64 64) u128 128),Z1869,Z1869⟩,(R u113 Z2605 113),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3760,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u20 20),Z6216,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1955,(R u84 Z2669 84)⟩,⟨⟨Z189,Z4880,Z189,Z189⟩,⟨Z1134,Z6640,Z1134,Z1134⟩,Z2080,Z2853⟩,⟨⟨Z381,(R (R Z5515 u23 23) u87 87),Z381,Z381⟩,⟨Z1361,(R (R Z7106 u64 64) u128 128),Z1361,Z1361⟩,(R u43 Z2248 43),(R Z3099 u128 128)⟩,⟨⟨Z559,(R (R Z5837 u62 62) u126 126),Z559,Z559⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2485 u128 128),Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z6334,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1989,(R u113 Z2718 113)⟩,⟨⟨(R u14 Z261 14),(R (R Z4976 u23 23) u87 87),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u84 Z1238 84),Z6692,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2097,(R Z2891 u128 128)⟩,⟨⟨Z399,(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),Z399,Z399⟩,⟨(R Z1411 u92 92),(R (R Z7237 u64 64) u128 128),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2300 45),(R Z3234 u64 64)⟩,⟨⟨Z613,Z5982,Z613,Z613⟩,⟨Z1777,Z7619,Z1777,Z1777⟩,(R u49 Z2523 49),Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1063 u17 17) u23 23) u29 29),Z6440,(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,Z2032,Z2776⟩,⟨⟨(R Z298 u78 78),Z5048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2201,Z2986⟩,⟨⟨(R u14 Z472 14),(R (R Z5630 u62 62) u126 126),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1507 93),(R Z7326 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u109 Z2324 109),Z3327⟩,⟨⟨Z724,Z6058,Z724,Z724⟩,⟨(R Z1833 u97 97),Z7683,(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2556 113),Z3613⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4825 u23 23) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,Z6486,Z1105,Z1105⟩,Z2057,Z2821⟩,⟨⟨(R Z349 u87 87),(R (R Z5245 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1320 30),Z6975,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u107 Z2230 107),(R u107 Z3033 107)⟩,⟨⟨(R u43 Z519 43),(R (R Z5781 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1582,Z1582⟩,(R u45 (R u43 Z2395 43) 45),Z3432⟩,⟨⟨Z812,Z6124,Z812,Z812⟩,⟨Z1880,(R (R Z7826 u64 64) u128 128),Z1880,Z1880⟩,(R u113 Z2616 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),(R Z6248 u16 16),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1965,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z221 65),(R (R Z4896 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u94 94),Z6658,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2085,(R Z2865 u64 64)⟩,⟨⟨Z385,(R (R Z5520 u23 23) u87 87),Z385,Z385⟩,⟨Z1383,Z7163,Z1383,Z1383⟩,(R u43 Z2252 43),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z5855 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z7478 u64 64) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u49 Z2492 49),Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1022 84),Z6354,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1994,(R u113 Z2726 113)⟩,⟨⟨(R u14 Z267 14),Z4986,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1242,(R (R Z6700 u64 64) u128 128),Z1242,Z1242⟩,Z2101,(R u49 Z2911 49)⟩,⟨⟨Z405,(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),Z405,Z405⟩,⟨Z1419,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1419,Z1419⟩,(R u45 Z2310 45),Z3250⟩,⟨⟨(R Z617 u92 92),Z6016,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1781 u97 97),(R (R Z7631 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2528 49),Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z6450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2043,Z2783⟩,⟨⟨Z305,(R (R Z5056 u62 62) u126 126),Z305,Z305⟩,⟨(R u93 Z1287 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2205,(R Z2993 u126 126)⟩,⟨⟨Z489,(R (R Z5645 u62 62) u126 126),Z489,Z489⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z7336 u16 16),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u109 Z2328 109),Z3352⟩,⟨⟨(R Z749 u16 16),Z6082,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1847,Z1847⟩,(R u49 Z2576 49),Z3618⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4836 u62 62) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1111,Z6508,Z1111,Z1111⟩,Z2061,(R Z2836 u87 87)⟩,⟨⟨Z353,(R (R Z5290 u62 62) u126 126),Z353,Z353⟩,⟨(R u30 Z1326 30),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2235 107),(R u107 Z3042 107)⟩,⟨⟨(R u43 Z528 43),Z5792,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u93 Z1602 93),(R Z7392 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3439⟩,⟨⟨Z822,Z6152,Z822,Z822⟩,⟨Z1886,Z7834,Z1886,Z1886⟩,Z2633,Z3688⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨Z936,(R Z6280 u16 16),Z936,Z936⟩,Z1979,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z231 65),(R (R Z4923 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,(R (R Z6672 u64 64) u128 128),Z1201,Z1201⟩,Z2089,Z2870⟩,⟨⟨Z390,(R (R Z5529 u23 23) u87 87),Z390,Z390⟩,⟨Z1398,(R Z7186 u16 16),Z1398,Z1398⟩,(R u107 Z2272 107),(R u45 Z3119 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z5868 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1731,(R (R Z7511 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2506 113),Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),Z6384,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2017,Z2750⟩,⟨⟨Z285,(R (R Z5019 u62 62) u126 126),Z285,Z285⟩,⟨(R u84 Z1246 84),(R (R Z6730 u64 64) u128 128),(R u84 Z1246 84),(R u84 Z1246 84)⟩,(R u109 (R u107 Z2140 107) 109),Z2946⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,(R (R Z7282 u64 64) u128 128),Z1429,Z1429⟩,(R u109 Z2314 109),(R Z3261 u128 128)⟩,⟨⟨(R u109 Z657 109),Z6032,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1793 43),Z7673,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2532 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4770 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6466,Z1095,Z1095⟩,Z2048,Z2787⟩,⟨⟨Z330,(R (R Z5226 u23 23) u87 87),Z330,Z330⟩,⟨(R u30 Z1308 30),Z6934,(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u43 Z2222 43),(R Z2997 u126 126)⟩,⟨⟨Z501,(R (R Z5670 u62 62) u126 126),Z501,Z501⟩,⟨(R u93 Z1518 93),(R Z7340 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u45 (R u14 Z2336 14) 45),Z3392⟩,⟨⟨Z773,Z6092,Z773,Z773⟩,⟨Z1858,(R Z7755 u92 92),Z1858,Z1858⟩,(R u49 Z2591 49),Z3639⟩⟩,⟨⟨⟨Z178,(R (R Z4866 u62 62) u126 126),Z178,Z178⟩,⟨(R u30 Z1115 30),(R Z6548 u92 92),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2066,Z2840⟩,⟨⟨Z363,(R (R Z5308 u62 62) u126 126),Z363,Z363⟩,⟨Z1353,Z7023,Z1353,Z1353⟩,(R u107 Z2239 107),Z3052⟩,⟨⟨(R u107 Z545 107),(R (R Z5800 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1610 93),Z7417,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R (R Z2458 u16 16) u64 64),Z3458⟩,⟨⟨(R Z826 u78 78),Z6162,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),(R (R Z7841 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2651 u20 20),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R Z6194 u92 92),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u109 Z1931 109),(R (R Z7851 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u84 Z2663 84)⟩,⟨⟨Z185,Z4876,Z185,Z185⟩,⟨Z1128,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1128,Z1128⟩,Z2077,Z2847⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z7036 u64 64) u128 128),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2245 43),(R Z3075 u64 64)⟩,⟨⟨(R u107 Z556 107),Z5819,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1626 30),(R (R Z7443 u64 64) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R Z2482 u128 128),Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z971 84),Z6302,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1985,(R u113 Z2712 113)⟩,⟨⟨Z247,(R (R Z4972 u23 23) u87 87),Z247,Z247⟩,⟨(R (R Z1223 u20 20) u23 23),Z6684,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,Z2094,(R Z2888 u128 128)⟩,⟨⟨Z395,(R (R Z5550 u23 23) u87 87),Z395,Z395⟩,⟨(R Z1408 u92 92),(R (R Z7214 u64 64) u128 128),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2277 107),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z606,Z5964,Z606,Z606⟩,⟨Z1771,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1771,Z1771⟩,(R u113 Z2515 113),Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6426,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,Z2026,Z2770⟩,⟨⟨(R Z295 u78 78),Z5038,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1276 u17 17) u29 29),(R (R Z6838 u64 64) u128 128),(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,Z2177,Z2975⟩,⟨⟨(R u14 Z460 14),Z5609,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1504 93),(R Z7301 u16 16),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u109 Z2321 109),Z3322⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z6048,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u107 Z1819 107),Z7679,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2553 113),Z3585⟩⟩,⟨⟨⟨Z159,(R (R Z4822 u23 23) u87 87),Z159,Z159⟩,⟨(R u30 Z1100 30),Z6480,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2054,Z2816⟩,⟨⟨Z344,(R (R Z5232 u23 23) u87 87),Z344,Z344⟩,⟨Z1317,Z6965,Z1317,Z1317⟩,(R u107 Z2227 107),(R u43 Z3018 43)⟩,⟨⟨(R Z510 u78 78),(R (R Z5705 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,(R (R Z7357 u16 16) u92 92),Z1572,Z1572⟩,(R u45 (R u43 Z2383 43) 45),Z3403⟩,⟨⟨Z809,(R Z6108 u16 16),Z809,Z809⟩,⟨Z1875,(R (R Z7816 u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2612 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z6220,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1956,(R u84 Z2670 84)⟩,⟨⟨Z194,(R (R Z4881 u62 62) u126 126),Z194,Z194⟩,⟨Z1137,Z6646,Z1137,Z1137⟩,Z2082,Z2856⟩,⟨⟨Z382,(R (R Z5517 u23 23) u87 87),Z382,Z382⟩,⟨Z1362,(R (R Z7117 u64 64) u128 128),Z1362,Z1362⟩,(R u43 Z2249 43),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z565,Z5843,Z565,Z565⟩,⟨Z1659,Z7468,Z1659,Z1659⟩,(R Z2486 u128 128),Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z6336,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1990,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z262 14),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u84 Z1239 84),Z6694,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2098,(R Z2892 u128 128)⟩,⟨⟨Z400,(R (R Z5571 u23 23) u87 87),Z400,Z400⟩,⟨Z1412,(R (R Z7247 u64 64) u128 128),Z1412,Z1412⟩,(R u45 Z2301 45),(R Z3235 u64 64)⟩,⟨⟨(R Z614 u92 92),(R Z5992 u92 92),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1778 u97 97),(R (R Z7622 u64 64) u128 128),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u49 Z2524 49),Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z6444,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,Z2034,Z2779⟩,⟨⟨(R Z299 u78 78),(R (R Z5049 u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1283,(R (R Z6900 u64 64) u128 128),Z1283,Z1283⟩,Z2202,Z2987⟩,⟨⟨(R u14 Z477 14),(R (R Z5636 u62 62) u126 126),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1509 93),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u109 Z2325 109),Z3328⟩,⟨⟨(R Z746 u16 16),(R Z6062 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R (R Z7684 u64 64) u128 128),Z1837,Z1837⟩,(R u113 Z2557 113),Z3614⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4826,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 Z1106 30),(R (R Z6489 u64 64) u128 128),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2058,Z2827⟩,⟨⟨(R Z350 u87 87),(R (R Z5256 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1321,Z6978,Z1321,Z1321⟩,(R u107 Z2232 107),(R u107 Z3035 107)⟩,⟨⟨(R u43 Z521 43),(R (R Z5784 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1591,(R Z7388 u16 16),Z1591,Z1591⟩,(R u109 (R u107 Z2409 107) 109),Z3433⟩,⟨⟨Z813,(R Z6132 u92 92),Z813,Z813⟩,⟨Z1882,(R (R Z7829 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2617 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),(R (R Z6256 u16 16) u92 92),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1972,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z225 65),(R (R Z4899 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u94 94),Z6660,(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2086,(R Z2866 u64 64)⟩,⟨⟨Z387,(R (R Z5522 u23 23) u87 87),Z387,Z387⟩,⟨Z1384,(R (R Z7169 u64 64) u128 128),Z1384,Z1384⟩,(R u107 Z2269 107),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5860 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u49 Z2495 49),Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),Z6356,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1996,Z2731⟩,⟨⟨Z276,(R (R Z4989 u62 62) u126 126),Z276,Z276⟩,⟨Z1243,(R (R Z6708 u64 64) u128 128),Z1243,Z1243⟩,(R u45 (R u43 Z2103 43) 45),(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z5580 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R (R Z7271 u64 64) u128 128),Z1420,Z1420⟩,(R u45 Z2311 45),Z3255⟩,⟨⟨Z618,Z6020,Z618,Z618⟩,⟨(R Z1782 u97 97),(R (R Z7632 u64 64) u128 128),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2529 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z6454 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2044,(R Z2784 u126 126)⟩,⟨⟨Z309,(R (R Z5222 u23 23) u87 87),Z309,Z309⟩,⟨(R u93 Z1293 93),(R (R Z6922 u16 16) u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2206,(R Z2994 u126 126)⟩,⟨⟨Z495,(R (R Z5648 u62 62) u126 126),Z495,Z495⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z7337 u16 16),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u45 Z2330 45),Z3357⟩,⟨⟨Z752,Z6084,Z752,Z752⟩,⟨Z1850,(R (R Z7726 u64 64) u128 128),Z1850,Z1850⟩,(R u49 Z2579 49),Z3620⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4837,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1112 30),Z6518,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2062,(R Z2837 u87 87)⟩,⟨⟨Z354,(R (R Z5296 u62 62) u126 126),Z354,Z354⟩,⟨Z1341,(R (R Z7015 u64 64) u128 128),Z1341,Z1341⟩,(R u107 Z2236 107),(R u107 Z3044 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z5794 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1604,Z1604⟩,Z2435,Z3451⟩,⟨⟨Z823,Z6154,Z823,Z823⟩,⟨Z1887,(R (R Z7836 u64 64) u128 128),Z1887,Z1887⟩,Z2642,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R Z6284 u16 16),(R (R (R Z957 u17 17) u20 20) u23 23),(R (R (R Z957 u17 17) u20 20) u23 23)⟩,Z1980,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z232 65),Z4934,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,Z6674,Z1215,Z1215⟩,Z2090,Z2873⟩,⟨⟨Z391,(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),Z391,Z391⟩,⟨Z1399,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1399,Z1399⟩,(R u107 Z2273 107),(R u109 Z3143 109)⟩,⟨⟨Z592,(R (R Z5871 u62 62) u126 126),Z592,Z592⟩,⟨Z1742,(R (R Z7521 u64 64) u128 128),Z1742,Z1742⟩,(R u113 Z2507 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1034 84),Z6386,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2018,(R Z2756 u62 62)⟩,⟨⟨Z286,Z5022,Z286,Z286⟩,⟨Z1247,(R (R Z6763 u64 64) u128 128),Z1247,Z1247⟩,(R u109 (R u107 Z2141 107) 109),Z2949⟩,⟨⟨(R u65 Z437 65),(R (R Z5585 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1432,(R (R Z7286 u64 64) u128 128),Z1432,Z1432⟩,(R u109 Z2315 109),(R Z3262 u128 128)⟩,⟨⟨(R u109 Z659 109),Z6034,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),Z7674,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2549 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4782 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z6470,Z1096,Z1096⟩,Z2049,Z2792⟩,⟨⟨Z331,(R (R Z5227 u23 23) u87 87),Z331,Z331⟩,⟨Z1310,Z6942,Z1310,Z1310⟩,(R u43 Z2223 43),(R Z2998 u126 126)⟩,⟨⟨Z505,(R (R Z5678 u62 62) u126 126),Z505,Z505⟩,⟨(R u30 (R u14 Z1531 14) 30),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u45 (R u14 Z2338 14) 45),Z3394⟩,⟨⟨Z774,Z6094,Z774,Z774⟩,⟨Z1859,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1859,Z1859⟩,(R u113 Z2602 113),Z3641⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4868,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1122,(R Z6554 u92 92),Z1122,Z1122⟩,Z2067,Z2841⟩,⟨⟨Z365,(R (R Z5310 u62 62) u126 126),Z365,Z365⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z7026 u64 64) u128 128),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u107 Z2240 107),Z3056⟩,⟨⟨(R u107 Z547 107),(R (R Z5809 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1611 93),Z7419,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R (R Z2459 u16 16) u64 64),Z3460⟩,⟨⟨(R Z827 u78 78),(R (R Z6168 u64 64) u128 128),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1918 109),Z7843,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2652 u20 20),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z6208,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1939 u97 97),(R (R Z7852 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z186 84),Z4878,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1131,(R (R Z6628 u64 64) u128 128),Z1131,Z1131⟩,Z2078,Z2850⟩,⟨⟨(R Z379 u16 16),(R (R Z5509 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z7052 u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u43 Z2246 43),(R Z3077 u64 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5830 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1627 30),(R Z7447 u92 92),(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2483,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z972 84),Z6326,(R u84 Z972 84),(R u84 Z972 84)⟩,Z1986,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z256 14),(R (R Z4974 u23 23) u87 87),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z6686 u64 64) u128 128),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,Z2095,Z2889⟩,⟨⟨Z396,(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126),Z396,Z396⟩,⟨(R Z1409 u92 92),(R (R Z7226 u64 64) u128 128),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u107 Z2278 107),Z3211⟩,⟨⟨Z609,Z5976,Z609,Z609⟩,⟨Z1774,(R (R Z7611 u64 64) u128 128),Z1774,Z1774⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z6428,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,Z2028,Z2772⟩,⟨⟨Z296,(R (R Z5040 u62 62) u126 126),Z296,Z296⟩,⟨(R Z1278 u17 17),(R (R Z6868 u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2178,Z2976⟩,⟨⟨(R u14 Z466 14),(R (R Z5615 u62 62) u126 126),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1505 93),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u109 Z2322 109),Z3324⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z6054,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1827 107),(R (R Z7681 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2554 113),Z3601⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4823 u23 23) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1103 30),Z6482,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2055,Z2818⟩,⟨⟨(R Z347 u87 87),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1318 30),Z6967,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2228 107),(R u107 Z3028 107)⟩,⟨⟨(R Z511 u78 78),(R (R Z5707 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1578,(R (R Z7360 u16 16) u92 92),Z1578,Z1578⟩,(R u45 (R u43 Z2393 43) 45),Z3405⟩,⟨⟨Z810,Z6110,Z810,Z810⟩,⟨Z1876,Z7819,Z1876,Z1876⟩,(R u113 Z2613 113),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z6226,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1959,Z2671⟩,⟨⟨(R u1 Z195 1),Z4885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z6648,Z1140,Z1140⟩,Z2083,Z2859⟩,⟨⟨Z383,(R (R Z5518 u23 23) u87 87),Z383,Z383⟩,⟨Z1365,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1365,Z1365⟩,(R u43 Z2250 43),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z573,(R (R Z5848 u62 62) u126 126),Z573,Z573⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z7473 u64 64) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u49 Z2490 49),Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R (R Z6346 u64 64) u128 128),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1991,(R u113 Z2720 113)⟩,⟨⟨Z263,(R (R Z4978 u23 23) u87 87),Z263,Z263⟩,⟨(R u84 Z1240 84),Z6696,(R u84 Z1240 84),(R u84 Z1240 84)⟩,Z2099,(R u49 Z2898 49)⟩,⟨⟨Z402,(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),Z402,Z402⟩,⟨Z1416,(R Z7249 u92 92),Z1416,Z1416⟩,(R u45 Z2307 45),(R Z3236 u64 64)⟩,⟨⟨(R Z615 u92 92),Z6008,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1779 u97 97),(R (R Z7626 u64 64) u128 128),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u49 Z2525 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z6446 u64 64) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2038,(R Z2781 u126 126)⟩,⟨⟨Z300,(R (R Z5052 u62 62) u126 126),Z300,Z300⟩,⟨Z1284,Z6905,Z1284,Z1284⟩,Z2203,Z2988⟩,⟨⟨(R u14 Z478 14),(R (R Z5641 u62 62) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1510 93),(R (R Z7333 u16 16) u92 92),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u109 Z2326 109),Z3339⟩,⟨⟨(R Z747 u16 16),Z6074,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1840,(R (R Z7686 u64 64) u128 128),Z1840,Z1840⟩,(R u113 Z2558 113),Z3615⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4828,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1109 30),(R (R Z6490 u64 64) u128 128),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2059,Z2830⟩,⟨⟨(R Z351 u87 87),(R (R Z5275 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1324 30),Z6980,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2233 107),(R u107 Z3037 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z5786 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1599 93),(R Z7389 u16 16),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3434⟩,⟨⟨Z820,Z6144,Z820,Z820⟩,⟨Z1884,(R (R Z7831 u64 64) u128 128),Z1884,Z1884⟩,Z2626,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z6266 u16 16),Z926,Z926⟩,Z1973,Z2675⟩,⟨⟨(R u65 Z226 65),(R (R Z4901 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),Z6662,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2087,Z2867⟩,⟨⟨Z388,(R (R Z5527 u23 23) u87 87),Z388,Z388⟩,⟨Z1385,(R (R Z7171 u64 64) u128 128),Z1385,Z1385⟩,(R u107 Z2270 107),Z3105⟩,⟨⟨(R Z588 u16 16),(R (R Z5862 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u49 Z2496 49),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z6376,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1999,Z2734⟩,⟨⟨Z277,(R (R Z5000 u62 62) u126 126),Z277,Z277⟩,⟨(R u84 Z1244 84),(R (R Z6710 u64 64) u128 128),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u45 (R u43 Z2115 43) 45),(R u113 Z2937 113)⟩,⟨⟨(R u1 Z420 1),(R (R Z5581 u23 23) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1423,(R (R Z7277 u64 64) u128 128),Z1423,Z1423⟩,(R u45 Z2312 45),(R Z3258 u128 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6024,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u43 Z1789 43),Z7669,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2530 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4737 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),(R Z6456 u92 92),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2046,(R Z2785 u126 126)⟩,⟨⟨(R Z323 u23 23),(R (R Z5223 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1304 u81 81),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u43 Z2213 43),(R Z2995 u126 126)⟩,⟨⟨Z499,(R (R Z5650 u62 62) u126 126),Z499,Z499⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z7338 u16 16),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u45 (R u14 Z2333 14) 45),Z3359⟩,⟨⟨Z758,Z6086,Z758,Z758⟩,⟨Z1853,(R (R Z7729 u64 64) u128 128),Z1853,Z1853⟩,(R u49 Z2587 49),Z3632⟩⟩,⟨⟨⟨Z176,Z4846,Z176,Z176⟩,⟨(R u30 Z1113 30),(R Z6540 u92 92),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2064,(R Z2838 u87 87)⟩,⟨⟨Z356,(R (R Z5301 u62 62) u126 126),Z356,Z356⟩,⟨Z1342,Z7018,Z1342,Z1342⟩,(R u107 Z2237 107),(R u107 Z3045 107)⟩,⟨⟨(R u43 Z532 43),Z5797,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1605,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1605,Z1605⟩,(R Z2456 u64 64),Z3452⟩,⟨⟨(R Z824 u78 78),Z6156,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1888,Z7837,Z1888,Z1888⟩,Z2645,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R Z6286 u16 16),(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,Z1981,(R u49 Z2692 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z4935 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,Z6676,Z1217,Z1217⟩,Z2091,Z2878⟩,⟨⟨Z392,(R (R Z5531 u23 23) u87 87),Z392,Z392⟩,⟨Z1403,(R Z7192 u92 92),Z1403,Z1403⟩,(R u107 Z2274 107),(R u109 Z3145 109)⟩,⟨⟨Z593,(R (R Z5872 u62 62) u126 126),Z593,Z593⟩,⟨(R Z1754 u33 33),(R (R Z7563 u64 64) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2508 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z6392,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,Z2020,Z2757⟩,⟨⟨Z289,Z5025,Z289,Z289⟩,⟨(R Z1251 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2155,Z2960⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u20 20),(R (R Z7289 u64 64) u128 128),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2316 109),Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6036,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1807 u33 33),Z7675,(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2550 113),Z3578⟩⟩,⟨⟨⟨Z139,(R (R Z4811 u62 62) u126 126),Z139,Z139⟩,⟨(R u30 Z1097 30),Z6472,(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z2050,Z2795⟩,⟨⟨Z333,(R (R Z5228 u23 23) u87 87),Z333,Z333⟩,⟨(R u30 Z1312 30),(R (R Z6945 u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2224 43),Z2999⟩,⟨⟨(R Z506 u78 78),(R (R Z5685 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 (R u14 Z1533 14) 30),(R (R Z7343 u16 16) u92 92),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,(R u109 Z2356 109),Z3395⟩,⟨⟨Z775,Z6096,Z775,Z775⟩,⟨Z1862,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1862,Z1862⟩,(R u113 Z2603 113),Z3642⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4869,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1124,(R Z6560 u92 92),Z1124,Z1124⟩,Z2068,Z2843⟩,⟨⟨Z369,(R (R Z5312 u62 62) u126 126),Z369,Z369⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z7030 u64 64) u128 128),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u107 Z2241 107),Z3067⟩,⟨⟨(R u107 Z548 107),(R (R Z5812 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1614 93),(R (R Z7422 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R (R Z2460 u16 16) u64 64),Z3462⟩,⟨⟨Z828,(R Z6170 u16 16),Z828,Z828⟩,⟨(R u109 Z1924 109),(R (R Z7845 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2659,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z6214,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1943,(R u84 Z2667 84)⟩,⟨⟨(R u84 Z187 84),Z4879,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1133,Z6634,Z1133,Z1133⟩,Z2079,Z2852⟩,⟨⟨Z380,(R (R Z5511 u23 23) u87 87),Z380,Z380⟩,⟨Z1360,Z7102,Z1360,Z1360⟩,(R u43 Z2247 43),(R Z3078 u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5833 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1636 30),(R Z7451 u92 92),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R Z2484 u128 128),Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z6328,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z1988,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z258 14),(R (R Z4975 u23 23) u87 87),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1227 u20 20),Z6690,(R Z1227 u20 20),(R Z1227 u20 20)⟩,Z2096,(R Z2890 u128 128)⟩,⟨⟨Z397,(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),Z397,Z397⟩,⟨(R Z1410 u92 92),Z7234,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2299 45),(R Z3232 u64 64)⟩,⟨⟨(R Z612 u92 92),Z5980,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1775,(R (R Z7617 u64 64) u128 128),Z1775,Z1775⟩,Z2522,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z6432,Z1042,Z1042⟩,Z2029,Z2773⟩,⟨⟨(R Z297 u78 78),(R (R Z5045 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1279 u17 17) u29 29),Z6870,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,Z2195,Z2982⟩,⟨⟨(R u14 Z471 14),(R (R Z5623 u62 62) u126 126),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1506 93),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u109 Z2323 109),Z3325⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6056,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u107 Z1828 107),Z7682,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2555 113),Z3602⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1104 30),Z6484,(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2056,Z2819⟩,⟨⟨Z348,(R (R Z5234 u23 23) u87 87),Z348,Z348⟩,⟨(R u30 Z1319 30),(R (R Z6970 u64 64) u128 128),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2229 107),(R u107 Z3031 107)⟩,⟨⟨Z512,(R (R Z5777 u62 62) u126 126),Z512,Z512⟩,⟨Z1579,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1579,Z1579⟩,(R u45 (R u43 Z2394 43) 45),Z3410⟩,⟨⟨Z811,Z6122,Z811,Z811⟩,⟨Z1879,(R (R Z7822 u64 64) u128 128),Z1879,Z1879⟩,(R u113 Z2614 113),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),(R (R Z6230 u64 64) u128 128),(R u84 Z922 84),(R u84 Z922 84)⟩,Z1962,(R u84 Z2672 84)⟩,⟨⟨(R u1 Z206 1),(R (R Z4892 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1142 u94 94),(R (R Z6650 u64 64) u128 128),(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2084,(R Z2864 u64 64)⟩,⟨⟨Z384,(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126),Z384,Z384⟩,⟨Z1367,(R (R Z7162 u64 64) u128 128),Z1367,Z1367⟩,(R u43 Z2251 43),(R Z3102 u92 92)⟩,⟨⟨Z579,(R (R Z5852 u62 62) u126 126),Z579,Z579⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z7475,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,(R u49 Z2491 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1021 84),(R (R Z6348 u64 64) u128 128),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1993,(R u113 Z2725 113)⟩,⟨⟨(R u14 Z265 14),Z4981,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1241,(R (R Z6698 u64 64) u128 128),Z1241,Z1241⟩,Z2100,(R u49 Z2902 49)⟩,⟨⟨Z404,(R (R Z5578 u23 23) u87 87),Z404,Z404⟩,⟨Z1417,(R Z7255 u92 92),Z1417,Z1417⟩,(R u45 Z2309 45),Z3237⟩,⟨⟨(R Z616 u92 92),Z6012,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1780 u97 97),(R (R Z7629 u64 64) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u49 Z2526 49),Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1067 u17 17) u29 29),(R (R Z6448 u64 64) u128 128),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,Z2041,(R Z2782 u126 126)⟩,⟨⟨Z302,(R (R Z5054 u62 62) u126 126),Z302,Z302⟩,⟨(R u93 Z1286 93),Z6913,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2204,Z2992⟩,⟨⟨Z488,Z5644,Z488,Z488⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z7335 u16 16),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u109 Z2327 109),Z3351⟩,⟨⟨(R Z748 u16 16),Z6076,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,(R (R Z7687 u64 64) u128 128),Z1841,Z1841⟩,Z2575,Z3616⟩⟩,⟨⟨⟨Z172,Z4834,Z172,Z172⟩,⟨(R u30 Z1110 30),(R (R Z6492 u64 64) u128 128),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2060,(R Z2835 u87 87)⟩,⟨⟨(R Z352 u87 87),(R (R Z5283 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1325 30),(R (R Z6981 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2234 107),(R u107 Z3041 107)⟩,⟨⟨(R u43 Z525 43),Z5789,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1601 93),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u109 (R u107 Z2420 107) 109),Z3437⟩,⟨⟨Z821,Z6148,Z821,Z821⟩,⟨Z1885,Z7833,Z1885,Z1885⟩,Z2628,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3771,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),(R Z6268 u16 16),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1975,Z2681⟩,⟨⟨(R u65 Z227 65),(R (R Z4903 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u94 94),Z6664,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2088,Z2869⟩,⟨⟨Z389,(R (R Z5528 u23 23) u87 87),Z389,Z389⟩,⟨Z1386,(R (R Z7178 u16 16) u92 92),Z1386,Z1386⟩,(R u107 Z2271 107),(R u45 Z3117 45)⟩,⟨⟨(R Z590 u16 16),(R (R Z5866 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z7500 u64 64) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),Z6380,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2006,Z2738⟩,⟨⟨Z283,Z5015,Z283,Z283⟩,⟨(R u84 Z1245 84),(R Z6721 u92 92),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u109 (R u107 Z2129 107) 109),Z2942⟩,⟨⟨Z429,(R (R (R (R Z5582 u23 23) u62 62) u87 87) u126 126),Z429,Z429⟩,⟨Z1425,Z7279,Z1425,Z1425⟩,(R u109 Z2313 109),(R Z3260 u128 128)⟩,⟨⟨(R u45 Z631 45),Z6030,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1792 43),(R (R Z7672 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2531 49),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4749 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6464,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2047,(R Z2786 u126 126)⟩,⟨⟨Z328,(R (R Z5225 u23 23) u87 87),Z328,Z328⟩,⟨Z1307,Z6933,Z1307,Z1307⟩,(R u43 Z2214 43),Z2996⟩,⟨⟨Z500,(R (R Z5652 u62 62) u126 126),Z500,Z500⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z7339 u16 16),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u45 Z2334 45),Z3385⟩,⟨⟨Z772,Z6088,Z772,Z772⟩,⟨Z1856,(R (R Z7732 u64 64) u128 128),Z1856,Z1856⟩,(R u49 Z2588 49),Z3633⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4847 u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1114,(R Z6545 u92 92),Z1114,Z1114⟩,Z2065,(R Z2839 u87 87)⟩,⟨⟨Z359,(R (R Z5305 u62 62) u126 126),Z359,Z359⟩,⟨Z1343,(R (R Z7021 u64 64) u128 128),Z1343,Z1343⟩,(R u107 Z2238 107),Z3047⟩,⟨⟨(R u107 Z542 107),Z5798,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,Z7411,Z1608,Z1608⟩,(R Z2457 u16 16),Z3454⟩,⟨⟨(R Z825 u78 78),Z6160,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,(R (R Z7839 u64 64) u128 128),Z1889,Z1889⟩,(R Z2650 u20 20),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1982,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4966 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1221,Z6680,Z1221,Z1221⟩,Z2092,Z2879⟩,⟨⟨Z393,(R (R Z5548 u23 23) u87 87),Z393,Z393⟩,⟨Z1404,Z7200,Z1404,Z1404⟩,(R u107 Z2275 107),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z602,Z5956,Z602,Z602⟩,⟨(R Z1755 u33 33),Z7574,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2511 113),Z3517⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z6412 u92 92),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,Z2021,Z2763⟩,⟨⟨Z292,(R (R Z5027 u62 62) u126 126),Z292,Z292⟩,⟨Z1254,(R (R Z6817 u64 64) u128 128),Z1254,Z1254⟩,Z2175,Z2962⟩,⟨⟨Z455,Z5593,Z455,Z455⟩,⟨(R Z1439 u20 20),(R (R Z7291 u64 64) u128 128),(R Z1439 u20 20),(R Z1439 u20 20)⟩,(R u109 Z2317 109),Z3317⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6044,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1815 107),(R (R Z7677 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2551 113),Z3581⟩⟩,⟨⟨⟨Z141,(R (R Z4813 u23 23) u87 87),Z141,Z141⟩,⟨Z1098,Z6474,Z1098,Z1098⟩,Z2052,(R Z2810 u23 23)⟩,⟨⟨Z335,(R (R Z5230 u23 23) u87 87),Z335,Z335⟩,⟨(R u30 Z1313 30),(R (R Z6958 u64 64) u128 128),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2225 43),(R u43 Z3005 43)⟩,⟨⟨(R Z507 u78 78),(R (R Z5696 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u14 Z1536 14) 30),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u109 Z2357 109),Z3399⟩,⟨⟨Z776,(R (R Z6098 u64 64) u128 128),Z776,Z776⟩,⟨Z1863,(R (R (R Z7767 u64 64) u92 92) u128 128),Z1863,Z1863⟩,(R u113 Z2604 113),Z3651⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4872,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1125,(R Z6562 u92 92),Z1125,Z1125⟩,Z2069,Z2844⟩,⟨⟨Z372,(R (R Z5421 u23 23) u87 87),Z372,Z372⟩,⟨(R (R Z1356 u92 92) u94 94),Z7032,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u43 Z2243 43),(R Z3073 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5816 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1623 u87 87),Z7430,(R Z1623 u87 87),(R Z1623 u87 87)⟩,Z2476,Z3463⟩,⟨⟨(R Z829 u78 78),Z6184,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1925 109),(R (R Z7847 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u84 Z2661 84),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19329 ok19329)
