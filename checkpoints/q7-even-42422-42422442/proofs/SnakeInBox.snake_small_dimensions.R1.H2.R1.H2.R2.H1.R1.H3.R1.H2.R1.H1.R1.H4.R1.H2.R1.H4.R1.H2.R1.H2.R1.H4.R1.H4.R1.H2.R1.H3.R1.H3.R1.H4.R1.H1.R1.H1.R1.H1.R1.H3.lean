import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s10935 : Store4 := (node (node (node (node (node (lf 155655) (lf 11658900734476825231388) (lf 13826023502) (lf 155655)) (node (lf 9346855575561) (lf 696403) (lf 927828392173748254) (lf 9346855575561)) (node (lf 417827) (lf 16040902862) (lf 917580) (lf 417827)) (node (lf 846773498580074636) (lf 3359035) (lf 792723701618835492) (lf 846773498580074636))) (node (node (lf 10000375941) (lf 565315) (lf 109960827043856) (lf 10000375941)) (node (lf 29139004497941) (lf 1007643) (lf 109962706092076) (lf 29139004497941)) (node (lf 88859811084653856798556166) (lf 112434676543674628493180980) (lf 130849266360400) (lf 88859811084653856798556166)) (node (lf 62125695688745) (lf 3359055) (lf 1071953475720052784) (lf 62125695688745))) (node (node (lf 79791760605864921497911300) (lf 57729259970569) (lf 113259898847256) (lf 79791760605864921497911300)) (node (lf 10671562903) (lf 7315693637) (lf 1032238) (lf 10671562903)) (node (lf 837764100167843978) (lf 3187075) (lf 882780299124572168) (lf 837764100167843978)) (node (lf 64324987412501) (lf 3162467) (lf 1071961172301447230) (lf 64324987412501))) (node (node (lf 95117487743115) (lf 1695823) (lf 917532) (lf 95117487743115)) (node (lf 33537050976269) (lf 68727060930605) (lf 12214730806) (lf 33537050976269)) (node (lf 33538393350157) (lf 3522845) (lf 8781442889593360089100) (lf 33538393350157)) (node (lf 105015642841255) (lf 3391869) (lf 105015642841255) (lf 105015642841255)))) (node (node (node (lf 1204357) (lf 103916332548268) (lf 8322416675) (lf 1204357)) (node (lf 5436219409) (lf 974937) (lf 5100650536) (lf 5436219409)) (node (lf 1466531) (lf 62129856913489) (lf 13825343566) (lf 1466531)) (node (lf 61026184060971) (lf 3350935) (lf 1071946878650286116) (lf 61026184060971))) (node (node (lf 13221666949) (lf 46734412161093) (lf 9664692240) (lf 13221666949)) (node (lf 83418980840616371454885892) (lf 778271) (lf 11543642156) (lf 83418980840616371454885892)) (node (lf 1035927981061849222) (lf 8389615675) (lf 666607517010395144) (lf 1035927981061849222)) (node (lf 1450156) (lf 3211601) (lf 97863783481394) (lf 1450156))) (node (node (lf 1006739467) (lf 13490503876) (lf 10201579544) (lf 1006739467)) (node (lf 1253401) (lf 7047274535) (lf 100067638165556) (lf 1253401)) (node (lf 33538393350187) (lf 3211529) (lf 74774575972360) (lf 33538393350187)) (node (lf 12148170901) (lf 3342703) (lf 130849266532432) (lf 12148170901))) (node (node (lf 94567463469188) (lf 100949364644900102929465358) (lf 94568603549726) (lf 94567463469188)) (node (lf 86441664369572064459407374) (lf 110016382146554406048989228) (lf 113262180548666) (lf 86441664369572064459407374)) (node (lf 59927477723173) (lf 3162407) (lf 846754802519474190) (lf 59927477723173)) (node (lf 1531963) (lf 3539325) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1089541) (lf 69823216705567) (lf 9663905808) (lf 1089541)) (node (lf 97316510998665) (lf 974871) (lf 688168) (lf 97316510998665)) (node (lf 125906229502117) (lf 62129722695729) (lf 1015892) (lf 125906229502117)) (node (lf 25841409253391) (lf 3227973) (lf 91266445082662) (lf 25841409253391))) (node (node (lf 2617368583) (lf 109964384813188) (lf 10200875032) (lf 2617368583)) (node (lf 83572884127876) (lf 1990885) (lf 12080021550) (lf 83572884127876)) (node (lf 57727649128487) (lf 1711436586065756268) (lf 747672310303211528) (lf 57727649128487)) (node (lf 92487031301390908245950482) (lf 3473749) (lf 103361341423676) (lf 92487031301390908245950482))) (node (node (lf 11476770955) (lf 5302231115) (lf 376860) (lf 11476770955)) (node (lf 3959660571) (lf 15503777959) (lf 12080513076) (lf 3959660571)) (node (lf 24741897609229) (lf 3260685) (lf 6936714439023520940044) (lf 24741897609229)) (node (lf 12148056213) (lf 3482023) (lf 7785513064) (lf 12148056213))) (node (node (lf 43433863667727) (lf 130855776862350) (lf 102265185058846) (lf 43433863667727)) (node (lf 104464276177038) (lf 69826572574767) (lf 13422395464) (lf 104464276177038)) (node (lf 97318390292621) (lf 3309867) (lf 81371109064724) (lf 97318390292621)) (node (lf 94905178124558541550600218) (lf 3441023) (lf 94905178124558541550600218) (lf 94905178124558541550600218)))) (node (node (node (lf 4630618117) (lf 69823216607263) (lf 9664053264) (lf 4630618117)) (node (lf 96766755176584) (lf 5973385289) (lf 113257214492712) (lf 96766755176584)) (node (lf 1026919682631049378) (lf 13577312605488242360368) (lf 1032316) (lf 1026919682631049378)) (node (lf 61026049777679) (lf 3391821) (lf 846770195682263082) (lf 61026049777679))) (node (node (lf 11208417415) (lf 5302198343) (lf 100065759117336) (lf 11208417415)) (node (lf 2080579607) (lf 1876069) (lf 13825065006) (lf 2080579607)) (node (lf 90068884532267570048622626) (lf 14093884496544902529118) (lf 846751502105542664) (lf 90068884532267570048622626)) (node (lf 8929043885775664726162) (lf 3391835) (lf 1071960072790048828) (lf 8929043885775664726162))) (node (node (lf 42333143965709) (lf 59928551661581) (lf 13422362652) (lf 42333143965709)) (node (lf 33537051025421) (lf 7315742763) (lf 109963377180726) (lf 33537051025421)) (node (lf 59926403964941) (lf 3227925) (lf 765688909715030028) (lf 59926403964941)) (node (lf 12819292339) (lf 3449251) (lf 12819292339) (lf 12819292339))) (node (node (lf 87420906365063) (lf 62127843418185) (lf 10603888670) (lf 87420906365063)) (node (lf 1946361873) (lf 131407344877774) (lf 13422788680) (lf 1946361873)) (node (lf 97318390243469) (lf 3162419) (lf 747687703466000420) (lf 97318390243469)) (node (lf 68723570860085) (lf 1335342) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 155659) (lf 103916399665325) (lf 1597552) (lf 155659)) (node (lf 1140973581) (lf 64327135043605) (lf 11543085096) (lf 1140973581)) (node (lf 1351843) (lf 62129856946281) (lf 1015884) (lf 1351843)) (node (lf 26941189349415) (lf 3391803) (lf 846766897147379748) (lf 26941189349415))) (node (node (lf 11074117765) (lf 1614019) (lf 9664299024) (lf 11074117765)) (node (lf 46731190542357) (lf 12765696389844098957338) (lf 11543347244) (lf 46731190542357)) (node (lf 100066766635142) (lf 8523800691) (lf 130849266565203) (lf 100066766635142)) (node (lf 62125695688721) (lf 3408207) (lf 96764271853616) (lf 62125695688721))) (node (node (lf 110510650499205) (lf 57729796874249) (lf 10201235480) (lf 110510650499205)) (node (lf 10671546515) (lf 7852564549) (lf 113255335444526) (lf 10671546515)) (node (lf 1053944578930204834) (lf 3252619) (lf 74773770665992) (lf 1053944578930204834)) (node (lf 33538661720085) (lf 3309923) (lf 107759387934788) (lf 33538661720085))) (node (node (lf 95117487743109) (lf 61028331806735) (lf 1015836) (lf 95117487743109)) (node (lf 10478020865789331144716) (lf 62129722466349) (lf 12214829110) (lf 10478020865789331144716)) (node (lf 59927477755949) (lf 3359007) (lf 846753703007846412) (lf 59927477755949)) (node (lf 1499317) (lf 3416479) (lf 1499317) (lf 1499317)))) (node (node (node (lf 1138823) (lf 1564735) (lf 8322416707) (lf 1138823)) (node (lf 79724190736521) (lf 680007) (lf 13422362664) (lf 79724190736521)) (node (lf 1351717) (lf 62129856913457) (lf 13825441870) (lf 1351717)) (node (lf 34637904994343) (lf 3547567) (lf 90167738990628) (lf 34637904994343))) (node (node (lf 13221798021) (lf 97926681079912863791333380) (lf 9664708624) (lf 13221798021)) (node (lf 99516071190675) (lf 106994141370981130044981282) (lf 11543740460) (lf 99516071190675)) (node (lf 1035927981061849222) (lf 8523833403) (lf 7010501413119470108680) (lf 1035927981061849222)) (node (lf 1450128) (lf 3375445) (lf 855787290541670460) (lf 1450128))) (node (node (lf 2885787659) (lf 110514207752328) (lf 10603446300) (lf 2885787659)) (node (lf 10268876937) (lf 7449927719) (lf 109963242962996) (lf 10268876937)) (node (lf 26941055131661) (lf 3293449) (lf 74774576201736) (lf 26941055131661)) (node (lf 99517816152213) (lf 3375473) (lf 130849266565200) (lf 99517816152213))) (node (node (lf 94567664820356) (lf 15973605574) (lf 10603577374) (lf 94567664820356)) (node (lf 10671538318) (lf 110016824868412175078228012) (lf 12483166266) (lf 10671538318)) (node (lf 59926403915789) (lf 3309863) (lf 846758101054357524) (lf 59926403915789)) (node (lf 34638710399019) (lf 3359103) (lf 34638710399019) (lf 34638710399019)))) (node (node (node (lf 872488965) (lf 34638307647519) (lf 86871082516496) (lf 872488965)) (node (lf 79724123619464) (lf 103367511432038938879508502) (lf 917544) (lf 79724123619464)) (node (lf 125905692565637) (lf 62129722499121) (lf 1032276) (lf 125905692565637)) (node (lf 34637770743823) (lf 3293509) (lf 91267250618406) (lf 34637770743823))) (node (node (lf 9597689991) (lf 1026930679425286276) (lf 94568200896536) (lf 9597689991)) (node (lf 98966248267922) (lf 1925351) (lf 12214255662) (lf 98966248267922)) (node (lf 57727112241161) (lf 1711436586065756220) (lf 765686708812726280) (lf 57727112241161)) (node (lf 92487031319405306755432466) (lf 3490133) (lf 1071960072789819452) (lf 92487031319405306755432466))) (node (node (lf 11476787339) (lf 7181295691) (lf 12080021532) (lf 11476787339)) (node (lf 3959676955) (lf 62129453998121) (lf 12080611380) (lf 3959676955)) (node (lf 59926403964965) (lf 3162383) (lf 738667311950757900) (lf 59926403964965)) (node (lf 1499191) (lf 3506545) (lf 1499191) (lf 1499191))) (node (node (lf 81604190059559036492267526) (lf 44535523156041) (lf 109961766567966) (lf 81604190059559036492267526)) (node (lf 2080612377) (lf 62129856700463) (lf 113263120072776) (lf 2080612377)) (node (lf 103915460059301) (lf 3326251) (lf 1071938082557493268) (lf 103915460059301)) (node (lf 103366643826858) (lf 3473791) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 9463472261) (lf 105015911309471) (lf 98965710602256) (lf 9463472261)) (node (lf 3422724115) (lf 5973385241) (lf 8322416680) (lf 3422724115)) (node (lf 1026915284114751620) (lf 7852679219) (lf 113257214541902) (lf 1026915284114751620)) (node (lf 91277957943850287122137102) (lf 3440973) (lf 846773494217146416) (lf 91277957943850287122137102))) (node (node (lf 13356032135) (lf 6912860231) (lf 102264782405656) (lf 13356032135)) (node (lf 3691192343) (lf 7047258181) (lf 688174) (lf 3691192343)) (node (lf 90068884478223274941366282) (lf 14093884496544902398014) (lf 846751503984590856) (lf 90068884478223274941366282)) (node (lf 8929061900174174208146) (lf 3490139) (lf 882809985938522174) (lf 8929061900174174208146))) (node (node (lf 80999653353768227677749252) (lf 12249124497688531386436) (lf 622620) (lf 80999653353768227677749252)) (node (lf 1946329101) (lf 7449960491) (lf 12214435894) (lf 1946329101)) (node (lf 33538393350181) (lf 3391773) (lf 6936768482219049484300) (lf 33538393350181)) (node (lf 12282388647) (lf 3187075) (lf 12282388647) (lf 12282388647))) (node (node (lf 113810124972175) (lf 62127843418129) (lf 10604118046) (lf 113810124972175)) (node (lf 303139) (lf 16040935654) (lf 13422805064) (lf 303139)) (node (lf 103915460010125) (lf 3227955) (lf 6936741473815424745508) (lf 103915460010125)) (node (lf 68723570860061) (lf 13087146030) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1106053) (lf 12685099188) (lf 1597564) (lf 1106053)) (node (lf 44531361898509) (lf 12544182333624451366932) (lf 94563100622888) (lf 44531361898509)) (node (lf 1368227) (lf 62129856946257) (lf 1032268) (lf 1368227)) (node (lf 34637904994347) (lf 3244349) (lf 855774096133701668) (lf 34637904994347))) (node (node (lf 13221601413) (lf 1630403) (lf 9664364560) (lf 13221601413)) (node (lf 46732801155093) (lf 778319) (lf 113261241024556) (lf 46732801155093)) (node (lf 126456052375714) (lf 8523800631) (lf 630578719991365640) (lf 126456052375714)) (node (lf 62125695639569) (lf 3457359) (lf 1071953475720249392) (lf 62125695639569))) (node (node (lf 110511187435657) (lf 99135754527527676485877828) (lf 10201464856) (lf 110511187435657)) (node (lf 10671546503) (lf 15369543845) (lf 7516880942) (lf 10671546503)) (node (lf 1053936882281627786) (lf 3285391) (lf 74774039101448) (lf 1053936882281627786)) (node (lf 64325524299797) (lf 3178861) (lf 1071964470836330564) (lf 64325524299797))) (node (node (lf 79174300680324) (lf 100949364644900102929465414) (lf 1032220) (lf 79174300680324)) (node (lf 1302559) (lf 68726792233005) (lf 12214845494) (lf 1302559)) (node (lf 59926672416781) (lf 3490079) (lf 1071933684510752780) (lf 59926672416781)) (node (lf 1499289) (lf 3441021) (lf 1499289) (lf 1499289)))) (node (node (node (lf 1204359) (lf 69823216705591) (lf 13087244400) (lf 1204359)) (node (lf 97316511015053) (lf 974931) (lf 622632) (lf 97316511015053)) (node (lf 88255274378863047984037892) (lf 62129856716849) (lf 13825458254) (lf 88255274378863047984037892)) (node (lf 26941189316623) (lf 3178821) (lf 846767996659007526) (lf 26941189316623))) (node (node (lf 1006706695) (lf 97926681115943859833552900) (lf 10200776728) (lf 1006706695)) (node (lf 99516071190661) (lf 1892581) (lf 11543756844) (lf 99516071190661)) (node (lf 22542605918217) (lf 68727732084797) (lf 738665111048454152) (lf 22542605918217)) (node (lf 11879678096) (lf 3391829) (lf 882808888305942588) (lf 11879678096))) (node (node (lf 2885804043) (lf 13490503816) (lf 327708) (lf 2885804043)) (node (lf 84122707067016) (lf 16040911047) (lf 12080218164) (lf 84122707067016)) (node (lf 59926672416811) (lf 3178765) (lf 6272631652368769122316) (lf 59926672416811)) (node (lf 12685058213) (lf 3408241) (lf 7785513040) (lf 12685058213))) (node (node (lf 1171471) (lf 13893157006) (lf 98966650126366) (lf 1171471)) (node (lf 12751986838) (lf 1957999) (lf 12483264570) (lf 12751986838)) (node (lf 59927477723149) (lf 3162411) (lf 81371108868116) (lf 59927477723149)) (node (lf 33539064487979) (lf 3383707) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 2483101701) (lf 69823216672815) (lf 9664004112) (lf 2483101701)) (node (lf 96766755192972) (lf 1630359) (lf 1015848) (lf 96766755192972)) (node (lf 125906229436549) (lf 62129454063665) (lf 1015920) (lf 125906229436549)) (node (lf 61026049810447) (lf 3408201) (lf 6936768498711723900970) (lf 61026049810447))) (node (node (lf 11208302727) (lf 125357547602052) (lf 10200924184) (lf 11208302727)) (node (lf 98966046916740) (lf 1892547) (lf 12482723886) (lf 98966046916740)) (node (lf 57727112224777) (lf 1711436586065690684) (lf 792708306576998408) (lf 57727112224777)) (node (lf 102816485367955) (lf 3490135) (lf 103361341620284) (lf 102816485367955))) (node (node (lf 93468018966667) (lf 42336231399437) (lf 12214255644) (lf 93468018966667)) (node (lf 1946378261) (lf 1925227) (lf 12080627764) (lf 1946378261)) (node (lf 33538124898317) (lf 3293455) (lf 6494019602851450667020) (lf 33538124898317)) (node (lf 11437512784544503578646) (lf 3178869) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 81605370723237347941498886) (lf 62127843434573) (lf 10603823134) (lf 81605370723237347941498886)) (node (lf 2080612369) (lf 69826438094895) (lf 13422461000) (lf 2080612369)) (node (lf 95119232770189) (lf 3457327) (lf 81371645968404) (lf 95119232770189)) (node (lf 1548349) (lf 3506559) (lf 1548349) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 12819316894) (lf 100065222246416) (lf 10000343173)) (node (lf 12013707411) (lf 1007691) (lf 810742496027377708) (lf 12013707411)) (node (lf 1026919682161262724) (lf 68727329300565) (lf 113258154065998) (lf 1026919682161262724)) (node (lf 1450033) (lf 3457357) (lf 96764003221552) (lf 1450033))) (node (node (lf 1122313) (lf 13893181639) (lf 109961363914776) (lf 1122313)) (node (lf 3691241495) (lf 7047258149) (lf 917550) (lf 3691241495)) (node (lf 90068884532266470469812234) (lf 14093884496544365527102) (lf 855758701360300040) (lf 90068884532266470469812234)) (node (lf 1482805) (lf 3318163) (lf 104460584615998) (lf 1482805))) (node (node (lf 81000833945388945089052676) (lf 12249124497688531386380) (lf 13825064988) (lf 81000833945388945089052676)) (node (lf 4093878293) (lf 16040943787) (lf 113261912113206) (lf 4093878293)) (node (lf 26941055082509) (lf 3473693) (lf 792710505600253964) (lf 26941055082509)) (node (lf 12819292327) (lf 3219847) (lf 12819292327) (lf 12819292327))) (node (node (lf 927820697673220230) (lf 62127843385361) (lf 10604216350) (lf 927820697673220230)) (node (lf 319523) (lf 131407344877774) (lf 13825065036) (lf 319523)) (node (lf 846773498580123788) (lf 3424567) (lf 765702103854563364) (lf 846773498580123788)) (node (lf 68723570810909) (lf 622627) (lf 68723570810909) (lf 68723570810909))))) (node (node (node (node (lf 1138821) (lf 12685099180) (lf 1597566) (lf 1138821)) (node (lf 3288473613) (lf 12544308436063486623764) (lf 376872) (lf 3288473613)) (node (lf 1400995) (lf 62129856946225) (lf 13825114190) (lf 1400995)) (node (lf 26941189349391) (lf 3277117) (lf 90166933454884) (lf 26941189349391))) (node (node (lf 11074183301) (lf 1613893) (lf 9664593936) (lf 11074183301)) (node (lf 46732801187861) (lf 1040479) (lf 11543412780) (lf 46732801187861)) (node (lf 126455045701766) (lf 8523849851) (lf 639585919246123016) (lf 126455045701766)) (node (lf 11216124826914795094032) (lf 3490127) (lf 1071953475720282160) (lf 11216124826914795094032))) (node (node (lf 900803497552822404) (lf 99135754527527676485861384) (lf 10201563160) (lf 900803497552822404)) (node (lf 12282224791) (lf 7449944167) (lf 8456405038) (lf 12282224791)) (node (lf 1417261) (lf 3514795) (lf 1071931485487497224) (lf 1417261)) (node (lf 12148170917) (lf 3244397) (lf 7248609360) (lf 12148170917))) (node (node (lf 94567664820362) (lf 100948774286038799349235726) (lf 10603528222) (lf 94567664820362)) (node (lf 4228112399) (lf 110016824881924623630630956) (lf 12482871354) (lf 4228112399)) (node (lf 33538124849165) (lf 3309861) (lf 8781442890692871716878) (lf 33538124849165)) (node (lf 1482905) (lf 3506557) (lf 1482905) (lf 1482905)))) (node (node (node (lf 7158066364012550996100) (lf 69823216705583) (lf 83572547584016) (lf 7158066364012550996100)) (node (lf 97316511015049) (lf 974919) (lf 13825065000) (lf 97316511015049)) (node (lf 99517413499013) (lf 62129722695761) (lf 917588) (lf 99517413499013)) (node (lf 61026184060943) (lf 3195205) (lf 855775195645329446) (lf 61026184060943))) (node (node (lf 2617319431) (lf 125357748953282) (lf 86871619387416) (lf 2617319431)) (node (lf 810731505810817156) (lf 1925349) (lf 94566322405420) (lf 810731505810817156)) (node (lf 57727112241189) (lf 68727329366077) (lf 7010510420318724866056) (lf 57727112241189)) (node (lf 63225878470707) (lf 3424597) (lf 103361072988220) (lf 63225878470707))) (node (node (lf 9597722763) (lf 13490487432) (lf 11543085084) (lf 9597722763)) (node (lf 2080612379) (lf 16040911015) (lf 113261777895476) (lf 2080612379)) (node (lf 33538124898341) (lf 3244301) (lf 6493992581253686394892) (lf 33538124898341)) (node (lf 12685058197) (lf 3457393) (lf 130849266565224) (lf 12685058197))) (node (node (lf 43433863553039) (lf 15973605518) (lf 100066161770526) (lf 43433863553039)) (node (lf 12751986830) (lf 69826572574799) (lf 12483280954) (lf 12751986830)) (node (lf 97318390292645) (lf 3244331) (lf 1071938082557263892) (lf 97318390292645)) (node (lf 94905178124558541550665754) (lf 3408255) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 1409392645) (lf 69823216672799) (lf 94567664025616) (lf 1409392645)) (node (lf 96766755192968) (lf 1622166) (lf 1032232) (lf 96766755192968)) (node (lf 810742502000967812) (lf 13577312605488510795824) (lf 1032304) (lf 810742502000967812)) (node (lf 34637770711055) (lf 3375437) (lf 792727000153718826) (lf 34637770711055))) (node (node (lf 11208351879) (lf 1630279) (lf 98966247473176) (lf 11208351879)) (node (lf 98966248267908) (lf 1925315) (lf 622638) (lf 98966248267908)) (node (lf 90067113590792198824411146) (lf 1711436585663037500) (lf 801715505831755784) (lf 90067113590792198824411146)) (node (lf 6863008549520194945170) (lf 3359067) (lf 1071960072790016060) (lf 6863008549520194945170))) (node (node (lf 1155085) (lf 44535388872717) (lf 12482723868) (lf 1155085)) (node (lf 4093878299) (lf 7449976939) (lf 98964368687156) (lf 4093878299)) (node (lf 59927477723179) (lf 3178773) (lf 6936741460621285212172) (lf 59927477723179)) (node (lf 11437512784544503480342) (lf 3252619) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 87420906365067) (lf 62127843434569) (lf 113260301500446) (lf 87420906365067)) (node (lf 2080579601) (lf 110620845065368920025317422) (lf 13422690376) (lf 2080579601)) (node (lf 103915728511141) (lf 3178801) (lf 7010510435711887654948) (lf 103915728511141)) (node (lf 33539064504349) (lf 3539327) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 13221568645) (lf 12819284126) (lf 102264245534736) (lf 13221568645)) (node (lf 97866602414227) (lf 614427) (lf 100067101294636) (lf 97866602414227)) (node (lf 30239724216359) (lf 68727329169461) (lf 8456634452) (lf 30239724216359)) (node (lf 26941189333009) (lf 3490125) (lf 96764271657008) (lf 26941189333009))) (node (node (lf 40134926082057) (lf 57729796874309) (lf 10201169944) (lf 40134926082057)) (node (lf 10268893331) (lf 7852630117) (lf 1015854) (lf 10268893331)) (node (lf 102815948431499) (lf 14093884494345342271550) (lf 855758702970912776) (lf 102815948431499)) (node (lf 64325524299827) (lf 3514795) (lf 104460853051454) (lf 64325524299827))) (node (node (lf 81000834017453136196747268) (lf 12249124497688531337228) (lf 688156) (lf 81000834017453136196747268)) (node (lf 4093878285) (lf 68727060930637) (lf 12214501430) (lf 4093878285)) (node (lf 59926672416805) (lf 3490077) (lf 792710507479302156) (lf 59926672416805)) (node (lf 12282290327) (lf 3375485) (lf 12282290327) (lf 12282290327))) (node (node (lf 1187857) (lf 101553901283135817486237712) (lf 10604232734) (lf 1187857)) (node (lf 352291) (lf 16040935630) (lf 688204) (lf 352291)) (node (lf 846771849111306380) (lf 3522871) (lf 6936768495413189017636) (lf 846771849111306380)) (node (lf 68723570745373) (lf 1597516) (lf 68723570745373) (lf 68723570745373))))))
set_option maxRecDepth 524288 in
private def p10935 : Prog := (q (q (ReplayFast.packedGroup 6 0xfb41f183ab07be0ee41428335044e035c1518251094a091611e8248846b0bb417784a5046708f41354201894e128425584a9095a080419384a3045b0a6414082df045208b414283b3075e0efc1ec83e707360cd406f825e845b037406d833504be086e1f38209877e0e7a100c279094504f614081fd027906b60ed83e6827b0ccc053813c825704ac1224007882e06b40d28417095212ac251800705be01642af41f987160d820f6c32b054e0834192833a83d70a0414241e1808a026404b804f00d20094010824b052a03320edc3bf076507661f683a083a708540e941d787a20f3a0e9c11f03ad07361f981cb87a20dd20e0c1f9066506ee1f18382836f0c9c0bd41a787e6062e1e883a4830f0a9c10c818683130f641be418785e20cf20c2c38b06fd060e1f683ea82f70a9c1928217067505ce11e824c828b0f8c1f0413d87ca04a4143413b875e0ccc1ec83e48273091c095c3ad07c60e52094c3d9075d046e10d80c7818e03b208cc3e107c60fba08ac3bf06c9044e1f1835a821b0c9c199406b818203b2033c2dd05f5017e08282d100bd00ee082829705a200ea003c067000e01aa070c2db032a013409d40a981ea10b201dc03b024d026e1de8392810f04bc298405f807604a2025c2d1052d004609c81a68007000c02f85350a8a05940b185250a72073408a40038a92012c29c809b0022008c01580270a4a15042948003065e1512001c0e1021a017c29a820105060e141c38343068a0d641a880a90006021a088c37b07ae0dba04dc1190a52012c29c8549021a017c29a8545057e0cbc2a183110236102c2578409093610340e38111026214dc298831b013604f42a3812b06f20d041ea8113064104ae167810d020604ac0d8413d85ae0b1c17382ab078a0f6c1e0412b83a6049208dc5290a92043409585410506135a08cc5430a8a017c29a831103a204342684087810e016a089c283046a1502025c1cd0a92043402f85350256150416185430a8a0c4408a852504b212740b985330226012a08ac103004605ec08b404b85b203fc0258259022900de01b8126822b175c09d41138a66017c29a8183030e044c01b8526822714cc02f85350206060c0c48127059e151a086c549037a040c089811d004e14a401185250022002408a814702561504110811b021a07a402f82c30382071429b8539036e05cc0c285330a8a05140258259027605042ec4113822a051c08d810d020604f429981130a4a05ec29c81ed031614da089c115028e04f4299805f0a6a150c2a283110a92051408982b9055a06f409585410442046c08180190096096417483c5078e0d041a1836d072204ec11681830506049c294800d016904560de805f0a6a040c08b80230a8a045408c418b83d206f40f5853d03b206dc04e8549038a14a208dc0ff0a6606f409e8103028e046c08b413d8232062c2a4410d837a017c29a8103021a051c08b80230a8a04560b28524821b06f409585410442040c2a28549057e051408c818b0a66043408e80110046009c2928529009609642ec8141027904362a48119031614cc0a28545057e06f4095854100be14d408182b10a860c440dd852502f614e40df81c5065e14dc29485d5021a0f140c2834106da04520ddc04b04b2175c09e412b820600ac162811c823315242a281bd00be14d408185db0232045c2a082ad000a008c01385430a4a14a412c81c1090a14dc0ed812a828b15242a281bd02060b5416c85330316045c0038144831715140de805f0a6a040c0b981750a7214940df81c50a6e14a4013811d05620b1408685430a82076c0ec82590a6214f4098818b091104560a38114830b14cc29a8183030a078429e413986d20f6c1bb411b8046149402f853502ca151208ac13905b2151202fc05f0229002e08181bb02360ab4157800a837700140038127056605120bbc22300560b14119414187b60db2005c1270016051202fc05f0a820b142a281770a7205e4292816f0a6605040a1c2230469017e0bc852502de14cc025854505b203fc0bb8539028e0b0412c814300be14dc0f6813d06da0d041e282eb065e152202fc0190442072c02f852883670d3c1eb8390828705e429280190a8a0964160822102ee14e40b785330282012c16c80ff028e040c08e82b10a920cbc17583c5078e0d041a1836d072204f411681e903da0a0c29b81bb0a5105060258147002200ac01385410a520884160825900bf038402f834f06860e4411682830a91045608185db0a82050c00380110046009c2928529022a04640de81c7039a14dc2a485390202026c18d828301c202a41ab834106f206cc0f481ed028214ca08ac0270a52008c2928011000e088408182af057204542a2854904b20a0c116838d07220d041a1836d069e051429980ff05b2012c0ac813d00be07a407082090a71050e2ed85410206045c08d81bd03a2071c0e682af057214a429b85490a72151404d828302020c6c197832107aa0d041bc81b303d207b40a185328bb7040c01582c5023506ee04e81ba890b14c409884848bb30d341c6805f014e08b22ebc2e906da0f6c1e2436387da0d8a0c1c5310a6a060c29943a787c60eb21a3c347074d0c0611e826c85ff0c0415982fe87530e3c1ee83a88bab0b6417342f7858e0b6c17b45d386120c142da410d813a06e207dc0fb0219) (ReplayFast.packedGroup 6 0xc5a0a6c155029a146c17884c282ab0b0428f414d85ea0bbc262410387de0fcc0f0818b0205052e0228172817b0c9c19280bd042e05ec1f783f1028a062419881d5066903f6108821a814b05b4052842c8023063400880fc824b0a94092414982aa05340b0814b029105860a6859902c215620a6c16302ca05342ab418184a2089a00fc2ff0446007a0a7c1ed03f6053a066c1bb0209030606080cc81f70af409a80fa82eb0a7c150819f04b90036002800c82db029c0508442814b029422f4083802e039c06d808282b30604003410f821e001a07ec2c901f9055e11583a904fd01d6131817506d608d403a41498292158a0aac15502b215540ab855a82b305b40ac859482ab157c2cb81550b35088e15682af05f5088627c82290a2102c604e80b0804b065401241d38536074a0d9c2250441045e13a82a8806b00d40d940ef804e074408b405380a603ba041c083009200c402d8073045e0d32110c40708020adc15a82f907fe091c1108222848f09d420142238b96100c16f840484430bbc18d40f786520a9412880f6809b0bf4026421b86560bbc15541f78a1a0bcc26041ef848e0dca03ec2a504a2080409e404f809e0b0c03e419b85de057a09ec39704b903de1118266817702ec07b413983ba0bda014c029027900fe01f80a30271004e0098257033507260e4818483d707fc12d41d3814607aa0e4c3ab03b207220cfc21b0669066e15d82d88217042c2bc81330509042e0858135050905ae0cf815a82cf059c2e985af060616c20b3c5b30b6e0c3c2dc403b8072077c01d415f83b2060c0e9815d851e0a8a0a8c1ff057d053e08c8266820b0ca40fd80d103dd026e110809a809b05440a7816d02ae1532012c04d01c201d411a83708037009400d824a810309d4082404184ea07da016c02d002602040204047808e0b5a0adc11f033503f6018818d01f9011e0af804702b605742b1404782be157c0b3804682bf05a40b5815f0ab50b5e17382d70a9e05b402342d782c60b5a173c5810aa605842c142dd818203aa14ac07b04da0a5407542d9848208aa14cc4ef05de13aa0c2c29903090b5e0b28550858f0c9c19a42bf85c20cd2142c5430b0e04b42c841f785de0b5c0e940bf899e07dc27440ab817e02ac066425f817a03a20fcc35d03f20a141f4825e839309cc16e401f847a007c0b9413b814a04ea0d3c327065213ba092c251034d040e14581d2805700ac16c404b83a2009c08140398246049401c804a821302740e4810885530bcc15482bf062d0aa617980c4850717342b682830b85097e173833484330f2c1e6818304be0b9c15441a785020782082c2ef020a069c0624139853204e2095c299025506c610c82ea80a30c940d8402380a2008a135c29b058d04ee18f813b050d082613a8208844b0adc11282b504d50c1e2e3859d060e1722135c2fb04d50c6e17a83fa85fb042c0a88169029d0ace13d82b2846301041188366822303cc22441018222040217bc2cf02490bae10b84b28597098c17b4127806a049a107c035024506ce167812682eb00c40cc82cb01f900de167803680bb006411581b300b9019617a82aa8037006c045806480d30cac10740478ab615fc0b5859a804705d40118068803b00740234153819600220a8c15105d6155c0a9855085d7056417541518ac6160c0a88598829f053c0aa81670af9053e2ac814f0aa50bae0b5857a816b008405a4025804a0196027806485d30abc17e420984a20bbc12e820905450b0e002806484d309ec02c855c80fb013c03e41d5837e0752062c25104d1030e06280c2830f09e41288239030d08b613c822c8583147417984c684cf0ca416f83348447088c1f3425b85ca0cd20d6c25d05820a1a0c2c22903d502de0d6810c816706141fb401f803e0922004c0b7001202ca113c29904b5050e029800e818f0c9c063401f803e050a0e0c31f0381083e10782c283830ca40e0409b844e026c115412185be099c090825c841308241fa42e7853a097216ec23903a50b6e19282b885b30b140a142d783160fcc0824139845204e40f5411d854e02ec192811d07ea0a8a16ac265034e0a8a163c0a5063e0a1a006c00d015d0b0e17882aa84b708a40f5825b05830a141d8412b845204ac0f542bf868e0f4a061c0c3001d0ae619382a885670b7c18b409f8186027a0e9c25104c906c617882150209061e1778264826f0c9c0c34007800e113a090c1d9072d03de19281d2815303dc0544101820206c207ec0fd024103fe07f8136845708841154267854a099a143c281050d0aa6153833a81d30aa407442ab854e0cf2151c2a706710996152826484d30a941344223877e088a08ec3bf02390a5e1df835e85270f741c7428587a20e720f0c3e303c1097e1f1839884030fb4100425987da0e02123c389079108d61de835484630ef41a5422f87b60d4a113c3c30555088e1dd82a284030edc15141e187720a8a08ec3b505250416153833e81c303fc0704037820a00da081c103023906e6111822e822f040c08b4127820a049a092c1050249048e0828122827b088c1184003800614b2084c1090371002e0b7800a818f0c7c09e40078402129c25584a9095a0a9c1938235000e06a40f084330536028c079822708d20ce419e83250416031c24f40078952001c241422789460b7c14083eb07de)) (q (ReplayFast.packedGroup 6 0x26e0e6815480d703e421b406581f210f2000c0010a2a000423081f5000200240358517064e026c22280f9084e0a5409281e30a02142410184e1097a001c10a80a700c9026e0fa81e7001101ae00081f508c200240358001016901ae0ae80018136118c0fa800900d6026c22380a1000211f406885188143026c03580fa813701ac0fa809b085a1194050810108a502860ac809b83ea002400080a10136080c00382e1016e02f40f180b8817b0a5417f80c9018a1414066850c817311bc23f816d07be060c08640b78136080c00380a100d6078c07c841d01aa05b408583de8137028400080b703c607d404d80f6816f056c050c06b08920c9c050820303c6001c21c815107be060c0288434814301ac22481e3087610e40a7843e800301ac0fa800101420024229842d02021192000c1f50002118c232815f08b500060008203000e01ac012811102da0f7c0c18137015303cc21a400180d607d4000842d08c6115c05c832901a6119408c845b029a0f7c1b1818301d203f4155806d08ba0bb4137400180d602a4035811103ea01ac1038147040a06f40798447087e10ec0a683df06c609640c1800080d7079c10281f501420024229846508b60b7c05b844b023601aa05bc465017a0582050c00908c5026e0d382950142141427383fd09b613f427f80c705de0a6c05181af016e0c7404d40f7801211ec23f847d01ee11c2085c18300a21062064c0c903ed041623e821709c50406193813b08bd01ae22a806b07de05140a6845a80d70c9415c81b7041601ac22540d5821610aa068c2950a06142c177825104ea0314276832b01a20a2c14682d4818b080c06a80c481a303441958112804b03cc2234001836e0c9c067821101fa041415c82ab03e20a4419180e9004a0384000810082c3079422a415f829a0f7c0c181b703c611520aec1e708890436028846a81ef11d40a781e308dd033613a85ca818b073c06240a1834e0a5416f833507be033405084ee819b0a5406880cd0a1a144c14080f6819b0a9c066810c82b7078c07c842b0846107c0a7841c82b307d422d8465029a0f7c0c181e308aa01442284125864e078c27082950a12140427580d103da0fbc092810c829b0b7c16340fb81f610a20a4c46301ea11f2085c0f9089103ee22380f908c5032e121823101f500760f7810a801b0074065800c825306442cc404d82fe0132044c17d0292001a042c0890b61011e0238158803b032c00e4011862a004202ec049010a08fc12b82bb00b90476209846b034611ea08cc4570422119206ac041000d031614a80c905fe148c2b980a301aa144428784ff0a0e0c9c12880c4822f0c9c1164113852a142c28180e384a20bbc062c2750189026e14d80a30502034415381ed023a0fbc11c823b02260e9c0f080e303a6094c00c809a821b0a5427f850f0a0e040c25d40a189d2028413a815e819b028c14080d104ce0f7c1f38201052e076c071825503a5031e0f6820d0199031615381e107460fbc0ae8264816b03cc23d40a7823207aa02fc09d0169010602082e105c6140a020c51505ca1402004c00901e60024020843709a6135402f8327036e0fbc0a28335099a0b7c268405f83ca1322020c04103ca017c223844508860c7c08683df030604dc21a405f83ca1122020c05f022e03d405384e30852145424a8217064a140c06284f9008a052c126850b046e0102062c4e3042e1454072827905a6087c2de40a7864e029c20e84e109b60b7c19a83df07ce07640c181db018e039c06284dd029604a2053c1b7017a0fbc0a2810d063e143c16f84fe80bf112428c8517092e03d4215850505be029c022814b049a093c286805f005609d401e8544814f141416f84fb04f2144c053822d053a089a063c2b90512031c26f412989be13640538184818b0bbc0624117888e10e422280bd05be10fa064c0c905e20bbc25c40c98a120bd425e40a1853213a2004c117001211b423e847f064e04ec23c40098012134c26a832701f2106c14a84cf099a134413a82ef05be057c0b04009819202840948009029a03e421482950a16140c28a827505de0bfc2b7414d82520c9c09d80c90012028407c8425052a141c27f850f05fe053413a856e82531464289826b063e04a41f283370a0a0b7c28b41558342056a08bc11703ca10dc0aa843b088e10d4224844500d20fbc0a281c1088505560f2811b085d016619282df04f601640aa4117822e11bc235847d08fe11b4192821505720fbc0a2810d063e11e208bc18b00d60b74105806d02d60a540bd818d0a2e1304286850505be125c0d0811682d70b74036806b041605d40cf8515085212fc271805105e20fcc0e5816b0929067e035820b031b0c9c0c683ef028a0cd4086819f05be133418f84fe833f134418f850e831b0c9c16d82ab09660bc427041758a2e135428c842b0a0a0b7c13d805902ea07e407180a70a25062e2238437086a10e42248325042a0ae41f78145021a0c7c221417b8a2a1464271850b0102140a0b9c059091905b6193815082170c2408540fb802a03ea085c195059500f601e810a82770a6c09d404d809a001a0b2c045049d02de05b8286825708e4139812a82c70b4c18c416187be0cd2040c3250101040e128827505e20a9c06880690656040a062c2750189033606683ee82ab068c17882150432) (q (ReplayFast.packedGroup 6 0xc40f38086803b000414a801f01920bfc053801d0a1a133c02881e707e200b4220401d8002029c010832500a20fbc1f881450312008c26681e7003a10fa011c32705be082406f814c8043000404385050a26079c16f825104ea0a0422480110536028c06f80d7035a0cb403e401f803e008414a84dd05e6000426d84df04ea0a0427282ff064e038c06b80108043041400080a70992079c07c8438803f11bc0268023003e11bc079843909b600840a5827509b9008e00d801f09b609e4010c0cf043e16fa00fc46f03621392000c5150a32007c28582ef08c6140c13a84bf05fe0044000810309da037406f856f0aca005c01080b103ce017a000c01f0a2a142c17f84630a32140c13a82ef0022037c2b280230b960004074803c803f0094119801f004b118c02e850b00b60a5423e802500ba142c02d829500520794080402980ba142c02d8463052a145428c85030442006c13c84bf05e2019400885c501ba00a42b74065844606e42dd81e5043d016e25f81050a2a146402d818300a201a427184ed0236052202dc515020a1464178801b04fa016a02ec01b0a2a09dc25f851905de140c0c381d900b70f2c02d402f805e014202dc0c50031013e049810480830104003404d81ea0412024c23d0035011e06080ab015a003a01bc045003500d607e81c9060604aa018c06d01360062017c3f1005b062400ec0bb0031006e27c8459003610f405381e70995006e27a84f1003a108400d8473052a13cc128845909f20a0427d832709ee0b7c13a80e301420e5c1ef825d01b20b1a00ec45909f2029c26581e700c9006e07984588033113400c841501f2124c218801d089a006420a848d035602dc01680f504d208f4233801b05b900b624b844d091e0bbc00c810d082a121c0d580b705fe01bc2b0804f0acd00762268497091a122c24a8327045a124200cc48d0922113424b8493092a0064247829508ce0c9c079822d0862052c245401985be0c9c128827501420e5c1ef849104ba03b40a640018002046200bc00103e500560008088802700040234011800216ca006c0010099002e0358452800f002c00381048017000400580070355002e042859a800f002c00a80070125002e00085b1001a001c005804d002a15a42b1804900fe004c2c680110b72019c000800700fe00542b48563009200342d880130b1a00442dc82ff059a09b2009c0010b62003400a8569006a049c2dc816705a2098c1388498801b00042da800b0b0600542b48135025e14ec2c68035024e083c2d881670b720b440ee81df04c609c42d580f101ce1202005c001005e15ac2da804b000200542b4800b0a7600340038563058a16b4120802d06920a4c00985b0801700040058016802300c40cc80748017000400885b1000e158c00a856900fe002c01a85990b6a16e40b3801d04c603ec00c85ac805f000400680070ac6036c22640178b1a00040068011002a15a406a848701ee04a2006c001002a15a40038563009201fc017853b00ba166401b800d0ad6005c06d805b069a050411780e10b7200d42c680310322020c03980ff0b5603940f4821c801b000401b805d0b3200bc29d85b1002a15a42da801d0b72012c0e882c5019a09140064037800216c40038563002a00dc2b4405d800200442d880070ac600542b480f7006f03ec2da85ad00ba036c077402f800216d4000813300761632003c011005e0354003402f8002160c00880910a7600542b480d501d2166401b802f090d00de00081950322064c2dc858d027216aa017c001026a16d2008c001002a15a42cd80110b72063c08984bc80230004008858d059e049c01740118002166c00a85690b6a01fc00885b0805f025c00ac001002a16c406881110b690056000808d0b0616c4047853b00fe16d406a8135002a00bc2c680370169023604680d501ed023600085b1011e14ec04682430b690236046808f024a093c000808d00560132092c001009a04940bb85ac824b00042b185b104ae13c2077c0ef0ad5032e06180ea803b00740704015802a032a08cc5b302d21622089c59b0b6a0c2c2dc4111861e0c542cd410d82e61052076c28101b2038a063c0c701d9042e230845b04ea1172082c4110852029c20d81e7081e104421480a70836078c20e842b083202cc20a4101820a1462063c0c70b1e04b429f40c7826a031a076c5850aee04cc295405381da014c06140118262004207ec2730301021e28c808708c9031e097852e814f06f405c408781721352019c033018d006611f80190576095c0ab403d814e00f41888086813f07440e3809e81df051c07740fb828e176a003c179000d03de0b7800681d305c400340d5828e06a2030c061000d018e031800681a704fc00340d181a2111428b846101a6134400481fd0a29034e28a81e309c212f4059849281a3145423081e701721342061c1b30185003e0d9800e819f138427182df09b5033615682e8818f06cc0838142807b067401e8086814f029c2ce85a3060a1692053c0a7061e0c242d340a7814e167a043c307061a0c4c2e7403d86160c542e54003807a0a140438002818b06840b1403f84f20b4c01f40bd819e097a04dc21505e2026a059c0bb042a02cc16d40b983fa002205bc1a50346121a04dc09b00a102d60b38492814f0c0c2d040a184ea066a041c1970105) (ReplayFast.packedGroup 5 0x200ac002400180320014000800f003e001c0e8800d00060a0a003c013000a0004007801f000e00242e881bf038a16a42b8809d004e012c05782b103ca0422004c001001a0054009800f003e0c7c004854b026600ec2c940098026054c2ba80a50062005c2e640058002003c00f8007003200340028013063e162c2e881350386152c0a98574800b078c00881e70016006400080090166001200bc01b001d000e007801d0006012400b401f85be034200ec27901a1006e13d80d0802b0b4c06840038006042a009c00308a500460018454801f000c22d400d8006117a005c003085900260018464800b1144001c005000600242584005814e0002001c009000611ac0f380a880070134011804500820024001802101a20fe40618005086a028c0758009096e015c022806d005200bc021827504a200d400d823702420002002c0eb005a00bc0234003809a01040018037002a004c01c810f013e00ca001c009096e0fe4068804d004601040f1800100a200f4001800d0016043c007802d0195000e02080f70032002425b84b301a2008c022801d000a048c001804f05ba004401f84348007006400484b701a200a400f804304ea000a00ec00907f2032c00e806d0052082c02180810981008e0208009004a008c0688055000212dc069803d00a30b7c0fd8006808b002425d4041808a0102026c1e7001203e421a404583fe0002021c009097100f622b8009096900e604c8104806f0254082401180220412018c037020900be0458104805b01e4082402980f60412012c0770209008e03081048043018c082401f811e041200ec10700a5006e126801a802f092400d40118086006a005c1b5002d002600e81e3003e002c000800903fa03cc21b400b8002002c05c846c8017008400f8011052a041400080a700150046008801d023602fc004401f83ca0072008c26101a20bfc00f827505e60044290800100460084043402385be09d4128832701c6028406c813c8043078c00e401f8002007405381e309990076068801f003a008410f8019023e008c00d82d30072163a011c023003e0074010821f004a04140b280450056006401c80c6804b007c00e821f004603d4012801b08ea11fc1788021005a052c014827508ed00b623f805107e6075c1788105023a0acc000402982960bfc2e0402588fe11e4000811708e9008e00e801f004610bc017847e8047007c00e80210046006c079844900a20fd408a80bd00da01c41808440804703cc2218449087e045c0004021842a084c23f401d8002007408280f9003a041400f80210892016421f402185ba))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10935 : (runProg 5 (evenMask 217) (s10935,get4 s10935 0) p10935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6689 := (m.poolC false [53, 54] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u112 (R (R (R (R Z2483 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2486 u80 80) u104 104) u108 108) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have good : Claims4 f s10935 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1545 u32 32),(R (R Z4564 u32 32) u96 96),(R u1 Z9 1)⟩,⟨Z354,(R u45 (R u43 Z2103 43) 45),(R Z5294 u120 120),Z354⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R (R Z5764 u32 32) u96 96) u102 102) u120 120),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1147 u118 118),Z3589,(R Z7430 u118 118),(R Z1147 u118 118)⟩⟩,⟨⟨(R u65 Z66 65),(R u49 (R u1 Z1688 1) 49),(R (R Z4859 u32 32) u96 96),(R u65 Z66 65)⟩,⟨Z471,(R u45 Z2311 45),(R (R Z5464 u32 32) u96 96),Z471⟩,⟨Z959,Z2971,(R Z6661 u104 104),Z959⟩,⟨Z1208,Z3680,(R Z7675 u104 104),Z1208⟩⟩,⟨⟨Z164,Z1853,(R (R Z5014 u32 32) u96 96),Z164⟩,⟨(R u107 Z545 107),(R u49 Z2528 49),(R (R (R (R Z5550 u32 32) u87 87) u96 96) u127 127),(R u107 Z545 107)⟩,⟨(R Z1089 u87 87),Z3318,(R Z6863 u104 104),(R Z1089 u87 87)⟩,⟨Z1317,Z3765,(R Z7805 u104 104),Z1317⟩⟩,⟨⟨Z276,Z1996,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z276⟩,⟨Z688,Z2749,(R (R (R Z5668 u32 32) u96 96) u120 120),Z688⟩,⟨Z1109,Z3458,Z6979,Z1109⟩,⟨Z1397,Z3874,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1570 u78 78) u126 126),(R (R Z4713 u120 120) u126 126),(R u65 Z21 65)⟩,⟨(R u16 Z373 16),(R u43 Z2213 43),(R (R (R Z5332 u84 84) u87 87) u102 102),(R u16 Z373 16)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2846,(R (R (R Z5770 u32 32) u96 96) u120 120),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1152,Z3613,(R Z7476 u104 104),Z1152⟩⟩,⟨⟨(R u65 Z70 65),Z1742,(R (R (R Z4866 u32 32) u96 96) u126 126),(R u65 Z70 65)⟩,⟨Z484,(R u45 (R u43 Z2395 43) 45),(R (R (R Z5469 u32 32) u96 96) u120 120),Z484⟩,⟨(R Z986 u84 84),(R u45 Z3115 45),(R Z6758 u104 104),(R Z986 u84 84)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),Z3690,(R (R Z7723 u116 116) u118 118),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1884 u104 104) u108 108) u116 116),(R (R (R Z5020 u32 32) u96 96) u127 127),(R u1 Z195 1)⟩,⟨Z565,(R u49 Z2579 49),(R (R Z5588 u32 32) u96 96),Z565⟩,⟨Z1097,Z3352,(R (R Z6872 u104 104) u122 122),Z1097⟩,⟨(R u92 Z1336 92),Z3825,(R (R Z7834 u104 104) u116 116),(R u92 Z1336 92)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z2020,(R (R Z5212 u32 32) u96 96),(R (R Z298 u78 78) u102 102)⟩,⟨Z750,Z2757,(R (R Z5710 u32 32) u96 96),Z750⟩,⟨Z1113,Z3498,(R Z7141 u118 118),Z1113⟩,⟨Z1466,Z3879,Z1466,Z1466⟩⟩⟩,⟨⟨⟨Z35,Z1588,(R (R (R Z4758 u32 32) u78 78) u96 96),Z35⟩,⟨Z391,(R u43 Z2224 43),(R (R (R (R Z5376 u32 32) u84 84) u96 96) u106 106),Z391⟩,⟨Z927,Z2853,(R (R (R (R Z5777 u32 32) u96 96) u106 106) u126 126),Z927⟩,⟨Z1160,Z3635,(R (R Z7552 u104 104) u116 116),Z1160⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1779 u102 102) u106 106),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u1 Z100 1)⟩,⟨(R (R Z507 u78 78) u106 106),(R u113 Z2508 113),(R (R (R Z5511 u32 32) u87 87) u96 96),(R (R Z507 u78 78) u106 106)⟩,⟨Z996,(R (R Z3179 u46 46) u64 64),(R Z6800 u104 104),Z996⟩,⟨Z1278,Z3712,(R (R Z7783 u104 104) u118 118),Z1278⟩⟩,⟨⟨(R u65 Z226 65),(R u45 Z1892 45),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R u65 Z226 65)⟩,⟨(R u45 Z628 45),(R u113 Z2617 113),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u45 Z628 45)⟩,⟨Z1101,Z3376,Z6937,Z1101⟩,⟨(R u92 Z1347 92),Z3830,(R (R (R Z7844 u116 116) u118 118) u122 122),(R u92 Z1347 92)⟩⟩,⟨⟨Z320,(R (R Z2047 u104 104) u111 111),(R (R Z5258 u32 32) u96 96),Z320⟩,⟨(R (R Z775 u80 80) u111 111),Z2796,(R (R (R Z5753 u32 32) u96 96) u102 102),(R (R Z775 u80 80) u111 111)⟩,⟨Z1124,Z3524,(R (R Z7283 u116 116) u118 118),Z1124⟩,⟨Z1490,Z3883,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1592,(R (R (R Z4816 u32 32) u87 87) u96 96),(R u1 Z42 1)⟩,⟨(R (R Z405 u80 80) u104 104),(R u43 Z2244 43),(R (R Z5399 u84 84) u120 120),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z931 u84 84),(R Z2865 u64 64),(R (R (R (R Z5788 u32 32) u96 96) u126 126) u127 127),(R Z931 u84 84)⟩,⟨Z1167,Z3672,(R Z7601 u118 118),Z1167⟩⟩,⟨⟨(R u65 Z128 65),(R u43 Z1789 43),(R (R Z4992 u32 32) u96 96),(R u65 Z128 65)⟩,⟨(R u43 Z519 43),Z2522,(R (R (R Z5544 u32 32) u87 87) u96 96),(R u43 Z519 43)⟩,⟨Z1064,(R Z3232 u64 64),(R Z6850 u104 104),Z1064⟩,⟨Z1304,Z3735,(R Z7791 u118 118),Z1304⟩⟩,⟨⟨Z262,Z1962,(R (R (R Z5148 u32 32) u78 78) u96 96),Z262⟩,⟨Z679,(R u49 Z2688 49),(R (R Z5663 u32 32) u96 96),Z679⟩,⟨Z1105,Z3415,(R Z6967 u118 118),Z1105⟩,⟨(R u92 Z1387 92),Z3861,(R u92 Z1387 92),(R u92 Z1387 92)⟩⟩,⟨⟨Z331,Z2061,(R (R (R Z5271 u32 32) u96 96) u106 106),Z331⟩,⟨(R u16 Z788 16),(R (R Z2834 u120 120) u127 127),(R (R (R Z5759 u32 32) u96 96) u126 126),(R u16 Z788 16)⟩,⟨Z1133,Z3553,(R Z7405 u104 104),Z1133⟩,⟨Z1526,(R (R (R Z4382 u32 32) u87 87) u96 96),Z1526,Z1526⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1550,(R (R (R Z4576 u32 32) u96 96) u120 120),(R u1 Z12 1)⟩,⟨(R u16 Z355 16),Z2175,(R (R (R Z5317 u32 32) u84 84) u96 96),(R u16 Z355 16)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2841,(R (R (R (R Z5766 u32 32) u96 96) u102 102) u126 126),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1149,Z3591,(R Z7457 u118 118),Z1149⟩⟩,⟨⟨(R u65 Z67 65),(R u113 (R u65 Z1714 65) 113),(R (R (R Z4860 u32 32) u96 96) u102 102),(R u65 Z67 65)⟩,⟨Z472,(R (R u45 Z2312 45) u46 46),(R (R (R Z5465 u32 32) u96 96) u102 102),Z472⟩,⟨(R (R Z983 u84 84) u87 87),(R u43 Z3011 43),(R Z6689 u118 118),(R (R Z983 u84 84) u87 87)⟩,⟨Z1211,Z3682,(R (R Z7678 u116 116) u118 118),Z1211⟩⟩,⟨⟨Z180,Z1856,(R (R (R Z5015 u32 32) u96 96) u106 106),Z180⟩,⟨(R u107 Z551 107),(R u49 Z2530 49),(R (R Z5566 u87 87) u106 106),(R u107 Z551 107)⟩,⟨(R Z1090 u87 87),Z3322,(R (R Z6869 u104 104) u116 116),(R Z1090 u87 87)⟩,⟨Z1324,Z3773,(R (R Z7819 u104 104) u118 118),Z1324⟩⟩,⟨⟨Z285,Z2006,(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),Z285⟩,⟨(R Z696 u46 46),Z2750,(R (R (R Z5670 u32 32) u96 96) u126 126),(R Z696 u46 46)⟩,⟨Z1110,Z3460,(R Z7005 u118 118),Z1110⟩,⟨(R u124 (R u92 Z1443 92) 124),Z3875,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1572,(R (R Z4715 u120 120) u126 126),(R u65 Z24 65)⟩,⟨Z380,(R u43 Z2216 43),(R (R (R Z5373 u32 32) u84 84) u96 96),Z380⟩,⟨Z883,Z2847,(R (R (R Z5772 u32 32) u96 96) u126 126),Z883⟩,⟨Z1153,Z3620,(R (R Z7484 u118 118) u122 122),Z1153⟩⟩,⟨⟨(R u65 Z71 65),Z1754,(R (R (R Z4867 u32 32) u96 96) u127 127),(R u65 Z71 65)⟩,⟨Z488,(R u49 Z2505 49),(R (R (R Z5471 u32 32) u96 96) u126 126),Z488⟩,⟨(R Z988 u87 87),(R u45 Z3121 45),Z6785,(R Z988 u87 87)⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),Z3707,(R Z7772 u118 118),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1885 u104 104) u108 108),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u1 Z200 1)⟩,⟨(R u92 Z605 92),(R u49 Z2588 49),(R (R Z5608 u32 32) u96 96),(R u92 Z605 92)⟩,⟨Z1098,Z3357,(R (R Z6879 u118 118) u122 122),Z1098⟩,⟨Z1341,Z3826,(R (R Z7837 u104 104) u118 118),Z1341⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R Z2043 u101 101) u104 104) u111 111),(R (R (R Z5225 u32 32) u87 87) u96 96),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z2759,(R (R (R Z5713 u32 32) u96 96) u120 120),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1114,Z3505,(R Z7261 u118 118),Z1114⟩,⟨Z1468,Z3880,Z1468,Z1468⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1589,(R (R Z4774 u32 32) u96 96),(R u1 Z36 1)⟩,⟨(R (R Z401 u80 80) u104 104),(R u43 Z2225 43),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R (R Z401 u80 80) u104 104)⟩,⟨Z928,Z2856,(R (R (R (R Z5778 u32 32) u96 96) u106 106) u127 127),Z928⟩,⟨Z1162,Z3639,(R (R Z7562 u118 118) u122 122),Z1162⟩⟩,⟨⟨(R u65 Z115 65),(R Z1781 u106 106),(R (R Z4956 u32 32) u96 96),(R u65 Z115 65)⟩,⟨(R (R Z508 u78 78) u106 106),(R u113 Z2511 113),(R (R (R Z5522 u32 32) u87 87) u96 96),(R (R Z508 u78 78) u106 106)⟩,⟨Z999,(R (R Z3181 u46 46) u64 64),(R Z6812 u104 104),Z999⟩,⟨Z1279,Z3713,(R Z7784 u104 104),Z1279⟩⟩,⟨⟨(R u65 Z232 65),(R u45 Z1904 45),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u65 Z232 65)⟩,⟨(R u45 Z634 45),Z2647,(R (R (R Z5615 u32 32) u96 96) u126 126),(R u45 Z634 45)⟩,⟨Z1102,Z3382,(R Z6942 u118 118),Z1102⟩,⟨Z1360,Z3831,Z1360,Z1360⟩⟩,⟨⟨Z321,Z2050,(R (R Z5268 u32 32) u96 96),Z321⟩,⟨(R u16 Z778 16),Z2797,(R (R Z5754 u32 32) u96 96),(R u16 Z778 16)⟩,⟨Z1126,Z3525,(R Z7287 u118 118),Z1126⟩,⟨(R (R Z1517 u77 77) u125 125),Z3884,(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1610,(R (R Z4828 u32 32) u96 96),(R u65 Z62 65)⟩,⟨(R u1 Z414 1),(R u43 Z2246 43),(R (R (R Z5413 u84 84) u120 120) u126 126),(R u1 Z414 1)⟩,⟨(R Z932 u84 84),(R u49 Z2902 49),(R (R Z5839 u106 106) u120 120),(R Z932 u84 84)⟩,⟨Z1173,Z3674,(R Z7656 u118 118),Z1173⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z1801 43),(R (R Z5002 u32 32) u96 96),(R u65 Z130 65)⟩,⟨(R u43 Z522 43),(R u49 Z2525 49),(R (R (R (R Z5545 u32 32) u87 87) u96 96) u106 106),(R u43 Z522 43)⟩,⟨Z1065,(R Z3234 u64 64),(R Z6852 u118 118),Z1065⟩,⟨Z1305,Z3739,(R Z7797 u104 104),Z1305⟩⟩,⟨⟨Z268,(R Z1964 u46 46),(R (R (R (R Z5149 u32 32) u78 78) u96 96) u102 102),Z268⟩,⟨(R u16 Z682 16),(R u49 Z2694 49),(R (R (R Z5664 u32 32) u96 96) u102 102),(R u16 Z682 16)⟩,⟨Z1106,Z3452,Z6973,Z1106⟩,⟨(R u92 Z1388 92),Z3866,(R u92 Z1388 92),(R u92 Z1388 92)⟩⟩,⟨⟨Z335,Z2065,(R (R (R Z5273 u32 32) u96 96) u120 120),Z335⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z5760 u32 32) u96 96) u127 127),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1138,Z3557,Z7414,Z1138⟩,⟨Z1529,(R (R Z4408 u87 87) u120 120),Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z4584 u32 32) u96 96) u126 126),(R u65 Z19 65)⟩,⟨Z357,(R Z2177 u46 46),(R (R Z5319 u84 84) u102 102),Z357⟩,⟨(R u113 (R u65 Z872 65) 113),Z2843,(R (R (R (R Z5767 u32 32) u96 96) u102 102) u127 127),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1150,Z3601,(R Z7463 u116 116),Z1150⟩⟩,⟨⟨(R u65 Z68 65),(R u113 (R u65 Z1720 65) 113),(R (R (R Z4862 u32 32) u96 96) u106 106),(R u65 Z68 65)⟩,⟨Z475,(R u45 (R u43 Z2393 43) 45),(R (R Z5466 u32 32) u96 96),Z475⟩,⟨(R (R Z984 u84 84) u87 87),(R u43 Z3018 43),(R Z6725 u104 104),(R (R Z984 u84 84) u87 87)⟩,⟨Z1220,Z3684,(R Z7679 u116 116),Z1220⟩⟩,⟨⟨Z185,Z1858,(R (R (R Z5017 u32 32) u96 96) u120 120),Z185⟩,⟨(R u107 Z556 107),(R u113 Z2558 113),(R (R (R Z5573 u87 87) u106 106) u120 120),(R u107 Z556 107)⟩,⟨(R Z1091 u87 87),Z3324,(R (R Z6870 u104 104) u118 118),(R Z1091 u87 87)⟩,⟨Z1326,Z3810,(R Z7820 u104 104),Z1326⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z2017,(R (R (R (R Z5156 u32 32) u78 78) u96 96) u127 127),(R (R Z295 u78 78) u102 102)⟩,⟨Z724,Z2754,(R (R (R Z5671 u32 32) u96 96) u127 127),Z724⟩,⟨Z1111,Z3465,(R Z7024 u104 104),Z1111⟩,⟨(R u124 (R u92 Z1449 92) 124),Z3876,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1585,(R (R Z4716 u120 120) u126 126),(R u65 Z25 65)⟩,⟨Z382,(R u43 Z2217 43),(R (R (R (R Z5374 u32 32) u84 84) u96 96) u102 102),Z382⟩,⟨Z906,Z2850,(R (R (R Z5773 u32 32) u96 96) u127 127),Z906⟩,⟨Z1154,Z3632,(R Z7535 u118 118),Z1154⟩⟩,⟨⟨(R u1 Z89 1),Z1756,(R (R (R Z4911 u32 32) u78 78) u96 96),(R u1 Z89 1)⟩,⟨Z499,(R u113 Z2506 113),(R (R (R Z5472 u32 32) u96 96) u127 127),Z499⟩,⟨Z992,Z3165,(R Z6787 u104 104),Z992⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z3708,(R Z7778 u118 118),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1888 u104 104) u108 108) u116 116),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u1 Z206 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R u113 Z2613 113),(R (R (R Z5609 u32 32) u96 96) u102 102),(R (R Z613 u80 80) u108 108)⟩,⟨Z1099,Z3372,Z6933,Z1099⟩,⟨(R u92 Z1344 92),Z3827,(R (R (R Z7838 u104 104) u118 118) u122 122),(R u92 Z1344 92)⟩⟩,⟨⟨Z300,(R (R (R Z2044 u101 101) u104 104) u111 111),(R (R Z5237 u32 32) u96 96),Z300⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z2787,(R (R (R Z5715 u32 32) u96 96) u126 126),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1115,Z3517,(R (R Z7279 u104 104) u118 118),Z1115⟩,⟨Z1471,Z3881,Z1471,Z1471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1590,(R (R (R Z4789 u32 32) u84 84) u96 96),(R u1 Z38 1)⟩,⟨(R (R Z403 u80 80) u104 104),(R u107 Z2239 107),(R (R (R (R Z5380 u32 32) u84 84) u96 96) u126 126),(R (R Z403 u80 80) u104 104)⟩,⟨Z929,Z2859,(R (R (R (R Z5784 u32 32) u96 96) u120 120) u126 126),Z929⟩,⟨Z1164,Z3653,Z7569,Z1164⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1782 u102 102) u106 106),(R (R (R Z4969 u32 32) u87 87) u96 96),(R u65 Z117 65)⟩,⟨(R (R Z510 u78 78) u106 106),(R u113 Z2513 113),(R (R (R Z5532 u32 32) u87 87) u96 96),(R (R Z510 u78 78) u106 106)⟩,⟨Z1005,(R (R Z3182 u46 46) u64 64),(R Z6823 u104 104),Z1005⟩,⟨Z1286,Z3722,(R (R Z7787 u116 116) u118 118),Z1286⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z1950,(R (R (R Z5128 u32 32) u78 78) u96 96),(R (R Z244 u77 77) u101 101)⟩,⟨(R u16 Z672 16),Z2681,(R (R (R Z5616 u32 32) u96 96) u127 127),(R u16 Z672 16)⟩,⟨Z1103,Z3388,Z6959,Z1103⟩,⟨(R Z1383 u28 28),Z3842,(R Z1383 u28 28),(R Z1383 u28 28)⟩⟩,⟨⟨Z323,Z2052,(R (R (R Z5269 u32 32) u96 96) u102 102),Z323⟩,⟨(R u16 Z779 16),Z2807,(R (R (R Z5755 u32 32) u96 96) u106 106),(R u16 Z779 16)⟩,⟨Z1127,Z3540,(R (R Z7288 u118 118) u122 122),Z1127⟩,⟨Z1519,Z3885,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z4839 u32 32) u96 96),(R u65 Z63 65)⟩,⟨(R u65 Z440 65),(R u45 Z2309 45),(R Z5435 u102 102),(R u65 Z440 65)⟩,⟨(R Z933 u84 84),Z2963,(R (R Z5842 u106 106) u127 127),(R Z933 u84 84)⟩,⟨Z1201,Z3675,(R (R Z7673 u104 104) u116 116),Z1201⟩⟩,⟨⟨Z141,(R u107 Z1815 107),(R (R Z5012 u32 32) u96 96),Z141⟩,⟨(R u43 Z531 43),(R u49 Z2526 49),(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),(R u43 Z531 43)⟩,⟨Z1067,(R Z3235 u64 64),(R Z6857 u104 104),Z1067⟩,⟨Z1307,Z3756,(R (R Z7803 u104 104) u116 116),Z1307⟩⟩,⟨⟨Z269,(R Z1967 u46 46),(R (R (R Z5150 u32 32) u78 78) u96 96),Z269⟩,⟨(R u16 Z683 16),(R u113 Z2720 113),(R (R Z5665 u32 32) u96 96),(R u16 Z683 16)⟩,⟨Z1107,Z3455,(R Z6976 u104 104),Z1107⟩,⟨(R u92 Z1391 92),Z3868,(R u92 Z1391 92),(R u92 Z1391 92)⟩⟩,⟨⟨(R Z349 u87 87),Z2068,(R (R (R Z5275 u32 32) u96 96) u126 126),(R Z349 u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2836 u87 87) u120 120),(R (R (R Z5761 u32 32) u96 96) u102 102),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1145 u118 118),Z3575,(R Z7419 u118 118),(R Z1145 u118 118)⟩,⟨Z1538,(R (R (R Z4557 u32 32) u96 96) u102 102),Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z4588 u32 32) u96 96) u127 127),(R u65 Z20 65)⟩,⟨(R u16 Z367 16),(R Z2178 u46 46),(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),(R u16 Z367 16)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2844,(R (R (R Z5768 u32 32) u96 96) u106 106),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1151,Z3602,(R (R Z7474 u104 104) u116 116),Z1151⟩⟩,⟨⟨(R u65 Z69 65),Z1731,(R (R (R Z4864 u32 32) u96 96) u120 120),(R u65 Z69 65)⟩,⟨Z478,(R u45 (R u43 Z2394 43) 45),(R (R (R Z5467 u32 32) u96 96) u106 106),Z478⟩,⟨(R (R Z985 u84 84) u87 87),(R u45 Z3108 45),(R Z6742 u104 104),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1226 u32 32),Z3686,(R Z7682 u118 118),(R Z1226 u32 32)⟩⟩,⟨⟨(R Z191 u84 84),Z1863,(R (R (R Z5019 u32 32) u96 96) u126 126),(R Z191 u84 84)⟩,⟨(R u107 Z557 107),(R u49 Z2576 49),(R (R (R Z5576 u87 87) u106 106) u127 127),(R u107 Z557 107)⟩,⟨Z1095,Z3337,(R Z6871 u104 104),Z1095⟩,⟨(R u92 Z1335 92),Z3813,(R (R (R Z7833 u104 104) u116 116) u118 118),(R u92 Z1335 92)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z2018,(R (R (R Z5198 u32 32) u84 84) u96 96),(R (R Z297 u78 78) u102 102)⟩,⟨(R u16 Z732 16),Z2756,(R (R (R Z5709 u32 32) u96 96) u102 102),(R u16 Z732 16)⟩,⟨Z1112,Z3495,Z7115,Z1112⟩,⟨(R u124 (R u92 Z1455 92) 124),Z3878,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1587,(R (R Z4741 u32 32) u96 96),(R u65 Z34 65)⟩,⟨Z385,(R u43 Z2222 43),(R (R (R Z5375 u32 32) u84 84) u96 96),Z385⟩,⟨Z926,Z2852,(R (R (R (R Z5775 u32 32) u96 96) u106 106) u120 120),Z926⟩,⟨Z1158,Z3633,(R Z7541 u116 116),Z1158⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1778 u102 102) u106 106),(R (R Z4927 u32 32) u96 96),(R u1 Z91 1)⟩,⟨(R Z506 u78 78),(R u113 Z2507 113),(R (R Z5504 u120 120) u126 126),(R Z506 u78 78)⟩,⟨Z993,Z3176,Z6798,Z993⟩,⟨Z1267,Z3710,(R (R Z7782 u104 104) u116 116),Z1267⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1889 u104 104) u108 108) u116 116),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u65 Z221 65)⟩,⟨(R u45 Z622 45),(R u113 Z2614 113),(R (R Z5610 u32 32) u96 96),(R u45 Z622 45)⟩,⟨Z1100,Z3375,Z6934,Z1100⟩,⟨(R u92 Z1345 92),Z3829,(R (R Z7843 u116 116) u118 118),(R u92 Z1345 92)⟩⟩,⟨⟨Z310,(R (R (R Z2046 u101 101) u104 104) u111 111),(R (R Z5248 u32 32) u96 96),Z310⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z2795,(R (R (R Z5716 u32 32) u96 96) u127 127),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1122,Z3521,(R Z7280 u104 104),Z1122⟩,⟨Z1489,Z3882,Z1489,Z1489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1591,(R (R Z4803 u32 32) u96 96),(R u1 Z40 1)⟩,⟨(R (R Z404 u80 80) u104 104),(R (R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111) u123 123),(R (R (R (R Z5381 u32 32) u84 84) u96 96) u127 127),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z930 u84 84),(R Z2864 u64 64),(R (R (R (R Z5785 u32 32) u96 96) u120 120) u127 127),(R Z930 u84 84)⟩,⟨Z1165,Z3671,(R Z7574 u118 118),Z1165⟩⟩,⟨⟨(R u65 Z126 65),Z1784,(R (R Z4981 u32 32) u96 96),(R u65 Z126 65)⟩,⟨(R (R Z511 u78 78) u106 106),(R u113 Z2516 113),(R (R (R (R Z5543 u32 32) u87 87) u96 96) u102 102),(R (R Z511 u78 78) u106 106)⟩,⟨Z1063,(R (R Z3184 u46 46) u64 64),(R Z6833 u104 104),Z1063⟩,⟨Z1301,Z3733,(R Z7788 u116 116),Z1301⟩⟩,⟨⟨Z247,Z1956,(R (R (R Z5138 u32 32) u78 78) u96 96),Z247⟩,⟨(R u16 Z674 16),(R u49 Z2682 49),(R (R Z5641 u106 106) u126 126),(R u16 Z674 16)⟩,⟨Z1104,Z3412,Z6962,Z1104⟩,⟨(R Z1385 u28 28),Z3854,(R Z1385 u28 28),(R Z1385 u28 28)⟩⟩,⟨⟨Z328,Z2055,(R (R Z5270 u32 32) u96 96),Z328⟩,⟨(R u16 Z782 16),Z2810,(R (R (R Z5757 u32 32) u96 96) u120 120),(R u16 Z782 16)⟩,⟨Z1132,Z3545,Z7403,Z1132⟩,⟨Z1525,Z3886,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z4849 u32 32) u96 96),(R u65 Z65 65)⟩,⟨(R (R Z455 u77 77) u105 105),(R u45 Z2310 45),(R (R Z5444 u32 32) u96 96),(R (R Z455 u77 77) u105 105)⟩,⟨Z941,Z2965,(R (R (R Z5859 u106 106) u120 120) u127 127),Z941⟩,⟨Z1207,Z3677,(R (R Z7674 u104 104) u118 118),Z1207⟩⟩,⟨⟨Z161,Z1849,(R (R (R Z5013 u32 32) u96 96) u102 102),Z161⟩,⟨(R u107 Z542 107),(R u49 Z2527 49),(R (R (R (R Z5549 u32 32) u87 87) u96 96) u126 126),(R u107 Z542 107)⟩,⟨Z1076,(R Z3236 u64 64),(R Z6858 u116 116),Z1076⟩,⟨Z1314,Z3763,(R (R Z7804 u104 104) u118 118),Z1314⟩⟩,⟨⟨Z272,(R Z1969 u46 46),(R (R (R (R Z5151 u32 32) u78 78) u96 96) u106 106),Z272⟩,⟨(R u16 Z685 16),Z2748,(R (R (R Z5666 u32 32) u96 96) u106 106),(R u16 Z685 16)⟩,⟨Z1108,Z3456,(R Z6978 u118 118),Z1108⟩,⟨(R u92 Z1394 92),Z3873,(R u92 Z1394 92),(R u92 Z1394 92)⟩⟩,⟨⟨Z353,Z2072,(R (R (R Z5276 u32 32) u96 96) u127 127),Z353⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R (R Z5762 u32 32) u96 96) u102 102) u106 106),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1146 u118 118),Z3579,Z7425,(R Z1146 u118 118)⟩,⟨Z1539,(R (R (R Z4560 u32 32) u96 96) u102 102),Z1539,Z1539⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10935 ok10935)
