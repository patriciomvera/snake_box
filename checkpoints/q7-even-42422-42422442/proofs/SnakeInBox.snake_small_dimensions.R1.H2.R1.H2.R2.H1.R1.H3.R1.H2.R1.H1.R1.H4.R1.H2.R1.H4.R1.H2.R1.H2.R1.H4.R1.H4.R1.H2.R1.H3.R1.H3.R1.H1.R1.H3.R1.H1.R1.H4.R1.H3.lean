import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s20641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 138551887888456) (lf 128654337392778) (lf 128654337392778)) (node (lf 941365585509941392) (lf 1098992666072973368) (lf 941365585509941392) (lf 941365585509941392)) (lf 139104664576181)) (node (node (lf 110511187435657) (lf 1144046255204073539) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 9445399573259522048008) (lf 1499191) (lf 1499191)) (lf 1007709) (lf 14020102025499227619420)) (node (node (lf 114908697043081) (lf 138548666662936) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115691372703) (lf 765690005736996878) (lf 106115691372703) (lf 106115691372703)) (lf 16443580645) (lf 3375385)) (node (node (lf 3959660571) (lf 16912449582) (lf 3959660571) (lf 3959660571)) (node (lf 8560262142083443753096) (lf 9445804912619148918820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826572574799) (lf 3457357))) (node (node (node (lf 1335443) (lf 107215269134364) (lf 1335443) (lf 1335443)) (node (lf 61027123585063) (lf 139652204838996) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632852) (lf 9445831971600308535400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 5167489035) (lf 9664151568) (lf 5167489035) (lf 5167489035)) (node (lf 1107989974220161190) (lf 6567707499954620760076) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1728667) (lf 115457138711704186634616894)) (node (node (lf 46731190542357) (lf 16643981340) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 9002776801278559600660) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3309861)) (node (node (lf 8191210140077751713934) (lf 136351522422836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344237589254090412032012) (lf 9002812842170206535722) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856946281) (lf 3490135))) (node (node (node (lf 11074117765) (lf 819754099167117364) (lf 11074117765) (lf 11074117765)) (node (lf 92487031319406406334308386) (lf 950352990869733412) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 103367511432038938879508502) (lf 70926621122665)) (node (node (lf 43433863553039) (lf 9372026932528314974224) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576115755) (lf 765688906225369100) (lf 34638576115755) (lf 34638576115755)) (lf 778271) (lf 70927023743041)) (node (node (lf 954862087049461892) (lf 954849988058759198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 6567806592340562624548) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803273) (lf 3375413)) (node (node (lf 1351843) (lf 139650191573046) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465414) (lf 8781587021274110623786) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419363561) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 1153037514493132842) (lf 31339638464533) (lf 31339638464533)) (lf 1777753) (lf 1153058410315186392)) (node (node (lf 927828394254614662) (lf 100065759117336) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356211759) (lf 882782497342423052) (lf 35738356211759) (lf 35738356211759)) (lf 1990891) (lf 1157564759124410608)) (node (node (lf 6715326495144419672198) (lf 1116991671687872558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535120437257) (lf 936838887815708708) (lf 44535120437257) (lf 44535120437257)) (lf 62129722712141) (lf 3506491)) (node (node (lf 12282290311) (lf 116561118134336) (lf 12282290311) (lf 12282290311)) (node (lf 62127843434569) (lf 1153019369732112434) (lf 62127843434569) (lf 62127843434569)) (lf 9224480056519836713138) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 918841536031588368) (lf 1106053) (lf 1106053)) (node (lf 7315218469) (lf 8855365009061525962828) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 1153055653616320568) (lf 1728595) (lf 1728595)) (lf 136905641205973)) (node (node (lf 2885804043) (lf 6715299469142098378768) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 8560054936911655288840) (lf 34638307680295) (lf 34638307680295)) (lf 1007691) (lf 16980599029)) (node (node (lf 3422724115) (lf 864777994168942620) (lf 3422724115) (lf 3422724115)) (node (lf 105565935550622) (lf 6272631656766815633428) (lf 105565935550622) (lf 105565935550622)) (lf 15906676901) (lf 3473693)) (node (node (lf 86871821664394) (lf 100067638165556) (lf 86871821664394) (lf 86871821664394)) (node (lf 7181295691) (lf 7010528451209908797478) (lf 7181295691) (lf 7181295691)) (lf 110621361578709332567834702) (lf 3457359))) (node (node (node (lf 872488965) (lf 1597468) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 138555109113976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 9003002018649834406084) (lf 8523800631)) (node (node (lf 1946263557) (lf 109960827043856) (lf 1946263557) (lf 1946263557)) (node (lf 9076653868811560468630) (lf 9445399575458545303564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224371956932425629850) (lf 141304358887615)) (node (node (lf 83417800140907063963435012) (lf 819741997224280094) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 8707664924895688933396) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3227943)) (node (node (lf 2080579601) (lf 12214288438) (lf 2080579601) (lf 2080579601)) (node (lf 130306155323589) (lf 1044928579018096682) (lf 130306155323589) (lf 130306155323589)) (lf 70926084202577) (lf 3490139))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 819754100241744018) (lf 1153044111160246308) (lf 819754100241744018) (lf 819754100241744018)) (lf 2023641) (lf 70926621024313)) (node (node (lf 81604190059559036492267526) (lf 86871619387416) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11585104751532957843482) (lf 8560054939110678544396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 843877) (lf 70926621089857)) (node (node (lf 3691175955) (lf 109961766567966) (lf 3691175955) (lf 3691175955)) (node (lf 8412670172895966150788) (lf 7674611236765148987428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 3359031)) (node (node (lf 1351717) (lf 13690830906) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 9003056036550084984874) (lf 114912858300559) (lf 114912858300559)) (lf 16175177961) (lf 3441009))) (node (node (node (lf 9740205143286557491204) (lf 13825761358) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363446580124630417428) (lf 116011227922488) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8120901705) (lf 8389615675)) (node (node (lf 44531361898509) (lf 1080947480969297944) (lf 44531361898509) (lf 44531361898509)) (node (lf 69823350956079) (lf 1152998479011184652) (lf 69823350956079) (lf 69823350956079)) (lf 1990819) (lf 3162371)) (node (node (lf 3825410069) (lf 1144014369366392878) (lf 3825410069) (lf 3825410069)) (node (lf 99135754527527676485877768) (lf 1153011673150717988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584194637) (lf 3408193)) (node (node (lf 1368201) (lf 139650862661696) (lf 1368201) (lf 1368201)) (node (lf 44535388905489) (lf 9002866889763781591090) (lf 44535388905489) (lf 44535388905489)) (lf 68727597867061) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 878307490654584856) (lf 1597573) (lf 1597573)) (node (lf 164933992267812) (lf 139651667968076) (lf 164933992267812) (lf 164933992267812)) (node (lf 1728707) (lf 8560226106682844512324) (lf 1728707) (lf 1728707)) (lf 139104664461493)) (node (node (lf 13624254603) (lf 9663905808) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1062924286098341896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827037) (lf 17249050845)) (node (node (lf 10134659219) (lf 12214255644) (lf 10134659219) (lf 10134659219)) (node (lf 4362592313) (lf 7674584206371291693076) (lf 4362592313) (lf 4362592313)) (lf 1892455) (lf 3440927)) (node (node (lf 4228112399) (lf 1116991671687921716) (lf 4228112399) (lf 4228112399)) (node (lf 15772278987) (lf 9002866883166711824422) (lf 15772278987) (lf 15772278987)) (lf 140203773485263) (lf 3391829))) (node (node (node (lf 2483134469) (lf 98966985670702) (lf 2483134469) (lf 2483134469)) (node (lf 1974465) (lf 116009886015530) (lf 1974465) (lf 1974465)) (lf 9003002017000365523092) (lf 16712130743)) (node (node (lf 112709673787525) (lf 8855355968876922372112) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953558553) (lf 7010501415318493364236) (lf 35737953558553) (lf 35737953558553)) (lf 8389369933) (lf 9445881518900173848766)) (node (node (lf 117110136283283) (lf 1116979577059917854) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 1062930883168108564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960349040712) (lf 3391789)) (node (node (lf 4362313753) (lf 109963377180726) (lf 4362313753) (lf 4362313753)) (node (lf 8707854109071898132676) (lf 7674701312056231444522) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 70926084153425) (lf 3195235))) (node (node (node (lf 2617319431) (lf 1116992774085738550) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 93464864161834) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1728663) (lf 113643491687329514818043960)) (node (node (lf 113809185431687) (lf 10200924184) (lf 113809185431687) (lf 113809185431687)) (node (lf 16913006772) (lf 801717703244398604) (lf 16913006772) (lf 16913006772)) (lf 1925349) (lf 141304359002305)) (node (node (lf 10671562903) (lf 9298113863140357341214) (lf 10671562903) (lf 10671562903)) (node (lf 13893181639) (lf 9445498667844487168036) (lf 13893181639) (lf 13893181639)) (lf 15906726059) (lf 3522871)) (node (node (lf 1026919682161262724) (lf 16643981370) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8191291231262545068174) (lf 9445795908718429044778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175145169) (lf 3277173))) (node (node (node (lf 9731907719) (lf 16107462768) (lf 9731907719) (lf 9731907719)) (node (lf 16443154611) (lf 1071984262045827155) (lf 16443154611) (lf 16443154611)) (lf 16711885013) (lf 17114833147)) (node (node (lf 5435957261) (lf 109961363914776) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705591) (lf 8707800028486463782924) (lf 69823216705591) (lf 69823216705591)) (lf 7852597349) (lf 3514795)) (node (node (lf 84122707067016) (lf 12885426222) (lf 84122707067016) (lf 84122707067016)) (node (lf 128107668906181) (lf 8781587017975575740452) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091597) (lf 3547567)) (node (node (lf 1908901) (lf 7600977402648716738632) (lf 1908901) (lf 1908901)) (node (lf 132505178595533) (lf 9445777898717966041138) (lf 132505178595533) (lf 132505178595533)) (lf 68727329169461) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 139651802185806) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 9445777915210640457808) (lf 64327403610181) (lf 64327403610181)) (lf 9298276040563618382004)) (node (node (lf 11476885643) (lf 1143993478645399568) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 9445795890026731372552) (lf 135801968418983) (lf 135801968418983)) (lf 1810587) (lf 9445872513900345131228)) (node (node (lf 12013756563) (lf 13690830876) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 6567806583544469602324) (lf 1581247) (lf 1581247)) (lf 7986798631) (lf 3178789)) (node (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 42336231399437) (lf 7010564482205951082538) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796814) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1335342) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1004407179904008204) (lf 1466419) (lf 1466419)) (lf 729111) (lf 17114783927)) (node (node (lf 112159649513604) (lf 131951059927056) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279119897) (lf 9445471633052583362572) (lf 66524279119897) (lf 66524279119897)) (lf 16980353237) (lf 70927023841393)) (node (node (lf 117110136283269) (lf 7084369466302363254814) (lf 117110136283269) (lf 117110136283269)) (node (lf 112713432342661) (lf 9445795896623801139220) (lf 112713432342661) (lf 112713432342661)) (lf 15638257865) (lf 3457327)) (node (node (lf 303139) (lf 116560447045686) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 9445588743135569625130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577380161132323209296) (lf 3178857))) (node (node (node (lf 13355786375) (lf 136350381572154) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 1044951123436044330) (lf 64325255864371) (lf 64325255864371)) (lf 2023623) (lf 9445854497302812360920)) (node (node (lf 711647915559436422) (lf 98966247473176) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35738356244535) (lf 8707664920497642422284) (lf 35738356244535) (lf 35738356244535)) (lf 1925351) (lf 141304224751857)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 8707664933691781955620) (lf 1646665) (lf 1646665)) (lf 16846250155) (lf 3359035)) (node (node (lf 10846928735012479320070) (lf 109964048269376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 936846584397103154) (lf 1712209) (lf 1712209)) (lf 16846332147) (lf 3408249))) (node (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (node (lf 12148056213) (lf 9445363544462503018504) (lf 12148056213) (lf 12148056213)) (lf 16711884953) (lf 17114816747)) (node (node (lf 9731956877) (lf 113259898847256) (lf 9731956877) (lf 9731956877)) (node (lf 34638307647519) (lf 9445804899425009385484) (lf 34638307647519) (lf 34638307647519)) (lf 7852564549) (lf 3293455)) (node (node (lf 118757524684936) (lf 13825065006) (lf 118757524684936) (lf 118757524684936)) (node (lf 7969930299079227113608) (lf 9445777891021384646692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135039063399416012) (lf 3424585)) (node (node (lf 3959808043) (lf 8855365006862502707272) (lf 3959808043) (lf 3959808043)) (node (lf 114912724066449) (lf 1062953972912341048) (lf 114912724066449) (lf 114912724066449)) (lf 139104933028083) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 3244417) (lf 155653) (lf 155653)) (node (lf 128654337392778) (lf 139651399532616) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080978823360118928) (lf 1153049056546455608) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 139104933028069)) (node (node (lf 13490069641) (lf 1144046259834699888) (lf 13490069641) (lf 13490069641)) (node (lf 34638441930803) (lf 9445471630853560107016) (lf 34638441930803) (lf 34638441930803)) (lf 1007711) (lf 14020102025499227553884)) (node (node (lf 14026940557) (lf 139648178307096) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117047) (lf 801718802756026382) (lf 140200686117047) (lf 140200686117047)) (lf 15638241477) (lf 3522841)) (node (node (lf 3959676955) (lf 17046683694) (lf 3959676955) (lf 3959676955)) (node (lf 1663051) (lf 9445831934216913190948) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 3490125))) (node (node (node (lf 1597587) (lf 286748) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 136355548954736) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 9445831973799331790956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523817079)) (node (node (lf 1946296333) (lf 105562780467216) (lf 1946296333) (lf 1946296333)) (node (lf 1107989974220161174) (lf 666609714423037964) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2056395) (lf 115457138711704186097745982)) (node (node (lf 46732801155093) (lf 16912449564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1614019) (lf 9445498659048394145812) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3326245)) (node (node (lf 2080612377) (lf 138550545711156) (lf 2080612377) (lf 2080612377)) (node (lf 100344827885064449117683724) (lf 9445534699940041080874) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 70926084202605) (lf 3359067))) (node (node (node (lf 13221601413) (lf 878301994975412276) (lf 13221601413) (lf 13221601413)) (node (lf 92487031301390908245950482) (lf 1004400584444756004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1777875) (lf 70926621122617)) (node (node (lf 43433863536651) (lf 864774695634042904) (lf 43433863536651) (lf 43433863536651)) (node (lf 11584834533905444192282) (lf 7010528436916257636364) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1827023) (lf 70926889590897)) (node (node (lf 954862087250813060) (lf 10603675678) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7822338331541218279556) (lf 765702100364902436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712081641) (lf 3391797)) (node (node (lf 1368227) (lf 9372062982216054931510) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 9445669807928862441514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194345) (lf 3285391))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 122607492333618) (lf 64325255864357) (lf 64325255864357)) (lf 5973385289) (lf 1153058410180968664)) (node (node (lf 1187857) (lf 9150404799263056248856) (lf 1187857) (lf 1187857)) (node (lf 35738356211743) (lf 1044912086343680012) (lf 35738356211743) (lf 35738356211743)) (lf 1925315) (lf 1157564759124345024)) (node (node (lf 1253401) (lf 100059450884142) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 1044925280483213348) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662989) (lf 3522875)) (node (node (lf 127005875298439) (lf 131954281152576) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523123217) (lf 7674701316454277955634) (lf 44535523123217) (lf 44535523123217)) (lf 2007157) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 7315218445) (lf 116561923440716) (lf 7315218445) (lf 7315218445)) (node (lf 696403) (lf 8781695118660283990078) (lf 696403) (lf 696403)) (lf 136905641205941)) (node (node (lf 9597722763) (lf 684626312090026000) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 9445498652451324379144) (lf 65424633258023) (lf 65424633258023)) (lf 614427) (lf 16980599021)) (node (node (lf 3422740499) (lf 10603446300) (lf 3422740499) (lf 3422740499)) (node (lf 139650863194294) (lf 6567779561946705330196) (lf 139650863194294) (lf 139650863194294)) (lf 16443547845) (lf 3490077)) (node (node (lf 1946329101) (lf 9150404814656219037748) (lf 1946329101) (lf 1946329101)) (node (lf 13893214411) (lf 9445498668943998795814) (lf 13893214411) (lf 13893214411)) (lf 140203907735787) (lf 3490127))) (node (node (node (lf 1409359877) (lf 131954482479132) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 139654620758136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8117540287063797563540) (lf 16712130803)) (node (node (lf 5167489029) (lf 8855337954478412857360) (lf 5167489029) (lf 5167489029)) (node (lf 35737953558581) (lf 6272631652368769122316) (lf 35737953558581) (lf 35737953558581)) (lf 6241820749) (lf 9445881521099734106334)) (node (node (lf 83418980840616371656237060) (lf 86865311285278) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 46734412161093) (lf 9002812830075578630164) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642341) (lf 3260711)) (node (node (lf 4362330137) (lf 1116992771199549494) (lf 4362330137) (lf 4362330137)) (node (lf 114912724033677) (lf 1062942977796014122) (lf 114912724033677) (lf 114912724033677)) (lf 70926084186217) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089971177462849698) (lf 950352991003951142) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 1777815) (lf 113643749955258445950943320)) (node (node (lf 87420906365067) (lf 810731499300438040) (lf 87420906365067) (lf 87420906365067)) (node (lf 11585104749883086422042) (lf 8707628891700623392780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 942183) (lf 14167680481138641338432)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 1630279) (lf 8707628904894762926116) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3408183)) (node (node (lf 10773348927598900822020) (lf 13825065018) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405666967695) (lf 9445777894319919530026) (lf 131405666967695) (lf 131405666967695)) (lf 17248952557) (lf 3457393))) (node (node (node (lf 9740205143287027277830) (lf 13826023502) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11363716797751741530132) (lf 134155384815672) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 5973286937) (lf 8523833403)) (node (node (lf 1140973577) (lf 1116976278525132824) (lf 1140973577) (lf 1140973577)) (node (lf 69823350956063) (lf 8707718963693170966540) (lf 69823350956063) (lf 69823350956063)) (lf 1597603) (lf 3252619)) (node (node (lf 31337759285257) (lf 475182) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595147973) (lf 8707718976887310499876) (lf 128106595147973) (lf 128106595147973)) (lf 8389501005) (lf 3440961)) (node (node (lf 1908903) (lf 9150666030031676768320) (lf 1908903) (lf 1908903)) (node (lf 62127843418129) (lf 9445588747533616136242) (lf 62127843418129) (lf 62127843418129)) (lf 66528306045013) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (node (lf 164933992267788) (lf 116562057658446) (lf 164933992267788) (lf 164933992267788)) (node (lf 1990867) (lf 9445831951809099235396) (lf 1990867) (lf 1990867)) (lf 139104664330421)) (node (node (lf 10403045515) (lf 6641539514444890226704) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 1098953083654176776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810643) (lf 16980549869)) (node (node (lf 10403094675) (lf 475164) (lf 10403094675) (lf 10403094675)) (node (lf 8657575999) (lf 8707601874500905631764) (lf 8657575999) (lf 8657575999)) (lf 7449944167) (lf 3473695)) (node (node (lf 86441664369572064459407374) (lf 105565196386356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893197963) (lf 9445588740936546369574) (lf 13893197963) (lf 13893197963)) (lf 140203773452495) (lf 3424597))) (node (node (node (lf 2483200005) (lf 107214463729710) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 950352988990685192) (lf 1974417) (lf 1974417)) (lf 778329) (lf 17114783987)) (node (node (lf 79174300680324) (lf 113259361976336) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524816023607) (lf 7674584201973245181964) (lf 66524816023607) (lf 66524816023607)) (lf 6241755165) (lf 9408965512754617893054)) (node (node (lf 99516071190661) (lf 1144001175226794014) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115943859833552900) (lf 1098959680723943444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282196222757368004680) (lf 3457325)) (node (node (lf 4362313745) (lf 112162400469046) (lf 4362313745) (lf 4362313745)) (node (lf 8117504253868195217548) (lf 8560145027595900534826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111225898279995991999184976) (lf 3228003))) (node (node (node (lf 4764803079) (lf 1116999922186387510) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 950363986388828202) (lf 1482805) (lf 1482805)) (lf 1827015) (lf 113643749955258445145505848)) (node (node (lf 113810124972175) (lf 1116976278525034520) (lf 113810124972175) (lf 113810124972175)) (node (lf 2064576) (lf 7010564465713276665868) (lf 2064576) (lf 2064576)) (lf 1990885) (lf 141304358969585)) (node (node (lf 10268893319) (lf 131951999451166) (lf 10268893319) (lf 10268893319)) (node (lf 13490512007) (lf 801730897383931940) (lf 13490512007) (lf 13490512007)) (lf 16846282987) (lf 3178809)) (node (node (lf 1368103) (lf 16912449594) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 9445804915917683802154) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17248952529) (lf 3342709))) (node (node (node (lf 10268778631) (lf 16107724912) (lf 10268778631) (lf 10268778631)) (node (lf 99517816152213) (lf 1153055659991761012) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 16980599027)) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 34638576082975) (lf 9445777877827245113356) (lf 34638576082975) (lf 34638576082975)) (lf 7047258181) (lf 3547567)) (node (node (lf 972861642219094152) (lf 1144019866924613678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595131529) (lf 9445669804630327558180) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590605) (lf 3195205)) (node (node (lf 15637717129) (lf 112163608428616) (lf 15637717129) (lf 15637717129)) (node (lf 114912858316945) (lf 9003074055346641010738) (lf 114912858316945) (lf 114912858316945)) (lf 112434676557187077582389300) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 100066497314844) (lf 1204363) (lf 1204363)) (node (lf 34637770743823) (lf 131955623329876) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327135043605) (lf 9445795929609149972560) (lf 64327135043605) (lf 64327135043605)) (lf 9150688575524852891828)) (node (node (lf 13624500363) (lf 98965710602256) (lf 13624500363) (lf 13624500363)) (node (lf 105015642742935) (lf 9445831918823750402056) (lf 105015642742935) (lf 105015642742935)) (lf 1826971) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 13825064988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559295) (lf 765693304271880212) (lf 17248559295) (lf 17248559295)) (lf 6912794663) (lf 3195173)) (node (node (lf 999903581552459926) (lf 113261777895476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 51132458639373) (lf 7674647268860702900266) (lf 51132458639373) (lf 51132458639373)) (lf 1144046262788374734) (lf 3359063))) (node (node (node (lf 11074084997) (lf 1597486) (lf 11074084997) (lf 11074084997)) (node (lf 32439284441139) (lf 950352989393338382) (lf 32439284441139) (lf 32439284441139)) (lf 680007) (lf 16577781943)) (node (node (lf 112159850864772) (lf 136349106503696) (lf 112159850864772) (lf 112159850864772)) (node (lf 66524816023577) (lf 747674507715854348) (lf 66524816023577) (lf 66524816023577)) (lf 16980353229) (lf 70927023841345)) (node (node (lf 810731505810817156) (lf 7527091324072197799966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125908377215173) (lf 9445831925420820168724) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803301) (lf 3506479)) (node (node (lf 319523) (lf 131953610063926) (lf 319523) (lf 319523)) (node (lf 8707854109071898083468) (lf 8707746001783609655338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577380161132188991568) (lf 3211625))) (node (node (node (lf 11208351879) (lf 136352529055802) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 1062965521945559082) (lf 29140480991253) (lf 29140480991253)) (lf 1630359) (lf 1153058410315284712)) (node (node (lf 927820697673220230) (lf 9150395792063801491480) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35738356244527) (lf 9002812825677532119052) (lf 35738356244527) (lf 35738356244527)) (lf 1990887) (lf 141304224751809)) (node (node (lf 10671546503) (lf 819754091852234798) (lf 10671546503) (lf 10671546503)) (node (lf 57729259987013) (lf 9002812838871671652388) (lf 57729259987013) (lf 57729259987013)) (lf 15772246187) (lf 3391803)) (node (node (lf 10847144912193109418018) (lf 9371846814931498893376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535523156041) (lf 1044932977064607794) (lf 44535523156041) (lf 44535523156041)) (lf 16443662515) (lf 3424633))) (node (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (node (lf 16443154597) (lf 6051198663690790535176) (lf 16443154597) (lf 16443154597)) (lf 1117012018828214424) (lf 2072701)) (node (node (lf 9731956873) (lf 116558433779736) (lf 9731956873) (lf 9731956873)) (node (lf 69823216672815) (lf 9445831921022773657612) (lf 69823216672815) (lf 69823216672815)) (lf 7852564517) (lf 3490065)) (node (node (lf 118757524668552) (lf 14227767342) (lf 118757524668552) (lf 118757524668552)) (node (lf 8560226109437932765320) (lf 8781713118765142343716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135037413930598604) (lf 3457353)) (node (node (lf 32438747488267) (lf 116561655005256) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178579089) (lf 1098982770468175928) (lf 132505178579089) (lf 132505178579089)) (lf 136905641320661) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 107212047613968) (lf 155655) (lf 155655)) (node (lf 128654337392778) (lf 9372026963314640552008) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080978823360086160) (lf 1099008059235991608) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 139104933028053)) (node (node (lf 13490135177) (lf 684626310076760080) (lf 13490135177) (lf 13490135177)) (node (lf 31339772796967) (lf 6567806576947399835656) (lf 31339772796967) (lf 31339772796967)) (lf 1007699) (lf 14020088513050675347548)) (node (node (lf 14026940553) (lf 9298239960631389061144) (lf 14026940553) (lf 14026940553)) (node (lf 140200686117023) (lf 1044913185855307790) (lf 140200686117023) (lf 140200686117023)) (lf 16443613413) (lf 3391773)) (node (node (lf 10671579283) (lf 1144046255204073518) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 6567806593440074252326) (lf 5302231115) (lf 5302231115)) (lf 62129856700463) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 1335324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 138554572243056) (lf 61027123585039) (lf 61027123585039)) (lf 134705007206549) (lf 8121147447)) (node (node (lf 42333143965709) (lf 7527172381168909221904) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107986125593821334) (lf 8707529812508821061644) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1663131) (lf 115457138711701987074490430)) (node (node (lf 29139004465157) (lf 17046683676) (lf 29139004465157) (lf 29139004465157)) (node (lf 1630403) (lf 801722101290909716) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3162407)) (node (node (lf 2080612369) (lf 139650057355316) (lf 2080612369) (lf 2080612369)) (node (lf 100344827939109294114947084) (lf 855777391849963562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926084202601) (lf 3391835))) (node (node (node (lf 11074183301) (lf 98966985719860) (lf 11074183301) (lf 11074183301)) (node (lf 100617462112403) (lf 122606552809508) (lf 100617462112403) (lf 100617462112403)) (lf 1827033) (lf 66528306077753)) (node (node (lf 43433863536647) (lf 918817891967795224) (lf 43433863536647) (lf 43433863536647)) (node (lf 11585104751532957909034) (lf 7231889365801174908940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2089183) (lf 70926889590849)) (node (node (lf 1237015) (lf 1144001175226892318) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 7010528450110397169700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016073) (lf 3506485)) (node (node (lf 1400995) (lf 12885426234) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 8707908131370195288106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17248952559) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 13423370312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325255864341) (lf 1099000916571226162) (lf 64325255864341) (lf 64325255864341)) (lf 8120901717) (lf 2056315)) (node (node (lf 9346855575561) (lf 918817891968040984) (lf 9346855575561) (lf 9346855575561)) (node (lf 69823350956087) (lf 1062926485121597452) (lf 69823350956087) (lf 69823350956087)) (lf 1925283) (lf 1157564758855909568)) (node (node (lf 31337759301641) (lf 12214255662) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729796874249) (lf 1062939679261130788) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 136352327729216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434513) (lf 8560145031993947045938) (lf 62127843434513) (lf 62127843434513)) (lf 66528306159701) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (node (lf 7315169293) (lf 131955086458956) (lf 7315169293) (lf 7315169293)) (node (lf 679955) (lf 9003074061943710777406) (lf 679955) (lf 679955)) (lf 136905641074869)) (node (node (lf 10403029131) (lf 83572547584016) (lf 10403029131) (lf 10403029131)) (node (lf 93694038668630720082395158) (lf 8707664918298619166728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007643) (lf 17249050869)) (node (node (lf 3422773267) (lf 376860) (lf 3422773267) (lf 3422773267)) (node (lf 139650863194270) (lf 738671706507608084) (lf 139650863194270) (lf 139650863194270)) (lf 16443547813) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 12080070708) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15772262603) (lf 801731996895559718) (lf 15772262603) (lf 15772262603)) (lf 140203907735783) (lf 3539279))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 139654889193596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 9003002018649834406036) (lf 17114800375)) (node (node (lf 5167620109) (lf 7600977371862391160848) (lf 5167620109) (lf 5167620109)) (node (lf 31339772813337) (lf 6567779557548658819084) (lf 31339772813337) (lf 31339772813337)) (lf 8389369941) (lf 9445881521099733975230)) (node (node (lf 99516071190675) (lf 954849988058660894) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734143692805) (lf 9445534687845413175316) (lf 46734143692805) (lf 46734143692805)) (lf 66528037642313) (lf 3309863)) (node (node (lf 4362330129) (lf 1144014369366425654) (lf 4362330129) (lf 4362330129)) (node (lf 130306155323533) (lf 1098971775351849002) (lf 130306155323533) (lf 130306155323533)) (lf 62129722695761) (lf 3514795))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 950357389318963242) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728711) (lf 113643749955258445950943288)) (node (node (lf 113809185431691) (lf 819738698689396760) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980123829) (lf 8781415867995595816972) (lf 16980123829) (lf 16980123829)) (lf 106994141370981130044981282) (lf 141304359002361)) (node (node (lf 3691175943) (lf 113260301500446) (lf 3691175943) (lf 3691175943)) (node (lf 5302198343) (lf 8781415881189735350308) (lf 5302198343) (lf 5302198343)) (lf 16846266603) (lf 3424567)) (node (node (lf 12148056197) (lf 14227767354) (lf 12148056197) (lf 12148056197)) (node (lf 131405532684431) (lf 8781713122063677227050) (lf 131405532684431) (lf 131405532684431)) (lf 16175177937) (lf 3482023))) (node (node (node (lf 9740205143287027277828) (lf 14228414548) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11363716796102272647188) (lf 140752454680632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 8120901657) (lf 8255332411)) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 34638576148527) (lf 9445588726642895208460) (lf 34638576148527) (lf 34638576148527)) (lf 8929278100447367282850) (lf 3293443)) (node (node (lf 3825410057) (lf 136347495383086) (lf 3825410057) (lf 3825410057)) (node (lf 128107132035269) (lf 9445588739837034741796) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091627) (lf 3473729)) (node (node (lf 15637733513) (lf 9372026958916594040896) (lf 15637733513) (lf 15637733513)) (node (lf 62127843385361) (lf 8707800049377184710706) (lf 62127843385361) (lf 62127843385361)) (lf 66528306044981) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 131955220676686) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728659) (lf 8781695128555888640080) (lf 1728659) (lf 1728659)) (lf 9298276040563618513108)) (node (node (lf 11476787339) (lf 86871082516496) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730988573316399126) (lf 1152996279987929096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1810635) (lf 16980549853)) (node (node (lf 12013707411) (lf 12885426204) (lf 12013707411) (lf 12013707411)) (node (lf 8657575993) (lf 9002749779680795328532) (lf 8657575993) (lf 8657575993)) (lf 7047274535) (lf 3490079)) (node (node (lf 87421577519247) (lf 109963242962996) (lf 87421577519247) (lf 87421577519247)) (node (lf 15772246155) (lf 9003074048749571244070) (lf 15772246155) (lf 15772246155)) (lf 9372026984762366017742) (lf 3473749))) (node (node (node (lf 4630814725) (lf 112163272884270) (lf 4630814725) (lf 4630814725)) (node (lf 16174817425) (lf 950352989259120652) (lf 16174817425) (lf 16174817425)) (lf 729159) (lf 16577880247)) (node (node (lf 918813498284261508) (lf 8855364976076177129488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279136281) (lf 8781388846397831544844) (lf 66524279136281) (lf 66524279136281)) (lf 8389369885) (lf 2105473)) (node (node (lf 117108257235077) (lf 98966650126366) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 1153002877057695764) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803303) (lf 3506477)) (node (node (lf 4362280977) (lf 9371864823832450269238) (lf 4362280977) (lf 4362280977)) (node (lf 8707800064226900869260) (lf 8707718980185845383210) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577380161132323242088) (lf 3309923))) (node (node (node (lf 2617368583) (lf 1335354) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 950367284923760682) (lf 31339638579237) (lf 31339638579237)) (lf 2023647) (lf 113643749955257345633878072)) (node (node (lf 113810124955787) (lf 810731499703140376) (lf 113810124955787) (lf 113810124955787)) (node (lf 2064564) (lf 7674647252368028483596) (lf 2064564) (lf 2064564)) (lf 1876163) (lf 141304358969537)) (node (node (lf 12282175639) (lf 136350046027806) (lf 12282175639) (lf 12282175639)) (node (lf 13893165191) (lf 7010564478907416199204) (lf 13893165191) (lf 13893165191)) (lf 16040943819) (lf 3211577)) (node (node (lf 30239724199943) (lf 17046683706) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125265038) (lf 9445831937515448074282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464107210014928) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 16644333688) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322573477) (lf 5460866824533992112136) (lf 134702322573477) (lf 134702322573477)) (lf 16711885001) (lf 16980599019)) (node (node (lf 10035389073414974177288) (lf 8855355973274968883224) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 69823216705583) (lf 8781713105571002810380) (lf 69823216705583) (lf 69823216705583)) (lf 7047258149) (lf 3178761)) (node (node (lf 118757524684948) (lf 13422362670) (lf 118757524684948) (lf 118757524684948)) (node (lf 128107132035209) (lf 8781695104366632828964) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063399416036) (lf 3293509)) (node (node (lf 1908873) (lf 8855355999663247949896) (lf 1908873) (lf 1908873)) (node (lf 114912858284177) (lf 9445795913116475555890) (lf 114912858284177) (lf 114912858284177)) (lf 112434528969722038816768052) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 107214597963804) (lf 1335435) (lf 1335435)) (node (lf 61027123585067) (lf 136353669906516) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632900) (lf 9445831958406169002064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9298262528114529304756)) (node (node (lf 1155085) (lf 819734300911386640) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 639588116658765836) (lf 135802505322663) (lf 135802505322663)) (lf 1728715) (lf 70927023726655)) (node (node (lf 1220629) (lf 14227767324) (lf 1220629) (lf 1220629)) (node (lf 17248559295) (lf 7010528441314304147476) (lf 17248559295) (lf 17248559295)) (lf 16040927463) (lf 3227941)) (node (node (lf 999903581552459918) (lf 116560312827956) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 59928551661581) (lf 8560090984400371990570) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788341966) (lf 3408215))) (node (node (node (lf 13221568645) (lf 136350381572142) (lf 13221568645) (lf 13221568645)) (node (lf 63225878454323) (lf 1004392886789505044) (lf 63225878454323) (lf 63225878454323)) (lf 974919) (lf 2039929)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 11511056563710617616408) (lf 9445480640251838119948) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 778319) (lf 70927023808625)) (node (node (lf 954846693886673028) (lf 100066161770526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853765) (lf 6567788577942053109796) (lf 117111478853765) (lf 117111478853765)) (lf 16712016101) (lf 3522863)) (node (node (lf 352291) (lf 136351656640566) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 9445615764733333897258) (lf 1695823) (lf 1695823)) (lf 132507192107241) (lf 3309929))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 1071972721200316458) (lf 64324987412517) (lf 64324987412517)) (lf 2023575) (lf 1153058410315284696)) (node (node (lf 927828394321764490) (lf 819738698957897752) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35738356244511) (lf 9445534683447366664204) (lf 35738356244511) (lf 35738356244511)) (lf 1892547) (lf 141304224686273)) (node (node (lf 12282224791) (lf 12080021550) (lf 12282224791) (lf 12282224791)) (node (lf 40136939708425) (lf 9445534696641506197540) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610) (lf 3440955)) (node (node (lf 10847144907794593103878) (lf 112163071557696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434573) (lf 1062947375842525234) (lf 62127843434573) (lf 62127843434573)) (lf 16577880243) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 17046986878) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443154581) (lf 6272559592575707807752) (lf 16443154581) (lf 16443154581)) (lf 778333) (lf 114852675792889672658419804)) (node (node (lf 14026940559) (lf 131951596797976) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672799) (lf 6051198666989325418510) (lf 69823216672799) (lf 69823216672799)) (lf 6778560549) (lf 3424531)) (node (node (lf 1269787) (lf 16107044910) (lf 1269787) (lf 1269787)) (node (lf 8560262138234951729288) (lf 9003074047650059616292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135039063399366860) (lf 3490121)) (node (node (lf 11476942986) (lf 131954818023496) (lf 11476942986) (lf 11476942986)) (node (lf 132505178546321) (lf 1153025966801928248) (lf 132505178546321) (lf 132505178546321)) (lf 136905641320629) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 113263388508236) (lf 2885984269) (lf 2885984269)) (node (lf 1080978823225868432) (lf 1153051255569743928) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 139104933028021)) (node (node (lf 7379382255801213173892) (lf 684626311284719632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34638441930791) (lf 765686707202113544) (lf 34638441930791) (lf 34638441930791)) (lf 679963) (lf 14020102025498824900700)) (node (node (lf 936828446616682632) (lf 9372080980121890029592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140200551833759) (lf 9445804900524521013262) (lf 140200551833759) (lf 140200551833759)) (lf 15906676933) (lf 3440925)) (node (node (lf 10671579275) (lf 819754092120686644) (lf 10671579275) (lf 10671579275)) (node (lf 7181279307) (lf 765703199876530214) (lf 7181279307) (lf 7181279307)) (lf 69826438094895) (lf 3440975))) (node (node (node (lf 1089541) (lf 548892) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 139654083887216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 134704470204565) (lf 7986896951)) (node (node (lf 5167521805) (lf 7600959357463881646096) (lf 5167521805) (lf 5167521805)) (node (lf 1107989974220062870) (lf 9002677717688710758412) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2056347) (lf 115457101795695841518534718)) (node (node (lf 46732801187861) (lf 1144046255204073500) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663171) (lf 7674647256766074994708) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3211559)) (node (node (lf 4362330141) (lf 918834384642457654) (lf 4362330141) (lf 4362330141)) (node (lf 100344827939109294114897932) (lf 936842186350592042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856913489) (lf 3440987))) (node (node (node (lf 13221666949) (lf 107214463778868) (lf 13221666949) (lf 13221666949)) (node (lf 133602945179827) (lf 1099000915631702052) (lf 133602945179827) (lf 133602945179827)) (lf 1777863) (lf 66528305946681)) (node (node (lf 43433863667727) (lf 10200776728) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751532957909018) (lf 7674611223571009454092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1826975) (lf 70926889525313)) (node (node (lf 3691192343) (lf 105563719991326) (lf 3691192343) (lf 3691192343)) (node (lf 8412670170696942895236) (lf 7231889378995314442276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579048063176) (lf 3522869)) (node (node (lf 1466531) (lf 13422362682) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 8781695107665167712298) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303419347177) (lf 3408241))) (node (node (node (lf 9740205138888510980100) (lf 13691805772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 1153044112099770418) (lf 64324987297813) (lf 64324987297813)) (lf 5973385241) (lf 8523849851)) (node (node (lf 1140973581) (lf 10201022488) (lf 1140973581) (lf 1140973581)) (node (lf 35738356146207) (lf 1071933684510556172) (lf 35738356146207) (lf 35738356146207)) (lf 1990851) (lf 1157563659344281792)) (node (node (lf 1677893641) (lf 1116992771199516718) (lf 1677893641) (lf 1677893641)) (node (lf 99135754527527676485877828) (lf 1098968476816965668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389533805) (lf 3375425)) (node (node (lf 1368229) (lf 138551351017536) (lf 1368229) (lf 1368229)) (node (lf 62127843418185) (lf 8707718984583891894322) (lf 62127843418185) (lf 62127843418185)) (lf 68727597867093) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 107212584484888) (lf 1335429) (lf 1335429)) (node (lf 164929563033612) (lf 136353133035596) (lf 164929563033612) (lf 164929563033612)) (node (lf 1745107) (lf 9445804926912800079934) (lf 1745107) (lf 1745107)) (lf 139104664461525)) (node (node (lf 11476770955) (lf 9150269686876188377104) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 1044909887320424456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825608356753915930) (lf 17249050861)) (node (node (lf 82814444134824463330082835) (lf 12080021532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581121) (lf 7010501419716539875348) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 3408159)) (node (node (lf 1302559) (lf 1080962874132086836) (lf 1302559) (lf 1302559)) (node (lf 13758980235) (lf 1062940778772758566) (lf 13758980235) (lf 13758980235)) (lf 140203907735759) (lf 3375445))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 1581201) (lf 9372063014101892137072) (lf 1581201) (lf 1581201)) (lf 9002984002601856041108) (lf 16712130791)) (node (node (lf 112709673787531) (lf 112159850332176) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279136309) (lf 738667308461096972) (lf 66524279136309) (lf 66524279136309)) (lf 6241820701) (lf 9445881521099197104318)) (node (node (lf 117108257235091) (lf 10603577374) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 936830091722686484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196226605860044900) (lf 3375405)) (node (node (lf 1946361873) (lf 105565330604086) (lf 1946361873) (lf 1946361873)) (node (lf 130305886822541) (lf 1153014971685601322) (lf 130305886822541) (lf 130305886822541)) (lf 70926084186193) (lf 3162467))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 1089970077883973778) (lf 116009885696042) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2023635) (lf 113643749955258445950812216)) (node (node (lf 87420906365063) (lf 918817891967942680) (lf 87420906365063) (lf 87420906365063)) (node (lf 1573044) (lf 9445498654650347634700) (lf 1573044) (lf 1573044)) (lf 1892581) (lf 141304359002353)) (node (node (lf 10268893331) (lf 116558836432926) (lf 10268893331) (lf 10268893331)) (node (lf 6912811079) (lf 9002776810074652622884) (lf 6912811079) (lf 6912811079)) (lf 15906726091) (lf 3506487)) (node (node (lf 15369412773) (lf 16107044922) (lf 15369412773) (lf 15369412773)) (node (lf 8781650092566125297862) (lf 9003074050948594499626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419314385) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 14228676692) (lf 84122371432583) (lf 84122371432583)) (node (lf 12148170901) (lf 1062972120357503038) (lf 12148170901) (lf 12148170901)) (lf 14564368585) (lf 8255266875)) (node (node (lf 44531361882121) (lf 9150449835259330035736) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576148511) (lf 9445615748240659480588) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 3350935)) (node (node (lf 84628054252196339615170568) (lf 139646432919598) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 114912455598217) (lf 8707800041680603316260) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639757) (lf 3522881)) (node (node (lf 1351817) (lf 9372062987713613070400) (lf 1351817) (lf 1351817)) (node (lf 114912858317001) (lf 9003056040948131495986) (lf 114912858317001) (lf 114912858317001)) (lf 66528305913909) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 136353267253326) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 9003056057440805912656) (lf 1744981) (lf 1744981)) (lf 9298276040563618513076)) (node (node (lf 13624270987) (lf 9664053264) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841255) (lf 8707908112678497615880) (lf 105015642841255) (lf 105015642841255)) (lf 2056413) (lf 16980484317)) (node (node (lf 12013723795) (lf 13422362652) (lf 12013723795) (lf 12013723795)) (node (lf 1441222253865320504) (lf 9445471637450629873684) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 7449927719) (lf 3244321)) (node (node (lf 105014032031887) (lf 9150485879449511854132) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679437) (lf 801734195918815274) (lf 1679437) (lf 1679437)) (lf 1144046262788374758) (lf 3490133))) (node (node (node (lf 9463472261) (lf 116561319460910) (lf 9463472261) (lf 9463472261)) (node (lf 16107700368) (lf 950363984375562252) (lf 16107700368) (lf 16107700368)) (lf 974937) (lf 17114783975)) (node (node (lf 112159850864778) (lf 116557896908816) (lf 112159850864778) (lf 112159850864778)) (node (lf 66524816023605) (lf 9002749775282748817420) (lf 66524816023605) (lf 66524816023605)) (lf 14832804045) (lf 70927023841401)) (node (node (lf 117110136316053) (lf 819741997492781086) (lf 117110136316053) (lf 117110136316053)) (node (lf 125907840344261) (lf 9003074038853966594068) (lf 125907840344261) (lf 125907840344261)) (lf 16712016103) (lf 3359023)) (node (node (lf 1297071879068286992) (lf 113261912113206) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 8707854109071898132620) (lf 9002866885365735079978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577380161132323242064) (lf 3342691))) (node (node (node (lf 9597689991) (lf 1597498) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 950373881993625642) (lf 31339638579221) (lf 31339638579221)) (lf 1826967) (lf 141303956283625)) (node (node (lf 113810124955783) (lf 7379508360984463310872) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564735) (lf 8560090967907697573900) (lf 1564735) (lf 1564735)) (lf 1876131) (lf 141304358904001)) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 8486430125394151096454) (lf 7674647265562168016932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943787) (lf 3277113)) (node (node (lf 56628540203047) (lf 1144046255204073530) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 855781789896474674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219) (lf 3375481))) (node (node (node (lf 84122371432581) (lf 16644595832) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702322573461) (lf 630578718380752904) (lf 134702322573461) (lf 134702322573461)) (lf 14564270233) (lf 17114816755)) (node (node (lf 79724190736521) (lf 9298077831044803428376) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823216705567) (lf 9445795892225754628108) (lf 69823216705567) (lf 69823216705567)) (lf 7315693605) (lf 3293449)) (node (node (lf 972861642219094152) (lf 13690830894) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8560262142083443769540) (lf 9003056033251550101540) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080994218402152652) (lf 3408201)) (node (node (lf 127554490237064) (lf 113263120072776) (lf 127554490237064) (lf 127554490237064)) (node (lf 132505178595473) (lf 9445831941913494585394) (lf 132505178595473) (lf 132505178595473)) (lf 112434676543674628493180980) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 13086703644) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 138552693194836) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762089264516544363790356) (lf 9445804950002544263272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298276040562678857908)) (node (node (lf 1946263563) (lf 100065222246416) (lf 1946263563) (lf 1946263563)) (node (lf 855784546461073558) (lf 6051198665889813790732) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056403) (lf 115457138711704186634747998)) (node (node (lf 29139004497941) (lf 16107044892) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105537) (lf 8781415872393642328084) (lf 2105537) (lf 2105537)) (lf 15638257863) (lf 3260709)) (node (node (lf 999903581552427150) (lf 131953475846196) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 100344827939109294114947140) (lf 8707664936990316838954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1974385) (lf 3424599))) (node (node (node (lf 10000375941) (lf 136352529055790) (lf 10000375941) (lf 10000375941)) (node (lf 32439284424723) (lf 950352989795991572) (lf 32439284424723) (lf 32439284424723)) (lf 974871) (lf 66528440393785)) (node (node (lf 25840603766799) (lf 139647641436176) (lf 25840603766799) (lf 25840603766799)) (node (lf 11511308765289750364184) (lf 6567806579146423091212) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1040479) (lf 70927023808577)) (node (node (lf 954862087250813074) (lf 9371765731446508404766) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 125908377247941) (lf 9445480653445977653284) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481) (lf 3162419)) (node (node (lf 417827) (lf 138550679928886) (lf 417827) (lf 417827)) (node (lf 44535523106831) (lf 8707800044979138199594) (lf 44535523106831) (lf 44535523106831)) (lf 16175194349) (lf 3342697))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 1098994318964588586) (lf 64324987412501) (lf 64324987412501)) (lf 9076798002143725928598) (lf 1121531563521933528)) (node (node (lf 927828394321764486) (lf 7527091320773662916632) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 69823350956091) (lf 855760899175546892) (lf 69823350956091) (lf 69823350956091)) (lf 1892515) (lf 141303956250817)) (node (node (lf 12282159239) (lf 1080962874132037678) (lf 12282159239) (lf 12282159239)) (node (lf 57729259986953) (lf 855774093315080228) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 3473723)) (node (node (lf 10847144912192639614982) (lf 113262583201856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523155985) (lf 1098976173398360114) (lf 44535523155985) (lf 44535523155985)) (lf 16846315699) (lf 3506553))) (node (node (node (lf 10268844169) (lf 17047249022) (lf 10268844169) (lf 10268844169)) (node (lf 134702322458773) (lf 8707529810309797806088) (lf 134702322458773) (lf 134702322458773)) (lf 761931) (lf 14020102025499227619436)) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 69823216607263) (lf 9445471634152094990350) (lf 69823216607263) (lf 69823216607263)) (lf 15906709733) (lf 3277077)) (node (node (lf 2080612379) (lf 16643981358) (lf 2080612379) (lf 2080612379)) (node (lf 8560262142083443769480) (lf 9445795905419894161444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999) (lf 3440973)) (node (node (lf 15704875170) (lf 136352864600136) (lf 15704875170) (lf 15704875170)) (node (lf 1080978823360118984) (lf 1098986069003108408) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 139104664576213) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p20641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4dc673477b8ef60c5a693c7f5062d19d633a867309d91de63ee87788e1b1dc43864d2582a202040b94d238c0218446534d218c62347e303865c990f19ac25f82f10c521a823adcc870eb5347631886609a3719ac1788ccc9a33181c32d4caf8b660f042af8cae9a2f13142c786ab0d5e18e41844d158c4a194a216c473085931a6263830718d1344e263858f01a61aac22c83d49a2302c4012441f8816107a1b4c34d06d11ce63e68739045932fe2388cbe8a3f198428f845e9a1f1b34376c62d0cb9001e00387ab0dd910b6309842c9a1b116c0b947978f5a1e5a3c2c7f70f09342e01b80b29a1312fc3118d08840b07141024d098b0616e43528c950f89341e32c8cb9190132fe2078cbe9a0b102c23281270bde12bc2104cb3881e32ca635c40f18d51f2e3e687ca9a07112c22e865c9a0312ec2b8869899ff18bc29a8658885312ec34c433b867610a267ec4c50d9a18b4356473f881e12e4309873e997f181465f442d881e12e42164cfb82a2131c0cc817902ea032c096806e8e7b1dc439e4cf98ffa33de3e6873899eb103c21647e98c9e0a8615087e899e7323c3b44cf199be193a64ec40b02423272677c13902620092676c38b09510a863f587d8853f0a7c22e82a099d719a42f48680998f331c3254ce98c72333a673c15519cb11cc0ba4ccf898a1b446674ce3881632762f3842081bb0f2c06e44918932124464e4ce18102310a66fcc410fb101be03b806f004933762f7864e99b705e40ba8039198533663a58cd78fd61d6a648c66719211d263fb87488f371fdc3cd844099ab18cc31b84ec8edf1dc43b74cd38ffa1e263e6878899a315c41fd83b6999f19c43564c2d8c4a0abc6164ccd847605ea216c1370859332e234852d0ca5328e25f82ff19453326614802487ab0fdc1ea4cc7887a0da2662c6310cb915b629d84ed0ada19d434c4cc3898e0c046608057033d33062638301193e31b40c28024997f12e4216474d8fba1d3263dc62f0c5613b23facc7b0fe932f626283050d5a129c0cd4cbb8cf219dc2764cb9882619dc2f04cb7881e12dc2164cb5881e10b2659c335085132c61f9838b076532be1c183b8995b103c2144cab822a0922640c53b190117f62fe860b09d932a63348680994f162c2c684ec994b11e40ba4ca38b061a8a650c2ad0521327e2638301193b05740cd4c9b88f231fa64cc187019606623a8c7710ea1325e23a85410cc132563fb87f4992712fc31482e50d41324625f862905fa1a82647c7eb0fd11e4e3f68c8d08411e463c986810fba1fb23bbc7910fd61dda642c479190932363ee8792991712fc33386bb18ee1a84644c7e9190f1fac3fc4c8582a205d2641c51d0d55320631684c50a6a13b433c858b0d5531fe0aa817498fb17e430184ec8e2b1eb438a47058fd61c1263dc7f70ecd31e60aa8639054531de35d8c758cce1a021cac395095131ce3168c718c1a31be238865c98db061c0cd4c6b896e0cd421545278a4e149422f4c698c721ab2633c4f10c8214ba127c4e109ca04641274c65807e02e2631c03f185202ca630c0f90165317e34982d284430a1c28b822098bb148c2cb40bb84e2196a05bc0b7001602ea62dc47902ed316622e817684ef071c13b4c578c8617ca128c1c704a131562ed8c1284ef045413b88a698a711d42a2865e844306e411081da8eeb1eac3ba4c51807e04ea627c08f0409311e1a98024982704545ffc1c7049d2a4e237845e8fa7011c21381408ddf011c62346638dde1f4a32dc65b0892198a374c54b0ae90ebe3748006848306ec142824086930c8c1d783488777070402283ba8e7f11bc21647038fc61cfa379c6f30e052826354830a93f3128c1db48a586460d2202fc05f08bd1f4635485968f6f1f0c3e84729838222922bec1c10af91c963f187248dd71bac394454f899a1bbc3db405d864a01741e6852106ad15362a6854f0951078e276802503c613b4012863b13eb057c15349f1838214342ed81d1001a093245ac73f0fc61d4a458c55103fd22ae19180490a1e0d1224ac3230092143c1a343bb84f207421dac3bb092a0ed23eac38f076d1c7602080b284071f5438e409b8ab6026c10148a78bb6093a452c50d0bb6093c00681d08f671bac3d984cc8afb0924125800d09a607422bcc57909a215f20dec1bd00aa085c0ee40df8a0e1a6206ec0dd0026037a1f1c8a707c622941f383db1169229e45888a511560f7445348b1916227d41ef89f891630fac1f289f087c70fb41f483e3141122b6549836317fe192460948a5915a22c41f088a4989b014428a81dc9527313454a86411525313632486451535312e04a82058aa208123bdc7db0fba1daa1b8c7cd0ef50dae1b8836b08bd28de51b8a3908bd312661a81a10703061c012437b8702111c1bd4c478646109c28583488aa715542a984a8988b11dc0bb4c4388ee05e2620c7eb0f2130fe3c987dd0e0d0e861c283a0987b0e4c1eb478b8382070c0fb46f18de21e2a1f7c4c306a20e2c1f783d08b3b177c127459b8b3a13642cd4c3b8c720c3261cc47902f105ee0c082c682e305ec2258170986f02641014c3582ae06140d04c338a02151a618c56f0ae613b2617c2ab05b230b611d829098571164224808506f911f611d826a8867102c219847d084130a604680910951309e27284d1008a0742612c1150499) (ReplayFast.packedGroup 6 0x37b628481c09bd7238449e81a9113d37a606981989bcf267c35e89a49bc3378445d4de58bde12ac6784de38656107a6f0c8ff035225526efc9010352255a3a8c7511001377623285e7095a33c23a2c7970e89376e2a7872299b30bc46164291828e08ec17886291a3633641484dd9810a05546214dd78b1e187a6eac70b0ec1050e25d8571076104fe0a1800d027d374e2f3864e8bfb18b435685fd0d6137462c186a48f27199c3c94dcf9ada0f0a6e6c66b05ea1a826e5c32709510d6e1ad86509b931b7c64b4dc78b1e0f3a6e2c53d0cb5370e2f88ca89b8318c436a83770606198435686b10c1636fe28e8cba9b7b198433c86770a3a14042764d6985ea35a26ddc041038114fe29c853f09d90dde36a86ec866f14fc19b83768b27151433045918b2616442764db9996a32b434c81350a0e0d126dbc18701aa06621abc35708bd337e66f864a8fbf1e743ef4db5858e1d8e3b187f29b670e3c1dc45d98bb2185a6cec4b90c0a36726d8c08b016536be157864e9b5b05540bc4dab99321f0a6d4cc310cea1a626d3c4b7196e10ac2f1832919450e9624483a49b4b02140b84da3810205c262cc44918b136862a18d189b3f142c1a34d9d88f232026cdc34d1891366623c85430cc1365e06880249b2b150c32d4d93868e141c1db4c818db232026c8c05b03c9363e03f81709b1b1b343388d8b8c5a1aaa6c4c11d1b0f018c0b84d8580fe05e2686c4471a19360e29e84ec998f1de43d48cc69b0311740bc4d7f82a205e26bec351080535ee19485e3195935e6183819a99e333c4210467d9a5219f26bbc3c119a61a7a6bac15d0c720c1c1514d7389460ee26b8c639060e1aca6b7c6c30cce35963118d649adb1e243894d6b8cea12a26b4c5830d45359e21f864e9ac7358c1be4d658b021a7a6b1c4590cc1358601f80b29abf30c41c683b0848f18d412385e09abb1fe46478cc09ab7199c311869e9ab3006c09d43af875e1c626abc013010d345615a8d149aab0d441e84d53807a0d0a663c5e70a5a331a0afc5050ae905660af81589aa31a2c2544d4f810611d42a28d3a873f0cac20f839f0f021e526a6c1671521352e1e18cd30d451dde255832b0eee107a6a4c6f10f9d351e08981989a63055c0124d2f8c46345e33386a08c3f0e2c1e746198c3e134c30c411b82ae046a3d3c52303c9001e00387a69a2719ac3504d098c721ab2661c5030689330625a8ca893eb07844fa4ca39946192a657c0490a1e0702651c43d06cd31de33886aa98930e141e048b1995a32d409c83448fef0e2c1e847eb8b060bec35241cf8cce328a0e6c1cf039a22923f2c6310cbd1f8e01c803d08551f760af805980b2117a19fc33f195905660ac80248fb719ec69847cd897a32ba2b6c5350ad91f0e2398d2e8f7f344c68b47b58d7a34223d8c15d19811ebe0ae8cc28f5b131c62447ab855611f21eac4c307a91dc625a8c768d4f070c458432f838a22c20ecc1bb03b1090e0df824283bb06ec0ee41db8376076a190c321065d0cc6190833086670c8419944238816108a210c40b08411076205841c8d4312fc35041938982064a351c4bf0d451a7e25f869e878f12fc35343c5897a0f1a1e1c4bd07890f0625e83c0839712f41e141b98372072a3b1c7710ec51d1e3b887468f471eb43d1479d8f5a1e7237dc7ad0df51c2e3d6870a8efb1eb43be47a58fca1e923b9c7e50ee51c6e3f2871a8f031f343c047338f9a1cca220c7dd0881043e3ee810e8f531f743ed479f8fd61e7a3a1c7eb0e851cc63f587308f431fdc3d047598fee1d6239bc7f70e6d1d963b287be8df31eac37c46f78f561bda3abc7c30ead1bfe3e186fe899b1f8c26643af8fc60eba266c7af09991e9e3da84cc8f4b1ec4266448f8f4e123a3d1c7a9091d1e863d1848e8f3f1e9424744418f3e11023cec7a108811bf63ce8440821f1bf40874d458a2a077e0dd81de9a8707fc27081fd1a83006c5ff4cb388de12dc6594d2582a2066a352c4bf0d490cee25c833a990713146414d1d88f23472655c4771a4931b62638c6c9897071c6554c3d838a312a453c1c7114d1ca613a872893e309d44f8459d898630f20e8c1c70b3907060e081d0868f0c8c1a345e18826178261bc1c5186d046e20a811a83cb070c0f241fd838a07f2218c40f086110ae207842a885f103c217434386460d0a1a2c32306890f4626183d086af0c941ab41ff838a07fa100c1c504010f4e26183d2879f130c1e743d789860f5a359c4c50d651aae26286aa8d5f1314357424d838e0932124c1c70491092e0e3824a984b071c6124d3f82aa30e20cfc4c7033d066626381988337131c0cd46ad898a1ab2358c4c50d6133f63388cfc99d30c0c6744cb98c6632e2627c1c5189d026e0e2809a986b131c61a4d3d829e05ca67fc5290cb5320632e865b19fe18ac2b645fd8cf219dc2c68c810bfa196a0d0c4c7034134ee1a883f506fd34e61c583b69a6f150432c419d898e067269ac30709210cee207860f0675320e31b8c829a6711740ba4d318d6a1a6c33386e30d0215042f1865e8e1f335c3874d2f82ea05e4097806e9933131c64c47938be21e4a696c0811a57054462147838f5a1e0a3c9c40b096a1e4a694c7970fe11e4e34081270f251dde3bb83668197032c0678024993b11b425a8c9c8fd3188c35b8667096a17a43f4868099cf)) (q (ReplayFast.packedGroup 6 0x256251bc45308aa115c2228a6f146d2cf60d888c88cc7198c3914b2f8e421bdc0324b2b89b215da537c20d14dd2c9e22b844502e92c0e0d5890a92df2c0c48a8969834623b2499c4c5098e10fc499896f12d12c460728b0b809e0192581c4c7128d2b6e0d9889495af06b40d388908be713ec2eb85f295ab01440ef41dd80aa088c0ee496f85de25ba568c16d00c9077628b81dc8ca307a4153443f898a131c328428f88f21982146c28f087e0a32148c2ad05212afe2c386a2955b188c35e869e950b176c126499193222cbc5b0825b17b126464c88b2704c22d5a4c8c25504ae2c424c5c98b04c2095c5ac498b96ca096c5ee498787ba0f844f948eb88e212e43028cac91c71adc69748d3897635aa1b9c3730a0600f41a348cd8226024c01248cb8cd635a2449c15d0602067a42dc5d704810d1601e850306e60d12284c5510a1215da42cc84f10ae1f8441d485381f2040c1e848518012005409e4847803e004405c484590ee14b44324017802e006466a483d90e621941f0886a9067003c059460f84760ab447540df8972183c06f8cac8e9726a40fc896486bb1d2c1ae8ccf08920b3422e86d10ce21abc6748989106608bc2ab89a9122225940fc8ba51b9e09546fe8b4503de05e2419cce9059a333c224874b13120d7422e822f109a213c4d4891112ca0bcc49e8dff18da373c4198dfc8e971d2c1ae8ccf08920b3422e86d10ce21abc674883d045e155c4298847108a0a241418b871b2207a40cf8b01150e06440758892908b155c5d28557050a192442881e903d605e44228bb290a7155c4298bfd17720a1442288311725214e1418847175d21462ab8b89108f211c4ae483f9136069449a483d86ba08ec667844908ba33a4489885710aa08bc45081a5035e250c6fe8dff18da20ce0bc807380f601cc012483183d205e23a5cce919fa0b341ae89a113a208ec4de435d8da219c4357835d0aaf155c0ff4555830624dc177874a87c715541f18209040e2b621f1cb5904162ab21aec8cb06ba333c2248ce9059a1b4470a845d0ce21abc67e822f046220cc466817902ea021403d81ef107e20c40a083e310b221443f0883c9063006c05989d1106215565cf8b41041a2afa1f1c633089e112433884c50972256c34c860f084e33542c88555080a0ee41f18bed173608245ab483f90b6214c3f0883e919b233446982ad1379234e46988e30fc223aa466cbd7172e23344bf48d580360502465c35d199e112467482cd0da2385422e86710d5e232c46a495b9852384405948d584622f745eb8be1172e23344be85ab04122f6c0f88b52919b085410d8b8d1b222c0a465c8cb17322e8c3248b9d03ea07ac0bc8a85170a05b414388e09197232c4b282af12b9232e42382af03f226a2423c1f913192116422884705720ad40fc8986908f211c15781f911b9211e0fc88d4908b211415a82af1195211646682b912b50d7667482cd0da2385467e869306ba2e8c5d088450c862e5a422ce1517422e5c419826304ca2d0458c88418a120eea419c98b13221f844b0435d8da219c435785bf0d2e1a4c667844919d20b3470a845d19fa08bc1ae817903ea21044e8883183f225fa1aec6370ce21abc2a585991c2a117467e8833027e0d7470f88310382210e421884516b60994585484584c60984595484397be2c941338b5286bb04fc27f85090ae602dc4208de1033e36441e58843040e2b4456e8adb15ae2b5413185b106b9210e5a98b55167a2d6c585828704ca2622420c84117c22fdc3228bf0908321045f7864317b52106324864117bd20ce2248e13195a141c010802319a920c64198cd5108221143f088309067210c42387e11065388e06985989c4300fc0a04e1f801e004466a474b8e96335c1614e1d896602b40c64d918a4636420adc0470049035622d815702b603541e84d138c46344a70dc3050195035606a802480930114024842a9c33137427185989c2f12241e04e13995a384c65a4e158496177c2ee86ac9c27011c09d4c6b88de31aa708c03f008610aa707c7a90ca5032e6ff80cb070337fc0cf819d02b60e02706c0411bd9382e04580da9c13112c22d837c9c0f0fe41bd4e05835e226a701c3551c0303441e8461b89c2186a66ccc870ea233626ffc18502ae066a08dc18502351d3e177814b126e060c3a7871503250a8632782a10d0d11f6682812708f937f6470823b11cd37ee37b87bc9bf3346c3ad8c8683970e140e54dcf835e227a698c9030d7a23f2607c8b90d7a22fa4e1c1af116d26ae0ad8d30931f11242258cbc8fbf1f7c329496d860a1ab24b3c6690aca1a0a49bc14b126d257e2708576928b373c0c9493785de30b2498c7a30fe11d1617681f9177109ae210874504d524ae11d87e0925315ac341447d8e8a11f23f0c2ed03f22e623dac5e90bce2672380c0450de714340e046518ca21bcc17f82f5126d1bce49482f712c5194617d82f105fa24aa219c6bd0b06303a211c52d0f690d7e1af89ab13860bd44b3435f85f625b4177893085f70be417682fb12890d764af81f9131d0d6e4818959035222fa0b7c40b06b61e3c3cc8c410f361bcc3ec816f06be19421adc40b0866108c1ae816f0e021bcc3cd87e106b50d761ae83630f361f5c3284df78d7a273a6fac46508da23ea6f9c46708c623c26f8c9c10d7a26ea6f7c23b113d) (ReplayFast.packedGroup 6 0x363c72147e38fc6247464684ad0bce1fb465489129d3700b40dc4d939b260eca74cc07b1c2304cc0b847f387e60e4a3f1c11d1cd224723d2c7a30ec10cf61c583f3076d012e19e87e31c22012402547818e121c343c087f30f49366e1ed8d9a9d2f0474734c4ad1cd1381e19a80811c0d3a561f085b89d271134254464f8ef6193a748c77b0c993a3e18782d09d1b06ac0d388c69d1711cc6c245d98946125c65983350bb214141d84e898b7235241e14d678872359a743c7cb0fdd3a1622e8ce086cf14b423487a906ce10f4665437187ce0dc2741c1ab118d3a060d3892286e312ac195852d06e1337666e87b513450dc623483708f7f1b3c3df4e7f8ce21b3c18486ac883b1d2420e4cf399e60c5a73ec35107ea38e267cc0851889337612987b50bde287a651ccf9045510763eb8cdc86e310743ca8c4106e21f646514d7b8a5a3452623c325188d1956255852d1bc61ddc620843d0fb2332a1b3c7a90ef219546bd83669cf710ec3cf4e798c721aaa327c6250566193a73bc4ff0a8d39d61c2881c925312c44944e738bce1a02038c0710049395633484b11ca9078629683e70b7105661ee80c7039501c60ac81e100e203441aa80609adb0f7406381931ada072a738c5290a5a27641fa846f06a2020c1bf47a1870a1e143d08e6f88763122175ce6f138a0bac4ea4e6f85ba0bdc4f4461789d2185a736cdb51951137e26b84df0a8d39ae26a84dd0a8d389626e832509c60c9c7124cf188ca33c26a6c08b00ae0362549c2a7053e18d45ff448f8882123a4afc0451bd90d4e1a98a92874f134c4af43a3874611fc1d342fd85fa0bdc17789c085fb275417e89a894ff29fc6a64cc386da330a734c46519c50f261e484a89ccf112422582a29caf112c22482a51c7a395a684c3031a11399626884e10c2929fe0b4816d14fd229628580431149398e4c58b311626398612a8b289cbf18e43584e5d888a12a26a6cd4d1661396e0668d969cb3396417b82ff12d539664ea82f31305395e0f0802499231f9c64a8c909cab24a40fc8e54925319a44944e558ec60b22729c2f71a25394618280d3033935f61be8d7d06f5393e1a883929b5f18946d74e4d87a60f5c1a884068c37134430d4e4b83f20b22724c7e302e51db616d8585062e16e43e5876c839716140e547a58d060e9624083a48ac717a42b2867e8ac3158c2b087a49c8f0c94208845e9c8b131420784b90ce230a269ec473025e34f2721cad712153906221845102e934ce2248d329c7f054c0304e3d838e070c1524e3b889e104c5ff82a49c730dfc1bc8503114933762328cdc9c6f0fac1ee88b2858f1fe466b82c6903b102c255879e9037207440d802480db04dc6c7406b80d60004036464d8c9a10dc32a4cd38d4a334c0e54d8582aa3612246c465091935561fa8d549c6b188c33585811aed38ce2558de29b4306d4448460f855e183a2aac23b0aa9259e25889668eef118c3bb4969834e25a242dc25910b51fae31487ea839f1ae40e74d1588da3452206c6d91b41043e206810e8d431afc35044278a16109a162c667058935e60ae8d788e03177427084db0b32177c359427f84fe1c0219dc46f06751a8633582df0c6f188c35046338c6e18cc65d8ca70d5d2a4e2078a929c6305440bc8c9900dd38be22a84a898eb1fe46478c749843179c6104809815a2022716c62d0daa0a3a667c3f9199d38ae19184e709aa11cc2158cad026e185a714cd290cfd12362f3848c9c4f11e41bb4b1590862ccc12a8b149c4b165c1eb4845908a21ca70fc22f1b7937f67048c429b9f07d40b84dbd9052069440643bf877e1e6a6c5c1a3105d360e0d7880c8287004400f80b301720fec0a14d6b903206bc4144d698e1a0632697c4c508220c945edc63917b5050e19183270285333e1918325010211dc1bc4c9387ee2fc2626c323064e12ec2b883b897e30c9c1928dc697db11e46904bdf88f21044192863117b7055422f4bd982ba0a9a5cfc4750b252166276871310ee216443186c110fe18b4262886308220c945ce847908be05445ab4b9d90322e6e0d88828970b181c23c8d0e96af2d5c414485989da1c4c43b885910960c6442b859f0d6a0044011801f00320b3443d857516aa1ae42b3887f0c5a1ab4253883b03f22e6c5da485989da1c4c43b86b50022008c00f801904a6215c5ff8319170a213c11d8b5510b12e1614f86310546112c5c24b9b85e60bb44178c9f109d2e4e0fc883a971320640d188288e270c9c192801f00321b2435e86c310fe218c43d835d060a20bc41d8b9317121c4c2c2886b07ae0f3c07e80d897271af443f86c910c61b0c43d835d10760c14417857f0e2602fc5c6c22f10191c4e36488630d7a21fc361887b06ba215c182882f030633a4427814b10760b5c0c9871319ee07e41154b89864e0c9405e80c707ae21aa1c9c0cd07260f4233ec6d31b151236256867d0841109e2138346858b1aec64942c3858a12341614b598a6e360a343c6b11b7a1ab233fc67f09021a1a4d6c5670b6d24ce00980b28693010c2838348887f1af44a942fb898a131c21f893316b20bec17989ac970b07ac3304b61846a22f25adc98312fe1af44be4b59898a131c49982fb087e24fa04ac09503f92d5e0d3882e837706ec6264b55838a0804271802496a7115c2228d84811f023c0fe4a6f834e))) (q (q (ReplayFast.packedGroup 6 0x1e64620843d0f0a1f2c38687d90c9a25c41a78353008e0d1c0a084270a06143c08a8b7704aa2fba1a9c3531962277a1a9c3e10b0a1f321a7c09d03190cde02585ff019a08cc4f182eb132611cc6c289af0c4a0abc1a98cca85d717fc03f81590bfe005c216804b0976033411989e30a5a363c74c812d05d6217c4318359069e054c0bc844712e23aa44ef838b1c010bae1f989df07b23a244b841738bb21fe2049ccdf0841012e06682eb0126012c4c989af13c217bc2328daf0fb2310468289148127005c45583f90bfe333c23b8081019a05640b9885f066e04cc04943379b4617fa049cb5319c2114422d815306fe0cdc0128539071e02bc4698093020d0d3e012838f015e364a175c5ff002e03340ac88ab199e217c1bd4017819a277400b80cd05d6264c48a89e1024e34140bf833b8f321c3470e40d188a2054c6644017819a27740688017069e056406685ff067611cc25c891513c626bc0bf83e7055e0d9c38887c912e21894234852d0ca61f5c3a4814b05f2064c149822303c103461a78159019a17fc19d89af02960dc406889e886e303340ac834f135e005c23483590bfe0cec23984b90ce21b3c6dc85e31b5e0d4e3eb8749126e27121a7ce8b0bfd0cee2168992802f033400b89e905d6264c02589af0296034666c89c4809717fc0668eaa802f0bac06689dd13b2264c48a834f135e1894157801713c211940938de4802f03340c781590bfe0bac4ee8915069e158c4f189af029605fc040899310be218c25c8d3d0676012c00b80251c8a2714177874f017a041c1fa88c2802f052c262897105f235b44ef80d11aaa054c1a98391002d0d3e73885fe85d70ff406689dd0bfe056421689e1069e11a46c7811d1c661e3c64a89e905d6344c4e2434f8bfe01fc06685ff02b210b44f083fd13ba08cc4f183e70a5a24541a784691b1e047471987950f9610744f1828113ba19c40c783090d6615fc2b485b2869f363c4d7863913ba10b44f084b310c22174234825302c60474719878f0f0a12ac4f1852d07ce0dc432a87770bd617941a782bd0ea61d542668561070e0e7a255c6710d9e14fc3558ea513bd0ff62ff8159085a033425583fd1156020423b8dad02fe13044ee82eb13c227a44e289af0cd6321c0a587f90ffe207438a8eac87fb12ac0bf85ff02b210b406688ab010211dc6d683fd13ba278c4d7814b1d3239f44ef897105f235b2461c9df1ada25c20b9c14f025a05ca1fec5ff010211dc6d68159085a063c1fe8e7f08ee116462c81331c7122ae06689d88fe7047420f47e98ce21b3c1508d230d551f8e09084208fbf0f841e047bf801e008409d45ff92d212aa29fc6710f7d0dee25d83f9010632cc19a85ff06f614e46af853e8ef732d4218846f115518ce31986ac8c2f0d0421845d999ae0b22255c0cd12290b9e01684f7037103360d380cc85c7320c73b8c330d3106ae15982bb11c103367418159035608cc48f852d019a243c15b82e71222189417183938ef6332a173c90f056e3614239890d123a0b9c2f78e90819b14b4412882908d213042168d8f1d3204b448e811d08160334488814b0c4a0acc3ef865506960d3448c891b07e60e2c1c98d9707a103362968825105211a46c28447121a1764744891b00e2185c06689190b3a12ac6f1857f0f2a1f2c0f046178fe601c22ecc82510520f641f0891b072601c2229c047084d10762248d80809711dc09a804a85531c6c0dc41cd838e070c15441ab8356114c2ec81a71ce224441598617123a107448781cd12320fe42ec8e7112220acc30b891d08ca189416e84770102338422d837f062e14a4707876a883b189420e8936839b0e5c0d38617123a11947388911056618940a585d905ba020467083170ece1dac3a487a90526194c0e985291c1207340fb46179ce2244415985d905ba0564216890f126e1d243b383168bb3069c48945639d0a39fa229c1a7122d06ae0d58969118d0a8636786711a0105663f189e711861f8c0ac8ea308ca179c25689c519821fc43cb8ea119c505663f188c313c205643f1863d0ac6114c75184b51d162764234806d132626bc4f185e9055e18942b382a088a70fe4229456382b21f8c31e84c107f63a2c2298ea3096a2764234806d132626bc2f482af0fd2052c3128daf13d21f5c3ec8c8f0d0212143cd834b069a375c4ef445398d604d409b8cb31c0e114c280861688a711cc25b840f18d60cd404085d9025e0de42298c4718520e3c74e41599d4e1f8c2b188ed1d4627744f084b50bce119411989e306e2276404084771d5e26bc3128171023a338c3c78c410f0a1f644b8864b02b214a469d89de9d5f179c4f183711d572764738c15519c1230e75387e312d2230a2b1cea70fc63aac47689dd132611cc2f4823313c6158c3f387ed0f0a1ea46c289af055e193473889df02b225c2756c19307060e1405e8d5513bd3aae751806d12d13aa61f08e89869a031c2c28e88928b0f841a680c712893a9e0d18ea29d4b15fc6cd4ea38fc624523fbc3f30fed30de2a88c36928b0bcc2c289449d3b0fe419a83b29d1b320c73b4e818f9616d232ac3e70ca9377602b80248fc71f8c7404dd388ca374a3f1ce8d0fc6069c0c78e43122218941598e9d123a3774750c11d1b1d3a7e2bf85b49d3b069c747818f00da390a3f1ce8f1d1a339c0d3818f0fc6) (ReplayFast.packedGroup 6 0x232c4ae46dd8ee60c044c986dd11b206c448746dd8ee60c0436e8849109635f464d84791a8d35f64878773060225744c982d7131a18644d2866b1cfd1b76663890e879f1b741e74773921e25743b989931afa23640d78235113535f66be83cf879e26823b9c619134a263417a815d121e12446ff866b1092212c18781b1198e236406587731b2e39fe4d08e330d4118666bc8e7d094e31a430c85c5133d18660ae8307033e18640698dff0c72167c151870117fd1866183815d033e226c487898d1cfe264c30c8e85835e236273fc89b0366243a73ecd79094e35c273bc639054d352e2c38d4a9a0f18b46834e718e7a1e32123c673048d107e090841e9cdb0bd46aa47e3895e1f8a2b1c60d0ac5314e3168c529ccb129c0cc4e4f99de32d2724c4b90951391623c87d69c8700ec0b84e3985ea38ce3fc8e0f99ae35520a2c14502e9382616b83168673129424c83f9067202c41d94e0785ea161c33583c69c03071c0e1829e95a303b45684def8d7e188c352435384b20d4a678c5ef19e130961268c250bbe12a2621c0851885379e0a7812d194937962f782b919e1378e2098bfe97b705440cc4153898a2f6a02cc15300b1377e732815e9baf13ec74d49638582085414489628ba705540a8830881a3053c06843c98ba608da0cbc197079137562ac85570d55374e07c81989ba3034c4494d298bce33046948e6899b3028c66c4d4782a205e471880fb1a8d372e0d788969a5702146954dc7834624ba6dcc92f034623426d7c1711a6607d414741d1860618e463c81d10d5922d623c859286a70afc45a8cfa866300ac278836308360cc41a985329b4f18c41514da182aa0a8a1b8c4b506e1365e64d8d3f007205026c8cc8912cd1e4618281511a4a1e440cf4d818dba067a6bec6df1abf18c46cc42c784760b1c6434d558302392a6a8c6691c9534f6334817a97fb0c6418f8bfc9a7731a421dc4a71af10f163cf878908760f12691c6691cd901d60a9807518851a7e33386b90d3d319e2d58c669a2718b43584c0b8a060d1a5f7cc0b17d22fbc35e89e895b702cc04681989213242456b8915034a228a484c90915b6251a484ce4312110d6e1ad88bf0d6e22f21adc35b0d6e377a67dc5d7048533d627d8267006606e2676c4f50371233614288cc99c71aec2d94cdf9bfe032c0378e1099bb0c141ae4cd99baa0632668c153019e0662664c88d036623b2663c89b0366264a596cb2d04c2096c5f04b2d966a09545964129821204a2645cc331afa101a62cc8a11bde226a05ac01f002202d2623c01d001e02d2619c475080d302e4f28a230d8228aa5f7c9e317d31afc3648a26972335a43cc49a382260622466c7250e062b5426582428f6b1adc3618a268c3318642248151060a066c42588490b9d1866487830506ba268c3d8830506ba233430c89a1079e05440cd84a70d6636446ff82490b8226244ce87b512ba189466082ed0fda2e445f487a9050a374a466c151060a066c25386b3094212646368dff098e11cc3b9845f00ba212462347b182a21b543168cbc8f2332f422485ce8dbb11e42e7c17902ea015c01c88cc8b83173c36e869b0b811b764d2835d05a9173e18285c18462379a230c415081e0502219c6971aa10f3e0a88c9f0602129c0c38185033e2a4c0e1805b0f622d4c0128bef007210741518bff049e136c1e78c690462165c4c689a512ba267c17a8432879f327c0c281510602061c0cf8a9300b6070c3d88b53004a2fbc01c841d05462ffc26d84d3049e05e42308447023a01f425286dd0a8e17042e783cf0466036a36ec6b5132a2634487899d095e1b7466e89a3084219a43c846dd8da21b744d2899f0a5a25742cb82f50b06302a5f7cc9f030e06140a88301033e2a4c02d81c30f622d4c012807b02e12d4e273801117fe050469982a28f630544180819f193e0614549805b038612643b9884b0f611dce23981351c91176e2ed824a8327060c0a582ef032513ce33886cf18d106ee27981bb06421dcc3934b3b88e633d229cc62f0c5613b463e853892b711e432e4937961a097c5b345278a4e0d5a2acc55903fd230e59d8c0904c22e0a455c1130275207620784130c391ffe1748dd088b7116c0cc47db83ea34723ebccfb030a38c23ddc62d0da636623d7c437191501f60aa8c4300fa1eba3bbc1550c6238f219fc60908e20cfa0e5c3dd03951d4e0d88da08e9f1b1c4b3471188c638ca234c4691b4d05be235816e8cab0f942dc464b881e256a2ffc463198d15b636c856c8bfb1b4c2fe455d871a15722f6c6051965171e23886db0c0a3312266c58f0999142e1b9803d068e142c32f43b58cbe173c2e383b48bcb18bc33045d9808a07022ddc32706460ee22d9c6670d05093620a84130499164664b84750fb5158e2388cb68ac3006400f832501b20f4229cc53b0cb51336261838b07e23a4c30f44ab8bda001a1fac3f51c9d10f62b98590884f10446e543fd87720ed41c58404873f2d445bf820b15710e3e20a841304a10e1e1c58e9307ad0dee33483718ace1a0a1b3c4c319d90d061a0842a86a71dcc3dd434f8ace16ea19bc5e70c950bae31c83030d6105661c583f11b8d03361fb8dc6809712ec6684017819a17fc00b82eb13260cdc4f085ef009608cc4f1852d08d20d640ac84bb1b1e047448a817f095e3414049878f0f2a)) (q (ReplayFast.packedGroup 6 0x40625a88730e260f641fc8e6b108a21943e6809d02020eb41b885670fe22a5c385816703191f361a6871306460c9c1dc855f0d061f9c3f787850f961f043e647b3903220a40c088730e2612f4433838507ba12cc3d9887f0eda21ec33489670fce1e843e0c58510751ece25e866b15591db64148cdd1b15144e2138513105220640d7823510191956644868288df337432a442b88de12e41918011004610ac4608cac8a27109c11a84270a261622326c3051a49109e4318427108620a40d88819034e34b44174615836622da189c6c10625109e1b288770c2a109c25c83230eda11cc65685e308560474216836510c61ecc3538e6b108a212c49382b70f82193442787d90e861eaa3b6cb9d10c51a9e27184e709d6137426a885910e5109e3d988730f66109c41e83ff120e0d94735886b0d4e161443283230a5a304441a832b106d1a9e1b2883d07fe39ac432852d1c323052213c6150976218c3d9890706ca39ac43584e309ce13ac26e84d5108a20f44398859124e131433884270d4e213c159876d1075249e27384eb09aa138c26e887310b221ac43f85950dca160460f490786ca21da30ac36510ee139c27584d509c613741b288630f661b9c483887310b21854735884510f63084437490790e60d9443b84e709d6135427184dd10b20d9473589071102211440c82bb1805241e27384eb09aa138c26e885906ca39ac1ff883d108a3062460c613027522b633484bd070a24c244ccb7f15ee081c5e8488385b6392a421c84310c5220625b8e2a908720340d988288f831044192847302a51ece4318829036608cc40646a789c613742cc8e7c8d3b048469446558ce2109a31ac18312890ef6296865486cb0ef46b583648b9b387c417423d847a210c12c825d126d0d961b28b8d10c515265c4882e877b15242e683bd0a270c6428945cd877a16266de882e8a930d944314513803e00640a880db033d141e36a8d12885f11e46c243bd86ca08bc431437f894e1a621b2c36516ad050e0a18c4c86cb2e6c40c88291bf606cc406431385be19ac2c086a285331834239842e847b210c58a825704b62d9a112caaf1582082457240e581ca18e411281eb0d3a08f404a869d144e260c2d185a5178908f6118821d13d1089614e86390d3a11740cf8e5912b108764c182db13a906fe25c8cac81cb18c431c831303d603940df869d0d4e08744f786490c86317c5e4421d8c7203940df869d043a18e43188a2a843b1a9c0f5863908ba1124324864317921a4c0f48231151205e43da816d120d06fe34e821d1305039607281bf043a1a7431c898281cb18c40f583130d3a1ad431c86350a4a116422481c3187a15446278201003e13b40f485070a0a0df40728299046227bc11e89da81cb2c145718a8f044a03944b9822f11310a6635a85a5145e281411ec641115906fe31881eb06261a7431c86350a4a070c5d485a5037e08f451788830c8213b42828bac847b07ac11e41bf83d62ea4189869d037e08f62e68ba7175218e422c844903d208c4543837f06ca276a0dfc5490b4a144c14c8b97037e1a7431c888113da261402d81e703d208bc5a18a8709ea00b446083bd0b121f0410187b319da08f44eb48c19182382c56080a3124d261634e85a5160208944c24bc5843a2f12231cbab05822f72079c2631bad01ae079836500d50cde231852d066d238e35b88e30bce3572672c13719c938d63e1897a9c0b262c5984dfb82a21b726f2c4bb06cd1d4617886290ea2321a6a4c7fd0f12366a171c67105c5328608f84af1bc9091e30082469893002c0e047518ea2051c11d8ca0885f04dc2174c45869a0f6c2c281e11a9231222b1c1370ac52ab62c08c45155924c649889669a371f9c4b34cc3823a34a2622ce351cf61fe2615c3071cbd149e6618d5302e1012602486f280bf017c2934be78162302a455c31917cd1c56314866b1a360a563ad83c683bb19ac1788629199a335c3fc83c70ec21c543ae874d0476052c0c981dd052908b615281d3045914d631785350cc11efe22e8c2b010a1bbc62246ed8e9230ba27fc4b9081e23ac3028cbf0cb631bc1918503008e1efc22a862f0c5622ac276867509fd18ee26d863b17fe0a8a23ec4b908e21814640415b8bde0abc23e40758102338403a8171029e056a343c305131e1a1c3764dbf86320d720b0c019004605847234d7d86060a9a6b1c98f0cc133ee3168d131b7e1ab2661c04706851cb60cf819d08ba129c4b64427803e008c0c484268df3069445b45bd8bf6329a27fc54d0d31085e27f85bd0ae906f612c8cfa8193085c02a81bd01921be4396415f8a9616fc0af4c618a9616fc2bb49998756330a466c4731959042608488cc932b022c63046638cc6375a424c5331bf601a23b9c27b0de51b7603f8c388c3311d46b1459388ea18c42c941cb8c3226944c686dd03960bd44ae46dd8ee6264c1808dff02ba1b744cf8619134a1ad435e89a11b4e18c445382a7079f07ac32d41cb879e236448781cb1c090f3e0ae877313260c040cf8c9f1092212c1e741cb92ba1b744cf8619134a263446587fd0f1205743b989930602067c05e8c9f0cd621244258dd1019635f44cd899503960ce44cc4773931a18644d2866b05be1dcc3fc8cd712ba35544874d7d817a034c4cd83e1069a352a3b9c6dd133e18644d286c1131a) (q (ReplayFast.packedGroup 6 0x296a026c40f027e11442218415028200e40bc40358826094c1308255147e304c5264027807e1182002c69312d100060e9800104a60d4c0784001881e009c39086f7000213f427b84fb09ea295452d8a5f14b20d241b98a35146600c402880ed00ce01941ac816b08a628fa000c413082a0004140828504a22932000c005146a009c06e8a55006a1c8437b87190e4a000402681f51466014456a851714ba0c642e1823701c6040c033836114ad0136250849f089e11442498a590a2a351456a804d00aa28cc51d808b13b603dc06d8e3d06320c2c62384cd046d001601380dd14aa00d4390871f0f6e1bfc38c87030e4a00040778775000a297c0ec8a4d021628fc0b4818b0251042e01c827d08c1001616b81d3146210242278451025628fc0ed82a5149a0a140de85d710b6042c002810d03be145c28d82170a32297420c879d0ec20b243348c5714c20c6c504421786660e641cd85f70bea19a431f8647091d076e209841504de2ffa095c1690316106c09541d9882610541388bfe81df009c06e8a55006a1c8437b81db1465037639086f701ba28d40ec87230eca000420780ef042e28cc1b9836f1aa629646cf83470752145452f84cf09a2296c3228c670a5e29842cf85a10fa2297210bc03103b7014456841d9807a011c5198a3f00a203b44c240ef81ba28d40188a5703b200f40238a33147e0144077898483b3295c51a87230eca1c8437b849d081e124c0ec8a590a2a076c1ac8d930685076e29885330b3e16c42d685a70c8a298452d8a5d14be1a3428286e883b3103c1b98c0b14660d64028890681bb1c8c3b287210dee103c02181d914ae037452c8373181628cc1ac802d00a205b403441d98086103c4cc83ab14b222941a1851514be0d64322853281bb103c1a48a5b008614542d685310a5e0d643228d9f14bd009e00084a108a203740dc8027005a00c45198a35132a03fc18c8199121103760e9840f089e114427784fd09ee13ec27a8a5514b6297c52c85c90d2615e440e82171bbe0ea41388a5d0cae295c1528a4d14c20a142d489ba8003074c207844f08a20a9c5298287000213f427b84fb09ea295452d8a5f14b2172434989bb0af2085c6ef83a914ba195c52b85a914c10006000872b0eae1c9c38d844f08a2074c15380f114a60a1c20784150372009c0198a3f06220af40b1813c8003113c22881d3054e03c45298287081e03743818719000235140ef8a59099206e401a802d14aa0dcc5194001881e000402881b919da28cc27e8a5906e62952078c25304aa093452640dd94a6088452e8287089e11440e982a70942127c24e849303b2076c56a821f146628ec07d87a11086037451a8a5701e2227a0ecca53050e113c22881d3054e128424f849d0926132c1c78a4d0486090400281d905ea0b6c1798939063e1ab43d0893e92731284228819b12710e3e227845103a60a9c1c749db806e104420a808b1bb9275e2218e5c930b00b4130816b165e06e24b9c4b7076d042608486f492d3141440e40d98032007c06c4945980230743248c16926f27cc1f588a892630c2473c830c924f30ec184490781de019a460c75311da228c0d789148ea71d4c66488c690d7325441e41bb805e06ea3f4c1430fd100a60148b1090cb12d4671471585e21c52396c3050e59212e0aa8e76883f119c20f48458c7237522f9c25d0be51ffe36087fe86a710541a942178a96085a421c0f71a991f8e23387e2907b1adc6ad42bf864e0afa41bce2501c10cfe25b833e8eab2fc407045ff992603822c8cdc90b21078e70081e28127119404945618d8617fa1c3c4c3070d0d4e2288e3a857f158407042a9895a370a001c64509e20d4c15f800305521d5241ac279008a04ea415c0371b6120260b580688ff709c408c88a6849f093c2a947d996d22d8c3208b668f9b22f40d789228f8322e447e81af123d1ece44d8e85121d0d0625b834085132f741448bf88f43131c254845103351e6e25d82d48d4b02543524779835e22ba3b6caa3154e0964550471388a212a2368c09506321a960ce869d830e07f22cac15d1525144e28989691d062452289c90b167a251a237c6710d9e1aba215c4791afd109e43d86b710fd0ef60518808802f005c48440e181c2215a1d6c625028e1e6a1b4c58705d21a921b2c0a715e1059642c882a81c30d9407088768203131423740e18a2621ac43987c11052038443d84b50cd204040c0851310e61c4c1b2886b097a0594437888110ce0f743d08d1a82cb20a4070887b096a04040c0851310e61c4c1b2886b081611942f38d29115a330408e88670fe21df40b28845107a21946c3836881c3040428988730e2620a4213886b01c221fc1d6866b0b02359443787fd08e610b43e5884b1bf2213c6c2880d077a376443240e190e621ac271801f09ba00643688cdd105e166441d80e10b0a031c58343ad9052144c4398713084e21ac43f866b1aca1fe46208d0507590596667880d034a34ac41741019052138c28988730e26109c1b2886b09ba2064080876d0b2a21fc33586230b0235943fd8165085621bc65083ad859a212a0b2c7790f5211b4439871310d612f47358845107a219453883690ca60d340b28440820321ac21385130f662064414818110e61c4c1b2887b0cd21a7443784b71b0621ec191832709c6135408085750761) (ReplayFast.packedGroup 6 0x12e2b884bb07f6012c5f383b08adb0f5c070447b8db215b432d43398c7205742638e1b1ba235e419c84a108f516860578d1088b708d445b43f782ba0c0431882a71b4e327c0c286db059a229c1e7429d8da617f41b9429b80fe35fa02fc29b053a017a1eac15d03310c461058a90844b0c445d58225040e2d921e9c0d307ee0f4c1ea84a508b502e605c8e2086930d245f08b5d04c62fda1a4c34916d20974604451b864e146a2a9c2fd127a250c17889588a73068c4a7451b864a146c070447b88f6017a281c5031cb224bc17a89588a6712f473a40b98036003405c4531881e3922297cdb91219146e1fb83d08a33244c078c0f11285145e007802102811446093833b1a09143e23c853518fa14e44ad41cb83960b34487450d802a00240a04505824e12bc5c88d048127049c04945039cb2250a280ce011ba2038406540938bde024a024c473009113f654982a7022a34ca0e5c1cb059a08bc41f43a387ce0cac1d141cb859a072c11787b289df13bc0b38169150d13be53e816d1635133e01b882b15b5072e16681cb0632321421580390db637fc0a08605044f07d432d41cb899e0b3427784fd039617044b041cb844e072c4c4422785ea054427a81f90cd60a0418c8dff0336067c5d2824902fa02f45cc82c9050a1d7c67b822689fb337416689a489df0c6427744f7830205ca27ac1fd012a02640cc44f197160a145d741738cd607e417a81731b9913be166895d02a2066c0be8cdd099e0b340fc89a5134219ac17a81730c6d133e166898c837f00ec0f986f30cb5012625c8caf009206fa218c4b9086113362668b1b175a097c5cb44cd899a2c8412b8ba0899b099412c8b1889970eec2698c12899307fc0fe84d11891127e3188d03054d1276226823c892b3984702410b965a042c58b4493871a234a247c01b001a02ca226c00b11a9110e01c813a873700bc1cd42679186099c1318265162d099e59a826716d1106626884d31a820802209c1f905ea2c72204c6630be50f2627f813e875714346dd43a988f233121cdc7fb09510e660218c0a871f199c63a863686fb060469143738c5a0154356436f9b22321a1b1c1511b0234921b0cc8f06e10d7e6a885670eb21f9c34241078496176c2ee895a807b129424c80b107e6034c1d9803d020d01ce039817086b7017c152435395ba2d741038ba28693095412c8b8286671174224810502f10cc61988333168a082c5584333841a0824561433195d62dac1038bb486230894105820d16850b9e47f81b112410af66148c6485732eb45d7864117510a1e23a862d0da634da13ac44f0aa631ea128cb590cb5093661f8710848711e468f42418d6617143564221899e2caa10fc9fd0656286a10bc5f90bc1077e5df8af1040e2dba0edc579183507660d1881483a32ff45b6825517d506a60d488c88387068c4a941bd9b62002470541bb834606a60d2888c82d706bc44a413d824e09aa095c2ed125d04a611a88ba821b08bc45d410b96d2095c5ae41098016356207bc1a5114103ce19280e10bfe03642c783d681e3068c47340ef8632141a075c1a91121037615c81230bde2cca045c5030a0232b2035c1a312ad01a642581d118f20454032c1e902e1015633882d480a31164358404f834e2552026c30f0a2500d6170896a8067069c4ab402f882a378a015cd8f0a2500a633481810f4a0b22000c02914660004520802f04fe28fc01581e703e2292c5278a5900a214540198a5506c6202437a872503be0a0414289f1149900ce0288001148209fc51f802b081e1254657835904a609d44048109149900be01480011482113c2218a5f0066079c0f88a4b149e296432f84f10c8a00bc28783ba805f296428a8a3300a20004520844d088629541be802f06c614cc3dc87bd0e4a1bdc0ef8069055a0a144cb8273149900ce5278029146628fc01580011482103c0b581e703e2292c52c80510a2a13c4322833114aa12541ac8848805300040f78a4080030004527400586c606ea001c5bf0a961662000c033081e1054014803f027a2654002827d14be09bc250849f089e1144000831f06320664530895b14a61ab4151864306bd00060148033007e103c20a813d009a02cc0098163000a09f452f84fb04de293401a8001149608dc0f481eb0b3e28cc52c80f30c8a000c39182810eca0794288852e809b114422180ff02f100ce01480050002292c25084511c8201340198dd30a2500ce0008a4b000a390451f816903d228cc0268033006a113c22181eb14b233b439086f700d6295c1e48a610cc20c5432488ee809b128424f844f08a2110c166831f06322984356819b045e0d6c0f586611bc100a6002803508a2110c51a8031009a28cc02a8a5919da1c8437b804f147e05dc0b58a35005228ec51f818b01da01ac0328884809f2964519844f08a2110c13e8a5f0cbe19140278a3b02f203b40b6806b111e019607e8a5680ab00040f58a4a809f05b4014404d800207a452540058002292c00281e9146500160268a3f006a000452584510886018c0b58177000a07ac52f844f0886296432f864511b5001601a8443009a11440318177147e05ac01980011496001452d82e70e421bdc02a8a35011628ec02780eb00c9022e03181c308221054226844300b6022c012804314aa07ac52c837d06c6235a02ac005041a))))) (q (q (q (ReplayFast.packedGroup 6 0x2020c5c6071b1a19c4214856f0b32320c32d40fd809a06c407e88fd11ce0a3448086cd1b1a23441b7812711b2181c0c584170aae07e45678bd508362ef462983990cb50dbe46888e711c2105c187855703f22c8c167826f10a22e8c3d384f0851b238447382d90c7e2342134c0d30fed03f60d88307103218b40ae828d11e6073469a8e7d033e032c06980b103f6166407e8268851b06c41838cfd02ba12bc205890111fa239c0c088ad11f2034c0cf42698cf20e346b8854b076d07ee29182a683bb23f4363890081af36dc06b80248293052450d41db870a0f742598583097e0604465866b08b5052650e81dd03b61852092c269051a0b0c336866f029205346b3812503ae07ec25541db83ba0dbc4bd81db0d9226e40d3894f05c20acc31283170ed61ea46658d2d13f509a60c082e1047630bc66682690f560a341618149029a1204336866f09f6075c0fd818d0062001a1b7c1dd0c2a0dbc0ed894f10da21bc0348379859e0a5e6c284471b1e01fc0aa8c991d3204b40658e57004a0a5c067806086df069c0ee43518ce21b9a0eec06913c1076e03489e1036223ea034c91d046201a20bfcbdf06c501a650d89cd0bf201a40ee8a0b045e22dc0bf8cdd03b6288435e8a1d10da21bc30041db86a2076c1fb89b91bf218720edc35107d6054450e81db13720bc44bd8423188627ea0edc5f512f505fe0ee8a0b045e22dc2fc806902fe0de40ee85f9141622dc1f580a503b6321408e8a1f030212cc2b287810319076e34d8a0b116e0fac3708a1f10da21bc2b2836f03b626e403e840682ff05fc1f580a5030212cc5108a1f10da21bc3268565030a061c3c0818d023a01ca1d2ce3311950de635c8a1e86a33374510417f82fe28743618a1e82ff1ec4510407580ee3842034c5ff143627344a785f900ea01a44bd858302fe10bc4dc8715039505fe4bd82f70cd6287435e8e331ca501d650d89cd00d2077450584b30cd601d44a8892d0aca1ae43418c89119501d60ee8a0b0cd612cc4bd8a1f039e159435c865480d327342ff8a1b129e2884034817f03ba282c4bd835d05ae33a4436886f1372052c6b68a1300ea0206056856903f2084c39787350eb21e0c1d285c280eb17e40ee8a0b07b2124c23b808106a20fd403a837880d327345108a1b02fe17e40ee8a0b0a721ad44a78069060631e411c8a1f12f619a41798db512cd14e62fc817f03ba282c2aa80650966287c4bd85390d86287423c83770bc60d7a2aac5f900ca05fc0ee8a0b00d3287c4bd85391ca901960aa8639060635f463c806500d114e64a782ef1371124e1f389fa88b71fe43fe879f0f1239ba1e2c4bf070a161c55f87f9078a1ff20bfc17f03022502201ce4d08050ce602a8d0883bb0ce435a8539123a0c3c4e685550c7a116c50f85d713720b344ce85e114361b2c24986411006253c51086eb03b917862eb89b9139a0b344ce8dbf14421c542c1897a88b714e42aa891d10de21b42f0845b129e180618c83628be712d40c08cd91aa1178619c8539139a247425a85550302286c35c8a210f62389c4a7897b0bc60bcc1afc66906bd155619c8a1d0bc2287c2aa8a210d7a08c450d4555939a3374674894f137225ec0fc85550395178629c83390d6a21b44378a1d0d6e288432b891d0df20ce436186628a7317842f988fb123a286c3008a1f0a7227341fb8cdd13722884148861d859a2672300c91d10de21b419c86b50d72288429c862d0d0d17ce48e833911f617cc50e8a1b0d861af450f8647144117f632d862b0c390ce64e6831f123a18dc510863303020ce450d8601143a357c2fe89b88c03247431b8a21030218022f0c2350bc1198e11a8a1a8c6f0ce450d86330dae18da32bc791129d190648e823519ba17fa31bc91d10de21b43c8894f08b7069422d463391f60ce450d891d0be708d44e1436186e23a1c4d64339867226e448e83610be628821b0c66b1bf20d822f9cdbf067218dc4dc4339867205542f98a1d1936175c16a827d04de0ea418d8da68be724740c08641067224740c0830319d218cc63c4339923a23ec19c89b90cae28842f9866b06c3321c0e587f906c2287a32bc91d0c6e191e66e85388c6f18dc48e433991f6247419c8647144219ac0d1894f07ee287c1b887e7192a232c4bd4647923a21bc436830319d21b542838a1f05aa15fc334856706e237043f78e670f9609c467f85b4867324740c08a1d067219063008a20867323ec48e8639035e22dc0d1894f02ba0ce46be463f830212d42e24637943e19a41b887e70eb2170c4bd4633943e08e433483710fce1d6416581f912f51806311817312f517fe37c894e8bfb143c4bd45f9923a23ec0d7822f116d17de71c88ca8beb21bc43682f5034a253c03e89fb07da108a2f9c8fb14421d444dc45e1916e23ec0d7891c8baf34fc36d87da8a6b131c3bb8bdf1c89143e314817280cb09bc0324493990a10ac01c84790a6a131c25d8143059a11840a08021030a3204287860309250ce6181863902ba07346e880e1067111ee31884bb02861b6469082470c0e112c71e847a8b8b0dec3b18d5085430a8430086110ce213140a1857109761fa43198ca7089e3354493838d0aba1a7425445c385da35522e0c0550cf901ee183863913ea05440d087ad094201ec0998d0d02a516c636b87908b5b12ec2d3c6071901) (ReplayFast.packedGroup 6 0x387447985ed11e20a3447c83f3071603547018c9919dd0a362c0834d07c235dc2db847f041606320eec6c1096a0b12088c62d03622384238830f0a26145c46882e1051a0dbc02a83b51202077425a83170ece1da43c28c8f070a0444479874f11cd0e1648085e31952239a088c4b7081e131c7098cb3196e061408888f109520d9c22f838311f20d2c1c2428d836218b463886cd12021ad4146437d896a0df21a2cbfb16be09745eb42878c5a1b4c2e08287087216f214cc4790c1a04dc2b1829902e234cc1a2443988e2182429d8658868304d41a0441b8b0a3a5220bcdf911b11056238860d1c9d0d161a2865e81171834458808b0fc910262c38d49157d0a261448b8e87eb27540fc8982876b11c43028d0e870b16143ef42ab8c6231c202bcc951a2d00ce1cc805707ea015c027805710ea21dc019829705cd00ce02b8033061e21dc43a81b305ce013c45d815119320c2c66f4243861e0796119890882af1b64121405780ae0c3c484823302ad012e251804a80af055c01981e5070a06cc02b407785d20b944b2405780ee171402b86d91abe0c3c24981070616316444f889b05562f5a03bc057082e01da0bac0ad115d01de0a8847902ea35fc03b81410046105202bc6d908f2348402b438583ca00cc1c281b3082e0ed443d841511790ed62f084db083637ec44d4385836607941c2887b10f2391445e43858872079425f866b0302136c0a88479098e055c01984af082e1aec6f38ca51afe047409980570c621ddc29a8bdf112e036c4598abf0ff21c146478533031a1dc42c888af013a178c28583b481b705442638db701ae0e14012405782a2329409984791afe379c187830b033e31b402b80db01a62034405802481b7102406d44bf897e22821dac63108f20ed41d444398066079443f887d1c8a10e2204c479081107960ab81e50ae6181c1cc45738db236522aac9ab1ba507960ab8033061e07940d8875311ce240433482df0d7623442b985550ff115ce3518abf0afe0f4c47c455585be19a470744db85d20b7c4b541e58362240a0abc15703ca062c0d98dfb11710d6e18b87f506d1079628b8157806615540f2835b02ae29bc23c830f034e242449a84ab1b0a24f2255c2e90d8212aa0abc15706b707942aa80330ae617842c182e90d820544263841709b618c43bb8bdf06b606cc6cb8c9b1142061408a88cb03320a943fe80bd03a61ce226dc6c1082e0c3c18581b31bfe136c2f8c89b113e37e445045e1836617166fd88be8ae7260c360883b082e25744b588391bf2259421d835b82a2131c23c8e3106b606146f444ab8fd60aac69341e58aaa11e401981b3034e379c25586c103ca24bc17483a5128507960d98de708f2069c25586c103ca0ba46fd83a51141079641c883b1c8a225a009c01303c9155601981b11206234436082e911ce0e9633583a48a7312ec6d44517836223f2278c5450f7e22d226dc15108f210540ba8011028112fe42a88571c8912ae45f887d10fe38c44ac449385ca0b7c44e445b897632c20f6cd3f02aa18c416f8cd7191e34f43b882390bc60a940f6865e870b0e1402c443b8366225a21cc1b3117d10be0d988bc882b054423c8ca50a2e351a1adc15108f218c429a8c9b1b2e34b420a811506b50b1616284238ff2323c1bd441b8d7612bc2f887af0f25102607d8d7e87eb06cc45d403380660e6618782ce86e7055431c8e3d060e067c06980e1052d040e3088573085100ce019804f06e600cc1cc81b31176040c18a897f13a2054427a81f904a601fc6c78a8704f209bc13e8b43172e10245d6410380660dcc0d988bb073208cc4bf89d103f2054427a8253020601fc6c78a8b04f209bc13e8b51174610245ea410394460c3c0a7897f13a207e40a884f5193221dc43a8d8f1d32310c3eb812d04f2032c4ff8447004a1aa40678cd1094a0f5c50b858507c22d345e68bc1041a040c566427784ee11ba1ccc30f0cf60b4a1b9c03305cd090631c8307087609021abc1eb06a318e41838bd8829f1a3c373404d8c720c1c35883510d6500ce01987bb009900561248015029e0d5a026c1b300990dbe46c82ab11c103ce19380f2853b1b4c316815d060e0734615829d04ef163c070404d806606c4026426b8da63652026c233111900ce019804d036622e2026c033009a0c3c1b7890908f218b40a8826b060e31e415381eb03d2197c13b817084d711e418784af0366331c450889f024e0aac13585e30be2343c45e436f806601341878909170a12bc1b781b3113e22f445086c703020b642e2889686df0c1c63c862d02a20a9c1b7827703d2316a1b7c62d054e11e40f5865e806700cc02681a71bf6254a0c5c1a712a500ce02684790c5a0c3c019818b06e6174c6fd83091a3a0ea403f817704ee0dba1c2c4a1033109ae11d87ab04d61d0421c84370dd90dbe0f582a48317013401984790c5a197430586611bf60c3c0d3882d105e33ec6c28308806701343668dfb0d6a12bc0d38033125e250c0c082db0b89055e0d3892e809b013407ec30f1181013602680fd03621ad40ee86711b1a31a418a818b11c2239c20b813f11b2049c11d8b250492092c0ab818509b61384711819883171ad40d881dd11fa23443388c6911c2239c0c5836f01020f9c6a788f086df181c4798269088e343a0c5c8d111fa23e40c588f307ba)) (q (ReplayFast.packedGroup 6 0x12ec1f98d39087a187a067c0150466254c01986c9009a18e40aa82b7019e253c0928d0504721e64151876f1c11033e745804c80ef069c030801512b200cc00a893d056619c4262830f125e0b84184894314d207e45d2809b0aae07f404c824f0d5d018603081b3034e00540268033112a255c4a186c500da363c661894e80c3069c00a892f12ae24d44a180330d8a0adc09e82db19e5005601980150c461afc34d804d02a2018403b8c990236136c067883901a60a5c4ae40d3907200cc15b81a0819f00cc31186bf09ee215406d82b7052e263203bc43b0066188c35f84f703662282030c0330d7e1a6c0a8830f00ee0c2c07c8c99023637fc0cf80cf01a6053c4b2806112d5053e01986230d7e07540c5835b029d03e603b81b301f1075631186bf1d320094426886905660d6a0d0c1ed1c69053e019818b133621a40f687c31425046e07080d30a3620da07cc0330d7e227c45080618566018206dc6230d7e077469386230d7e1a846f78369139e15fc1e989ca80c3349c350405d825a091408d4035830e068200ac04d02a20054187821d01b609cc01a830706e601740cf81d518f100d6026807f02a213d464c81b30066005418782cf05a6094c74c842d0536363c62186710292111c224811d025a09bc13c827d095e32e4030874b056600d407c8c77029e1e2c0fb87d90f4e148c103801919a212642528699000630c4429824106862ba457086c9043d053e73584df05c6009424c8cd081f3005418786b5029e0c5c1128769013a374c382817d0319018603f815119320a1c07c82b3062a213c42689bb1362009429680cf00c207ac5e540f981f23a3415c428780fe054464c830f029e03e4159884f109a25944dd89b1004a032c2968cd1019e018435484a503d60f5c5e38585136d03e65438b43175a08946eb802d01f21c8458086f7161509ce119821c83ab07540a4403585b200d2120c97703f2272206dc15109ea00cc00a830f10fa21fc06d83f504662fa43728bb906f20c2a10ec1b3061e22fc11b815109ea09040d98897114207e44058033061e227c159839905a61b3c10e82a1016e2b02127c6910951090e00e8832843b1b3c18780a302ea202c1504175814605d210bc0b7096e192a0eac2391bfe0c3c5ff81250e02034c66341ab896e2cea092c4af0066119415b812483170adc1598988827b12d4675404d861e013428940fd8cce0dc2026c033009a188c35f80a991a213dc473404d81fa00cc364859f01520054187890311a2239c183804d05b607e42ab82d317720d5c3468bb3176e19145d241258bde04f207ec0a91206090447e40a9831600cc36480fd102e204c0d588e111ce234431282d9030207e431f831712021d9c3b4876b0e6e1d243ac87850e0a1cc43a187a90b860b0c0928ccb09021224337866d047e2364478814d015223e406180d307de23ca061c0ad043902a601986c90c4a332c4788813102e1614114822b03ae030c05484351bea0f043098cb307ba23ca054c0330c4a1b2410b86530a56001c2a780a90e46063467a820e829b07540a6421d8ad2084a0c5c18b11f9049601982b705b6189411d8c2d024a33320a6c14d0525085e159864e83f70fb42b041ed895e049c67841dd8ffe0ba4693404f815e013a0edc2730995073611a853e832f18ac10b4177895e107a0a9c4730681005631e8014827316342c5858f01c213b209ac02316a5034622b80d0825f130c0cb411188da0eb206dc4db0439032636183368113022406440d58d92311204bcc6b04fa32ca042c15119c900ce0d98015006622ea027c3fb0fa900ce00a804f012e00cc00a80851439025e00a82e6810b21dc43a81511b5501ee19283270ad90176207847302a634bc31c8155098a01341838521039a017402a8c690dce12e46d0824f0b320f341aa8c350f5a229c09a8cb480bb18e40aa8307039a103c23981531a5e04dc0bb808500ba01ea02cc57f03a608a200ac0d50066076c12184790366131c0a88111081e00546fd880b101a225c17488a1030219ac09c889f0c62326c69f845f08fa04d40978059069610bc06d8025096a1aec4598187157e06643fc80bd1c16025c64783c51a96219445783d90abe25ca09cc66b03020ba40d982991136203440582c70d76367421740158532103c2638479036637ec45f880b101a18b414e85c1050e04e42c7858d002904e636981391a0d076e06a818b861e08cc3a941398da618b421c860d0bf6329c2e040d58066069c0d9830f01aa11e409c81db121236140d3829903b624d40c5893d03ba2564255892e83bb0a641da8e8e83b7103c23c81b3098e05440ee81fb0c621ddc5ef8c9b1a7e117c09a812f0fba0d2c06d8e31004a22cc44b84db117222840c383130d8219ac0cc87f903b602f40f688af1a9610bc2f683e1115107ee0ee82991bf606cc44f88b9113612ac44b41dd853206cc1878dfb117e0ed41684139929e04466fd88b681ab06c418785170a261d4c47d8819102a035447388d105b6044448186c1074904460ae8c990c62103c26383071cfa34d40cf81fb019e034c20a8599049e369a06ac5170362238408889030272035446c4139836212ac46840d58a2e06c4088890311c2239c17286290d8206c440a8819061e1d4c28981810cd6321c3fc87fd0e0a335c3e582c903ba240465f811d0272) (ReplayFast.packedGroup 6 0x1b5c4738061060a34ec396805111a205ac47081bd05cf07e41768ac285cb016c0d786d71176228403083051a76225c0b5889f03f20ad615a82ed174901462c7805102b1016e3e082e500b6223448082c585ce159c25a80a311ce0dec3f78733042607e4468405b835e06843e682e90636159c25a88bb1142203440582c506f601a43f68097096e1ea44548d7b113e18e40308dff193e05746ba8351030e067c14e827100b6185c01242e98ace12d445d88a1058a0dec03487ed0fde025c3d487cb115214b46bd889f1d3e0baa173c6c311fd0b963bc88f283271c3c0c9416b8aae05aa06ac6b901a90b8614a8d5485b30cac090833b02ed0b462ef8c12858b179c162428d8c620a32163c1691c390a3663f8155053901c631e8070823719ac08d4287850e0a32162ce2919390ae62318bf8856f19ac2fb42a98a5a3a0214ec26f054503562b280d485370fac2b48364852729dc1888a86851f12b47394287850e08241038af4851b2f34566820d16990a1e5bd820b1569000e28e800284e7152c62e41c38386247a116c22d104909b66bf8908849f00543648920848f27f450683db1429091647682b5135d045e08b8248810f0a3c5cf80868343068445c42419a6223fa116c01510bd087e4ec83db13bd08761218c31016d085e48181af124907ce60788ba8027004c0ba4009801224ca0f6c22f1171078600a88908317062c4be40a5941a247c05288b883bb125c4fc41d5892e35ca0dfc015138906ce20085d4834f278c00a891e828b069c0a241b1921a00544b841a98cf219dc42c40138a4a004c0fe41a7834e28ac35c8a28834f1af43618a2c834322ec36188bc831725fc361898082ff0fb449b41758ab21aaa0b5c5590d5d056e49086bf1249054e2fd8c6e829f18c464b414990fe218c35f8876828b288c3da8a24826b03fc05b41058ba20dd40828406824b27744f0832b13b1041e4c389f707ce281a07cc3e7115d039e00b890a81ab12c42d9406180c206a2054cbcf17e630344b18b94812700dc6ab80b280ef08cc460404d802a013416a81cb132501360268163059e01dc18f8093027e013408f8b3502da2a04054822f00c102a6180815d1bfe07a45494093859e0b5403b85c7009a06bc11788a11176024c45f4077859e01340d7822f024901860d1816a80af072c16a404d809a08bc167404d85aa0b3c02680570bae01da026c04d00c222ec45080938c46024a030c1a500c1024e27b889680ef0514030c2d500ae0b3c03085d705aa0b3c03086db00ae01340ad80f902a210ac0928107099e06fc0518add15d2095455c406185aa015c167804d00ee024c03082310396327c0be83011c0205d405b80a91176203445781490a2211cc03440a98602327c0be8e0101520524224847301ce01a2054c4d509c621cc43385770ad2033a049c07705aa0b3c0e58175016e0b3c06a804d029e0abc0bf407780ae0b3c0268077015222ec405889b101a2254311814900fa08c423988a9117201a429684af012502a6167805700ee0b5402680a900c325543118060815305541188301193e37fc5498e0102fa02a40348135029211240e580e7895e028c0aa8127031a1c1c6468d0513a2288c073897e81530554239883080ef01342f8804d0152013405180f900ae0b3c02680d50c4601dc0a7c623135213dc4b2407782a201dc157806908e6054c0a7817f863e2ba20bdc1a51179056e054804c819f0c7c57b40a9931218a44c684f712b9015e44681a5059e232402b80a902b623fa02bc057019d056e1fb80ce8153013431180a8829f131c10b8db11cc9034606889050ad623d2068c5670ad223da026c0d10099034e11788be81a3069445f8015045e27a2026c9a5002a256448189e902a227540268c85015e312c4e080d107ea13d411d86db1745013600a89e912b2240c4ea818102a221fc43e8a2b009a01a4257812701a617bc682830100fa05243cc819f1bfe18ec7338a030e8e1c34118809504722ffc453826d031a289c26982070a5a151c5e4404d9456240c00a89e912b221f443f84730292270415789d5047605441fa84f513060bb4161875d0e9a30b40268c4b172d05260a88cda828b0694092413d834a22ea096c1a5113d04962f888be802f063c00b411b85ea1022073c66b0302232c17a85830ff21ff43828cd719ee06340bd80e7047208b207cc93d1bf2250a06aca2b13a226846fc89bc8183161c1ef80c119a5034e4ea89a51382056c51540af86023804263817e80af0054476890311ce240446c88c911a20bd402b815d060202bc03488ff08e2369c11c8d3d06fa335c2f187f9198a232c36f88fc80af1e4c154843700ae1f9a068c959145a27544d289c110fa21fc4c1823b05da0df42f185e914563214215836318960c7432d81f30691033e48188e1082e239a057c5e9096a0e3a03bc2af03d900560d8801480e3178c2f38b3b029100560d38014809b11cc0a2403381a205e200ac0150066013431186bf00c324bc27b8942809b069c03b8061036600544ac8895002a20bc416804d006624bc03f823312a61b240678935085a253c4a182db1b1e37646d68e99023a04b44a484470a5a02bc4a5871101aa1e544a687cb00e2396c0f0857f0b3902be123882f105a036c4a680d3015e01c206dc58508360d341f087c50eb21e1470b8d5481a7))) (q (q (ReplayFast.packedGroup 6 0x25aa038c6b90192242c49085671ca61fe464780d50cfe01c448c40c98d720adc07e87e7192a0324729897e81931ae407e87e7192a321c3f687a912aa24f403681550192339c03440c98c46032467c894881771ae401880af026e02ec48989431352324407e40bb853201a425686b90176242c4888c9106f502ee35c80fd0fce325407b40af8062146401880af121624340e7875b01e902be35c82b70a5d00c605781a7015e00c402889cf123e02ec43888730c0102be057803101d2057c0d886b911960bd43fc8c8f010a199c0ba8015123a0a3c4904175922a278447189e482bf06fc48940e98062014405786e302a211e46528d7f04fa089a057c031010a01a405786b901d2244c4b589d101fa160c43587e681d312b435c837b0d721f9c3f68c950f52232c07b897f107220ec03e8623019225d2057c031015e057c35c8913135203f464480e882bf02bc0428069095a1ae421180f79196321c4b2403185a600c411787c08177288c0a2862309ee25f2018c0310176244a074c6b90fd625aa05dc6b901fa1fbc3e587e7192a02ec4e8883d0b0625aa05dc5670d72199c18f896b0b061fac34f86a30b6a26a431082d70a52057405d82a2806303dc074830f031e094c07180310d7203f415b87e7192a321c4bf89651ade37444bc40f781ee03a60af8891121a159c35c88cb0b0607e417a87f90ffa1cc467b87cb042608ac07489ac82bf1ae415b815e81ef0c3c0c7825301c603dc018c1b70e2e080c48685670d72232c0fc87f90e62323c10982110cfe13ec01881b881ef1ae407e82b70fce0c6464a8c8712ca057431880f682bf372c46841298c620574094413788f2014464d828d04fa0ea418d86e282530c0407bcda7054e09c418f83ce81270c0403a850080cb182c6e2405180a20b4c0328e2d1c4e09f46e74051812618e4169805106061b5470086ad0cee19e407b8b591052206469d8d8a81ef1b5418186390cb619841388e6681eb060c17240ef8c1a11c43f2409381ea1ad41698051026e03dc28c817b00a21ad409b865b04f6182c11886b501ee18b432d8b9f01de155c117831902be1ab4094852303ee024c2978deb05da0cc209bc051026e05d40bdc82d03b220920bac0510a8614f429b86b50c5a04a418c86ac826f150c29e85370d6a31cc034862d12da0c1425386790a0e166472881291072209442a880b109a205443c82ed024217ca094ccbb035221ca086c2690b3103de3168d6281eb0b4c02886d50c5a03d44e98901137e248c4c081a312ae25b418285590e8903d60868519021a03d42f186d518e601a4256866919521f9c3f887590f2e03dc09488c681ef1b5463980690fc603dc488410d81ea178c36a8c7300d212b43168b9f1be625b433286810fce1fc43ac879708420434489812111cd043631686d512da19946398069021a0484094c8e10b862342086c3050c5a1b544b689110ab21d1448640f58daa31cc034837704d603d428c810d118e234447088fd11920be431f410d821a24f40d18910821b12b407b87e706f6070a07bc6690eb203dc486890b05f2060c6a840f78eb2170c6e340f58daa263a05fc9e7002a248a03cc55709ea11740ba40718bc6179c038406d823a04dc694806880cb0194514806512460194028887910f601b42d88957034a2d82036c06500a2289411789d3030221ec43c88bd014605ec4ab83050c9a05443c884a7033e339435a80bd0b9e01a42248477095e1acc500857f0a5a0fb42dc87c70f9e1c1437d818d1b1203d2032c065124201b4032805110ee21d42d88955034a04a2036c06513a20194086806510ea21dc511866900a206944aa83050c9a05440cf8791094e173c35a844908ee1acc4ff857f07da0d82032c05100da01e44898235104a20a42d8890b00ca2244488890d05de060c05f81931aa101e6036891300da014407b8669123e159c36180791b1d03de036889100a219a4036891f0ace1b0c03c817100c603dc48e84731b4a245c29683ed069e1f1c3e787c9191e1df43d4896708d2246207bc6c3095a39cc3f681fb1b4a245a03cc11d026e12340344071835601a2036c231045e01b402880791286215c42a89cf060a19340a8819f0ace1b0c24c84a70b9e01c422484770cfe1acc4e387ef0afe0aa203cc06d00a201e407b806919ca054415a81a081ef03dc08e8d330342062c15ac953125e1b0c176863e8343213449e884f063e1e420c5c151063e32f207bc181096a34a473481a10f32028c6b4406d846201b2032c6d700c901b607b818b00a2273c2b386c300da179c33f87f10f2e3a5c6c7407980f201420c5c05101ee062c15a806d80da01a20c5c6690d6a1b0c0c580651376170c3ae8c8d1b1e01b408e8e6900d10ad67508d2881ef03dc0d281a111720b1444b4079863e019202dc07909dd014602888c700a2244c0288921058e014448583050d4a24340fc82b500b62442163c051058e231a172c2f31aa10b1e117805101d50b16179863e80b70c7c69d4051845e016c0288397016e0b1436b80ad11ce018469d830511a205ac17388e0858b016c480805b111a016c47e82c500b701440568397016e016c0d786d700c234ec4508305112e05ac173889e80b701440568397016e15e40d781a10f821f342b288a1030224a43f88ae50e160b1a028c2e5111a0b9402d88f30146) (ReplayFast.packedGroup 6 0xb340368c4300520b3400a805f005a1b3c11682a113ba02b44e281b103f2001c216812500a6242405b8079158a3a641a14053802a00a416680ad005a001c21689e100be2e144f28465095e07344ef821f07421dfc6c78c8d0fe500b601482cd034e005402f8007170a27942168671138a06c40fc802d128e242400b86b500ce01b467080530d2e12ec4ee81250ad2149c5dd406d88ba174c35640538d6a00a416689c5036207e40d38b8513ca2764171852d00a5019e422830902d5014e5d48d8f0c8609f45e4402d80520b3400a89c5036207e40d38007085a27842578181005a2774056856901861cd43858783031a0e8c08e89d9195608da016c029059a001c0a8802d19c208da016c029059a00540d881a713b208dc01482cd002a2714003805f06e626bc1768b8513ca14b40fc822d01261f5c223826913be16141a683e101b603a435a80bd00dd001e01482cd118208cc01482cd034e005447689c5030206c40fc8007005a277425980ad01861cd4385818d023a048439f89e0805b001c01482cd002a27140d8805f0a2601e40fc8397012e278401482cd1182020c2058359002a017c28988ed00b626bc071825309de09f413c8c5313ca09145288bad150e2d0c2f5802d1bae1c843ba86f70642019c0bb805302221e3a003c029059a005402f8513118223b403c89c5036207e402d89af034e276400389dd07ce0202003c01500520b344ec81a700be144c460807911da27140d881f900b6001c4f0808b13ca14b412284b9135e0bb41168093175207d417184ef0d6a1a3c09880db017e277a003c01500520b344ec88ed135e051c4e281b103f2069c0c0885d10c2094c09082d913ba001c241866d0cde01b44f282450c4a14b40b785eb175207c40f581f516862e1c5438dd703ae376a036c029097619c430386cd1b1a1a64687865b0ade111c641810c800f00540c082d913ba0484257840b08d6051c17681f910ba21842e1875d0ebe1d8466b8c8d01921e2467b870b0fc605dc0c6832909f20cb404e809f08b6277c25e8585069a0f843d183c304521bf41c480c503ae189c003405b80520b3411680930c720c1c0ae80cb053a016a02fc029059a01c40f2805f00e2054400a8029059a01d44f2842d13c212bc03689e880eb00a41668015085a27844e28181045a024c0ab84790db234cc2d680fd023a27744ec824d1c39017e038801500520b344f4805f135e18a44e282f10a2623040d8866b002a03bc7364071802a00a416689e900be26bc4e281a700d606c202fc029059a00544e289e900be279431180d3021e10b44f084af02aa01b4484830d00fe01c2036c0150362188c4e2866b1cda335c3fc8e0713be0bd41e387610e1607e427b818109ea01d46db88a300da028c560818d0c9204746e78ac8821f19ac00a8513118206c473682f501df01d414a40d3802a00a4166805f13d227145f780d30361017e01482cd002a27140c0822d012618c402f86d9029e11ec23e815713b227744f082d911d9017e0148015059a27a44e281a700be2fb435a82b70361017e01482cd034e18c400a89c513d219ac0c080930a2623044b788ed02ba017c0d884f513c20adc736858303f20bd425781210d6a1d743af87611a42323467b870b08ea05dc114818d065204940e9809d08b60a942cd826f163d022e01486cd18e5017e01484b9081e18c4475847100be03bc1b5808a80bf00a425d86311c7a103c65f84710556025c1378131053a1a3c15280bf00bd013e30386d9009d012e36c842d0c0e346407e804b1a0103de01486d901ed03f62a08d1881ef00a40a18571097610b423c86071a32169c68085410a76003c121834703a9013e25d857107f6013c68084a703ba02c42aa40f58d9e19c4498846e80df054464c8199030a01bc014867102061f5c223844918ee05c4099827d04de009465c8e3f0a4614e2074c22b1ce20f0a06ac6a91785034e27b82b70c4627aa05fc38b07e60cf470185a080f319c4263809b00f213d40fe80990d221c4a05dc17d1bd102be490813d12a9024e414801510c502164d78015122101f6488812d127900a61698231005101d62bf858707a6277a038c155083a0a740b8406d82a2133c6b08170806b025401a81fc80c71a945d24051959e08345a840318b0e328c55f40298052274c01480bf0052248c01889bf00a228b40368a24806300a40188901124601445168a25026e018a018c029124628940288a2d0062018e0a28062806300a40288a2d144a248c01889bf00db2604035c2f10c5219ac2c182e080c70adc4c040318052248c094806a8053014401889d500a200c406a80d30cd201440188a27124a00a40a28a2b06e201b43f387ed0eb202bc03180f51305018e43e8a2710fe256403e8093010a05c450188bf1442018c0fd4029806201444928a2701a621f443f8299026e288420580710d6a18044ac81a5117e01d405d8de7140627044ac81a5117e052c17e84c1030212d443e887f13060fd41af86350052178c50c838312b6396c22c833307a101c64e089250cd20dc43f3875900e1034e028803101a603564f480151249034e0188051042e034a064c23f021d02be4e080718b86260a018c2d300e200c4057891e8177368c670827d1a0502be4a981a503d901c601886b9017602bc0388913128603f43f38c95039e)) (q (ReplayFast.packedGroup 6 0x31404280110972024c080887f0c46006442b84f710750046049808500b6007c4408010803f006427184d50af6211c43d882910ce15ac05680ce802303840088325003e008c05982690a91008e04280e106460c9c27184d5096e030200cc6a7010a139c20884eb09aa006425c823100be19c409c827700ba03ca00cc87b01c2004419384e300460c9400f84d5003219ec06286c310e6109c0668159101a02d4433857b014e15ac42b8b550185031602d887681872e4c5654085805a030c042804b1051030e0498cdd0b990216353808501263374079408590521a9c02f8069046a050c1de805b10ee215c0c08505009d017e0a4805b812608bc02f805b010a204400a880e810b017c0428805002a201a042c1af00be06d4410405f80be135400880010381017e062823109c613742cb801f040220ec02d84d500be15d4063887e80bf016c062823100be138c26e8597003e080441d887f018e1044193887f01c2130c00884e70046007c00c80010866030c1fb817d1036207c042850e818f004400f80b3050e160c3e040c589ce13ac26a80c5027203cc1828506818b0384316805b09861044011801f005a33743388ce903120afc6f28c3302c1016e016858900223214000805a8187138c27384eb09ba13544398859009903062dd83b307e215d2044c191011102fe0f4809e817708bc03040ab8b0607e446582f51945028617f890c813f055427e829e812f09040d18064811712dc466405380a622a407c88b8810b135426e84eb09c60592041c1af048101de03b89d08103196c0f5849e80a7014c4fe83e9141901fe12585db0bba197203dc5370bc901e62fe866080eb01d44a1807512d60be44d440779bee275203ac075127a0bcc4b2407585de04aa038c291113d01be4e786c313a1018603081bb01d6231a030c061121501b649089250d7a247a033c92112461b0c48f406592aa10fc4ac405f81b220da02ec0e10eaa04bc03d405b80460c8c475814080b319ac7364057820e091a029c0e302fd013e0008056809700040264049885a012201ec62b02a500d6000879a806300045ff402d80020b52014c001059d009e3398196802f0004013401384e20e6a003c45504e9000e317851e800300a416680070002246400b802d0006004c489891512160b743678671036203d403681f90afe163c48d80c704562b5c39d8ce10de2366c48b4013802e00a400186cf000e00b45c289210002246448982cd122a13cc04281b1056607e41198891016e029c56080950aae004c54e8ae704462aea001c007005200b400b8b8512420b3448a81a7049e039c014802d059a069c0d88003046d00b60038029118e0b3448a8b0300520b3403b8007118e243401482cd000e245401689210576069c1278001123215a448988271046094c16d81f9062e1d9c3b4876b0e6e1d243ac87310f520b0c1098211014202ac01880850c4a053468a823f075e33b2018c029000e244c0fc82cd122a0b6c00b867106a201646b8402d800e00a40008919059a069c2b48915002e19c448986cd1b1a31a42ab81b1010a07e4158806518c22eaa00bc00700520b3448a80311216005c014840d005900c600380290002246401e8891014e02dc48982cd122a249416f81b1006207e40a8804b061600d4561404b8062054401482cd0362001c48a803d112200b4489892505be000448c822d01260174025892102b6188c0b980c102fa246c0cc8e9901ad012e3188156807b00a400389250002246448982cd122a08b404981b1006205446968e45122e24840ad8623023605cc05d891a806300a40038913059a245401688c7081a00f2016c029000e244c1668915124a069c016890c800300a4166822d000200c436782a0802f24840ad8016806300a40038913124a19ac166891505be00041168093036207e40258891118203dc490815b0c4606b40b9890b02fa05446928199061602f474c805d0062035c48d404b80520b3400389150362244c4928001045a024c02788c7009624840ad862302e6005c0be890b1a4a0a5c185404f800200a40038913059a24541168093007a013c581403d924a0b7c490815b0d420aec693400180520b3411b8029000e0b3448a8913034e06c4016892500022e14490824f01ce000e01482cd000e2454489802d124a2e14127892105b60dcc6968085122e0acc31283928003001c01488c7059a245448981b1005a249433881f905b612ec11680930a2601e402d8001010a051c158803d12361614001891707f2025c48e840b08ce014c161823900ce0c5c3b3805f178203545d84067805219c41668007122a08b404986b5049e040c303862d08ea19640cb8c830a71017e25e8737045208ac14583be80a700a400382cd122a244c016892505b6335c3b483170d6a093c303862d08ea151432c400380520b340d880071236161425e89150562051c48981f905b611ac1f0834d00060b0c02f82c9090e122c029405f897a1214244805387821e1c3c684410e7a0a2c1144003800e00a41668915122606c401689250ce20b6c66b8769062e1ad412786071b1a10a4001865a807b0e2c1f98e0306ce061c0c2803d004900b60fc82db0cd6160c36088cb0ff21ff44008cd719ee1dbc44182c3045208ac18b817d03060a1405e890b07aa2442003c05f005200b436780070ce2) (q (ReplayFast.packedGroup 6 0x1da04bc17100c1008e11e80230d1212a2041cdb10109006600c808303e500960128b41169e09645a14093891e00fc6b08db1027602345ed4011802231ea039c01100e5001e00880068113004429c408580220e02040c0110ce901f60088c7c80eb0044618405191320e7c10480508067004407f80b1006501ae2818345045e02bc157807c808b0114536405394da292412a8a66808b29241318a7280772bcc5bc8207179500be22284550cb900960128bad04aa2e82012c26304ba2e5a00fc16d14f5007600f831f000200740f8865b0632013c657802502c600b4017803b106a08bc6ff8060807710c406e8068805f01d4507856914450096008801f063e000400e81f10cb607bc18c804f195e003c0168dbf005e01240b88dfd089a1434034822f008a101c01280531bfe02bc2f78944803f004403a801d001e09fc3b9800b001a01cc394801f01a20c640f3822f1b7e0a7c3e0856911c2240c47288c500d6233a00fc01d0ee600ec13f8001075601d400f8001099213bc10580810526059c551408182d205b453a40758022007403a827f0ee6002c000800f001a01cc01d83ab009e32bc00f872914fe0c640f881e7045e0a7c2648081010a2a340768ad8810b0a7c04288e511ba23a414d82891916183a042c23b0572237c12b80a71549020644388891256222a03ac081009e007400f80850d6a000403a81ef03e215f40b88a7f0cb60ce412040858022007c00e804f010200b40ed83bb09a61ad4000800f184e094418c8dbf03ce08bc0f9806d053e132405b80a301522b9412c8ad880eb01d40428bdd04be3012042c07504ca095c5f94081809e007400f831f180e0204611827f0e522ce412b8bf48103099412c8b3903b62fd203acb3716520964598406f8a2a022200ec01d009d00860b88d3302aa194200ec021003a00046a1801d003e0c7c18c8331000201d403782491c2a37fc281406f86320c7c00f802d00de12441bf8c9e80eb0c64000807480df0c640374075914e37fc016806f86ba140a033cb091626082c54f401d803e007401083e3044a095412b825900ce00b400f822506320cc4141800100de0b0403a860516fa082c55b407580220c6400f8001001e0204589813f0bae0d8c03a408184162a7c09f85d7137615a44d3406f80220d74198800f16962aac5848b4f0dde18145a3813f073a175c1b189a712760bdc4da4067803e0074010831f07c6089412a839f06320cc403382c1005a2aac00f831f073e0c641ae806d014608bc0f9406780ce0d7403b406780de274a02fc05f04b609844c58209172d017e24a82091636095458c404d80d2231c09388d116122c3c10d8afc804308bc05b401d80420074344802c803b026c18c801d011e0134010800103fa1a9404c802d0d2a14c4254844d1c8202ea026c45708aa0a8c00f82fb146d007604d801f063e02542ab808f045e3934201801d16e62acc5b78b710b460292011ca451486095c51e4021803e00b418f80210972156434c4021847a000422681fc803f00042bc831f0d161a5c34981cb003e15442848c37013608142bb89d70832037c24e401f803e15e40e58693063e157c0118dbf00420ea4033804d069208f4036808100ed013618c802300420e9c0008c13017e05c2010c001074e092c2bc80231b7e007c0e586930d2e1a2c18f8067069208f418c802100be01342a983490126021468180ad00d9017e00885790d26008c00083a70496019c18c81cb047a047418f83491b7e007c2af800f06c6006402f80768127154c04280a7015a01b436e8890810b2b4c56f82551561008622284c708ae00842a98179015a04d451c4067800221047218dec809b005c15e402f918e09040254023809a15e40e586930d2e1a2c18f83a70002003c011802f17fe092c609800d023234246f6826700ce025c03640678022094466284450a99008e2bc81cb0d261a2c18f800100ce34240118913121a07e426688410692016c0364023809a15e418f868b00ce342400f81cb0d261a5c2af8001015a012c01180f100b608f4040c11d00bd019e026801f0af2072c3498697063e157c0008067015a008c1a4805b047a04746df80f100bf02b402f40238002008a033c90b1226231c488823b05de0ab418c8bd6809b15e40e58693063e0e9c000804d00ce00641fb865b049607c402d4067802215e41d3804d19ba007c1108001015a019c180815d07ee37fc03b859516b62ffc139822f03f20a8c10e8acd01ca2b0a033c01f015a15e40e586930d2e0e9c000824b00ce008e7068841004601a4093876c80cf00041d3824b003e02b42bc804d19ba072c349831f0abe016c1208077023e017e0c08e1d0e121ccc109805d83f22d6a02dc3c90479013666e81cb0002013448f8913118e24943a88911112602f4055890c8043131422a865d00d9007e2bc83a70002246400f8281049628346df831903961a4c18f8020804721043bd402193922844025823b05221c5435e82f111e616a42d28a0f17c62f944ad81050839007e2bc8dbf06322464349831f141a26cc508804b0d7a0204507401d803a285400f83df1419007e45c801d9c6e00741f288ae803b38dc503400f845a00b40e58855002213a427281c50042003c00e84d7038e0c640f1884d04761f8441c401593260054487401980ce337403640119052) (ReplayFast.packedGroup 6 0x52004401480030392001400a802d045e08c4000805d03e601dc5ad806d01460604107872f0eb20164515850500d2012410b4001800600a40168231003a00d4117800103e201ac0f780750cb618641d5869307f9000e014802d0632005c000800f00ea08bc6df8231003a12ec00c80070006004c09f80090bb6229c2c9800d091e367c1fe4009802e002c00a8e6300be0024033822504ae0f8a00cc01d097600140058075002a01b402e81f3014606940d780650482349402180230ff62b04555825507c5005e002800b002a157c0148319045e08c401686931b7e004c036807700ba07cc5ad80a30302009410982390e5e1cd43ac870b034a0b0c165806505da1204052818d0032047401040138632000403a8015000e196c681805b03d6127c0098060800b00a41178005005200466df802c800b009c008800b00ea0054000801b000a03b4545820b1532257c540802d152a1a4c1328a9a800b006c00b802900ea07c4579806b15de002c567801114f20c640318aed0b3e079c00e8abd072e001200dc0170022002c03a803300a2006c016801700ea00543498afb04c62ba200dc011001601d4076802e802f00a405b80170022000400d83ab195e1c7403d8170803702dc2478017002201d400a8001003e00fc6b08e210122023423984b71b5a05e422b8c2500360d2200fc017002205c200bc0011182123c6288061002e01d400a800104ce042c3fd8c9f1509005e00780410632020a008c0290022002c0008075002a005c57481ef1572098c130825515f62aa462a8352802f07bc07f803700ea005400080a700360114133834905a2005a00dc0750002003c18c8083011a02442478015003611842268425003e014c01584a900aa013200fc001114d006e03a80150002229c0854011802208c403a809d03de002c00d8c5f00a1006e03a809d03de002c0f48051002216fc03881f5007a006c1038b3f009e08644bf4011802208dc03a809d03de002c02881e9002a000418c802d0d26099c1a48c4b022a027c221401183ea00440f7809d001601d4103803b00ea03ec57f81e9167e01d4071806f00722db200dc00b00ea2d4400d80148023002c03a801117a207bc1178b51002a317c00dcbd504c62eba008c1ef013a002c03a855f00a1002e197809b0aae0254014800b03fe07f40478559013208c400e80351b660edc4eb8387002208bc202401189b2134403a8001066a0db430d80110cc1002e00581ff03fa138400d8030801700042648015047a007c04d800103fa1564005801b01320504298802c80730c640144033957203b4541402389320dfa003c00700ea36ba003c023000e00b2011c0750cb6340c011400788f2000403a86050d2a1a4c344844d0066001c25281130fa605041dc8039083a366400e80471bf6268a023c47904d9001e34a860508f21a24019869300ea01cc000800f00fa001c1c683b908a6011c45a84611c5d001e0038543003a00a2003c07509e21a5430284790d1200cc301869300e60004007807d0cc2113c22a80070952156c1c8807907fe015c2ec804a80f301d411981b2802311542278001001e01d403c801101020e52021c043012636c45ed407b8212022c226402383ea30e2009c0130335007e011801f14c500ce000844d001e02e40198d608097077c03d820d009501ee5598af104122b1a03ac31f005101ce23c807a804f009c45f407197022f4c1038af880972d241058ab2804f009c34d804b1121009e0f088a3005a009c34d8015111a224403881a3112a0fdc03940638462018a038c88d112201c44504027804e1a6c039c23103e5009e35a8479112200b440582cd1136175c03d88a100fe316444f82f10e2a009c1188063003a168c03a88aa80d70004657404f8fb2013c5c1864916ed013e322864316f10136025890b01422492002c2150009010e01b803f02e100ae0e88014802f005c05b40238046098c12a8a648047291c12c8a42803f29ac12e8a448027000408c82488013008c009800903de025a004c02b0462007400f801300460c6418f80350002003c0168dbf091e00240308073164e05c47208d33001630a405f80870d120924035402b8046004c4844023845e00ac009c013046200a2009c089016e123c00f8001001e0054014802d006a0c6418f8dbf00c6004c449819d033e0214124809308961174020810b0cc20062009c08f00520c7c18c80b7006a00b426380150abe26540de804300820e2c1d883cb0046066c25386990026017c08585ab0b462dd2011c015000211440ae8117032a017c011401f8112013c0f8848f016e00b40fa8171118208c43e0831f063207ac000800f002a157c6df86d10b2a092402f823d02161a2400c85af0a8a14dc27f807d132201a42ae840507960134091801f1619013e0fa81710176144a00ac001009e0052044c22f005100f62e485cb0cb500be1038a8a8007103c3028471067e00bc681803d0006022200bcd61002e113425b8c2880c7018c01640938942126c253808d18c6342c0b840638002069c18c81a706ba289c4e7866b123e06040d3899f045e25f445c82f503f2392c051875f0e66083c0d289530d4a018c56182610126104a053c0ff1a1502966f889bc80d701ac0e5405d80ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20641 : (runProg 6 (evenMask 217) (s20641,get4 s20641 0) p20641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5809 u48 48) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z2097 u112 112),(R Z7757 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2979⟩,⟨⟨Z185,Z4719,Z185,Z185⟩,⟨Z1360,Z6763,Z1360,Z1360⟩,(R u45 Z2300 45),(R Z3181 u30 30)⟩,⟨⟨Z392,(R (R Z5049 u48 48) u112 112),Z392,Z392⟩,⟨Z1604,(R Z7097 u92 92),Z1604,Z1604⟩,(R u113 Z2550 113),Z3432⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1889,Z7487,Z1889,Z1889⟩,Z2795,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1166,(R (R Z5856 u48 48) u112 112),Z1166,Z1166⟩,⟨Z2178,Z7848,Z2178,Z2178⟩,Z2999⟩,⟨⟨(R u22 Z257 22),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R Z1408 u92 92),Z6906,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2324 109),Z3234⟩,⟨⟨Z472,(R (R (R Z5184 u48 48) u78 78) u112 112),Z472,Z472⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7225,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2613 113),Z3495⟩,⟨⟨Z776,(R (R Z5644 u48 48) u112 112),Z776,Z776⟩,⟨Z1965,Z7586,Z1965,Z1965⟩,Z2841,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1276,Z6298,Z1276,Z1276⟩,(R u43 Z2225 43),Z3063⟩,⟨⟨Z310,Z4900,Z310,Z310⟩,⟨Z1477,(R Z6961 u92 92),Z1477,Z1477⟩,(R u45 (R u43 Z2395 43) 45),Z3273⟩,⟨⟨(R Z510 u78 78),(R Z5262 u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1775,Z7412,Z1775,Z1775⟩,Z2671,Z3563⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5701 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2017,Z7620,Z2017,Z2017⟩,Z2871,Z3821⟩⟩,⟨⟨⟨Z139,(R (R Z4571 u48 48) u112 112),Z139,Z139⟩,⟨Z1321,Z6446,Z1321,Z1321⟩,Z2242,(R Z3103 u92 92)⟩,⟨⟨(R Z352 u87 87),(R (R Z4997 u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1577,(R Z6994 u92 92),Z1577,Z1577⟩,(R u113 Z2515 113),(R Z3311 u112 112)⟩,⟨⟨Z559,(R Z5518 u87 87),Z559,Z559⟩,⟨Z1850,(R Z7447 u92 92),Z1850,Z1850⟩,Z2737,Z3595⟩,⟨⟨(R u84 Z970 84),(R (R Z5774 u48 48) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2055,(R Z7696 u92 92),Z2055,Z2055⟩,Z2942,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1102 22),Z5819,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2102,(R Z7768 u92 92),Z2102,Z2102⟩,Z2986⟩,⟨⟨(R u1 Z206 1),Z4739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,Z6813,Z1371,Z1371⟩,(R u45 Z2309 45),(R u94 Z3191 94)⟩,⟨⟨(R u1 Z414 1),(R Z5063 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1619 u87 87) u93 93),Z7189,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u113 Z2555 113),Z3455⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5593 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u45 Z1904 45),Z7493,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2808,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),(R (R Z5866 u48 48) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2202,(R u43 Z3018 43)⟩,⟨⟨(R u22 Z264 22),(R (R Z4871 u48 48) u112 112),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1412,Z6916,Z1412,Z1412⟩,(R u109 Z2328 109),Z3246⟩,⟨⟨Z480,(R Z5223 u87 87),Z480,Z480⟩,⟨Z1731,Z7244,Z1731,Z1731⟩,Z2628,Z3501⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1981,(R Z7592 u92 92),Z1981,Z1981⟩,Z2848,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4450 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1301 u93 93),Z6348,(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u107 Z2229 107),Z3070⟩,⟨⟨Z321,(R (R Z4932 u48 48) u112 112),Z321,Z321⟩,⟨(R Z1490 u30 30),Z6966,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2490 49),Z3282⟩,⟨⟨(R u43 Z528 43),(R (R Z5280 u48 48) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1782,Z7417,Z1782,Z1782⟩,Z2681,Z3572⟩,⟨⟨Z883,(R (R (R Z5727 u48 48) u93 93) u112 112),Z883,Z883⟩,⟨Z2026,Z7625,Z2026,Z2026⟩,(R u88 Z2879 88),Z3828⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4654 u48 48) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1328 u30 30),(R Z6538 u92 92),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u43 Z2250 43),(R u45 Z3115 45)⟩,⟨⟨Z357,(R Z5008 u93 93),Z357,Z357⟩,⟨Z1581,(R Z7000 u92 92),Z1581,Z1581⟩,(R u113 Z2519 113),Z3317⟩,⟨⟨(R u16 Z577 16),(R Z5531 u87 87),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1862,(R Z7452 u92 92),Z1862,Z1862⟩,(R u22 Z2750 22),Z3615⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5782 u48 48) u112 112),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2062,Z7710,Z2062,Z2062⟩,Z2959,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R Z5831 u48 48) u112 112),(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7818,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2990⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,(R Z6844 u92 92),Z1383,Z1383⟩,(R u109 Z2313 109),(R u94 Z3200 94)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u16 Z1631 16),Z7196,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z2575,Z3463⟩,⟨⟨(R u16 Z732 16),(R Z5605 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u109 Z1930 109),Z7544,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2827,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4370 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5903,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,Z2206,(R u107 Z3035 107)⟩,⟨⟨Z286,Z4879,Z286,Z286⟩,⟨Z1419,Z6938,Z1419,Z1419⟩,(R u45 Z2337 45),Z3262⟩,⟨⟨Z495,(R Z5232 u87 87),Z495,Z495⟩,⟨Z1755,(R Z7253 u92 92),Z1755,Z1755⟩,(R Z2651 u20 20),Z3528⟩,⟨⟨(R u16 Z789 16),(R (R Z5675 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1990,Z7606,Z1990,Z1990⟩,Z2857,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1306 u93 93),(R Z6411 u92 92),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2234 107),Z3076⟩,⟨⟨Z333,(R (R (R Z4974 u48 48) u87 87) u112 112),Z333,Z333⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),(R Z6982 u92 92),(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,(R u113 Z2507 113),Z3294⟩,⟨⟨(R u107 Z545 107),Z5301,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1815 107),Z7422,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2714 113),Z3579⟩,⟨⟨(R Z934 u86 86),(R (R (R Z5744 u48 48) u93 93) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2044,Z7629,Z2044,Z2044⟩,(R u88 Z2885 88),Z3847⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4694 u48 48) u112 112),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u94 Z1340 94),Z6677,(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u107 Z2271 107),(R u109 Z3134 109)⟩,⟨⟨(R u16 Z368 16),(R (R Z5024 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1585,Z7023,Z1585,Z1585⟩,(R u49 Z2524 49),Z3337⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5546 u48 48) u87 87) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1877,Z7476,Z1877,Z1877⟩,Z2774,Z3620⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5789,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2078,Z7726,Z2078,Z2078⟩,Z2965,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4104 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R (R Z5846 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2169,Z7836,Z2169,Z2169⟩,Z2995⟩,⟨⟨(R u65 Z237 65),(R Z4825 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,Z6880,Z1401,Z1401⟩,(R u109 Z2317 109),Z3205⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u88 Z1653 88) 94),Z7216,(R u94 (R u88 Z1653 88) 94),(R u94 (R u88 Z1653 88) 94)⟩,(R u49 Z2590 49),Z3488⟩,⟨⟨(R Z772 u80 80),(R (R Z5627 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1950,Z7580,Z1950,Z1950⟩,(R Z2836 u87 87),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z6072,Z1254,Z1254⟩,(R u43 Z2214 43),(R u107 Z3044 107)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4894 u48 48) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1429,Z6945,Z1429,Z1429⟩,(R u109 Z2361 109),Z3266⟩,⟨⟨Z505,Z5248,Z505,Z505⟩,⟨Z1770,Z7289,Z1770,Z1770⟩,(R u84 Z2664 84),Z3540⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5693 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1994,Z7611,Z1994,Z1994⟩,(R Z2865 u24 24),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4542 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1311,Z6430,Z1311,Z1311⟩,(R u107 Z2238 107),Z3099⟩,⟨⟨(R Z347 u87 87),(R (R Z4986 u48 48) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1573,Z6988,Z1573,Z1573⟩,(R u113 Z2511 113),Z3301⟩,⟨⟨(R u107 Z554 107),(R (R Z5306 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1837,Z7440,Z1837,Z1837⟩,(R u113 Z2725 113),Z3589⟩,⟨⟨(R Z957 u20 20),(R (R Z5756 u48 48) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2049,(R Z7691 u92 92),Z2049,Z2049⟩,(R u113 Z2924 113),Z3859⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4702 u48 48) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u94 Z1350 94),Z6730,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u107 Z2278 107),(R u109 Z3145 109)⟩,⟨⟨(R u88 Z382 88),(R (R Z5037 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1589,Z7035,Z1589,Z1589⟩,(R u49 Z2530 49),Z3388⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R Z5567 u48 48) u87 87) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1885,Z7482,Z1885,Z1885⟩,(R Z2784 u86 86),Z3654⟩,⟨⟨(R u22 Z1044 22),Z5798,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2088,(R Z7744 u92 92),Z2088,Z2088⟩,Z2973,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3889,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5810 u48 48) u112 112),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R Z2099 u112 112),(R Z7762 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2983⟩,⟨⟨(R u84 Z186 84),Z4720,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1361,Z6792,Z1361,Z1361⟩,(R u45 Z2304 45),(R Z3182 u30 30)⟩,⟨⟨(R u88 Z395 88),(R (R Z5050 u48 48) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1605,(R Z7118 u92 92),Z1605,Z1605⟩,(R u113 Z2551 113),Z3439⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1890,Z7488,Z1890,Z1890⟩,Z2796,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4169 u48 48) u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z5863 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2179,Z7851,Z2179,Z2179⟩,(R u43 Z3005 43)⟩,⟨⟨(R u22 Z261 22),(R (R Z4863 u48 48) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1409 u92 92),(R Z6907 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2325 109),Z3235⟩,⟨⟨Z475,(R (R (R Z5185 u48 48) u78 78) u112 112),Z475,Z475⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7226,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2614 113),Z3496⟩,⟨⟨(R u16 Z778 16),(R (R Z5645 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1966,Z7587,Z1966,Z1966⟩,Z2842,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1278,Z6308,Z1278,Z1278⟩,(R u107 Z2226 107),Z3065⟩,⟨⟨Z316,(R Z4911 u78 78),Z316,Z316⟩,⟨(R Z1487 u30 30),Z6963,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3275⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5263 u48 48) u93 93) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1779,(R Z7413 u92 92),Z1779,Z1779⟩,(R u84 Z2672 84),Z3564⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2020,Z7622,Z2020,Z2020⟩,(R u88 Z2873 88),Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4572 u48 48) u112 112),Z141,Z141⟩,⟨Z1322,(R Z6496 u92 92),Z1322,Z1322⟩,(R u43 Z2244 43),(R Z3104 u92 92)⟩,⟨⟨Z353,Z4999,Z353,Z353⟩,⟨Z1578,(R Z6996 u92 92),Z1578,Z1578⟩,(R u113 Z2516 113),(R Z3314 u112 112)⟩,⟨⟨Z565,(R (R Z5521 u87 87) u93 93),Z565,Z565⟩,⟨Z1853,(R Z7448 u92 92),Z1853,Z1853⟩,Z2746,Z3596⟩,⟨⟨Z982,(R (R Z5779 u48 48) u112 112),Z982,Z982⟩,⟨Z2056,Z7706,Z2056,Z2056⟩,Z2946,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1105 22),(R (R Z5823 u48 48) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7809,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2987⟩,⟨⟨(R u65 Z221 65),(R Z4740 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z6817,Z1375,Z1375⟩,(R u45 Z2310 45),(R u94 Z3193 94)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1620 u87 87) u93 93),Z7191,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2556 113),Z3456⟩,⟨⟨(R u16 Z682 16),Z5595,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u109 Z1918 109),Z7500,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2815,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4176 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),(R (R Z5867 u48 48) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2203,(R u107 Z3028 107)⟩,⟨⟨(R u22 Z266 22),Z4872,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1414,Z6933,Z1414,Z1414⟩,(R u45 Z2334 45),Z3258⟩,⟨⟨Z485,(R (R Z5224 u87 87) u93 93),Z485,Z485⟩,⟨Z1742,Z7246,Z1742,Z1742⟩,Z2639,Z3503⟩,⟨⟨(R u16 Z783 16),(R Z5660 u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1982,(R Z7593 u92 92),Z1982,Z1982⟩,Z2851,Z3756⟩⟩,⟨⟨⟨Z87,(R (R Z4452 u48 48) u112 112),Z87,Z87⟩,⟨(R Z1302 u93 93),Z6350,(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u107 Z2230 107),Z3073⟩,⟨⟨Z328,(R Z4966 u87 87),Z328,Z328⟩,⟨(R Z1491 u30 30),Z6967,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2496 49),(R Z3290 u48 48)⟩,⟨⟨(R u43 Z531 43),(R (R Z5287 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1784,Z7419,Z1784,Z1784⟩,(R u113 Z2708 113),Z3574⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5733 u48 48) u93 93) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2032,Z7626,Z2032,Z2032⟩,(R u88 Z2881 88),Z3829⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4656 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1330 u30 30),(R Z6564 u92 92),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u43 Z2251 43),(R u45 Z3121 45)⟩,⟨⟨(R u16 Z358 16),(R Z5009 u93 93),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1582,Z7012,Z1582,Z1582⟩,(R u113 Z2520 113),Z3322⟩,⟨⟨Z579,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z579,Z579⟩,⟨Z1866,Z7464,Z1866,Z1866⟩,(R u22 Z2754 22),Z3616⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5783,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2065,Z7711,Z2065,Z2065⟩,Z2960,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4101 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R Z5838 u48 48) u112 112),(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7832,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2991⟩,⟨⟨(R u65 Z231 65),Z4771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R Z6846 u92 92),Z1385,Z1385⟩,(R u109 Z2314 109),(R u94 Z3202 94)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u16 Z1635 16),Z7198,(R u16 Z1635 16),(R u16 Z1635 16)⟩,(R u49 Z2576 49),Z3464⟩,⟨⟨Z750,(R (R Z5612 u48 48) u112 112),Z750,Z750⟩,⟨(R u109 Z1931 109),Z7545,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2830,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4372 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5978,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u43 Z2211 43),(R u107 Z3037 107)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4884 u48 48) u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1420,Z6940,Z1420,Z1420⟩,(R u45 Z2338 45),Z3263⟩,⟨⟨Z499,(R Z5234 u87 87),Z499,Z499⟩,⟨Z1756,(R Z7255 u92 92),Z1756,Z1756⟩,(R Z2652 u20 20),Z3531⟩,⟨⟨(R u16 Z791 16),(R (R Z5682 u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1991,Z7607,Z1991,Z1991⟩,Z2861,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4504,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6418,Z1307,Z1307⟩,(R u107 Z2235 107),Z3077⟩,⟨⟨Z335,(R Z4976 u87 87),Z335,Z335⟩,⟨(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),Z6984,(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94)⟩,(R u113 Z2508 113),Z3295⟩,⟨⟨(R u107 Z547 107),(R (R Z5303 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1819 107),(R Z7434 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2718 113),Z3581⟩,⟨⟨Z936,(R (R (R Z5745 u48 48) u93 93) u112 112),Z936,Z936⟩,⟨Z2046,Z7631,Z2046,Z2046⟩,(R u88 Z2886 88),Z3849⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4696 u48 48) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1341,Z6712,Z1341,Z1341⟩,(R u107 Z2272 107),(R u109 Z3137 109)⟩,⟨⟨(R u16 Z371 16),(R (R Z5031 u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1586,Z7030,Z1586,Z1586⟩,(R u49 Z2525 49),Z3339⟩,⟨⟨(R Z613 u80 80),(R Z5550 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1879,Z7478,Z1879,Z1879⟩,Z2777,Z3633⟩,⟨⟨(R u84 Z1031 84),(R (R Z5791 u48 48) u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2079,Z7728,Z2079,Z2079⟩,Z2968,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4142 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R (R Z5853 u48 48) u112 112),Z1162,Z1162⟩,⟨Z2175,Z7839,Z2175,Z2175⟩,Z2996⟩,⟨⟨(R u65 Z239 65),(R (R Z4833 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,Z6883,Z1403,Z1403⟩,(R u109 Z2321 109),Z3211⟩,⟨⟨Z455,(R (R (R Z5173 u48 48) u78 78) u112 112),Z455,Z455⟩,⟨(R u94 Z1655 94),(R Z7217 u92 92),(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u49 Z2591 49),Z3489⟩,⟨⟨(R Z773 u80 80),(R (R Z5633 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1961,Z7582,Z1961,Z1961⟩,(R Z2837 u87 87),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1255,Z6118,Z1255,Z1255⟩,(R u43 Z2216 43),(R u107 Z3045 107)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4895 u48 48) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1432,(R Z6949 u92 92),Z1432,Z1432⟩,(R u109 Z2363 109),Z3268⟩,⟨⟨(R Z506 u78 78),Z5250,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1771,Z7292,Z1771,Z1771⟩,Z2665,Z3542⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5698 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1995,Z7614,Z1995,Z1995⟩,(R Z2866 u24 24),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4544 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,Z6434,Z1315,Z1315⟩,(R u107 Z2239 107),(R Z3100 u92 92)⟩,⟨⟨(R Z349 u87 87),Z4988,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1574,Z6990,Z1574,Z1574⟩,(R u113 Z2512 113),Z3303⟩,⟨⟨(R u107 Z556 107),(R Z5509 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1840,Z7442,Z1840,Z1840⟩,(R u113 Z2726 113),Z3591⟩,⟨⟨(R Z958 u20 20),Z5760,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2050,(R Z7692 u92 92),Z2050,Z2050⟩,(R u113 Z2928 113),Z3860⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4704 u48 48) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u94 Z1351 94),Z6749,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R Z2294 u112 112),Z3158⟩,⟨⟨(R u88 Z385 88),(R (R Z5042 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1590,Z7036,Z1590,Z1590⟩,(R u49 Z2531 49),Z3397⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z5572 u48 48) u87 87) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1886,Z7483,Z1886,Z1886⟩,(R Z2785 u86 86),Z3656⟩,⟨⟨Z1056,(R (R Z5802 u48 48) u112 112),Z1056,Z1056⟩,⟨Z2091,(R Z7746 u92 92),Z2091,Z2091⟩,Z2975,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3980 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5813,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z2100 u112 112),(R Z7764 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2984⟩,⟨⟨(R u84 Z187 84),(R Z4733 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1362,Z6807,Z1362,Z1362⟩,(R u45 Z2307 45),(R Z3183 u30 30)⟩,⟨⟨(R u88 Z398 88),Z5052,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1608,(R Z7132 u92 92),Z1608,Z1608⟩,(R u113 Z2553 113),Z3452⟩,⟨⟨(R u109 Z657 109),(R Z5583 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u45 Z1892 45),Z7490,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2797,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R Z5864 u48 48) u112 112),Z1168,Z1168⟩,Z2200,(R u43 Z3009 43)⟩,⟨⟨Z262,Z4868,Z262,Z262⟩,⟨(R Z1410 u92 92),Z6913,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2326 109),Z3236⟩,⟨⟨Z476,(R (R (R Z5186 u48 48) u78 78) u112 112),Z476,Z476⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7238 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2616 113),Z3498⟩,⟨⟨(R u16 Z779 16),(R (R Z5646 u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1967,(R Z7589 u92 92),Z1967,Z1967⟩,Z2845,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4426 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1283,(R Z6312 u92 92),Z1283,Z1283⟩,(R u107 Z2227 107),Z3067⟩,⟨⟨Z319,(R Z4913 u78 78),Z319,Z319⟩,⟨(R Z1488 u30 30),Z6964,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3277⟩,⟨⟨Z512,(R Z5267 u93 93),Z512,Z512⟩,⟨Z1780,Z7415,Z1780,Z1780⟩,(R u84 Z2674 84),Z3569⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5712 u48 48) u93 93) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2021,Z7623,Z2021,Z2021⟩,(R u88 Z2875 88),Z3826⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4604 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1323,Z6528,Z1323,Z1323⟩,(R u43 Z2245 43),Z3105⟩,⟨⟨Z354,(R Z5004 u93 93),Z354,Z354⟩,⟨Z1579,(R Z6997 u92 92),Z1579,Z1579⟩,(R u113 Z2517 113),(R Z3315 u112 112)⟩,⟨⟨Z573,(R (R (R Z5527 u48 48) u87 87) u112 112),Z573,Z573⟩,⟨Z1856,(R Z7449 u92 92),Z1856,Z1856⟩,Z2748,Z3613⟩,⟨⟨(R Z988 u87 87),(R (R Z5780 u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2059,Z7707,Z2059,Z2059⟩,Z2949,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4032 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1114 22),(R (R Z5828 u48 48) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7813,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2988⟩,⟨⟨(R u65 Z225 65),(R (R Z4746 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1381,Z6835,Z1381,Z1381⟩,(R u45 Z2311 45),(R u94 Z3197 94)⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7192 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u113 Z2557 113),Z3458⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5603 u48 48) u93 93) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u109 Z1924 109),(R Z7512 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2818,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4234 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),(R (R Z5868 u48 48) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2204,(R u107 Z3031 107)⟩,⟨⟨(R u22 Z267 22),Z4876,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1416,Z6935,Z1416,Z1416⟩,(R u45 Z2335 45),Z3260⟩,⟨⟨Z488,(R Z5229 u87 87),Z488,Z488⟩,⟨Z1746,Z7247,Z1746,Z1746⟩,Z2645,Z3505⟩,⟨⟨(R u16 Z785 16),(R Z5662 u93 93),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1985,(R Z7595 u92 92),Z1985,Z1985⟩,Z2852,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4494 u48 48) u112 112),Z88,Z88⟩,⟨Z1304,Z6406,Z1304,Z1304⟩,(R u107 Z2232 107),Z3074⟩,⟨⟨Z330,(R Z4967 u87 87),Z330,Z330⟩,⟨(R u94 Z1558 94),Z6968,(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u49 Z2505 49),Z3291⟩,⟨⟨(R u43 Z532 43),(R (R Z5293 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u43 Z1789 43),Z7420,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2712 113),Z3575⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2041,Z7627,Z2041,Z2041⟩,(R u88 Z2882 88),Z3830⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4674 u48 48) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1332 u30 30),(R Z6568 u92 92),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u43 Z2252 43),(R u45 Z3124 45)⟩,⟨⟨(R u16 Z364 16),(R (R Z5016 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1583,Z7015,Z1583,Z1583⟩,(R u113 Z2521 113),Z3325⟩,⟨⟨(R u16 Z582 16),(R (R Z5539 u87 87) u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1875,Z7467,Z1875,Z1875⟩,Z2762,Z3617⟩,⟨⟨(R u84 Z1025 84),Z5785,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2068,Z7719,Z2068,Z2068⟩,Z2961,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4102 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,(R (R Z5843 u48 48) u112 112),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7834,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2993⟩,⟨⟨(R u65 Z232 65),(R (R Z4779 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1386,(R Z6847 u92 92),Z1386,Z1386⟩,(R u109 Z2315 109),(R u94 Z3203 94)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u16 Z1644 16),Z7200,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u49 Z2579 49),Z3465⟩,⟨⟨Z761,(R (R Z5620 u48 48) u112 112),Z761,Z761⟩,⟨(R u109 Z1936 109),Z7562,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2834,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4392 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1247 88),Z6050,(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u43 Z2212 43),(R u107 Z3041 107)⟩,⟨⟨(R Z296 u86 86),Z4885,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1423,Z6943,Z1423,Z1423⟩,(R u45 Z2339 45),Z3264⟩,⟨⟨Z500,(R (R Z5242 u48 48) u112 112),Z500,Z500⟩,⟨Z1768,(R Z7256 u92 92),Z1768,Z1768⟩,Z2659,Z3533⟩,⟨⟨(R u16 Z794 16),Z5686,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1992,Z7608,Z1992,Z1992⟩,(R Z2862 u24 24),Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4534 u48 48) u93 93) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,Z6422,Z1309,Z1309⟩,(R u107 Z2236 107),Z3078⟩,⟨⟨Z341,(R Z4980 u93 93),Z341,Z341⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),Z6986,(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94)⟩,(R u113 Z2509 113),Z3297⟩,⟨⟨(R u107 Z548 107),(R (R Z5304 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1828 107),Z7436,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113),Z3582⟩,⟨⟨Z953,(R (R (R Z5746 u48 48) u93 93) u112 112),Z953,Z953⟩,⟨Z2047,Z7632,Z2047,Z2047⟩,Z2887,Z3854⟩⟩,⟨⟨⟨Z176,(R (R Z4698 u48 48) u112 112),Z176,Z176⟩,⟨Z1342,Z6714,Z1342,Z1342⟩,(R u107 Z2276 107),(R u109 Z3139 109)⟩,⟨⟨(R Z376 u24 24),Z5032,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1587,Z7031,Z1587,Z1587⟩,(R u49 Z2526 49),Z3351⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z5554 u48 48) u87 87) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1882,Z7480,Z1882,Z1882⟩,(R Z2782 u86 86),Z3639⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5792,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2082,Z7729,Z2082,Z2082⟩,Z2970,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4144 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R (R Z5854 u48 48) u112 112),Z1163,Z1163⟩,⟨Z2176,Z7842,Z2176,Z2176⟩,Z2997⟩,⟨⟨Z247,(R Z4838 u93 93),Z247,Z247⟩,⟨Z1404,(R Z6891 u92 92),Z1404,Z1404⟩,(R u109 Z2322 109),Z3220⟩,⟨⟨Z459,(R (R (R Z5178 u48 48) u78 78) u112 112),Z459,Z459⟩,⟨(R u88 Z1660 88),Z7219,(R u88 Z1660 88),(R u88 Z1660 88)⟩,(R u113 Z2602 113),Z3491⟩,⟨⟨(R Z774 u80 80),(R (R Z5638 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1962,Z7583,Z1962,Z1962⟩,(R Z2838 u87 87),Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4410 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1261,Z6176,Z1261,Z1261⟩,(R u43 Z2222 43),Z3052⟩,⟨⟨Z300,(R (R Z4896 u48 48) u112 112),Z300,Z300⟩,⟨(R Z1434 u20 20),Z6958,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u45 (R u43 Z2393 43) 45),Z3269⟩,⟨⟨(R Z507 u78 78),(R (R Z5253 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1772,Z7400,Z1772,Z1772⟩,(R u84 Z2669 84),Z3543⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5699 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1996,Z7617,Z1996,Z1996⟩,Z2867,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4569 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z6438,Z1316,Z1316⟩,(R u107 Z2240 107),(R Z3101 u92 92)⟩,⟨⟨(R Z350 u87 87),(R Z4991 u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1575,Z6991,Z1575,Z1575⟩,(R u113 Z2513 113),Z3305⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5516 u48 48) u87 87) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1841,Z7443,Z1841,Z1841⟩,Z2731,Z3593⟩,⟨⟨(R Z959 u20 20),(R (R Z5763 u48 48) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2052,(R Z7693 u92 92),Z2052,Z2052⟩,(R u113 Z2934 113),Z3861⟩⟩,⟨⟨⟨Z182,(R (R Z4706 u48 48) u112 112),Z182,Z182⟩,⟨(R u94 Z1352 94),Z6751,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u45 Z2297 45),Z3179⟩,⟨⟨(R u88 Z389 88),(R (R Z5047 u48 48) u112 112),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1591,Z7038,Z1591,Z1591⟩,(R u49 Z2532 49),Z3405⟩,⟨⟨Z618,(R (R (R Z5577 u48 48) u87 87) u112 112),Z618,Z618⟩,⟨Z1887,Z7484,Z1887,Z1887⟩,(R Z2786 u86 86),Z3658⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z5807 u48 48) u112 112),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2094,(R Z7747 u92 92),Z2094,Z2094⟩,Z2976,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1101 22),(R (R Z5818 u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2101 u112 112),(R Z7765 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2985⟩,⟨⟨Z189,(R Z4737 u87 87),Z189,Z189⟩,⟨Z1365,(R Z6808 u92 92),Z1365,Z1365⟩,(R u45 Z2308 45),(R Z3184 u30 30)⟩,⟨⟨(R Z401 u80 80),Z5056,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1617,Z7171,Z1617,Z1617⟩,(R u113 Z2554 113),Z3454⟩,⟨⟨(R u109 Z659 109),(R Z5587 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u45 Z1898 45),(R Z7491 u92 92),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2807,Z3683⟩⟩,⟨⟨⟨Z35,(R (R (R Z4171 u48 48) u78 78) u112 112),Z35,Z35⟩,⟨(R Z1169 u24 24),(R (R Z5865 u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2201,(R u43 Z3015 43)⟩,⟨⟨(R u22 Z263 22),Z4869,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1411 u92 92),Z6915,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2327 109),Z3237⟩,⟨⟨Z478,(R Z5189 u78 78),Z478,Z478⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7242,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2617 113),Z3500⟩,⟨⟨(R u16 Z780 16),(R Z5655 u93 93),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1969,(R Z7591 u92 92),Z1969,Z1969⟩,Z2846,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4428 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1284,Z6344,Z1284,Z1284⟩,(R u107 Z2228 107),Z3068⟩,⟨⟨Z320,(R (R (R Z4916 u48 48) u78 78) u112 112),Z320,Z320⟩,⟨(R Z1489 u30 30),Z6965,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3279⟩,⟨⟨(R u43 Z522 43),(R (R Z5272 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1781,Z7416,Z1781,Z1781⟩,Z2675,Z3570⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2022,Z7624,Z2022,Z2022⟩,Z2877,Z3827⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4632 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1327,Z6532,Z1327,Z1327⟩,(R u43 Z2246 43),(R u45 Z3108 45)⟩,⟨⟨(R u16 Z355 16),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1580,(R Z6998 u92 92),Z1580,Z1580⟩,(R u113 Z2518 113),(R Z3316 u112 112)⟩,⟨⟨(R u16 Z576 16),(R Z5529 u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1858,(R Z7451 u92 92),Z1858,Z1858⟩,(R u22 Z2749 22),Z3614⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5781 u48 48) u112 112),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2061,Z7708,Z2061,Z2061⟩,Z2958,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R Z5829 u48 48) u112 112),(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7816,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2989⟩,⟨⟨(R u65 Z226 65),Z4748,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R Z6843 u92 92),Z1382,Z1382⟩,(R u45 Z2312 45),(R u94 Z3199 94)⟩,⟨⟨Z429,(R (R (R Z5122 u48 48) u78 78) u112 112),Z429,Z429⟩,⟨Z1625,Z7194,Z1625,Z1625⟩,(R u113 Z2558 113),Z3462⟩,⟨⟨Z724,(R Z5604 u93 93),Z724,Z724⟩,⟨(R u109 Z1925 109),(R Z7527 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2821,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4236 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5870,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,Z2205,(R u107 Z3033 107)⟩,⟨⟨Z277,(R (R Z4878 u48 48) u112 112),Z277,Z277⟩,⟨Z1417,(R Z6936 u92 92),Z1417,Z1417⟩,(R u45 Z2336 45),Z3261⟩,⟨⟨Z489,(R (R (R Z5230 u48 48) u87 87) u112 112),Z489,Z489⟩,⟨Z1754,(R Z7251 u92 92),Z1754,Z1754⟩,(R Z2650 u20 20),Z3527⟩,⟨⟨(R u16 Z788 16),(R (R Z5667 u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1988,(R Z7596 u92 92),Z1988,Z1988⟩,Z2854,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4496 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1305 u93 93),(R Z6410 u92 92),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u107 Z2233 107),Z3075⟩,⟨⟨Z331,(R Z4971 u87 87),Z331,Z331⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),Z6970,(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94)⟩,(R u113 Z2506 113),Z3292⟩,⟨⟨(R u107 Z542 107),(R (R Z5298 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1792 43),Z7421,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2713 113),Z3578⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5743 u48 48) u93 93) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2043,Z7628,Z2043,Z2043⟩,Z2883,Z3831⟩⟩,⟨⟨⟨Z172,(R (R Z4676 u48 48) u112 112),Z172,Z172⟩,⟨(R u94 Z1339 94),Z6616,(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u107 Z2270 107),(R u45 Z3125 45)⟩,⟨⟨Z366,Z5018,Z366,Z366⟩,⟨Z1584,Z7021,Z1584,Z1584⟩,Z2522,Z3328⟩,⟨⟨Z589,(R (R Z5541 u87 87) u93 93),Z589,Z589⟩,⟨Z1876,Z7475,Z1876,Z1876⟩,Z2768,Z3619⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5787,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2076,Z7725,Z2076,Z2076⟩,Z2962,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4103 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R (R Z5844 u48 48) u112 112),Z1160,Z1160⟩,⟨Z2155,Z7835,Z2155,Z2155⟩,Z2994⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4821 u48 48) u87 87) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,Z6874,Z1397,Z1397⟩,(R u109 Z2316 109),(R u94 Z3204 94)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1647 u24 24) u30 30),Z7201,(R (R Z1647 u24 24) u30 30),(R (R Z1647 u24 24) u30 30)⟩,(R u49 Z2588 49),Z3471⟩,⟨⟨Z764,Z5622,Z764,Z764⟩,⟨Z1943,(R Z7578 u92 92),Z1943,Z1943⟩,(R Z2835 u87 87),Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1251 u86 86) u87 87) 88),Z6070,(R u88 (R (R Z1251 u86 86) u87 87) 88),(R u88 (R (R Z1251 u86 86) u87 87) 88)⟩,(R u43 Z2213 43),(R u107 Z3042 107)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4889 u48 48) u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1426,Z6944,Z1426,Z1426⟩,(R u109 Z2360 109),Z3265⟩,⟨⟨Z501,(R Z5247 u93 93),Z501,Z501⟩,⟨Z1769,Z7288,Z1769,Z1769⟩,(R u84 Z2663 84),Z3536⟩,⟨⟨(R (R u16 Z801 16) u48 48),(R (R Z5688 u48 48) u112 112),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1993,Z7610,Z1993,Z1993⟩,(R Z2864 u24 24),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1310,Z6426,Z1310,Z1310⟩,(R u107 Z2237 107),Z3089⟩,⟨⟨Z344,Z4982,Z344,Z344⟩,⟨Z1572,Z6987,Z1572,Z1572⟩,(R u113 Z2510 113),Z3299⟩,⟨⟨(R u107 Z551 107),(R (R Z5305 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1833,Z7438,Z1833,Z1833⟩,(R u113 Z2720 113),Z3585⟩,⟨⟨Z954,(R Z5749 u93 93),Z954,Z954⟩,⟨Z2048,(R Z7689 u92 92),Z2048,Z2048⟩,(R u49 Z2902 49),Z3858⟩⟩,⟨⟨⟨Z178,(R (R Z4700 u48 48) u112 112),Z178,Z178⟩,⟨Z1343,(R Z6721 u92 92),Z1343,Z1343⟩,(R u107 Z2277 107),(R u109 Z3143 109)⟩,⟨⟨Z380,Z5034,Z380,Z380⟩,⟨Z1588,Z7033,Z1588,Z1588⟩,(R u49 Z2529 49),Z3357⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5561 u48 48) u87 87) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1884,Z7481,Z1884,Z1884⟩,(R Z2783 u86 86),Z3653⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z5797 u48 48) u112 112),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2085,Z7732,Z2085,Z2085⟩,Z2971,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4148 u78 78) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R (R Z5855 u48 48) u112 112),Z1165,Z1165⟩,⟨Z2177,Z7847,Z2177,Z2177⟩,Z2998⟩,⟨⟨(R u22 Z255 22),(R (R Z4844 u48 48) u112 112),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1407 u92 92),Z6902,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2323 109),Z3232⟩,⟨⟨Z471,(R (R (R Z5183 u48 48) u78 78) u112 112),Z471,Z471⟩,⟨(R u94 (R u88 Z1666 88) 94),Z7224,(R u94 (R u88 Z1666 88) 94),(R u94 (R u88 Z1666 88) 94)⟩,(R u113 Z2604 113),Z3493⟩,⟨⟨(R Z775 u80 80),(R (R Z5643 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1964,Z7584,Z1964,Z1964⟩,Z2840,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4412 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1266,Z6182,Z1266,Z1266⟩,(R u43 Z2224 43),Z3056⟩,⟨⟨Z308,(R (R Z4897 u48 48) u112 112),Z308,Z308⟩,⟨(R Z1437 u20 20),Z6960,(R Z1437 u20 20),(R Z1437 u20 20)⟩,(R u45 (R u43 Z2394 43) 45),Z3271⟩,⟨⟨(R Z508 u78 78),Z5257,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1774,Z7410,Z1774,Z1774⟩,(R u84 Z2670 84),Z3553⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5700 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2003,Z7619,Z2003,Z2003⟩,(R u88 Z2870 88),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4570 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,Z6442,Z1317,Z1317⟩,(R u107 Z2241 107),(R Z3102 u92 92)⟩,⟨⟨(R Z351 u87 87),Z4994,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1576,(R Z6993 u92 92),Z1576,Z1576⟩,(R u113 Z2514 113),Z3308⟩,⟨⟨(R u107 Z558 107),(R Z5517 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1847,(R Z7445 u92 92),Z1847,Z1847⟩,Z2734,Z3594⟩,⟨⟨(R Z960 u20 20),(R (R Z5769 u48 48) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2053,(R Z7695 u92 92),Z2053,Z2053⟩,(R u113 Z2937 113),Z3863⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4708 u48 48) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1353,Z6760,Z1353,Z1353⟩,(R u45 Z2299 45),(R Z3180 u30 30)⟩,⟨⟨(R u88 Z391 88),(R (R Z5048 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1592,Z7081,Z1592,Z1592⟩,(R u113 Z2549 113),Z3417⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1888,Z7485,Z1888,Z1888⟩,Z2787,Z3674⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z5808 u48 48) u112 112),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R Z2096 u112 112),(R Z7752 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2978,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20641 ok20641)
