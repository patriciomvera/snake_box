import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 13422362670) (lf 11611185285) (lf 11611185285)) (node (lf 128107668906181) (lf 8781496947082539794470) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187)) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 63225610018867) (lf 1004406080526581774) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092016033906830) (lf 8781713131959281877052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028083)) (node (node (lf 927820697673220230) (lf 7527172381168909221904) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737953542169) (lf 9445471630853560107016) (lf 35737953542169) (lf 35737953542169)) (lf 5973385289) (lf 17114816747)) (node (node (lf 12282224791) (lf 13422362652) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 738671706507608084) (lf 140200551833759) (lf 140200551833759)) (lf 1990891) (lf 3162371))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 9298276004821570879540) (lf 15637733541) (lf 15637733541)) (node (lf 13893197963) (lf 1071954575231483954) (lf 13893197963) (lf 13893197963)) (lf 1067481769849749676)) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 1153044111294464038) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912791199888) (lf 9003074071839315427408) (lf 114912791199888) (lf 114912791199888)) (lf 9298276040563618382004)) (node (node (lf 79724190736521) (lf 94568200912920) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259547) (lf 8707709954294892953608) (lf 12819259547) (lf 12819259547)) (lf 1007699) (lf 141304224719069)) (node (node (lf 118757524668552) (lf 1144008873956327454) (lf 118757524668552) (lf 118757524668552)) (node (lf 1630403) (lf 8560136008302017871892) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 11611234469) (lf 7600977402648716738632) (lf 11611234469) (lf 11611234469)) (node (lf 130305886871693) (lf 1044938474622779448) (lf 130305886871693) (lf 130305886871693)) (lf 7449976937)) (node (node (lf 9887797105876965343236) (lf 12886237248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593222676) (lf 950363987596787772) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 134704738771093) (lf 9372063017957968363702)) (node (node (lf 12013723795) (lf 9150449835259330035736) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 8707529812508821061644) (lf 68723570810909) (lf 68723570810909)) (lf 9224371956932425629850) (lf 141304358985967)) (node (node (lf 87421577519247) (lf 112161729380398) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 801730897383931940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 1004407179635572744) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 8707718990081450033212) (lf 1695823) (lf 1695823)) (lf 7852679219)) (node (node (lf 25840603766799) (lf 94567663894544) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 1071984269629177960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1777875) (lf 141303956283609)) (node (node (lf 810731505810817156) (lf 1409052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356146207) (lf 7674512145478718750734) (lf 35738356146207) (lf 35738356146207)) (lf 843877) (lf 8658083961)) (node (node (lf 4362313745) (lf 12215222326) (lf 4362313745) (lf 4362313745)) (node (lf 40136939708425) (lf 8781496945983028166692) (lf 40136939708425) (lf 40136939708425)) (lf 16712016101) (lf 3244331)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 16912449582) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 846770192461004842) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389501029)) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282405043) (lf 1153044109683851278) (lf 12282405043) (lf 12282405043)) (node (lf 44535523155985) (lf 9445831947411052724284) (lf 44535523155985) (lf 44535523155985)) (lf 139104664576181)) (node (node (lf 1187857) (lf 112159850332176) (lf 1187857) (lf 1187857)) (node (lf 11511056563710617616408) (lf 7231889363602151653384) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 5973286937) (lf 2072701)) (node (node (lf 1677893641) (lf 14227767324) (lf 1677893641) (lf 1677893641)) (node (lf 4362592313) (lf 9002749779680795328532) (lf 4362592313) (lf 4362592313)) (lf 1990819) (lf 3252619))) (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 1908901) (lf 116560447045686) (lf 1908901) (lf 1908901)) (node (lf 59928820162629) (lf 8560136024794692288562) (lf 59928820162629) (lf 59928820162629)) (lf 8523735119)) (node (node (lf 10403045515) (lf 1335324) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 1071979318270083114) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 9445831958406169002064) (lf 679955) (lf 679955)) (lf 8523817079)) (node (node (lf 114908697059465) (lf 11543969816) (lf 114908697059465) (lf 114908697059465)) (node (lf 12013887643) (lf 7674728314962298044424) (lf 12013887643) (lf 12013887643)) (lf 1810635) (lf 9445872513900345131228)) (node (node (lf 1302683) (lf 105563719991326) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 8781505944386189901844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 138552156323916) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 1153024867290284088) (lf 130306960662733) (lf 130306960662733)) (lf 7449944145)) (node (node (lf 112709673787531) (lf 13691805772) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 1044951124644003900) (lf 134702322573461) (lf 134702322573461)) (lf 9003002018649834406084) (lf 66528306077753)) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559221) (lf 8560090967907697573900) (lf 12953559221) (lf 12953559221)) (lf 8389369933) (lf 141304358887615)) (node (node (lf 999903581552459926) (lf 138550008840238) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302198343) (lf 8781451909986754379812) (lf 5302198343) (lf 5302198343)) (lf 16040911047) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 1071979315988381704) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 8560172059089269456956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243)) (node (node (lf 81604190059559036492267526) (lf 7084261372214724771856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968418983) (lf 1153055659186454644) (lf 135801968418983) (lf 135801968418983)) (lf 1777815) (lf 1153058410315284712)) (node (node (lf 954862087049461892) (lf 113254932529180) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216672815) (lf 7674647253467540111374) (lf 69823216672815) (lf 69823216672815)) (lf 942183) (lf 70926889590849)) (node (node (lf 352291) (lf 13691617356) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 8707800041680603316260) (lf 57729259970569) (lf 57729259970569)) (lf 1925227) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 9150404814656219037748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560262142083443753096) (lf 8707709972986590625834) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639725)) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388627) (lf 1044951123033391140) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 9445669822222513602628) (lf 5436448841) (lf 5436448841)) (lf 136905641205973)) (node (node (lf 1140973577) (lf 138548129792016) (lf 1140973577) (lf 1140973577)) (node (lf 11511308769138242387992) (lf 846751500763332616) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 14564368537) (lf 68726792364093)) (node (node (lf 84628054252196339615170568) (lf 1135043453861691420) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8657575993) (lf 7674647256766074994708) (lf 8657575993) (lf 8657575993)) (lf 7852597349) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 1342097980609806346) (lf 109964048269376) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 100344827939109294114947140) (lf 9445579740334361378866) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773485263)) (node (node (lf 13624500363) (lf 1409187) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 122608297689144) (lf 31339638464533) (lf 31339638464533)) (lf 1728659) (lf 17114800375)) (node (node (lf 14026940553) (lf 6715425574329711493144) (lf 14026940553) (lf 14026940553)) (node (lf 1126004373065187482) (lf 8781587002582412951560) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 2056415) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 113260301500446) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 9003056024455457079316) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3440913))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (node (lf 130305886822541) (lf 1062963868517138488) (lf 130305886822541) (lf 130305886822541)) (lf 8657936465)) (node (node (lf 112711552835717) (lf 16644333688) (lf 112711552835717) (lf 112711552835717)) (node (lf 846776247694688404) (lf 1071979319478042684) (lf 846776247694688404) (lf 846776247694688404)) (lf 9003002017000365523092) (lf 113643749955258445950812216)) (node (node (lf 83418980840616371454885892) (lf 86864505847836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980091061) (lf 7674692288364302270476) (lf 16980091061) (lf 16980091061)) (lf 16980353237) (lf 9445881521099733975230)) (node (node (lf 2080612377) (lf 918833291573428276) (lf 2080612377) (lf 2080612377)) (node (lf 15503794375) (lf 936838887815708708) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3326245))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 61027123585039) (lf 1004400582834143244) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717255) (lf 8707800054874742849596) (lf 131405532717255) (lf 131405532717255)) (lf 64329148440629)) (node (node (lf 87420906365067) (lf 11543904272) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107986125593821334) (lf 6936615357632695353352) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1827015) (lf 1153058410180968664)) (node (node (lf 3691241495) (lf 12080021532) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 8707709957593427836942) (lf 12953575607) (lf 12953575607)) (lf 1892581) (lf 141304359002305)) (node (node (lf 1400995) (lf 16644407416) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 9003074047650059616292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 116560312827956) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 9445669807928862441514) (lf 13893214411) (lf 13893214411)) (lf 130307497500845)) (node (node (lf 1138699) (lf 878285499884830736) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 122606687027238) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858316945) (lf 9445777908613570691140) (lf 114912858316945) (lf 114912858316945)) (lf 139104664461493)) (node (node (lf 44531361882121) (lf 864774695634042904) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041835) (lf 7010609499510527197192) (lf 12685041835) (lf 12685041835)) (lf 778333) (lf 114852675792889672121417788)) (node (node (lf 972861642219094152) (lf 864785697058848798) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248559293) (lf 1062930883168108564) (lf 17248559293) (lf 17248559293)) (lf 7315693637) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 116561118134336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114897932) (lf 9445777898717966041138) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407344877774)) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299813) (lf 129757338239032) (lf 64325524299813) (lf 64325524299813)) (lf 102762089264516544363790356) (lf 16577880247)) (node (node (lf 82814444134824463330082835) (lf 7084369463003828371480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 9445795890026731372552) (lf 1548349) (lf 1548349)) (lf 1728667) (lf 115457138711704186634616894)) (node (node (lf 33537050976269) (lf 139648580960286) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377247941) (lf 9445804903823055896596) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 1004379691844468744) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1099008059235991608) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657395038999380048)) (node (node (lf 918828891648401546) (lf 17046683683) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 1044949469739245648) (lf 1499191) (lf 1499191)) (lf 729111) (lf 141303956300021)) (node (node (lf 99516071190661) (lf 1144001175226662940) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 9445579719443640451084) (lf 1564735) (lf 1564735)) (lf 778271) (lf 2105473)) (node (node (lf 4362330137) (lf 1135006073687605300) (lf 4362330137) (lf 4362330137)) (node (lf 15503777927) (lf 1153011673150717988) (lf 15503777927) (lf 15503777927)) (lf 13282196222757368004680) (lf 3309863))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953428113) (lf 1153044109549633548) (lf 12953428113) (lf 12953428113)) (node (lf 8781650092566125297862) (lf 8707908141265799938108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528305913909)) (node (node (lf 113810124972175) (lf 1116971880478523408) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524279136309) (lf 7674512142180183867400) (lf 66524279136309) (lf 66524279136309)) (lf 1630359) (lf 16980599027)) (node (node (lf 12282175639) (lf 927847081589604380) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117023) (lf 8560226076996030562318) (lf 140200686117023) (lf 140200686117023)) (lf 1925351) (lf 1157564759124410560)) (node (node (lf 1315106069256880132) (lf 864790088797028398) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 110514274869385) (lf 7010609516003201613862) (lf 110514274869385) (lf 110514274869385)) (lf 16846282987) (lf 3178813))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 13825065006) (lf 12148056197) (lf 12148056197)) (node (lf 119310502109321) (lf 9445579733737291612198) (lf 119310502109321) (lf 119310502109321)) (lf 9224444023324234301610)) (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 11289650596080848748562) (lf 1004407180038225934) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1712209) (lf 9003074060844199149628) (lf 1712209) (lf 1712209)) (lf 136905641320661)) (node (node (lf 927828394321764490) (lf 7600959357463881646096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 66524816023605) (lf 6936723444023752441864) (lf 66524816023605) (lf 66524816023605)) (lf 8120901717) (lf 2089211)) (node (node (lf 12282159239) (lf 13690830876) (lf 12282159239) (lf 12282159239)) (node (lf 1144019871287656606) (lf 6936714443421567451156) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1925315) (lf 3187075))) (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 1368201) (lf 105565330604086) (lf 1368201) (lf 1368201)) (node (lf 15772246155) (lf 1098976173398360114) (lf 15772246155) (lf 15772246155)) (lf 1135037413930401964)) (node (node (lf 10403029131) (lf 107212584484888) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 122606955462698) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912791167120) (lf 9445795929609149972560) (lf 114912791167120) (lf 114912791167120)) (lf 9150688575524852891828)) (node (node (lf 9731956877) (lf 810742501127651352) (lf 9731956877) (lf 9731956877)) (node (lf 16845889715) (lf 8781496930589865377800) (lf 16845889715) (lf 16845889715)) (lf 1007691) (lf 141304224719037)) (node (node (lf 2080612379) (lf 10603577374) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 8707709960891962720276) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 12684992683) (lf 112163608428616) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301381) (lf 1062952873400696888) (lf 121510062301381) (lf 121510062301381)) (lf 8657952877)) (node (node (lf 9887797112474035109892) (lf 12885450816) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996995749) (lf 1004407183125233724) (lf 103915996995749) (lf 103915996995749)) (lf 121510330671253) (lf 2039929)) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (node (lf 1423172670715232284) (lf 9445471633052583362572) (lf 1423172670715232284) (lf 1423172670715232284)) (lf 6241820749) (lf 141304358985919)) (node (node (lf 105014032031887) (lf 113261241024558) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 6936777502612443775012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 950373879711924232) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 8781505966376422457404) (lf 61028331806735) (lf 61028331806735)) (lf 16577896691)) (node (node (lf 43432789811215) (lf 79167924437008) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 1153049062116687976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827033) (lf 136905641238745)) (node (node (lf 954846693886673028) (lf 136350985551900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956079) (lf 6936714440123032567822) (lf 69823350956079) (lf 69823350956079)) (lf 876645) (lf 70927023808577)) (node (node (lf 4362280977) (lf 918839888643194944) (lf 4362280977) (lf 4362280977)) (node (lf 57729259986953) (lf 9002857874867945439268) (lf 57729259986953) (lf 57729259986953)) (lf 15638241481) (lf 3309867)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 17046683694) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 7010609518202224869418) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389501005)) (node (node (lf 10268778629) (lf 3441021) (lf 10268778629) (lf 10268778629)) (node (lf 133602945179827) (lf 1044951121959649300) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465225) (lf 9002947961154144174142) (lf 5436465225) (lf 5436465225)) (lf 139104933028069)) (node (node (lf 9346855575561) (lf 113259361976336) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242404404) (lf 7674611221371986198536) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 8120901657) (lf 70926889558077)) (node (node (lf 3825410069) (lf 16643981340) (lf 3825410069) (lf 3825410069)) (node (lf 4362575929) (lf 9445471637450629873684) (lf 4362575929) (lf 4362575929)) (lf 8929278100447367282850) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908873) (lf 136351656640566) (lf 1908873) (lf 1908873)) (node (lf 44535388872717) (lf 8707709977384637136946) (lf 44535388872717) (lf 44535388872717)) (lf 8523735087)) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 1153044111562899498) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 9445831971600308535400) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 14026940559) (lf 819738698689396760) (lf 14026940559) (lf 14026940559)) (node (lf 16845791403) (lf 8781532959386884407304) (lf 16845791403) (lf 16845791403)) (lf 2056413) (lf 9445872513900345131196)) (node (node (lf 1269907) (lf 9371810767442782191646) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 8560226080294565445652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 136353267253326) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 1071961172301299768) (lf 121510062301325) (lf 121510062301325)) (lf 8657952849)) (node (node (lf 112711552835723) (lf 13826023502) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 1062965523153518652) (lf 103915996881045) (lf 103915996881045)) (lf 8117540287063797563540) (lf 70926621024313)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 846753699786588172) (lf 12953559213) (lf 12953559213)) (lf 6241755165) (lf 140204578824383)) (node (node (lf 999903581552459918) (lf 139649520484398) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6912811079) (lf 9002812838871671652388) (lf 6912811079) (lf 6912811079)) (lf 16040911015) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 34637770711055) (lf 1153044109281198088) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 8707746011679214305340) (lf 114912858300559) (lf 114912858300559)) (lf 16846315699)) (node (node (lf 81605370651179753903570950) (lf 86871082516496) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 855784546461073558) (lf 6936606350433440595976) (lf 855784546461073558) (lf 855784546461073558)) (lf 1728711) (lf 1153058410315284696)) (node (node (lf 954862087250813060) (lf 376860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216672799) (lf 846754799298215950) (lf 69823216672799) (lf 69823216672799)) (lf 942187) (lf 8658067521)) (node (node (lf 417827) (lf 1117004869317623884) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 9002947946860493013028) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 105565196386356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 8781496949281563050026) (lf 1663051) (lf 1663051)) (lf 130307900154029)) (node (node (lf 13490069641) (lf 3408255) (lf 13490069641) (lf 13490069641)) (node (lf 16308953267) (lf 1062972118612672548) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 8707908145663846449220) (lf 5436448785) (lf 5436448785)) (lf 136905641205941)) (node (node (lf 44531361898505) (lf 139647641436176) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819341491) (lf 936823494652919816) (lf 12819341491) (lf 12819341491)) (lf 16711885001) (lf 114852675792889672658419804)) (node (node (lf 84122774184073) (lf 94568603566110) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601592) (lf 9445534687845413175316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047258181) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966160039970) (lf 112163071557696) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 100344237589254090412032012) (lf 8560172053591711318066) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773452495)) (node (node (lf 7453250302387237781643) (lf 1597612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 122609505796152) (lf 64325255864357) (lf 64325255864357)) (lf 1744981) (lf 16712130791)) (node (node (lf 936828446616682632) (lf 7084360455804573614104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126004373065121946) (lf 9002947931467330224136) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1826971) (lf 9445872510601273245884)) (node (node (lf 1946329101) (lf 116558836432926) (lf 1946329101) (lf 1946329101)) (node (lf 112713432342661) (lf 9445777882225291624468) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3522835))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 138555109113976) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629901) (lf 1071971067906097208) (lf 130306960629901) (lf 130306960629901)) (lf 8657903697)) (node (node (lf 774698310208405636) (lf 16644595832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574692) (lf 1153037515701092412) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 778329) (lf 113643491687329514818043960)) (node (node (lf 83418980840616371656237060) (lf 864777994168942620) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16980091053) (lf 8560136003903971360780) (lf 16980091053) (lf 16980091053)) (lf 16980353229) (lf 9445881521099197104318)) (node (node (lf 2080612369) (lf 954862088592457780) (lf 2080612369) (lf 2080612369)) (node (lf 13490512007) (lf 1062939679261130788) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 122604942196748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 8781587031169715273788) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 1116987275252531216) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974220062870) (lf 7231763262812585050120) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2023647) (lf 2056315)) (node (node (lf 10268893331) (lf 864791188308672540) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 8781496933888400261134) (lf 12953575583) (lf 12953575583)) (lf 1925349) (lf 141304358969537)) (node (node (lf 1466531) (lf 16912842876) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 9445831934216913190948) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846266603) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 136351522422836) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 846774590507515954) (lf 15772262603) (lf 15772262603)) (lf 139104127393965)) (node (node (lf 1006739467) (lf 107212047613968) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 1004406082137194534) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 8781713136357328388164) (lf 114912858284177) (lf 114912858284177)) (lf 139104664330421)) (node (node (lf 5435957261) (lf 10200776728) (lf 5435957261) (lf 5435957261)) (node (lf 12685041819) (lf 7231970428395444469768) (lf 12685041819) (lf 12685041819)) (lf 761939) (lf 114852675792886373586534460)) (node (node (lf 118757524684948) (lf 918828892587393054) (lf 118757524684948) (lf 118757524684948)) (node (lf 140750441922748) (lf 1098959680723943444) (lf 140750441922748) (lf 140750441922748)) (lf 7315693605) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 136352327729216) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 9445831941913494585394) (lf 114912724082885) (lf 114912724082885)) (lf 139654017663182)) (node (node (lf 42333143932933) (lf 878307492667850806) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325524299797) (lf 130856849883192) (lf 64325524299797) (lf 64325524299797)) (lf 102762974726248130400632852) (lf 17114783975)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 6936615359831718608908) (lf 35738221977629) (lf 35738221977629)) (lf 2056395) (lf 115457138711704186097745982)) (node (node (lf 1302559) (lf 98967589650478) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9445831925420820168724) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 1004380791356112904) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1153052355081388088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657395038999347280)) (node (node (lf 918828891447050372) (lf 17046986878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930803) (lf 1044957723055947856) (lf 34638441930803) (lf 34638441930803)) (lf 974919) (lf 136905775554793)) (node (node (lf 117108257235077) (lf 11543101468) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211759) (lf 7674728317161321299980) (lf 35738356211759) (lf 35738356211759)) (lf 1827023) (lf 70927023841401)) (node (node (lf 4362330129) (lf 1144013272942362676) (lf 4362330129) (lf 4362330129)) (node (lf 8486430125394151096454) (lf 7674692301558441803812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915977) (lf 3326247))) (node (node (node (lf 9740205143287027277830) (lf 3473785) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1581201) (lf 1004393985898496014) (lf 1581201) (lf 1581201)) (node (lf 8191291231262545068174) (lf 8781695117560772362300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329169461)) (node (node (lf 113810124955787) (lf 98965710602256) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 8707529810309797806088) (lf 35737953558553) (lf 35737953558553)) (lf 2023575) (lf 16980599019)) (node (node (lf 10671546515) (lf 12885426204) (lf 10671546515) (lf 10671546515)) (node (lf 12819292319) (lf 8707800029585975410702) (lf 12819292319) (lf 12819292319)) (lf 1990887) (lf 141304291885248)) (node (node (lf 10773348927598900822020) (lf 12080021550) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311039013061) (lf 7674692302657953431590) (lf 119311039013061) (lf 119311039013061)) (lf 16040943819) (lf 3195197))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 14227767342) (lf 15369412773) (lf 15369412773)) (node (lf 128106595131529) (lf 9002947947960004640806) (lf 128106595131529) (lf 128106595131529)) (lf 1941613)) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158069854242) (lf 1004417075643023374) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 44535523156041) (lf 9445795918614033694780) (lf 44535523156041) (lf 44535523156041)) (lf 136905641320629)) (node (node (lf 927828394321764486) (lf 109960827043856) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524279119897) (lf 7674593206973476683784) (lf 66524279119897) (lf 66524279119897)) (lf 5973385241) (lf 2056435)) (node (node (lf 6715326495144419672198) (lf 13825064988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 7674584206371291693076) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3195139))) (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 1908903) (lf 9150449851752004452406) (lf 1908903) (lf 1908903)) (node (lf 8634004080183119200394) (lf 1153019369732112434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1135037413527748780)) (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 1004407181917274154) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912656949392) (lf 9003083079038570184784) (lf 114912656949392) (lf 114912656949392)) (lf 9298262528114529304756)) (node (node (lf 114908697059469) (lf 819749700382408728) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819194011) (lf 9445579717244617195528) (lf 12819194011) (lf 12819194011)) (lf 1827037) (lf 139104664527069)) (node (node (lf 10671579283) (lf 98966650126366) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 9002857866071852417044) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 116561655005256) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323589) (lf 1071960072789655608) (lf 130306155323589) (lf 130306155323589)) (lf 7449976913)) (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517816152213) (lf 950367286131720252) (lf 99517816152213) (lf 99517816152213)) (lf 134705007206549) (lf 70926621122665)) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423205656265465908) (lf 6936723446222775697420) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 8389369941) (lf 141304358953199)) (node (node (lf 105014031999119) (lf 1409070) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 7674647265562168016932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743823) (lf 1004417075240370184) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 9445588753031174275132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846332147)) (node (node (lf 43433863553039) (lf 864770297587531792) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841255) (lf 1153051261139943532) (lf 105015642841255) (lf 105015642841255)) (lf 1777863) (lf 141303956185305)) (node (node (lf 954862087250813074) (lf 98959536537628) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956063) (lf 6936723447322287325198) (lf 69823350956063) (lf 69823350956063)) (lf 942181) (lf 8658083905)) (node (node (lf 303139) (lf 12886310976) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 9445579732637779984420) (lf 57729796874309) (lf 57729796874309)) (lf 16712016073) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8560262138234951729288) (lf 7674692304856976687146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429788191944845590604)) (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 122606552809508) (lf 12148170899) (lf 12148170899)) (node (lf 44535523123217) (lf 9445669818923978719294) (lf 44535523123217) (lf 44535523123217)) (lf 139104933028053)) (node (node (lf 1140973581) (lf 116557896908816) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750364184) (lf 9445498652451324379144) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 14564368585) (lf 70926889492541)) (node (node (lf 31337759285257) (lf 16912449564) (lf 31337759285257) (lf 31337759285257)) (node (lf 70922862567481) (lf 801722101290909716) (lf 70922862567481) (lf 70922862567481)) (lf 1876069) (lf 3293443))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 127554490237064) (lf 138550679928886) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162573) (lf 8781496953679609561138) (lf 59928820162573) (lf 59928820162573)) (lf 7449731119)) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 1153044112099770418) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 9445831973799331790956) (lf 1728707) (lf 1728707)) (lf 8523800631)) (node (node (lf 9731940489) (lf 864774695634190360) (lf 9731940489) (lf 9731940489)) (node (lf 855787295240175770) (lf 8560226073697495678984) (lf 855787295240175770) (lf 855787295240175770)) (lf 1810587) (lf 9445872513900345000124)) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 9445669795834234535956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 139651802185806) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 1153025966801928248) (lf 130306155323533) (lf 130306155323533)) (lf 8657936489)) (node (node (lf 112709673787525) (lf 14228414548) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460773) (lf 1062972120223285308) (lf 134702859460773) (lf 134702859460773)) (lf 9003002018649834406036) (lf 113643749955258445950943320)) (node (node (lf 83417800140907063963435012) (lf 138548666662936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16980123837) (lf 1152998479011184652) (lf 16980123837) (lf 16980123837)) (lf 8389369885) (lf 140204310388927)) (node (node (lf 999903581552427150) (lf 819754099771097140) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4899528711) (lf 9445534696641506197540) (lf 4899528711) (lf 4899528711)) (lf 16577781927) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585063) (lf 1004380791624548364) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967751) (lf 9445615774628938547260) (lf 131405666967751) (lf 131405666967751)) (lf 9224480056519836713138)) (node (node (lf 81605370723237347941498886) (lf 94567664042000) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107989974220161190) (lf 7674476113383164837896) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2023635) (lf 1121531563521933528)) (node (node (lf 1237015) (lf 139646432821276) (lf 1237015) (lf 1237015)) (node (lf 69823216607263) (lf 7674692289463813898254) (lf 69823216607263) (lf 69823216607263)) (lf 942147) (lf 8658034753)) (node (node (lf 1351843) (lf 1117005968829251662) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 9445669804630327558180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9150449850652492824628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 9445579735936314867754) (lf 5302231115) (lf 5302231115)) (lf 139104127590605)) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 1153044111160246308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 8781695121958818873412) (lf 5436416017) (lf 5436416017)) (lf 136905641074869)) (node (node (lf 5435957263) (lf 94568200765464) (lf 5435957263) (lf 5435957263)) (node (lf 12819341467) (lf 1062924286098341896) (lf 12819341467) (lf 12819341467)) (lf 14564270233) (lf 114852675792889672658419772)) (node (node (lf 119307280490633) (lf 810742501530304542) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575613) (lf 846758097833099284) (lf 12953575613) (lf 12953575613)) (lf 7047258149) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 9150503900445091135552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827885064449117683724) (lf 9445669812326908952626) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1144045712696983758)) (node (node (lf 1155085) (lf 1335342) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 127557509644344) (lf 64325255864341) (lf 64325255864341)) (lf 64327135043605) (lf 16712130743)) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (node (lf 1126003272882405530) (lf 9445669789237164769288) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1728715) (lf 2089087)) (node (node (lf 4093878293) (lf 136350046027806) (lf 4093878293) (lf 4093878293)) (node (lf 125908377215173) (lf 8781713109969049321492) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349229) (lf 139654620758136) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 1098992666072973368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577380159482921549904)) (node (node (lf 918813498284261508) (lf 16912769148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574676) (lf 1153044112770859068) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 729159) (lf 113643749955258445145505848)) (node (node (lf 99516071190675) (lf 927828389891653660) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472877) (lf 8707709956493916209164) (lf 139101174472877) (lf 139101174472877)) (lf 778319) (lf 9445881518900173848766)) (node (node (lf 4362330141) (lf 12081004596) (lf 4362330141) (lf 4362330141)) (node (lf 15503843527) (lf 1071946878650089508) (lf 15503843527) (lf 15503843527)) (lf 7047258185) (lf 3211559))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1581229) (lf 1004407179904008204) (lf 1581229) (lf 1581229)) (node (lf 131405532717199) (lf 9002947960054632546364) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867061)) (node (node (lf 87420906365063) (lf 864770297587679248) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953558581) (lf 7674485120582419595272) (lf 35737953558581) (lf 35737953558581)) (lf 1826967) (lf 8523849851)) (node (node (lf 10671562903) (lf 12214255644) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 9445579720543152078862) (lf 17114341567) (lf 17114341567)) (lf 1990885) (lf 141304224751809)) (node (node (lf 1315079680977813508) (lf 17047060606) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912455614661) (lf 6936741474914936373286) (lf 114912455614661) (lf 114912455614661)) (lf 15906726091) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 138550545711156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 936846584397103154) (lf 13758980235) (lf 13758980235)) (lf 1135037413930598604)) (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 1062972118746890278) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 9003056057440805912656) (lf 114912724066449) (lf 114912724066449)) (lf 9298276040563618513108)) (node (node (lf 5435957257) (lf 1116976278524887064) (lf 5435957257) (lf 5435957257)) (node (lf 16845873331) (lf 7674692286165279014920) (lf 16845873331) (lf 16845873331)) (lf 761931) (lf 141304224768245)) (node (node (lf 972861642219094152) (lf 11544018974) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1153002877057695764) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 138551351017536) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 855787287454646328) (lf 114912724082829) (lf 114912724082829)) (lf 139654017630414)) (node (node (lf 9887580933094851559428) (lf 13087719478) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987297813) (lf 140751649374264) (lf 64324987297813) (lf 64324987297813)) (lf 102762974708232082422267924) (lf 17114783927)) (node (node (lf 10403094675) (lf 9150404799263056248856) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 7674512144379207122956) (lf 68723839311925) (lf 68723839311925)) (lf 1663131) (lf 115457138711701987074490430)) (node (node (lf 4228112399) (lf 100067101294638) (lf 4228112399) (lf 4228112399)) (node (lf 8412670172896167502018) (lf 6936723459416915230756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 950362884595482632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1153055653616320568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657395038865129552)) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772796967) (lf 1062965524495695952) (lf 31339772796967) (lf 31339772796967)) (lf 581655) (lf 141303956300009)) (node (node (lf 117110136316053) (lf 98967589650460) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356211743) (lf 8560226075896518934540) (lf 35738356211743) (lf 35738356211743)) (lf 2089183) (lf 8658083965)) (node (node (lf 1946361873) (lf 864791195556511798) (lf 1946361873) (lf 1946361873)) (node (lf 1646665) (lf 8560136017098110894116) (lf 1646665) (lf 1646665)) (lf 16712016103) (lf 3162411))) (node (node (node (lf 9740205143287027277828) (lf 3506553) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12886311056) (lf 1004396184921784334) (lf 12886311056) (lf 12886311056)) (node (lf 8781650092566125297806) (lf 9003056046445689634876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 112434676557187077582389300)) (node (node (lf 113810124955783) (lf 100065222246416) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023607) (lf 6936714436824497684488) (lf 66524816023607) (lf 66524816023607)) (lf 9076798002143725928598) (lf 2072827)) (node (node (lf 12282159251) (lf 1116998268757737500) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 8781587005880947834894) (lf 17114325175) (lf 17114325175)) (lf 1892547) (lf 141304291852480)) (node (node (lf 10773348927598900822020) (lf 12214255662) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035269) (lf 8560136018197622521894) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 16643981358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 9445669805729839185958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389501035)) (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 1071979316391034894) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465229) (lf 9445804925813288452156) (lf 5436465229) (lf 5436465229)) (lf 139104664576213)) (node (node (lf 927828394254614662) (lf 7600977371862391160848) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023577) (lf 6936741458422261956616) (lf 66524816023577) (lf 66524816023577)) (lf 8120901705) (lf 2056427)) (node (node (lf 1253401) (lf 1144027563506122780) (lf 1253401) (lf 1253401)) (node (lf 35738356260921) (lf 8560027921910960783380) (lf 35738356260921) (lf 35738356260921)) (lf 1990851) (lf 3219847))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 1351817) (lf 9150512902146787754038) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 7674692309255023198258) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1044957720505810986) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 9445804936808404729936) (lf 696403) (lf 696403)) (lf 9298276040562678857908)) (node (node (lf 9731956873) (lf 864785696656195608) (lf 9731956873) (lf 9731956873)) (node (lf 16845889707) (lf 7674701293364533772296) (lf 16845889707) (lf 16845889707)) (lf 1810643) (lf 139104664527037)) (node (node (lf 10671579275) (lf 100066161770526) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 9445579723841686962196) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 113263388508236) (lf 15906218155) (lf 15906218155)) (node (lf 114912724033677) (lf 1098981670956531768) (lf 114912724033677) (lf 114912724033677)) (lf 8657952873)) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 950373883201585212) (lf 134702322573477) (lf 134702322573477)) (lf 134704470204565) (lf 70926621122617)) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696718364) (lf 6936741460621285212172) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 6241820701) (lf 141304358953151)) (node (node (lf 999886538786652302) (lf 136350985551918) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 8707664933691781955620) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 1062972116733624328) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465358) (lf 7674728343549600366652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 43433863667727) (lf 9663905808) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617327796375) (lf 1153052361456877678) (lf 100617327796375) (lf 100617327796375)) (lf 2023641) (lf 9445854497302812360920)) (node (node (lf 7822230218758660702340) (lf 105557411610652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307647519) (lf 6936741461720796839950) (lf 34638307647519) (lf 34638307647519)) (lf 876647) (lf 8658067577)) (node (node (lf 319523) (lf 1144019870012129344) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 8560226089090658467876) (lf 44535120437257) (lf 44535120437257)) (lf 1117020816129425608) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 100067638165556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8560262142083443769480) (lf 8560136020396645777450) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639757)) (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 16308936883) (lf 1004406082002976804) (lf 16308936883) (lf 16308936883)) (node (lf 5436465169) (lf 8560226106682844512324) (lf 5436465169) (lf 5436465169)) (lf 139104933028021)) (node (node (lf 44531361898509) (lf 136349106503696) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308769138242404376) (lf 7674647250169005228040) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 16711885013) (lf 68727329366077)) (node (node (lf 3825410057) (lf 17046683676) (lf 3825410057) (lf 3825410057)) (node (lf 8657575997) (lf 6936777493816350752788) (lf 8657575997) (lf 8657575997)) (lf 7315726437) (lf 3318163))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9002857882564526833714) (lf 59928551661581) (lf 59928551661581)) (lf 69826438094895)) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 122608163455032) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 9445831974898843418734) (lf 1990867) (lf 1990867)) (lf 16712130803)) (node (node (lf 14026940557) (lf 10200924184) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065187498) (lf 8707800026287440527368) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1827019) (lf 9445872513899808129212)) (node (node (lf 4093878299) (lf 112160789856286) (lf 4093878299) (lf 4093878299)) (node (lf 117111747322053) (lf 8781695095570539806740) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 136353669906516) (lf 11611185293) (lf 11611185293)) (node (lf 130306960629957) (lf 1044949469739221048) (lf 130306960629957) (lf 130306960629957)) (lf 7315726417)) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 1071972722408276028) (lf 134702322458773) (lf 134702322458773)) (lf 9002984002601856041108) (lf 113643749955258445950943288)) (node (node (lf 83418980840614172431630340) (lf 139648178307096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058221) (lf 7010609501709550452748) (lf 12685058221) (lf 12685058221)) (lf 14832804045) (lf 9445881521099734106334)) (node (node (lf 8191210140077751713934) (lf 864790096044884020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 846766893926121508) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 1004393985764278284) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 8560226102284798001212) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 81605370723245044522893318) (lf 810742500590780432) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220161174) (lf 9445363544462503018504) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1728663) (lf 1153058410315186392)) (node (node (lf 3691192343) (lf 864790088797028380) (lf 3691192343) (lf 3691192343)) (node (lf 11732696719620923899934) (lf 8560136005003482988558) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 106994141370981130044981282) (lf 141304359002361)) (node (node (lf 1368227) (lf 14228488276) (lf 1368227) (lf 1368227)) (node (lf 99135754491495030974873608) (lf 9003056033251550101540) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7449960491) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 109963242962996) (lf 12282290311) (lf 12282290311)) (node (lf 7181279307) (lf 9002947950159027896362) (lf 7181279307) (lf 7181279307)) (lf 139104127590573)) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 1004396186532397094) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 9003056050843736145988) (lf 114912858317001) (lf 114912858317001)) (lf 139104664461525)) (node (node (lf 1140957193) (lf 810731499300290584) (lf 1140957193) (lf 1140957193)) (node (lf 16845889725) (lf 1152996279987929096) (lf 16845889725) (lf 16845889725)) (lf 16711884953) (lf 114852675792889672658288700)) (node (node (lf 84122707067016) (lf 819749700785061918) (lf 84122707067016) (lf 84122707067016)) (node (lf 17248559295) (lf 936830091722686484) (lf 17248559295) (lf 17248559295)) (lf 7852630117) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 1342130965958639626) (lf 113262583201856) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947084) (lf 9003056040948131495986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139654017663206)) (node (node (lf 42333143932939) (lf 1597486) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661720085) (lf 129756532932664) (lf 33538661720085) (lf 33538661720085)) (lf 102762974726248130400632900) (lf 17114783987)) (node (node (lf 3422724115) (lf 9150395792063801491480) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372394033306) (lf 9445777875628221857800) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 2056403) (lf 115457138711704186634747998)) (node (node (lf 4093878285) (lf 138549069316126) (lf 4093878285) (lf 4093878285)) (node (lf 117111478853765) (lf 9445795896623801139220) (lf 117111478853765) (lf 117111478853765)) (lf 1892455) (lf 3195157))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 139654889193596) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 1153035862406725688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657395038999380072)) (node (node (lf 7527046280383705464964) (lf 16913031292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319459988) (lf 1071979319612260414) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 974937) (lf 113643749955257345633878072)) (node (node (lf 117108257235091) (lf 10603446300) (lf 117108257235091) (lf 117108257235091)) (node (lf 1135012671898681516) (lf 8781496932788888633356) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1040479) (lf 9408965512754617893054)) (node (node (lf 2080579601) (lf 1116991675178090548) (lf 2080579601) (lf 2080579601)) (node (lf 13893165191) (lf 1098968476816965668) (lf 13893165191) (lf 13893165191)) (lf 8121032777) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417361) (lf 1071979316256817164) (lf 1417361) (lf 1417361)) (node (lf 131405532684431) (lf 9445669817824467091516) (lf 131405532684431) (lf 131405532684431)) (lf 66528306045013)) (node (node (lf 113809185431687) (lf 9664053264) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339772813337) (lf 6936642379230459625480) (lf 31339772813337) (lf 31339772813337)) (lf 2023623) (lf 17114833147)) (node (node (lf 10268893319) (lf 1116992771199516700) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117047) (lf 7674728318260832927758) (lf 140200686117047) (lf 140200686117047)) (lf 1876163) (lf 1157564759124410560)) (node (node (lf 1315106070263537698) (lf 1144050656337707128) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 128106595147973) (lf 846767993437749286) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 139650057355316) (lf 1368229) (lf 1368229)) (node (lf 15772278987) (lf 1062947375842525234) (lf 15772278987) (lf 15772278987)) (lf 1135037413930598572)) (node (node (lf 2885804043) (lf 9664225296) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 1071979318001647654) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912791199944) (lf 9445777915210640457808) (lf 114912791199944) (lf 114912791199944)) (lf 9298276040563618513076)) (node (node (lf 10035389073414974177288) (lf 86871619387416) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819259563) (lf 8560136001704948105224) (lf 12819259563) (lf 12819259563)) (lf 1007709) (lf 139105067245805)) (node (node (lf 118757524684936) (lf 1116987276192055326) (lf 118757524684936) (lf 118757524684936)) (node (lf 1614019) (lf 7674692292762348781588) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 139650862661696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 936852081955274808) (lf 130305886871749) (lf 130305886871749)) (lf 1144045712696983758)) (node (node (lf 81000833945388945089052676) (lf 12885426211) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337364) (lf 140752454680632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 102762974726246480931749908) (lf 16577781943)) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 8559955859918876213260) (lf 68723839311901) (lf 68723839311901)) (lf 2056347) (lf 115457101795695841518534718)) (node (node (lf 86441664369572064459407374) (lf 105564659515438) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7822338331541218279556) (lf 6936741473815424745508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 1004406080123928584) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 7674701321951836094524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1990771)) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 1153044114113036368) (lf 34638441930791) (lf 34638441930791)) (lf 103367511432038938879508502) (lf 141303956283625)) (node (node (lf 117110136283269) (lf 112161729380380) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956087) (lf 9445669791436188024844) (lf 69823350956087) (lf 69823350956087)) (lf 1826975) (lf 70927023841345)) (node (node (lf 4362313753) (lf 918834391085056054) (lf 4362313753) (lf 4362313753)) (node (lf 57729259987013) (lf 8707709969688055742500) (lf 57729259987013) (lf 57729259987013)) (lf 15638257865) (lf 3195179))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 122605076414478) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 9445777904215524180028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 112434676557187076642734132)) (node (node (lf 711647915559436422) (lf 105562780467216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 66524279136281) (lf 7674584199774221926408) (lf 66524279136281) (lf 66524279136281)) (lf 1777753) (lf 17114816755)) (node (node (lf 10671546503) (lf 1144019866924613660) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 6567779561946705330196) (lf 17114325151) (lf 17114325151)) (lf 1892515) (lf 141304157634752)) (node (node (lf 12148121765) (lf 12885426222) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 8707709970787567370278) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p23430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53e58e842708a22bb40dc8347163a06e401b8b13070a0bec0a6800b017e042413e4009960a0b2c57c8b1304522cb42c886c90b76002425984b516520e7c02985b507860f742ec884b0f161fdc1864009960a08a459685bb0f6a2c4c36485910b2e2c3c33781e705962be40f68a6307562ca41cf80530b6a081c1618b1d0cc217641ee83c30782153c26684e509ce143c145830b0fe61fd43c187870fa61edc20880010012053a145cb1d073e2c1459685bb16261b242c8866f03ce29941c28cd3070e1dfc3be8b270e121d0c3a4867f0e622cc42e88867087e28943c1847905161f4c513862d041d1986364859103ce211c424884b0f061e1c3c587d30f6e21a43fb84110cfe0c2c0008009067e05421d5c2cb15f200fc1d2839d04522cb42dd87b516261b242c881e70cc21e0c3e9820f061a1fd43c3880f10d20eac3d6867e861b0c3458947ad8f6a2c4c3648597161e19bc1658a630e121eb4597870f163a0b0c4eb89d30a1e133a3d6c5af0c3e17c42fb8b088cc30e742c8880d10ce0eb433f84270c161c243118b2e829f029c0a745a991021f722cbcb1305ba079c33082cb15f204dc14387e90f061fcc1148b2d0d920c36053830c85971ed458981ed009e0b2c59785af040e087c1148297058a0b3c5828b2d161e2ccc0f385bb05ba164433085970e12187c2f885f716622c2c131820f050a117e3ea88830fd50b2e165845e8b2f19840f588571625117e22f8aed009e1ed458981ed040e15d42d485b3043e2cb45998b050b2e2c2c3d6829f161e04fc659816902c205e4288819e8f5b16ec43580d3021209ec0918af5013e098402e8a4112ca27e43eb81d50f121eb4074486b81422bd413089ba8b2f1ed40f68cb508be2bb4052823e88bf117c165cb13052e0b2c16282cf163a2c3c599870f03d619842cb8857843e08a45828b2d05ba1b2433e88670f061f4c3f4841100120a1a428c019047d117e05a8605009e1ed458981ed040e15d42d485b50b66087c5968b29166610bc3648851163a11644e889eb053e2c3c65986b506261bb427482f288b3117c294845890a3181438782af13b227442a9845e8f6b0944126824f04822cbc58e8aed161617b404e8ce110a22ca42da87b5043e08a45828b13165a16ec42b8af919b605a42c7839f0966131c599870f055e1b2433f886910d61e1c3c4884910aa176430683dd084e0f0266dc1e9026a04fc58782dd046e1f8443882990fda0a0a48bc41d08b5215e589839f15da2c740a381b9006e0ab442b842707820f14286840f09f232f4053891690af02742f681e919bd1ed64288b290b6a0944597824d163a093c57682411616338404e85ed052e336c57c87b5161e0b1c599859716661c3c57c8037037202742f68a6319ce183406188570f5320fc3d44ce783720e7c21383c1078a1434266855113191ed601b81b9073e02740f48137046e1f743c187a30f6a030c0a8842709660f1266dc2970bda07a416282cf16262c3c59985970e1e198411b87dd0fc21e0c3c487f910ce1fb41a2867d05fa0a12428c24f15da0904585809d04a22cbc2f681e9049a2c742cc842f0076336c11b87dd0f061e8c42880c30c1a06e43878af9059e2cca672c03b073a0b141638af9166606e425a80c3075a338e3d3881190e2204266dc24f15da00ec1288b2f085e16641ce824d163a09045858ce1013a17b41148b13165a336c3c187a30fe6203442880c3075a0ea430681b909660cfc1a085d715f20c440c3816a99b72cbc576809d0bda07a466d4ce1813a17b40f4802d00a6013c5948af9085e06e466fc0c30f4633763c18cdb8fba08da4f1c09d046d277e04f8af5013a2bb409180991383093c02580d292bf27041318b0b0bfa2cc44e08cdb160a09b4593831f161e278c4af89de93c70b74589499b90e21f2a4afc37106f6278c4cd81d512bd336e2fe8b310bee2cbc1128641165933662cd803d03f9335e66c8af916260ab414e8cd699b3013c10385b316262ccc157829f19af2c7466ac319161d189657a8b31015617f411f46238c4615cc3124a4183d2017413082108f8322443e041058b4e179a081c10300320412483c667058e1a8a481c903092a124448349039482241c24389029483124c2478a4099a72c7459a838d1625241e483848b12012e1e6698b8705762f72669c2b9057a2e82668c05b0b760842667c0b10a81333633385a50d392cae27184e1015202b42a0480990ee21e4404481d90c62072584cb0904c62cc41f28b2a96132c2c1f28b089997029412280d2880310041fb84fc999317f431c4cc78e9a0cba2ffc5ff047d331619a8cc38e0e1c142c54cc1834e00aa208c5bb0425102e20884e5081532fe1cf84c70b620f123a3c7470ef917ee2fd85f90a8132f628a819c997714540cf4829911220b23c9c793105127f61bd89fc997305740ce47538ab60f3c20c849708f519ae38187528c7b1bf4398463b8af6160433586390ead0cbe31e85790c75068628b819e832f06842748196865b0cbc29f832c996f16942f34a258c1e18542c54a158c22185c2c54a118352072249ec50b05fe1b4228cc6490c8a31e2269c4a709a6146425d4937926e284451282f7142924de4a0893d05ea24da508c30105f62842053caf903162c4a051c0a3014e150265ac5850ae6013c1034cb3827e0a52658c1e503f1) (q (ReplayFast.packedGroup 6 0x2c2c2f48b1300122bfc0f2892315da095c597859b04a62c7415581f70f8e22043ee87cd10b61ee43e588710ffa2c4c1c5800915fe0aac0f28237068a0d0c005870f0ff62ccc16487ea8f0b098c3c24927826a04fc3fd47858b7a1e123fdc00915fe2be401e8b130556029c3fd49258e1a0d12491c5e910b22c2c589800915fe079401c809d12462cbc12a8b1d0556159466e87c692472164585809d00122bfc01c85e9124307942cd88e1846e21be3f088710f9607e2436c5130bca1bb242cc243048e091458e8b2f10b22bb2435c1e504da083a42cc00915fe07942cd803916260aac0fe87cf107e20543e588710ffa0c7c5938387068a0d0c38781b916662be4164813f02c20594028885890d324844c981d112b5219e055823e842b1f4c3ee821490b32ca4259839d085e0eb242bc5a90f8d214e41f88148f771c2430e85710b5618dc59987490f75212e2cf8b32909310443e34847821a2382229c44108a615023fdc1b502991fe62f6809d050a16a411a47eb836a06dc57c8aed027e1fa60248160842b097c11982310ace001c10a47d787a600aa3dfc09d01851eee3858b34820f07cc0048aff03ca32cc16c8319041a2c2c3ea810704611eb60048aff005a010401e8b2915f2131c09f8168878b16ac0048aff005a010401e803916522be4576839f098e0f123c4c1e50b3e0ae40fb47878fba1f4c11982310ace001c1084285813a002457f81e504621f843c487ed050a2c143ef87870faa1f1c0048aff00722c9c0048aff03ca32c42b0820f05be2c4a3d2c50d09f90a163e3800915fe00e459381ef0f4a2cb42e28285161e15943d68cb08f6f04fc3dac051098e05a23d6c29700122bfc2c6859b0b3e16845978b331652199c1cf8a150d4a131c58982b115f115960048aff05b707940fa42858f8e002457f803903ca1eb40fe8565050a0b6c58947ad80122bfc14d8b128f4b1f1c0048aff0f2b00e43c8c59519611e3e0288cbe8de3199c65946e98dd2139c378478b835a06ac015478583d21f4c3ee8211000e08d23c1c8830f491e062a9872c8e871f841d58a408e67160431b472b8f020032393c5bf098119fe43887fc8b3b071407f43c588a20f1225ac39d0b3a12d41d6467d889e10fc2a0466191021fa2312c7950f7d165e29d845a8b231cac29587328adb06dc1a1456b873e0f12268c06d09f913063a4863688bf1e4442c441191021f4a1d5c7890fad0e5626084c709fa102c186c3a100d211dc2e483da859b17b411942cb8be617d42a0421b8b1600ac10d858b00561afc0c182f28587199c34f400983da1ed458982cb15f2002414b829d19ae0ab415a8b0f16162c74599821f0452199c0f485b3160a2cb410385bb0026012c14a8aed06260b64593814f041e0b0c09bc7d5020f220c3ef4009843e002201bc5f7047d00261658af90f6a2c4c0f68b0503ce002459985b3006e2c9c16f8107163a0b34103822900962cb457685bb029e083c3ea87870fbe1fac1618b0b19aa04dc14142c3813a08e42f485ed165e1c9c30f414f84be0b0c58541078f6a2c1401b810716160b2c57c814f15da06e40f68b2712b60b0e136826b0c49053e58287b5162600dc59382df00122ccc2d981e705962be40f6804b014a081c11482c7165a2c3c2dd813705061fac3c387d5041e09b411f85fd1661041e3da8b13006e2c9c1c38b0505be002459985b303ce0b2c57c81ed04be041c576804b040e08a41638b2d161e16ec09b820f08be0a0a083c1b9013a0d0c11885a90ff100de0048b33160a079c1658af90f6a2c4c0a78b2f05862c7401b8b0b020e00b4025805315da2ca422c81b9013a166421789d119ca030c58787a3026e0b743c187e90505041e0048b33029e2cbc01b8b0b0bda16cc58281e705962be43da8b1303da081c1638b0f026e0b7414187ed0f121f844ef8236806f0024599814f0b662c140f382cb15f21ed458981ed061a081c11482c7165a2c3c09b82dd020e026405580a515ea2bb402e803708221f543c387850fd600342b68286820f2be458781370b76079c5318a65047e160c30085fd064a2cc414187eb0f0e1f54107841104de015c57a802b028a13e40e28479020d0c3659781ed0022012c029823f15da2ca422c85fd085e257c59842c3965e16cc3da81ed059a081c025805315da2ca422c842f13a1053e0048b330f6a053c58e82cd0e4e0e541ab414f80122ccc58282cb0f6a2c4c0a780a7032e248c1638b0f05ba0dc4492414f85961ed41614009960a00240a782291659053e3da8597161e2c4c16f8b2706262c74165814f0e162cd41cb82c39626054e05381970716249a0a7cb130b2e2c3c16f8b2706262c4c364859105962be42dd814f0bb20f74161867f10de1e3c3dd886d0f16204c3378b1d02a60d1c1868b28868f0e7c02985b507810c361658af907ba0b0c3da8b130d9219bc53183a513de134426785510a1e06d44c8415385962be4213815316520e7401f83ac82a72c7458982df164e0b2c57c8a63073e014c2da83c30a9e1334287830d165e114457680370372029c0a9430d8c9a190459a8b31072e1d243be42c3896612d4594828b873e014c2da83c2829f1ed458986c90b22165c58782cb15f207b442487870f4a1edc3fd885310d219fc33e84b3096a15ac594839f00a616d41e28207084e0b0c0a7860d165d) (ReplayFast.packedGroup 6 0x26540d4838d052a05040e4438d83e615ec334863b043a1064033806d08f508ce58981f3001208cc57f402d805a01ac13d8b27020e2c4c0f9800915fe079466580d316160064010809901422bd413289bd04620b7c3f08b0510e2089410e87cb165a15ec2ca8295052e07da016c06b04f60e14593810700122bfc0f2802d096a0a5c1a481f5163a1f2c43887fd06860f141c68aec896b004c0078b1303e6002457f82950af6199c10e8b33160a0acc16f89cc878b0d240db8b1c871b00b40098011001e0e1458981f300122bfc0f28049009a036457c8b29084e0ac41ce85a103ea1f243e587cf110621c441f87f50ffa20541d684b50966052459983110612199c36182df052a2c141a4821d163a15c41a287090d390a160ba82718a2e0672035cb27020e2c4c0f9800915fe07945318a6504e22c2c0358b0505be053c3c388810f8e0a14144838705620acc1558af916662c743d6831d063607e42d0859b16522cbc028867d197d0e1e0048aff03ca07dc0fa859f0f5a2cca142cb1307122772035c22500d508ce15882b315f21bc4599406b80122bfc596859504e22c2c593810716262994035828905ce0ba41c489cf137e0acc1558b33163a0c74119875113ce0db4508899884671c8c1ab406b964e2c4c0f9800915fe0794035821d0b962cc42f78267046626fc4de87e105ea21c43e581f680d72c9c5898a6500ce01ac57a8265137e26f41c3835d163a264c18d81ce84e32c9c0838b1303e6002457f8a6506320cac58e82ab070e273c14489dd05be2c144df836913ce0dbc598875704e21734142436f8b9617f4428821c850b2bd411ac0670439085627d819c8413145c35886ec820f002457f81e5020e090c12a825316162cbc576859b0bda00e404e88e0820f041c5858b13163a0c7c5938387163a041c5858247165e09145768b1300122bfc0f282ab0b3600e40fe87cb10e21ff42b641079626002457f8b1d0556041c0c38a6314ca0824582821506160bec57a87c70f92220444187f5045a0a1459885bf046a2cd466983110d861b1c1908b3306de17a42f686370c722cbc3a58475071a15021b7c20900122c145898aff163a0aac17d87c711020a145988235166a334c3e588710ffa1f740f2836f13c62bb21c6c5a50e4a18742a78ccc86df2c4c0048aff0556095c4928b2e850b17bc3c2423584ea2c74589800915fe0aac1048b0505f61f2444187f5042a041c0c3838b0e920c44361877c84132c4c0048aff163a0aac0f282fb0f8e22043ee82090b9615945988af5041f17bc134809f046908260838187163a2c4c0048aff05560bec3e488830fea08243e388810fba07cc0f28a65043a019c0368af5013e083c593828504d22cc411b85e90bda18dc31c8b2f0e9211ec59a841907190a1604f800915fe0794118420f813e0d64132828484132c4c0048aff05560b641728309070e2c9a083c1f310b22c2c0838b050412019c1e28b1d04ea083c2b2821c841f0dbc0838b0510b22c2c589800915fe0b94593820f163a0aac1c3828913f10dbe0f98107160a082403387eb10b22c2c589800915fe0f1458e82ab05f61f1c3e487cb1102220c43888010fea1ff42b2821d05b20b94593838704ce0c241a18b310c6e1cd40e8836e8acb019c589800915fe0aac17d87cd10b61ee43e388810fba15f42e58b310bde249c0f9800915fe079411b8099001602740158aed00921fea1e2c8591616094c576809d00122bfc01c8255165e17b44904209820e2c143f58859161607cc5328af5041209941348b2716620b942e5821d044a01b431b8639165a11ec3a48419078a15861898b1c878b2cd41c6864d165d0e36589800915fe0aac17d87cb10e21ff41c687bb0689082642c8b0b013e2c4c0048aff03ca082458e82ab05f61f1c44087dd04610bee0048aff03ca0bea142c00915fe079411887e10fba21c444087cb050a07dc576859b04ae2cba104c8591616002457f81e504aa094c5978aed0b3617b401c886f0469041e42c8b0b1626002457f821504122bd404f826100ba0c2c14b82b105660aac57c8b33163a199c083430b80ba09840f2830b042215842b381f710ae248a185c1e50fa61f5444088830f8e1f7c0fb8563124508560048aff03ca2c9c12f82df041e2c74155821511021f1c17dc1f70f1207d42cd8b33078a2cba107c00915fe079412a8253165e1fe45764209801208243f58859161609d417d820f16621c9c1898b350fd62c4c0048aff03ca2c7466982ab12be2cb42df86370616095c597859b0e1a274c0fb430b80122bfc5898b1d0556257c59687eb10b207cc576825d0072168c2b287c911061fd418586c7166609dc333858b003e009445d838101fd083e589800915fe07942f782630b7a1e1410788810faa1f1c44187df046a000c04e856515da0aac1298b1c85f709d410487eb00121c2c17d8b310e4f1c9c11642fb9626002457f8859161607942f782630f0a22043e382fb125a0e2c17a8b1d03ee09542cd8b2e85f72c4c0048aff03ca0bdc17d80a703ee27e4164884a9323019427e470b966a09d416c8b1300122bfc0f9839113220bdc0538313163a1c2c5998667059232ca385c7890e16274e3e683450fff216c3ff499196260e4449f49658b7e18da4afc1e50b2a1b2c0fb830b0f92220c3fa4923813e098411a47eb90b2))) (q (ReplayFast.packedGroup 6 0x17fa335c55d0cd5081e0f68206877b0e7c1de43c3873e0f0a336c4af0cd905162588144843b07bc10e44cb8956132a267c4ab099d10961d18424877f0e7c1df43c1873e0f0223dc55b08f50f6e1d083da847f07c411f447d8ab611f223cc55b08f111fe2ad847e8903156c24047578aba1d5a3a7c55d0e9d0a560f98294965307cc6594b2782f206820e6c55f0399071e2af81c68393157c0e447518aba1d423aac55d0ea923b61bd88ec92bf1bdc4af47fb86ee1fea3c4c6b70f112c4e0b98198839f157c0e74b0f87a213f2585c3cf0936103a0b3c01b02cd2c2620c845a8397157c0e54b05904e1b421dac4ab0d2e0ed21c6c6bb07192bfe27d819a95f30ad415e8bce94cb066c0cf81571095173e2af85ce94c70dec0c082ee944f0244446c175197520ce419888c88a7114c40f4a1182f2067225ac4b507d927e6285867310b227ae42886d281e303c407a802a90b3142c2a6885893cf13e4207480990120e4a4f1c30f0725277e37d86f90b15206e43c881a93bb162c19186af0dcd276e0ba8091033127660ea899c8fdb21c43f649d78d6a1bba4e9c68f0dd11c2e32a84650c0a1c2a4e8c6050e5d133628884cc83eb157c1c081f4819b033401544b9894e12e23e5c50f0f95273e3b789cd8d621baa3c6c3a707d90036006883f0f190c261be8308899b1a6c26641fd8aba07f24e4c4f9033126564ca887a9067210441948239122208a4e3c6fd06a21a3c39649bf8dfa0d4431d49bb8aae1aa44dd403783e200da4ddc62b0cb61cf42b6885c8f9712ac3e544d989b2135c1714999894e140c0a586790a8e12ea3afc4ab0ebd08d62558234932b196c430c86310c1132627484fb0dd50c261448308876b0ed4264495f8aba1dbc358875085cb0dfc2ae82e48f971a343e5495d8abe0b924adc55f142124b60ef8928899b12ac2a884cc924b05d42af81c7033e066c0788924924f154c397492582aa212a3f3c8630fcd221e25584cc85db0bb444349218ac2201a477c8510da12166253814910b123b62af81810352073a470c5510e6122ee20c8540911f14f422e47138a8a1c4a176c88910e90bae17584fb05d91c4e37a86a9094e140c339871287e30fc436647fb8d7a1fea437c17910d714440cd47fb8aba1dc43fd4869894e216633984ba83fb0df40fe485588de040a416c09119751c4e25d882d1066222442088751126223436687370c821c4a428c82910e9212e044807f005520de33c86d0878b157c1e2482f894e0e9c25b47f191221fc2413c56d10e52066448883709bd205635b86bb0b15200644b87fd90c6209a3fdc6f70ea11fe634d85510e591fd6281854d094e19cc38b81b509751fce0ba87d28fd7157c1bf8a10899b057426647df8a0e175c36a43f189b60fc23eec6b50dd51eb61a687ac8fa7157c1b98a108f97154426647bb8d661abc2c547ad8dfa1cb2187c30f111d1c0638086ff0b151e2625786ff0cd91e1e2ae870306fe1d5a3c2c4ab0a9e13323b9c4ab09991d7e1d784c88e4f126420c84568e47168c30f470b88261172378c4ab0991053e2f8814e8cff1a14349858a8cd31694352463b85120cc22f4c51703350e1e28b83868b9f069c07881c68adb224444742fb867e0bea2b2c6ad06be0e622b0c889110d1306417871710f2222a25ac82d08a7222440c43c586f6060450843998aae1bd43af82fb0e72221c4448892872b1c0c358855d0ee60dd43a8438d8b7e1d3a1c3c17903350d1625586910bf6162a191c6810d16162a187c89110090c260bc86bd05dd0bee3af82e98dea1c5a172c17514210b6634a850f0dd507e602081f8846b153c1d784ca8467173c2e684fc846317f431b41fd8e0607d635e875082a719843e3414f8b461882002c1e5050600140fe41078246034a06ec2df0b7a21aa053c5c5046900b6589800915fe00b405382ab0ac1029e0048aff014e2bb401c802d020e079418f831316162c740fa809d0f8e1f2c44088710fba1e9c3fe82370bd217b42f78b2f1662037421381b70185037658e87bb0c420d142b884c119a5036e2e58636814f00b40838b1300122bfc0f2831f06262c2c58e82ab05f61f1c3e5888110e21f7442a80a7165e166c2f682370132027c57a812301b6109c306870d166a0e5c13e40a7805a0c7c585800915fe0c4c58e8b1305560bec3e388810fba0c84191810703ca298c5328453014e08c404c809f01b62bd2053ca6514c600b4191832108a60c7c5858313020e07cc053801901422bd4134826116622c142e582e50439029e0538b1c81b72c4c09180d7001e012407f837302a503662d5872c814f036c0248af9014e065c0da891480d7036400880dc805b2c9c016829105120a4c589800915fe08cc1588af905662ccc03582ab163a0d3418c8b0b029e0e6459a831d05b20e1408381e514ca256c4e482e9160a1e1c440827b0fe623b43b381dd061d0ba617382e914221d4443489cb03421d6c4e3414f820e07cc5318a65029e09941338b0515ea2cc417382e9044a0e540b281a10d4108ce016828905b201ac1c28107162608cc1c3827b0f9223bc44187f503ba0c22119c02d0512041c4ae402d80d60e14083802d04660a5c1a48b1d05f60d0c33f87ca846708cc4ae402d80d609ec5938107162607cc532802d15da0f1411989cd11de26ec16f80b906d20d9c58289d113b6) (q (ReplayFast.packedGroup 6 0x373e2d185ab0dcd373609e80a9005536860338da09b97141c2eb8d2881131444044815b033137262f086ec9b8f011c2d38405078137162fb85af04921882368cd730da221cc2b68dc3134e26e442789a29b8737140e8892f129e370c49d4dc592d6263c4ba8dc386ce359a6c6c9b51b1a262a6e0cd730d9936fe2a885530ad536f62d685b10b2136ee2fe8d6096932d245948b3e9b73048c097847a9b6f007400f88149b6b313c62b864d18a11dc63b8834d073536ce01081689b6301240b44d1d8b9634726d7c051005536b607e80fb005536ae0268da9814203526d3c04f00a6132a6d2c57d0b0618e26d1c5730c71368610e86bb0b961d5a291c52308c9367e378877300a205826cec52b0a5a0cca660c3cf08de103a11ac50d0469137e024804d099503c65d480f083971ff426f40f181e205fe5d481cd039605fc660425b8096096a6cdc0a10201366629d84549b2f06a40e54d95893a102a6c9c0f708f5364642482109b1f16043514ba9834a05ec0e4463f8c7e0da43178ba89a9b35341d44891834a2242176c6d105da1c6a6c6c1d11295362e2a98d898c361cba6c3c1a50a81361623784a088cf10542334d838ec2253a6c0c761122532d60bf8cb4907320e436a49f98d5627e24f5c50313d612ea6a0c5810c4121fe2a183a71a8120664cd87a6830b04ec0c247bd8af61a8a0b3c00f02cd1b4e02784d38b66081a25ec5d7107d0f8e4a789b903ae244a1efc4a707be20ac41a88291032189443a819107c61b4a1f0c73d104e1b521efc4a709a612f41f081910f7a189440c887f07bd0f861f083e9103221cc3694d7f8a06142c4a44d7d8b86170427e425b8b5e096c1034d7b81f2071a6bcc6790a8623ba6bbc3a7097120ce41982e89aeb19d4582c6f5160a1ce26b9c6a90d5628ba2ffc3310bfe0cb26b8c6fd0e5e0cd4125c24b006d35be11e858a9adb140c339854511dd05ae1b5836d137905960b5801302c935ae14982890d4935a628084309acf18ac39e4d658c56196a6b1c0ab00553586052823e9abf0e8c2a043df87be1b4a6aec41908b9356e2df87009ab31c043a749bf835226fa6abc04b040d35562ef85e30b1515be2b7885307510ec62f183b1080d354e38183309aa317943774d4f8ece27ca6a6c8170fa1352e31986310b1535262d683c09a8f069c07d81c69a8b0f6c27e4d4382962e9a6a0c4b7162a10e269fc4b710a32144366487d8d9a20e641c887c9a7b15ec34f4d3b8b620ef269cc41d08b91996332869e81a702840694d3785f21b4269ac7030ead34ce1e784789a6305e40cf4d2f8b9e210a696c08302ee0662695c523086d34a641e881b10f1349e041817704e134960488196842b139c10a4d238a7a116a690c04d0b620f0a438c3c910e1347e1e185ad08b53476033821c9a3733d43984d198dfa0d443984d178d621bba68ac08f032d344e3b786f71a231ac43a74d0f811e067a686c2930cd9272627289c89a171ab457c4d098bc2162a1f8c81b107a0fc2683c5b50ad5341627d819e9a0705d40cf4d01879e128267fc3a50cde1bc267ec381039133ee29d873091df23bc25d4cf9809a0f0267bc1810d7a0e041774cf58a761172679c071081933c602f809699df0dfc676c7030ea11f163fe87c499d7277c2a0473b8c561cea674c40d19cf13dc3774ce58092034a670ca250836115266fc6f50d521cda66ec32b0a811ece253840f08160f1c1d287b3105212da66dc045012d33662fe823e99af0f3c23d4cd593be1cb2669c047077d0fc633985d707e133362d5861e997f106c2a0417d830605f2218c3a7097210c458ac821106121960c48b14896b150c1d384b509711e4e3c9886499730fb42298430996b05ec0154cb38d522be637a873894cb06a40e349bb8c161962491c5b107811a9e20c84788d431a9c2ba86a0912305ec0a248898b960872006c00d0add0026016800905a5220e2d383c090f321e4366488180a616d4103487989b60fb243bc6f70e9d21c620a846484430b1411082f090c701441e0485b883211ea427c62b06d21cf2422c045008e132a031c06309f90ee61dc86f082fb05f4015470b8aaa1c2a1a2c6830689210e2888a64908317c4310483f8ec226ea389c7610e250aee15d8af883f316840fc42fb8a9a0bea1b7c1e712450b360f8836e83d307a4166480b83ca3362143c511197108360f3820c83d707ac143428383d60a0a108c1e7042108de0f48236847307a411c43a9873a0ea21d6c39d075912f625384bc83ef07940fb44bb894e12ea25bc4a7096d12fe25384be8e73155c39c41bf8ab206fa39dc5570e751cde2ab87368e7f155c39f44698aaa11a2232c55508c9119e2aa846683f707940fd4139901604e241cc84110711e6e438879a9077220c41d480f9106203a3e4c8830f9120864318820907b21e443b481f9112207a3f7c8890fdd1f9644887e49007200c42748179006205a3d7c83f0f5d1e7e41f879e8fef216c3fb47b990b61ee2395c8810e551eae44087aa8adf21142b7483b908615ba26fc83b09bd20e641e84de8f6720e426f41398f6604e2599c5bb0427079c109475f8a1a153c3af4b3182ea072239ec5570e7924f6355893c876b15441da438d8aba0e324ebc51713ad276e28a89da814f07bc053420f83d2083a433c1f110cd241e2d98906965f172c66445ff83e2) (ReplayFast.packedGroup 6 0xe5446e875d11ae09d434785910c42154c4e347158b161b444698017052e081c38a471b8e361fe45ea82a118891fe614d829917c11c563ac839511ba1d7446b834d0736237414b8029003e0dc445b8637043a22f414a862b0e2a1c6e5e48c21055630b2103c275040d1c5646e88b70c6e18ac38a829905422f5238acc4505ba3002368c76d118a1d8446e876711ae18ee1ba877081e703cc210847a8bef375430e85f30e9d13d624989ba87c7131c1e143978bba3422102c7150a3e1c6a101c0ab19b105ae0e8896081af003c00c80d6809314cc298804902d60d64199416b82d601246ff820504060e5c1f185f71bda2a1c1118a7b13890f8e2fb8a8914fe13d42718a5b033e063c31d855b0aba157c1f1892f128e18bc6f68a868c7717dc2ad855d025e2a14197864b150d0e5e6ff84f509c61b441cb8a6d14e637e431d8a588da313d42718a81155e37e452f863b833e063c49443979bfe06dc4b0420589ea138c5618ab1150637e42fb8a6114ea067c0db8914840701241cb8de4837b282c3b08a0682d701247098dff13ca05ac1cb89c501be156c279855d09c637b40de826914f62a8c55582250dde2a9c36589ed0c5e27da0decaa904c22a7c1128abb15ce156c279855f09c62b8437786cb13da039c4cf416b80922a946ff8ded02d609a456b416b9bda2b5c2ad855d138618a44e5404980921fe4102839a8093081431d80490ff208146ff827b0abe156c08181bd02d6080a0deca7515862a0c0db884682d7156c2ae832f037a05ac5368a81150e272c0db8986840715742af89a113260da44cb40498ff2080c024827b1995080e3fc82050c76080c2e984e309ea066c3ac855d0abe149413d822919960b5c26f866f0dbe36346bf86d1104e157c4d382ff123d209e2ae8d731b82209c6e142039bfe029411f857904f6332c00780430406087411647f99bfe09f455c870d89ea138c68745f78ab6157c6f542059bfe156c27884f30aba157c29284e30e1a089c1018205043e08a470a839704f60cbc37781030ba217dc66587f88bef07c42fb8dc5047e187c01287ad0d1228923fcc55b0aba0cbc27a84e3033e29e429285310abe1cbc7038a6714d636340c78d828e1b15742af8ab314fa09ec70e855f0ab609ec081855d065e0e5c5598dff052e14bc279852509c62a341b8831f05a20b4c386804504561bbc3fc815d012a128c47985ab0bee0f0c22b862091e7156c25185250a5e157c22d890315be2b6c36588f28ff301142af855b020615741978dff0a6229e43fc8e1f1256128c7108ada925714bc278852509c6389422d878f080d1fe62d585f7047e1fe430f470d85a60b4414b855b0aba0cbc2af8103151a37fc29884f509c6067c11685a51256388c386492b94b229b453b8a7114de063c16e826f12551c366ff870d15a22454534470d8a4a14c43978dff052e381c550870d1be62a6a550c5250a621cbc70381b714ce24560c7891494f329e456a8a8915ce2a840db826f12d538962ad852f0a4a0ffc22e84a09c3f194c70f4a8d94e62a3455d4e1f8ab61574197864b15c12ace11182251c3e0e5c13d8e1d063e13d4271819f1bfe14c416882d3156616ac711c5f7047e187c00887f980421fe40b14ab38a4a138c27986ef09ea067c298872f156601442d884c702c61a740108581047d2ace27184f30dde13d40cf855b0a5e13c42af852508ba1034250890315be2b6c5598e218d96363270ec31f1c39387e27a84e30446067c55cce13157225ea70ec2d10092332a125c0a50495386e0f981f1066933460ea88ae83cf079c6684e1983aa26e270bc1df123d38562ae855f043e29f2709cdff0abe27644b04a7d94fa0e0a708c7cf1c1f1e7c03a4e0d8f3e1f3a705c5790c4138262ae877a9c0f26342af89b703a2253255cc55f13522a760e8893e952f17b411c4a7d89e613d417982f1063e37920a9c28302a607ea53dca7b04de098c53e4a7b94f609a454b4a93851e19b24c3c55b0aba18b44c34a8f8c52280a31dc5330a6218ea386c70d1529299e5338a5e94d72a74557470d951e1c345494a6794ce1c345354a9d95721c3455f4a9b95362a843868a9c9bff09d46ff4ad1836e2b42702c10b00b201d254cc3dd093d2a365468a7f1532378c701c8491bdd37fe6ff8e0312f613d427181d303a223fc687893e9c07157c4d44dff8abe09dc6fe8dff1c0307844754dff9bfa157c4ab4dfd83b607544734dfb80b6379a6fcc55b0abe049c0814df78eca1dac52b4df580b6084a6f9cacd1502166c6f7884903ed37c608480d49bdf01741378de69bcb15742af8de5070537b62ad855d065d37ae09181028c6b16fc2ad855d0be218d26f4c18f00e9379e2de821091d3184c2c548e591d207444724de58a6614c414483349bc700e416d4ce38a2e1bba4b1c2ad05622f8a479c8f312c6074c4cf41858326061201dc03b0752338c05f4de1806632c26efc06d00ce11ea433c5f7048e219a6eec5f10b9611bc31c4ddb807232c26ecc0771baf205c3d04b8d9bae2e3415b8bc09baf0a8c1508b808e6f1aa43b087369b53199c14a4b9197222e5c5e882a71839048602181211b512e466eb8b9105622f126ebc29b053a2e126eac5f10c39374e23c8481025212926e8c50f0aa21a343784cb38eb632ca675c55319d5101620285a7008e0f0a43fc50110fd)))) (q (q (ReplayFast.packedGroup 6 0x24c4518850700f6284c511867506820be40b886ab1512175c17688750c0a15844f28717019e148441c83c9108a28da2c4c1fd147d08d624e823502b605743af87350cca16942c446658a22153c2558235075e02443328157081213c43eb80a3083a26420e8c1d10732222c49f8d1f146628e42a686730a0633f451880910a2a35d451186ab032e051c434882b1052208c43a89ff0d9a2b842e98b0b146d35d63398cfd1ae728c46a0c17910592b6e1848a3f19660db44ff4a7783a20e6452c8918911707441cc8d41127e347c5198a130a220d0433a8a77110a222c411883d14d2288c17c84d715b628dc57089fe9adb29cc0154d419a3e01ec52c4d3f8b5a16ac3784d3d8916039e1e480e70f2718b43c94d378c0a1164695c0cf13c907460e88d1f873225ea684c49910b50d5e13b83569a0f09dc4f24cff8af2187a66dc895107a1b32260c54509812f5631682729553120c32d4991893a0ebc22b469f80d226421ccc69f06bb37f45548bd5112620a40ec81d506ba246c68a815d07312aa66838aa903aa06ec53889750d560bf466d89891ada051c68a4cdb83aa06ec538807b06b92aa61ae8d0703aa0c244c74aa3806607ea537c1ab14dd29ee68f845690e3022c0ac81968733051c1cc8988908b106424c845a901313e40cf454980ce03fa25bc3a7096e146a1dbc4df01a901561db884509be369c02a451b890a21c21aec35d0a910e662a28aa886bb1a7c6838303073219d40ea835d17aa146c44a883d09ae174c6fe85070a0626244c189810e6b0ebc0488d9486bb07541ae898e82cf059c66d451b86060d94551435d8a9207544c6830306ba19d41c286c30efe29ea1aecdfd073207544c187351a0e144419e8675060607542ac89750d560d740b8851b1012135c3ef85d31302023c1d7840a8a37153c1818483093212744c2851b130129ee3508c5c8a37141c2eb83c90dae20e444585210a3629ea39ac1d50d861cd467f4d0783b2075448d49318a2229a2332c53b0a561d7c1d786650b5611523c9c65b0f2611a2236c46d09f90e661cc854983aa25c21ccc69f0a9219d419e8399126207544c749318d3e1b0c0ea893112ea0d7419e86750606182c4904931870a24c236bc5d70a0e20f436b84db0fbd33f62488cfc9a03076448d4cff870a263c498c77f03f91a7e0ea898c860f0bf41818307126112de34f84b699fb150c1d385d710f112de2818543096d2fc65f8854099b30e942e98a8c99af1af41be8d3499a316b41de48798a0e21e241bc3cf093620da667c17918b3025465e4c458d321a242c54c2d8a0634fa610c3ab0f4d1e36248878c90f312dc4188829103a21d443c4bf18e062a04199860108492f561b28cb287db206c1f64bc98ae218e23ebc3a10fad283618282ff14192e66302843495bf277c56f4b8d8f061e6236bc83d10361b5c67f83ec96271af43a74aff8b46179a57dc6970c2e1cc2573c5d70922196a570c48701ce119a3e2c48701ce06fc3e2846695bf1cbc396868714292b6e2e985d71462126c28683cf0126103a34fc7fd106116262c4869e95a315c469e4ac3988e0adc5eb4587971a2f3c60d82a7172915de2bb85870d3d2aee10e83d50b96120255cc57d0b0e1b0453a48ef8a0623ba559c05f01fd2ac60298d06954f36f41de47a5814203fa2bac6630d3e15c4360451d87a61e9221cc5751a81086e0f98291043510d621a851d087121965538864955f175c64f488387fa220a555c13f06612aa6281886888d711ac2a0461d8b5a17d430e4aa78316063c57d44e389c61502543c667150d21964328b98948b140c2838a44954b20a44344aa38d5235d2550c3d709012a7e37b872e8867207c2194a9d86ea19aa54dc37507352a362068d01081503ce1e780f295131aac69b4a878b661a7a541c47d09020f3c2524a818aba1c0c667833294ff15cc6c74a7d908a066253dc33d0cea1c5a490c39312420812233c62d08cd29e6007801101fd147e28f8d2a94ef19d4305820494eb0e8425684fc94e714440ab8b1294e337f44ab4a6f851a05160b9814494db139c57f4a6b83e607bc1784837881e10242d3856a8d9f140c41b407d8926121c485407b82ba3452000c07b000201f226bc6cf09ae1b5a400c73d1002119a534c1791a1d0e6635483650731299e24d8cd694c31af435b829494bf150c6bb4a5b83c6239a0edc91f03b6237a25ac501096929660ea8a9c909f1ab442749f782f6071a4b1c59503ed12a615a8962827312a409c43e38b620f8a0c2c061030927b60c08cfc937f0dec4df41f983ca07e22abc5570e251b4e16786d2876b14341da49cb851e1e2239cc6a90e711e9625587a48d3b0b5c16886670d39271e0d4855f0dfa154c2a0484b82ea067c2e7884a9387270c4e382af05722f4a4e3cc4319060acc5ef49c398b22fc41558c82898319ec26084ba9377224c2b082e8922b127448a49a1832613f24cfc53f0e5d265e4cb82791165265e45581d31141264e0ee88a0930f07744554325864a1502495c6fd0e5d22e635e88b8922b0e7c1d080910a2a1022479c517095a0e8435a88b982f213f2423c18105e51c562898d508da3162c36888d30e2a23143b288dd0d62157446284ad0742211c28b84fd02ea1fe2423c8a703be22aa413c68f0a2e273a3fcccd111551c562c5871511720d2436888d30eb2) (q (ReplayFast.packedGroup 6 0x32fc2c541c9839222ea670c177010b021465d4c4d8dfa0d4c3974c378b461ba2617c0cb01a200aa2b7c39d0add1d0e3a1836e985b1ac43aa4c238e920cba5f8ca3f0eba28f2214c42907ce0ea25f1c12f00d52a96552876d0ec228fa5ebc5ed046d2f2e70181fa8ed329941c1435d8ed20d72171c2e314e337f44bd81d311fd0b8e1718e0113510b8e538895282a30b8c0a84aa1806a2a8403b4bbb8b2a07ea5cdc211000e08e227ac75d09e91dc61bc8770973305dc07a81c69727237c0f0893e970323ec0f08a1285c70b8c1d642a797020ac41538c2497032e7414d8b92951b2b8454684a483b7076c49f4b0b964a0fa46364ae785922ca2570c51309492b6e00d802102012aa668e85cb02063694197863903ea15cc3804aa594761d9452a41a382e2068a550ce0d03f1068e0d187c4839f0dfc0d48ced0cd613ec10181ce9513164c1f480011bae0ea20e4c1c9033e066c02f80451b9929f625884ab02d129de288815b14f929be02c802f021601da533c59303ce0ea452fc80f0fa9296e02f8097141b004408049f786fe06a4381855d17e1221e288888688fb11f45e58c2f0556308a23ec47d17c60a6c623447d85320a845eb43d788f211f41eb80fe9333145c375499181360302119c2331a890c1e1c28307126d24e65dd8c5d05622fca499c13d02c1249625584af0d4924561b18d6691c305d453248bb82ea073243ac7030e9d21a61f483a890a312545184845972a2e6c15c8b808f5b154434687ac907324940d2884a8c03180411f48378446067a348c1790d6a29aa243c01d004603fa1dcc6910a1e0ee2233c48708cd18760ef8a5a87c706ac1f1443f887e1872409c50114bd14260d289f687bf14241ef43f18a020fc23efc5071a511f0e20d86028f83199c35247b389ca339a3c2c33305e6172c118470d8d661bba10dc29304351c2e25884af05291b5e1ea847a8cab106455045218a1e1e1228eca0d12660be449c40f3893603ca253c4ad1abd10c62e48638883f175c32a43e3852205121d8c61b0e610dae22c845b098e33ea171c7b9102506fe2ad88ba81ef0eec26540e798ee1c3c651407b8ea6179a02ac869011e1ecc434805501ce284c0df8a390cf203dc2eb850707ba01ec2a98d15028e25ec2a38999061220ac418882909b6208c430887509ae27fc69582e300a20f0c0b483e30b4e16d409f8bef053630da171c2e30e4e28da171c48b0c5a1c2a0dfc0f710d201543d985d701ce284c288897b034629a451181710d560be43ef887310f61f043f888611a5627fc1b381bf05c6037c1378aa90265039e434808f00f621a402a84cd01ee154c3d985d71a2a21c40aa80e7118223141ee836b02ee067c27289ff1a7a28dc20c8d9281cf126451b848301ce27fa184c851097503de3d98309076203dc5098a23147219e42818a8910ea20a44cc897a87630154470849d10d2245428a80910f6601ec4c888c1083e05641d8441f9a4a21a21d8c70d105a13bc27c8177081e0ec401585df083a032467580a902650dae015841d019229ea184c86900aa1ecc03d88e1122a230442240558f6628cc02a836b0f660c245098a390cf233f21b5c7b31466015420f807b0f6621a41b585110aa225ec51181a309220be436b87c310be27fc35585070bae1b5443987f102e20d9c0df82e304de2b9a20fc93110d10f1e1ea84fc86d7133450940558f66015451f830914261b0c0dd80f714460be41b5852081ef21a43d98d7280ab0c243d98a331462284c4bd83c714461aac17c80551472140c0a58d7880ab1ecc03d8869146625ec1e38a23034602442a88a73076a015421881710aba27fc1b387c5146e03dc53381770a3a107c6db44318aa212ac0b888c1118a1bdc2ae84a7093629ba1e3cd4110d10c2641b87b3146621a403d84cd14720e9c4bd83090a0e0f74361877d092233f43378d1510e2051c1df8a5f106220841a88c6d0b2206dc5cc43098f6621a403d84cd147220dc5198cfd0cde12442eb897b061205c40d1854b0a0e34540a38a5f096a20ac41883c707921f044308a3713fe0d9c0df80df1072120429484131a32181421848398c4e2b9a184c309144520de41c81a310d201ec26687b311c2024428a8d311466288c0b88871106e29be51b89ff06ce1f124c8c17302aa0662470c7b31461222e314897890fb052425d4027802a009c0b0486994b220e2422c553093a024c3af83af0d0e102c2ef8ce11aa920e63d9897a8feb144469684cb077600aa3ebc13f009e05a23d9c1d505d91cd62088210871b0e3457f8cb70e511c5e1c68cb68e2701441f1406f842e01ba332c4e508f516262738d048ab318ac4b5452187061df462644a780561e2c0518541015a04ca1ccc15514dd0bb613b896080ab14540ad8054846b1a1c686420583e607c419641d18d36238203dc399147a0e642ac81d100f6129c339850314ee347c1768a2302e21aac1028499093a28dc51883c90bae21f2102c5030ce6151411a8a310bae081211ac5030ce61514048851504690bb61cc86c30efe347c03d85590a420bb4509452182961c4c2c442ed873201ec68f8a7705da224c56d42ed905215841848a3f0dea1fd211ac7b30ba61b340cb8875028e2a92102c6cd185a21d41d288290ac234dc43481b5040901ee1cc8a77147207441cc86c30ab2153c11a8d1f0a9a) (ReplayFast.packedGroup 6 0x4dc11c4325864e0c924c3c77d0ef61b7c3984915827e058a46bc61d127e23fc0ee897a8c3b18745c9891a91970f942c148c996da30345fd830b17b5231e0d48d52917b352c68941258142049423780670201228e01a8a6690fb00d4544485983de2aa22c1c0410b0516660178e048a0b14146ba44298b3210a2405c76512290eb62d083ac8e4717c439147f5824a34a23e9c50510f91eb615b880a8e771d6c66f46b98eea1eb211ac7050469180605886008773153c1dc463f8a9e1fd21b5c55106d50c26281830887e31d9c1f84625835a2a022ffc5431ad108d635c8234875b01041d645c58d66171467145838b4235340fc45778a2e1dfa285c59b196110b6216881919cd10b601c842d021e030227fc8fb099f35e44b840f78a9e03da0bfc1f100220094055817e895b166c6f043df87be2964680897a87bf255c70b89a885ff0dcc07c8d9683231dac1b1873a82db327c6518641194d007e0b6801f132e23120b6c01f03aa22aa014c05505c5007e25688a7115613fc25688a7115622bc00f84a7119e052400b802902c6232c2c1857d06e61dc446e83c5117a18fc45b401f915612b445388af003e232c2aa88d7099e233c0a4867310b220d431281df118a142c1cf83a1078a1f4c45e84e902da1aac17f89f907be06442e98cf3118d133e45584ad114e133c27fc1df1189133e00f84ad114e22ac45786c3099e264a256c577115e1fcc0ba855f003e1b0c46583a3095a231446e86a90ec60f144ae88bd157222dc1ac82fd09fe144428a873d0c5e233c4638897160a1ff446b851b119115de17288ae899f06a43e984e906e60e7c2c18025094e133c1a488a30bfe15dc26545ff86920b2413c85fe91470d241cf8583004a1bc42bbcd9d04f208fa267c39f002e00a40b08577099d129e2a884a68e7b18bc1b1873c913322643c3489b99de226627d87ea8acb0cfc2b247f98c521d9439e45458a8a226200fc7f9118a007c6f94899867a37aa3fcc7f9003f261c6ff8899003e07844514899803e22640ef889a930f23146ff87f3114e261c45048c9938e23226ffcdff04f623126ffc8d31156077c6e688a6803f009400f810111c1379634d8160914737944514df9895a0e8428888b89be7265c4574bc188fa37cc5e08c1a9be711f41578c1a9bd719ec2b24de583c6226a253c6fd094d370634a8dc09baf144426544a78abe06a42534dc18a22370265dc5370a6213f2292c5250a4e35f24cfc52d133d2e562a886f096231ad435e877c95ef0b2c3914aa385662a8a000c11d07d600024f3ccbb0a2a279a506c169001e2832435c15d10d5062e4218a04831306245ca818f15ed06260c5818916212cfe0db81b5167d37360ba8d7e8e6f154c0df438d8dee0e32291c3c9091618a429187369b8b12541b184bc9b8714f422a4dc182ba133a6dbc15d0a4136be0ba8d87812a0682424c8491bc1155e0a4855689a717c45e4884089a3369c269423389a208ca4f8c4b11b0d05ae4f8816b12c236963f9899d03a7074c6adc27b11e127c64f889f50eca27926a7c5451ab52b9e3338ae6904b1fcc4ce478182ee067a0b5c16b13e627c43ae89f482d705ac6db89e482d70d343ac839b12520dcc0b544398df21e0421c46c5812220b4670819702e636ba1f6c8250d8a0fb2434c03510d127c64f889f30c7627946a7892912c20b944ec4d4f93e227cc31d8da493e31c246a789f09ab7140425d4d4f8e12353c1ca89e48ea31ac46168d5b0ea105ae0b5899c9a9f1dac4f949f19a9e27c26d2cda513c936de4948da583be2582074c26100ba290407487af0fb133362f88ccc87af0f5c0814d95888e220a6c9c12f088e01aa018c18d006201e26c7c043025a034a426c411109a1e846fa85d905fe01e267cc3dd088e33e2083c0a1020d36362ae877c9b07011c6a44901885604644804d7f811e068268bc76f1a2d33a62898ce89aa3144c35a8d509af3077449a448d996a13f2234c3c9091a11a2582c6730d522c126bbc5530c3631326bac149097133b63588cec99bb0ca466e487d8a8e21f26b9c6b119dd148634a85209a5717946954d678d6221b26afc5510a8120e628b88389a831acc3578a149a7b022c0ce48878d2a221a69bc5130ddd346e2a9861b1a3534ae289840e9a53111c6d54d2588de0cba5cdc1f303de0baa434c59310d115a60d4870306fe0cca0f5c00b000e0b740f585690425159e2de85ef04c62e6a1b7c4110b5229042b3836e96ef303c5fe826116dd2bd65bc8af507d22dda1f0c3630c5e1d8c35483e092bf0dfc4af48ef990e30541318c028cf319e4477435d8e120d7268fc095197534360b981550bd1341600e802302011e4e0728792815b02b40804cff87d200ea45cc55d117133f62b88cfe9547167c551443189fa17ec21846cf8d521b3a235c1c308d52b0e56185198a3231bc3208c70958731cc63d864f19011fb61b989a3138a09e43f688f6911b025444641a7834e071a363cac30d961b1c63e4ac399121b2463f48458eba282215dc84505762b0a5e0c2b917810a96152847c9837306c14f82b31785306e5e782a918351fb60e9896a82a70dc459440058d7a33b2001c0050fc208dc001800b02a500164cd87ed000933ee0198df5109232c2673c59b1bb52c9e0bc82ee93db0e1c593804502d11cee37a873a83eb07d429f89ec9177))) (q (q (ReplayFast.packedGroup 6 0x2f0404b82bf070a2a9404b830f14360afc52a833f06c60cec0f08e03078a243c51581e30d5a0bd40538a4a867f025c503430f812e07844878bc11c0605d42e788d111a60e640d48b9910e200aa140c5270a6a11720f1c0f911c1029e1c9830f0e79025e15f8e0d012e029c0f18e190a2e0e140ea82e3134a0cec14082fb86c61d9419f41e3814e384a0d2c1750abe145c42581e3034a35ea053c0971c1a029c17d83c506c61d941c28dcd03c22e0447e833b067f213c17a89e285f7383415f81e11b9a244a053ce0d012e0afc505876502ea27ec19d80a70d5a0d7c17a81e114ca23dc07c8a0313c61fe2053c9fd12b9025e7068517014e0afc1c281e103aa343417d838705c61c0404b42d58d6a2c9a04bc9a30eca025c4d3884f112620a468a8147115e1a3c28b808f067e16244d7886d05a90e1e0f08d0d0a2e075417d81750bd2145c68180450eca343437e8351137e06a45328e1b01be0e1c23988fd1142213c6af889712161ff4233833f121111ce2398838870f22dc41c88f6867f0a3c34785531a321854512860f0f76177437642fb9226236c46e884b13710b5640989ac851f1bf4357828f0cd9082e2a98726814f082c15f82d5014e0cfc1c2877b0fba19bc1c382fb110a15b40c881e111ed0e1e0f08912814f0b5415f820b014e0cfe0f08910814f145c6fb83850ef6151c19f81e105c6257448988fd114222741c381750ed223dc2b283990bd2067c337815900be26643748d5f1bfe331c05388f1069e23ba1c3c8fb0a8a23f216ac385041618720f1c1750a2e1ad416a838713da289c258813f03c5082e15f81d5125a082c1e28179070e20b40a38547070a1dec6fb89b7137226b43ee833f0a0219bc25d420b925a07541c2877b1bee082c6e68b928417145c10584c911c2049c68144c98a2e151c4d385650cde1324687420b867e151c51788d91372236c46e88391416082c50f44bb906612ea474c61911d10afe15f8bc105ca381a70ac8291025381e15f8e02908f08941c0c6bd0702211a62ec6bd07021d523f7c7ef0f0d1d563aa8c5d0ead248643b86111029201e1bf866a900b33bc3f7c37f09f6073219bc37f03520cda380c1d5115910f621e844b0a8115be49a82f5127513662bd8e06897f1c0468842bf857e38341c282e505c50b065fe864d17fd0afe7068dcd13b1082e0a5820a850329a44d3420b8cf60d6c17a839312422014403860b0c12181c3f887ef10520afc16084bb1a9e12fc140804109b2082c2b749d984ee2762709c1d513453836496838511ad382e28986e69c0f160431c492d84ee24b26d9cdc90b1528b63b58a2c8caf182c32b4d5f9a8e03f4015446981ca11a266fc6a91015317637b877e98972fcc51c4c3b86fe365a3c9c3c90f2517de6e785f695072a0c2504c258a5214ec3964bf384ea27ba5ecc369189512f624a84bc88e703e400f42d58abe1a444798838851314ac29d84568443161401541cf86a62fca066c481003d032606480cc815b073c2b440978d6a145c0bc828906a21a3c16a82d304421bb2034c06909d6150423980ac803b005400e85170a26025a5e6c3230b211d36604826116d51b06296833485531d3433186c083b307646128bcd056630ea0ecc1d917b20aa462e492b8dfa0cd2417c3a1074611e400f434d869a24aa2a1c543105d2e762a886f90d0e1cb25c5c4ab1abd26860ca8a7d1341259600d800f02d110d624883a7086923e618288f8927317c44b24857813a215c67342a7854e337c5c542bd802236ca15ac939057a0acc15a8b8a857b2e7415e8bd88fbb145c3ee4d378d6234da6c4c3fd0e2516663cf8598937714fc2968d888e6715ec39947398dea26ec39c4bf38dfa0ec62a983b095b714ec3a58480941b127430d8458853f2b6c50641e384660bc20edc5d7092a196a0ecc29b053e2fca0ebc1db03b2078c0eb89a883c7076c0f181d89c0b08fc30081ad0a81380e4a581df1315380630a845c91cb0e5c37441d983b623940ec88ea918f0dfc463412980be11bc0948dff815604026f9c227088a0a2c114840e9bd715c47054d9f813a0c9a336c6810cd936762a9845a9af3048c6cd4d7593fe1db450344018b4e100427e85e719a3143c1e14a7993fe1dac50446358a9e06fa2cec50f09f902a62df85f10c6e1d343a586350b4e33440e2859d14f202a42a0867d1b7e3752668c5a7080213f42f3850f0786334453c81c30cf935a62a78b088b3b01942ce4d538aa6115a6a1cb5f022e2cd2680c38b18ad33ee397855301a933ce069800f1b35337e5ec829d1799306e10c82f282f705ec6cf46f18b4e16943784bc183aa26d21aec35d12ad2e96130826918012e4e0ea89b69713278c6854b0582ca350a55cc5350956149c558828b07fa116a554c18707bd2a5e3878ae895130d3c4f2485790ae2a5a540c4ab09d61384206840f088e2ac2451c3e91145299e088807694b317c431c4a43831e16624fcc44d0949265e0888de889c71384271499388c637bc3ec87af01d924062b885730c6d1306280833d098120be280882e8ac7290c249890489530f9c48044738ab613ac239854088fb02ac07f42bb8576158c2548b8305662e92152c2a5183611f2152c2a51781158e15d84a905560abc5c4450b8b7a33ea106c563046d07a60fc850b18d504de106813703d10c9e2f782631bf6) (ReplayFast.packedGroup 6 0x5844998aaa84432f7c14d8c2a83a704fc6d840f7844203dc0e98275044303dc04489e5037609dc1714029837600a2051c4ab0145064618a831b05dd061e1e3840882f7052c40940f781ee05ec0c8818683c3330c2b7418793aa09e40c384fe832303dc0bd8191133a07740f04191832208840ee88f1078a278417b837305fe2714197862b17b108860c881dd078a0dcc1a5827911fa0bdc61e836911ed06464fa81dd04f2244a0bdc0f7011205664f2808903ba09dc47f40f781ee05640bd82a902b203dc0bd85170112279446089a9118a05d40c88a2309a2069435a8089147e231446086fd03520d4c476837b14c627fc19982f30f0a0a4c11d823d00ce18ac0808acf05960c8c6d9419182ea022451f88c5118206a41a989ff06d20644315884f112e1f9c53280df04e608bc4958dcd034217a414f8045027e357a0c8c08913fe06a437e855f118a12ac2a887cb1ba21a345c5815702b60e940e78413109e0884519889311fe152c05c8493086505ee044893f126a24a43ba83550d7206420acc17b02b20aa63f98275133905660bd80f7011227944d48089147628fc3548a13055228e40ac83c514450aa61e281a90abe1bf45c585510a2212ac04489ff06a605d451f8a2306d21df4315872d18ca321c19782a908e213f20eac62f09120394400417b9252022413a893e81ef022407b89e5104a24a207bc0f702f607543f989a5136e26e417489b506e205e435a82f30a2e20da174c54d0fe6268c33a82e9110a15b4315873a83ab02241e289a882f70f1448f40f783aa0d2c0bd87f3134a26dc4dc89a3134e153437a83691a16224c44b85610ffa218417487190cde19d433d89b517e6182c4d780f703c309e447540f78ebe26b407b862b0a2e22bc456849503be196c4d885d30ab61bb435986af0b12020c2a2417b914e253c49d894d126a229448f892f0d5a153437a855f06e606a41b48af91582224c2b082e90e3219bc33a867b12962fcc287862b0c16318c4a2832f1202153c0bd839283ab022451e89ff142623044d4893f1446231451f854d0dea0da42af8d0b112606a42b082e90e3219bc33a867b147628e428b84ab0ef6182c519854f0772119c3754191960a2fca0c5c54d0e71056617c861c81e31afc60d40978d560bf436a408983aa078404488eb011209dc4ce408981e238341e2808903c2025c3b1817503520e640c588b7116a23dc2e781e31732280c015815913b6122c500418b81120e640d481750316173c0f18b99003e21c401582771161062e044839903c205d404b88a1113a23f417e8a6510e2347c4358d5f120a291448585d707c102261e281e1012e1aa43b181750cae022445b88b513f623dc30e85cf0315022604b865703520784354876302ea064445888b313aa23c430e85cf011e2e6404489ee8323078404b865703220cec13b88fa8323025c35487630bb503c67068191012e03c41c282e503c60f145058a4d145e0bf43b6877d065e18b462d4089811235b20c8c1e1032112de2cc87ce87db12dc1f6851a8caf0c0c17e8a0e8a47226c1ef448b8916175c2914233999e08ca314c48f0bae1e4a30ec547029619e22edc80b06c6278a291c6290cb62174411856d0a4515be6b783328553171c15445658aa63802290c0cf141910b604d842c8a0b04ac6c244bb9bee2fc219bc703066d129e019879088d71c1454942c7858e2a1a234c5470a0910a601a842881ef144407b4439809a3652078c6c301e10f8e0958854878f0e7c36243b78ab611aa074c09f01d10d5e21c859086a32e840d98b528147028c1db42d982ea21aa147c15707c5025e0f0809683bf18bc234409781e2243c0788bc1051e025c07881df149d0b2e2ad86bf078d0afe1da858a851f03c470141df91a623440afc1751a5d03361d083a3019903c604b81d503c2077c078815f051e0e144ec82e2851f0f1414784bb1b9a078447e88fb06760bec47b428f82ea078417288dd11b634bc489419185ca244a0afc9b3119e233448682cb107228a450c833b05ca294417d8a0481e3077c1c283df12920f140ef893b01e2253c0c8815f126906460ef833b05f624ba0afc1df01e2253c3b2838507be157c45288a70d2a06a4147892f129a1dec1a881910c561ba435986af112e174c25388610cae2512078c1df12760e1430e83df125e0d6c078856f126a0afc19d837f06ad03c60ef838507be229c452850f0d621a5416c8dc90eb21dbc3768d67129a174c4a180f1128a182c248865d10ba272c3c388230c4e352c28d894681e3077c45288a7070a0f7c30e852102be0dfc07845458f16129a268c50f0aa21a3435a86ed0de21a446e8839f0f9608d41a981cf0c7a218c2ed8a148977145c34a815d1b6e37040cb8a6d097503de0ad80f68993153c3e188e909a10d5e1ab8c3c8977371c37644a789560ee42a78473998622ea233c6b30f76330c65f44258b9213f21c9c1bf0e0e330c3dd83c686a31dec16c428f894e0d4434a81a90956157c37e828f0aa2374433e863c8597233c46681a5129108860ba85cf0abe06a437e81e3173215041108424851f1bf40d483511c36157c2a881a909561f2c6e880510d1a143c1478d191a920b2c69f87bb0b16176c37643878d2223cc421435f8ed6292219fc47b003d0c3e3b58a1c857f143c34689ce814f0b2c30f4097812e)) (q (ReplayFast.packedGroup 6 0xbfc2c9803510d2300c624880d10a6205c02d85bb109900965f280c500fa109c0128b2503ce31dc01b8c1501322d6401c86790f4e266c6588595045631fa04cc22318062f9404c8b75045631fc2dd83ad14be290204cc2571b1d00de06280bd00fa2b4c56a824710ce092c01b80af16ea2d6404c8553089e043c3918c6d07c231fa0f3c0c5017a01f42138ad315aa1114226844918da2d640578c150cf220640fc40af8be2091c70286fd0e06240430f402597ca031403e842700e200cc0f38c03080a31dc0128c15015e2d6433c87a70f36153462440af80b600cc213845118da16841f383a9102e1e8408e8076804b031405e807d15a62b540f8824710ce092c01b860116ea2d6401280af0472168c2df8ceb0e4510160388be5018a01f42138445089a31b45ac85a1080a305433c88191bc11016062807d089a2d6422480bd0be22b4c56a824710ce00dc7028b75015e1bf457b823883cf01c405e80c50be201f42e58a590c6e10640f38ddf03fa08720f3c0c5017a01f42268ddd16b22dd41128238818b03140f385ea86e317b43a141e7990a101463f8545080a31fc2388c030b7601f405e8c85020e2d64017842715a62b542448b750136042c1b880bf18da1e9c21d84430756079c520826b0cf63052244c0bd00fa32142028c7f020e2d6401780c5084e2b4c56a83e31a4a122460a87bf0f4e0eac40881e710d2097c6368c650876110c0e1874b0a8111c610f80c597ca01f405e8c85080a31fc0838b590072109c67387cf0f5219e406180c5182a026c5ba84710bcf0f8c1aa8d250b8e33ba083c5e717ca041c2f5c2271649041e2f38be5049e012c10f8c030a8a10cc60a8427088e31b44518261020e2dd22f3c5e7164a088c60185bb086630542f6874316ea017c6bc846f0a89179e21384a70f9e214c4348c6d0c9e111c63b4405880a08a45f2440580fa02f41128c0308ce2d642df8c85084e00e467387cf0f5219e406280c3182a026c6648b7508de35a463b8459023210145924467990a08a45f28433182a166c2338b7506de1f1c256865688cf08a45f2846718ee312432b85db806637843e7879f0a9b016c259c11d1bd1119e091822917ca16fc2138ad315aa111c692844b08de0f8c636801f1a0a18e42c185730bf60f740e187510bcd10ce2fe866c817b01f42138c8708ce02f41138b25086631fc2598c0305d22d64176802f0a9a2dd443388ef114637ec63687d5088a1e0c63b8119017d1536017810b0c1512ce10f80bc886708a405e43ad8b2a109c226845118ee31b4020843285d311342cc423998fe01f42138b25021617dc1f58b0b088a31da076c059022603b205ecbe508ce01f421380bd18fe165411c8c1505d22d641cec6791032376a174c427089a114430e8c7684732f9405e823908ce2f9463f859500fa109c125803716b2026401c80c30f4e266c65840bd97ca119c03e80bd182a321c1158225164a300c4778d9f1bf62d643ea84510f9207e463640bd8456119c5f2886716ea321c5928033073a2d6405e87a7075637bc174439d88ce219c5ba805900fa11342288c7718da044c1f38aa08473119c643807d084e095c1238b59182a0bb42f786790f4e1e8c4cd85a9047223bc11285da865732142a68c86847f01742cd85eb084e379c3ea823f18da111c317423f901e16f40f2839d00820eb441d8bcb096619c432f82970cd23222052c297014a2b4c56a8c4905660a6c1588c8918622e9c2d2866716520ca419581f10c0208fc45b85410af233ac2a78d6a88532b5456986af02460294624867d08511abe0268106885331dc6428c6d08520f9c40b8ce50f4200c45d3467d8c02048c225827d064a0e6a233cc87190a119c2a6467b864a319233cc0390f7d19b61228d6088cf08a464284670caf08ac592462f8c8a31da233cbe50b3618bc5ac803300fa109c6f087cf0f52119a317c59b190e18bc1128c0311de016c2de8849042118be2cd807d15a62b541228225180637843e384111892191406e8c7718ca180422583248c3b232c636460b9bde308405f45f7805e026c5378b8d017d176e3ca8c7e8b33192463b456f825e095c035456180d6093c5f284ad0f8e16a42088245182a14146438567180608942a6c64118fd15163278c7689ff0164533448b8c82321a244c241040511c608d8c7688cf045c062443387ca0ea21f0c3e507c110ae09884a487c310ac2c9803a86e3163c2178cfe85db027404d8371182901f6176898311ce124c63b84a512c209d403e83c7812a235a03ec96111ce2c9403e82570677045c5ac407d92c2239c03e833b16b209141278121164a30546428be504ba12b417787c70f9e321c2d4885317ae026404f80d516ea01342378c6d085231da090cc85182a17b41158227044631fc12e8c03024216ec3a18b74817b026c08580bc87270b7c59942ff844e08a417f4373900e3614402437190ce2dd21aac46f19910d2e5198a39074e28c219dc11716490c6e445897e862b03944bc42ff961631fa177c24f04ae2f9464284ad0c821f1c63f84110b52089417f40e381c618ac54740e3949a18b4505407d894231dc03e82ee81c30384071896885530aa451e42ff8ace300a17ec6b115c217da177c9090942291c2478c7685d308946014293852627ca165c98d0c16260a154c60b14650a4e30589e884f3) (ReplayFast.packedGroup 6 0x1e400f867b0e0a179c382827d048210cc15980c118f22d545b88bdf0b1e01741358ddb18c21f1c2088b33188610be16e831f18550306382827d048210cc33d864d16de2d4c5ee809b19ce00e43e787a90f3e101458f842f021a0302217c427085e10ac1ff8c68880b026c0858a6f01820f7421384a485671c1445b8d7514f210142db82b318f22d545b88bdf0b1e01746c88dda856719345b78b5317ba01746c88ce680f3007c03c867b0e0a11bc28284a3065e34dc328827d075a03be37b8d8a81d303a412f8b4702323032074cc5f02322d3a03cc65100f211c4113801f0e0203bc63c8c1116aa2dc459085bb021629c407440ef88e2089c32682b316de2d4c08587a080f301e405089c1003e03bc5ef867b0e0a160e3fa846f0a0a160c63540ef803e01e432680a113822f7433d87050fea1414237858318d101e600f807916e219446088c790b7629043ea880f01de089c1278b2100d6109c4348c6b1b2619ea077cc1118f216ec52087db10061f643d7826100ba163c33d80ef07ba17643618d7481df304404f84a308c229c407740798ca201e4127827c8567193458f4079803e01e432682b28bd70f7425242b3981e2dbc3c98bdc80f3193458f8c0f16de2ddc5ee80430616310414b82b105660a6c6ba8ba118fa30a453c813f0d1a05a201bc27702d5007e01b8079003e17ac2f186d4803f00dc03c822908e205ac2f5801f0da917ae01b85eb17fd194613a816a80f300dc03c45eb8c86300203cc22b16062d9402c8229177a2fdc5ff8111031e17aa01bc03704562c8403c8b55022e00dc0b5827504ee310c1c888fe8c1b09bc47b41e98f3e290a03cc22b006e2c8402d822917be00cc621816b04ea09dc1228c1100f22dc43068c710872007c0f48c810f8e16f413187348c1b0e4439c445f823a31c203ccbdf06160dbc13089c30f8e35d453c868d03d21794690403b8f3e265a01bc22b045205ac13a82770ca2190c01d847108be016c01b807902d6178c13b827504561dd22f1c5bf06a901e6114822b02d609d413b86510c8611c422f805b00f100de23886430bc6164c01b8be10b7e08c461d82e2806f12b43e7879f0f5200cc2f58077006e0f7425284271322063c5a545e38ca201e222fcafd15d62c745918ce70b7e33243e3835508c21eac578805d0136164c17181bb01d500ee321865102d609dc13a822b0452091422f860d0ce21dd400fc0a104ee09d42df850508de034400f84a31a0a17942f1803b07591dd617188d70b1205d40d08aa510ee0eb2338c05b0ca205ac13b8275045608a403ccc3f17b612b43e7879f006619c42df82e3031e01e41ee88d702ea06843ba83ac8c1b2bf458e8b23087214142378b1b0b07109c25183dd0b05117e328845f0f0917ae0198e110959117e328879b00b617ac0b582e302222d8c5b58b67006e166c01984ad072217b43e787d10f3e117c03c83dd094a109c06880cb0c1a1c241d686af118a235c65a81a08f4323d404488e28bd7016c2f58033095a1e843e780371c1d17ae5e785eb072223d23d0c05b006612b43e387cf06de1e7c6f48c088f3730345b68bdb0f270dbc3e384ac8f0b2bf45788b07163a0dbc21c87c703f22c6a3c1c78316a2042c5b647838232044c59d4775996e16423b4cb6d04c23032031c12f08de33ca030c06100c51d8e4518c6c869b0d3403547618a5a370a017c05b005d164e2c98b3b02222baa3aec74b0e5d1b565ff865117f51806300832f0462080c36a4751823a2baa3a6c50f0a260a2a2cbc52b0b2d1d2e2958cf48e8725ec3b5898c8e7b14b4691473b968a2c0c08c8bfa8e73047447f434d8aa60d321cdc7ed07351c9e4ff808912d51c665168a22818b2b840628a8c8e031c0416047078e0e29543ae8a528e0f1d843b38a568e0b1bc463c864318f51c065bb864d182209845b846f59886193462046f18c8e193464045f98bf218da375c90f0ece2442373ca070ece282236ac5c908f50eb61d68a3b0ed6294a1d6c76d07591b165fd8c0d04c631ca35ccce319e208b2357c8c10ed6235233ec2b318e9158e24a85628cf719ec638864d18dd19ee328865318f119c63388c730c8631c2338c64b0ca23202336c0671bfd19a620c8dde8caf1ecc695462f960e097c58c448d960e1234591461d8abe075a305cb1d15d6043c57845fb80ce35e22fbc74d17ed163e2c7859517bd0a762f78bc3053a2e0a2f7c29b05622e3a2f5cbbf177a09845b1459d98f6303c1348b6e8b27043408b8af08a9b2d5c5a28263168d15163dd86ee891b098c581448989561672133c48904ce300412f8c128913302c631826317f1099e136826717e911c612e816a889f113c6008bf504d22d92227c44f174a098c5b9444f982609bc5b3435f86be28ca202c1f10bfa2f321f0c5bf0b8e1bba1d6c76714790ea62af848c859b07f416642ff92a2038447142398096014c22e41e789da14dc3a7402f805e01da07fc4e509ce17446ac40c58f1e1b9a05fc3230f761bbc27285d0817b16a42b3409987ba0f0203ec10901fd00ee4ef8cfa806f063c5b54025818a00941148c7f044e2c9403e8427006a2d64176802f043e300c02d8037088a31dc08c83eb017e2e3403b403780fa109c0628025044e2c941148c7f006a2d641768c6d1616164c08b803a806b089c592842708a208a46368c7f043e))))) (q (q (q (ReplayFast.packedGroup 6 0x171c0758277024e048c30f8deb04161bbc3a6822c81d700ec00f85f1024218dc2e3857f0afa0cbc23a8d250e66240449c835101d609d447287150c3e37ac392868d0d1e075c6a9835714f6011c11641d784b608b402186b881d712ec00f803b024209f430d8251017e17c431b85c7065e11d4692893910ce0d4437486ef045a1c7c39285131656138c55981c301d6158c13341218ca200ec00f85f10c6e171c2e4832f12720d4425d81d704a209dc30d86ef19c613a4289822d085611ec29e812083af075c13e43718456164a1abc8811aa621021a8c65115490cfe5a8811716390bf608d865316a503a6074862e84cf2fec606825f18bd081e2268a8d0b5a21020ebcd091bd5071604488c08243071c0eb40ff87420e8c19f40d38566187a01dc01f0076091c0b540bf91fe1d94489404b811228da01dc03b044e048400f803b038a03fc13d801f0076094417e80bf0242012c37483510da612342a68189022e065c46f404b8076007c128804b06a2034c22740bf81fe048400f803b0b5e07b417e89d30dd21ecc103868104f6005c02980bf19d2183c2fa84a508f2240c63781058c8e31ca07fc0ff05fa0414227812b04cd096e4e9825a85fb08a401d41e781121d944c741c584a216bc2ae81e71a263444295853f014d03fe07f803a8243048413d8121038a04ac01d81050452099e1a686c4838b0484227827b0209048601d81c501fe089c54e835704622d5c08b8b2281ff007c128827c807700dc01d8a9d024100ee1338121003e09f4082854d00760dc435783ad05fa344430c86130dfe1b442be85dd01fd0dc613e8105089e099c2a6803b0242007c43b861b0c22185c35b86bb0da20dcc24342678242007c12b81c51a26344415985f30c3d071600f825704fa04840e280a100d6110422683d706f21dc413386e6838b007c12b81c504f904863288120817f23941cb80be86af06f42a686470c56244c08b848d04562ff41318c0e86a3211450541c5889e0e6a090c01f04fa041425d8aa504ae186c22782670a9a00ec2528d51070607146c388d68077007c41786c50242046c01d434d8ca6192c63d40d995060bbc294853b01b10cae340835685df18842fa8a82858308ac2048afe81ff1ac411682b30dde007407f42b38b5630da11fc44d0add08c66c0890e8427185c4904121823623fa083c32319a904166ba8a791a2603ae4ff8765141500ee01d861700c71dac488403b8ed61d94488889d1242244a00fc01f043e00ec5f28063003e03ac2e5810504ea0b3411841058076321403180eb08662d6400f85cb04462c94012808913ca08c413b8213020a2dd2075c03b003e0894195406380c6087c00f406380762f94642801f044a088c63f8b250c82193c6438c7700c609d413d810716b204145ba846f10b1018e01d801f04462c94642822518fe1904643864f18ee009404489e504ba09dc0928b75022223fa01dc01f00c6087c1128223024210cc59785cb08c208c4166827704ea084c01d8bdf18f22c841718b5516e2129c02c81bb0136042c3e387ab01d5084e0fe8d1c84231e0c305420392ca349a031c01f00c6087c238406380c6007c09782250cf5018e031801f02d6093c5ef8225044631e459084a700661f3c3cf87050cf604945b884ff07ba0fa4252844718d5018e031801f024200ec092867a8077007c1118063043e193437a8bdd163e2dbc01984ad00b200ec3e7412180c61c12052c9d70b8a0872031c225003f029400f8c03190a09d413d806318fe048460a820316b219043278c8718ee179c5ba821117ca089c592810b11e1084602e85bb19ce1f1c208821116660b0462442039b76122a090cc030b7609d4320864f190e31dc624837116ea34941f1838106f2319412f82df1379041e083806a80c7029413d8275003e300c642822904562f945928c490b36018c60a812116b2339c08287c716ea104410182ee80c7166c3c984ad16ea1f1c2ed84110b5231dc2b38c8700c634941f18b5906f2215c12f8c648243016c6428dbb00d60d34643842916ea09bc11f40a5803e32140528c7f180616ec012808902422d64159822717ca312467389e50f8e097420886410c9e321c63b812916ea01741088213058309ac16042b3803e300c0528c7f0b76321459282b30c82193c6438c7706a230541b88b7507c615a46924351804a022412089e48567007c0908b59014a31fc0128089190a2f944f2827704ba04143278b7518ee179c2454121803e029463f802501123214159812d0086332c4f28121020e122a159cc7f045a093c320864f190e31dc0838be2814b007c601802501123214114822b17ca2c94624859b014a2d6467389e50f8e09dc12e8411020a2dd41598c770bc60bbe643850b01ba0b0616e8c65063e30c2159c11911fd041667387cf0f3e1ea4019842d080a31da052c01f180602940918105182a091413e4105803e300c0528123190a08a45f2859b189208ac5928025011227942ed8c7705de04142b040a584522f941158b25006632142cd8b750f2630542198245190e19141378bcb014a2f8c63b410588ce321a03cc3af0209007e00f8079058103061278d5680f3007c03c827b04ee19ec0978131045a1bd406086d31a2a0acc3268b55174621941c881b312310ace58f8351031e0e4448c40c18b221ba41d640798ca2) (q (ReplayFast.packedGroup 6 0x2c9400f884100d616b45ac8c6d081612a203ac015011e2dd201bc03704ea09ec00a8b7518062c9400f807518fe01ec643826f014e029606c862280f700545928c0304f609d401b807518fe2dd456a8ad3003e01ec2138449088a02bc63682c1182901ee13a80e880eb00545ba805b003e168c1148c4917ca00cc03d8c8705de09bc6fd844d088a1f543ec8b5918da1f243cf810b0b4207ec47c807480f7168c42085bf00f6296201bc27b002a2dd46018b25006e31dc08980a518fe195c1f58904814b09ec00a8b75003e023c1ca8938806f007c1598015189209d413d8b7518062c9401b8c7f045a1ba43698ba7031a029464382ef04de029e21384450ec5029600a8c7f164a007c4208207084e11145ac8c6d021621f201bc01504f6007c2f289f916b2042c01b808f8c1a321a01bc275003b24e431d8722802b00541118651011e0eb425d86b10aba005401b822500ce007c37782b3014a138400e8d110a5614fc053827711ad007600f8651011e0eb400a8037044a1ba46ee8ccd04ee095c056801c811f194401b801f002a023c0548aa50dee2c4c6ee816b04ee095c09040a9802a023c10c801f044a07bc37482b30d021b44308816a811f00543288037003e08940338d1d043a173443b8aa50dde05ac552827704ae186c05f8ae10159018e2f885cb0c6e0ddc68e403b8be2036a01bc015044600dc031803b0e0e2a741d64037802a08943d9801f0566018c066803b006e07bc054808f1a6e3444616857915b6187c251827504ae084400e40a98076194425d4063802a089401d8037003e17c42e58a590c6e018c37386eb075a09d431182cd08321d4c05489f91bbe2aec1bb80d30ca630345b6826518bd034e5b78b1f022631ba054c03b00c600dc0834063803e17c401d80370566187c13a82570b26007201dc03b006e00540f7801f00c6089412b827d01a6033408280a90ff621dc2e686b7043a289406b40a9849602a40de40d384ae09f42f885cb0c7218dc3fd823f00d619a44444063807600dc1d08593007600dc31d82308077194401b801f0076095c13e403b8ca200dc00a81ef003e03ac09180ff042202fc68985f10b9618e401d80d300c5048e32880eb006e00540f7801f04fa186c30b8611151a2b841cf8544820f164c3754105889a0362075c2250029034e1918c2480c7018c23d40a98b3a0d34082408f856612fa031c4e509ee373a01dc0ff0c7227741918106802f0714454401584ce007c01d85f1002a0eb400b825701a5009e0448742802f03ac1338015075a1ac400f803b002e018c047801d004e02b2047c01f075a17c413b80d280c717c4095846f0c72128c2df8d36802f03ac1338015075a1ac400f803b002e018c00e8211004f08ac01340638be209dc311861f0ae2373c52c84e510b5005e01d80eb04ce00541d6801f002e00741b886b1004f338c46b401d80c623fa00bc5f104ee075a00ac267003e005412b8017024609f200bc01f04ce005412b8017025a09f200bc01f04ce005412b827d003e00ec1338015002e10cc00e842708a2009c0478bfb18de082c58e88a318cd023e3298b770e4d009e07586f7002a00742a9872d003e110430a803b04ce005c07f82570b7e29643a98db915fe13e419588bd0d1e068401381891149007600f803b04ce005c12b84331082134c0a785ab184a36e427284f71b9e04c200bc257025e09f200ac26701d600ec00f80a9002a023c13e82510c36185c282822d002e0dcc17e8c6f16a230fc3658391146a02e44be40178d62345c3748d3719c6007434086b914b6005c45e412186e602b619f811b0ea1023e00a812704ee02a407586f704ce00ec00f822d0b5e21042a9872d0da6345429140158152099c075803b003e023c13e824704a2186c30b8015015a0484098c25b1ae9048607f86b11a2e1ba469b8ce3003a143c340868f1a96059c4818b9f17b62324062c2b1187d02b600a801f04ce023c13e82470152084412d87a0802b007c133808f04fa186c25283c70076007c133808f04fa186c25080eb0c6602a41d0861b094a185c35880c5151a04843e5839f0ad61a0400a8a14811f099c0758277015a023c1c040ad815a04ca083cc250cc902b613b8109015203ac37b82670aba007c01d8131020e134c2138553088a1cb41cd8d7507ae02bc5648a5d158a02b4554887c87af09dc1eb43e39bb221a21ebcb77045a17dc36983910d9634540c48940873702a401d801f020e17c431c85c704ce03ac6718522858309844514107826209dc054803b003e1264074c8410b5e08b2054c2670076007c11585bf14b2041c433846f006e0e6c6ba83730e7603a411580a905c6235c2708d02815316fc57f8a5908ea11dc23780a90582145446b439b84ce00dc11580eb0dee1ac41cd872d0dc6235c1d1cd0305c50e6e00f87251332235a083c01f007616fc52c822b0b4603ac37b8267073609f430d83a304ce03ac00f803b0be2084407f837307ae227408343d78a521c9423d84e513990e8e25285e50743164c1b9439b8b7e168c2f88277029e154c20c875309321cb457f80ff0d1a041c00a8a7a870302b41ef437986fe0f7a1b9c8ff0eda243a1abca3b0112262a133ca9b01d5096e5bb865304171da45fd41d78c46187c24c8bc882431ac470540eb86a2007c01d85f1024224e419786371202) (ReplayFast.packedGroup 6 0x124c47f43d782ae00aa079c49b01e50ec613b8dfc84fb09f469a43a980c6082a1d3c92b06660dec6d443078af2106c18343a1867612220c8c5d1059903262af89f103da00ac064805308ad03fe07f8190838b07140c84189831206420dec1bd03210d4e1a98190826304c40c840ef81de06420f0c1e103210e7e2688190868b0d140c84213842606421cdcd8b03210e5e2908190872b346c0c843919aee06421c7cc4d03210b461688190870f184c0c843818c220642128c25103210806100819084ab09540c8424d849a064212cc2590321093e127819084a7094c0c8425784ae0642068c0d1032109261248190848309040c84247848e0642122c245032108f611e81908487090c0c840cb819606420ffc1ff03210df630b8190818f031c0c84377876206421bac61b03210dce209853b13a210da067c0cf03210dc63ac84bb1ae60eb213bc2770321069e0d3802a86db0cec376436598861b2463c40bd882202f21aec01519090bce2fe82cc830f05f417940a5814a061a0c4c0a5031106f605281bc81f7029407d4353814a30ba1a7c0a51b5904c60528130814f0294053434d814a0ea20f0c0a503c10d26052847281af029406b415f814a057a1a2c0a511d1084e052821281930294064433f814a2f3219dc0a50f750cae0528c44864f029465a4323814a18fa10dc0a5043505f6052817c862302941cb4307814a33aa17fc0a50f150bf60528d5485e302946a542ef814a277a176c0a50cfd0bae052832285d302941a242d7814a2052169c0a519890b460528a14859b02942c5402b814a00aa165c1730f690b063a48900857f05840b2805117290aa61a9819085270a4c33e8bda85270aac1578bea84eb0a4c165827501120aa211dc23b03210ace2d587c0853b0864175428f90a223fa13ec66b0d621dfa13dc4bb0ef60762135cabf152a0a6c55642678a2e1bb2132cba9078a0a5419b40418b4201041f28d4d177509865188089130109765d483131121048e0528123064508fe0f881f3047d096e0eb8016849726ec0c8423f835224aa11ac0d503910396072829c839f073c0c842318ae2368a10ec52b1b31084605281f11ac5082e0f7820783ae284a0f7c08912e1029605281d784ea06420e8c38f0029072612e8191832224a44b0808913ca07746ad419192c202246d289e482cf28cc044898280db1af40bc8a6b02a606442a8855d0a2212ac147837d00da0bcc312821702cd07162a88afa837b07c46b741538d7e15ec0bc84cd043203c417881bd02a621ba0dec93105c605e41bd80f0834b0bcc18982f0832315440bc8a7680db2e6c11a86fd095629d40c884fd05e62e2c036802b0842108c15f83da831f259c4bf836d12a500c61a0803081ff06b411d892a81cb161c07f82ad05322dfa070c2ff01c203944aa418b90aa17420c4c55115bd061e29b85311afa277a0c1c5dd0e1905ae041878082cf12ac6fc8511005622e4045815b1391048e289812282bb1394404414f8d5219cc66d8cb282670d0407b4131933235042c840f3879e03cc0c340fb8a2e05d4476828f01fa03ec015815b1a79034e0ae86951b8236dc1a380e8819b05d42e7855f01a623cc06641238d662c3a090c4ab0c6900c633a8030822719bc0a380e8806b121401a41078a021e32004c063001100961838024820b042446b40ff855617ba037c18300dd03ae03181d081d3018c16b40db80c60b4a06cc06305a10126031804881af15e426440d382f20e1a066c691034902fe02289a0815f018c34e406989e201a2056cdf3156100563ac8014815303945ea40a782ea0722052c8ab01122312047ca23011225d203dc959011226aa03ac9a90112255a035c52d111d018e0318089069e2582031c349151100ee1ae897a806f15c43de4035874e14041e483ec80631d6c0c540258a3a24da00fc85f0cb900761b289508003000400a8b25004a022400f8031021200d45ba801d006e31dc428811908162d642288daa806f005400f8b25006208fc19d401d802a2c94018801d023a31da00ec015164a00d45ba82251806007c4338c15047e2d646cf8c8708de007201ac015006e007a018c0150002009404488ff002a000401280891a0d00163cf84b28003000400a8b2504f609d41128c7f006a01ac0028c8700620cea002c01f1a3a00ec031800480d709d46ad4035802a2c9400f8b75006a00de089810b18ee08fc5ac4035802a2c94000821f17ca00cc1128c7f04ea09ec01a8c870b3200545928b7500b2007c0528427088a31b458583e2806b00545ba8001044a31fc10f8be50b2a09d413d8b25003e17c42e5803b0c720b3460a803500f623dc3348265043a0ddc63240358066005400f823f16b2376c3e787a90f3e101200ec5bf14b1000600a8c03164a007c01b886704f609d460a801d18fe0004643803116b20bb41934031802a007c174806a800300545928037003a31fc00f827504f60094044803118ee01ec2138c49045a04740c78035000221f45ac879d18da06cc3fb8881174e0a5c36986c7062100c6692885508de1dc467e8a58803b005400f8867182a09d413d8c0300b6312400e8c8711de37ec6cf87d916b21e7c050806b19ca11442268ba718da31dc1f38030806f00546018b2516ea09ec13a803718ee044c03a88f704d609846328c1506ea180203dc01518ee))) (q (ReplayFast.packedGroup 6 0x1c4a087c02118862f7c1ff822317fe2f2c15889c30e262e8a02ec02116e231c45aa810f0136192463c802118e200845b8805d048500560108014848708945ff405d80ba09bc4c941d98b4a08120e8c0dd1bea10bc630419580422b0a0c9c2c90565060e01081d0819b257c1ef406383ae0292010c1d700c6060c12181d704ba0de4010406384ee018a034c32714c9018e06481d705c6235c121825300d20ea406683c503762d340318069022e2c5a05fc04301420962031c27707da089c1d4806904aa075c13b82a704d60764031825b11ae090c0ca8193014e0aa444d81a9078a0c5c3508575098a09ec05f425584ee0fb40ec8063078a09520ecc1d704ee089c03483a9056a0764238819504b60b8c18980a6819b018c19c8105019a0b8a119c233075909760348ced0041073627885c905d1008612e83c5004202240e640218672018c010897a853f2edc5dc8641176509f623582cc84bb090c1ef425595ce0972126c37105c5090e15480690a2e018c19c824313ae1bbc35881d7097603dc0e642438456075c13b8517074508ce25d875919d906961878a12831f1a1c34b82cc80cf019c3d24131858a1f5a07dc15b0a2205aa034c1d700d103e6327864118a501a607c806907bd03e615480690ef61dfc1bf8d970d621e1c46b80f909b2018c121818e80d3018c19c875900d2108c066c1750fd603da034c06912f60ec44ab4069855205d41268727055226344bd83a906721d64034808f05ea0d6c4ae837f1712263a034c51702ea0aa412a806304b604c421686b5019a0dec47682d505220694473831d00d235ac2d880fb069e022c1388db10ef609f4660846f08ee260422c88b9092a09d456e40fb853e088c0ce406991da1ad428b81a902ea157c255848900d203ec2628232849b1fac3bc41cd87520ce44bd8727011e0bec4c7415b82b60f5a0c1c2a9075904c615481d70efe04c40eb842102ea0292098c1830bca1b7437281d700c60934704877b062604c421181cd061a13f4423870a849b060c37286df03ae093213dc069038d0936189895b05ee018c09f82bf1afe0b8a0c1c6df049a075c0c182a90752177413d82e1066e108a17bc5e907bd0b860de83190f11097e180897d060a24620f3c70b0aba096c1788295003605046a24131855204c20f1cba907bd06ee1b0897d05f225ca0c1c2a903ae17843bf416f83ae0f7a09bc25f026d008601080f682971c0c3bd4131862609f2091c6970d0e054c16640d583ce25ec010c4bb154a04c434080170eb2008416880d50a2e060a06ac089147e008412a8131097606ec03a8aa50d1e27fc31581a906ea059c00a83810e4a1814509868d14721a0433780170eb224fc0b287d3105620c43f8856d10420f1404786ad02de0bdc1b4873f05c206dc28f827f0622194c07f8d71167d008601080a584ee235a010c4bb154a04c43458681037601d400b87590a2e05d401089d7014a0aa44cf872f06f614940f04021837601d40ba8aa50a2e022425d81310d1e284c3468a3902961a2c340855f002e28fc3ac82a9133e1bf41c8838f13fe059c293862b02460cbc0f180c907b602e40ac892b15ce36a406a80210026193467d8b4082b317f40de833b0849035613f8ae71b52008400980d516922cf436d83e282471d641c7852907221bf44cf81590c9a048c495860315ce0cfc2928bae8247149c345868d0d0208f40de81230a4a34ec1a58c9482b3149c3468bb515ce1e3c18a8c9b047a048c1a5413189762a943ac813102b1119e154859082b302240ac893e88a709dc47f44358a5214ec61282550e5106ee0dd84228263005c154813087370e6c1ba874a820f10d42298106806b00d43218cb8815f02bc35042cf812a08b2072c0e50b0d096602f802a8193032404488e68193075c47f40ad81921c2423684ab0b6a12bc27584ed09c2075c0568227049a07fc352886d0efe0eb40008a9715c9032625884ab059e018c236805302d22ac412c85350a4e0954064845a859f11b423a847308da0ffc2778479059e119a23cc46d09621ed423680c983ae12ac55883ff09de32f4064447589562ac429a84eb0a4e1384056847888e711cc23a8527095611b4558853507fe11e6127845a88e708a427684e10dda11d429b85270e62075c54084730efe0eb40008ae315d21b2415781ff144111d627584ab09c202b42364467997a11b42558467156111ce55b81d708da13b42708ab90dda2ad4326877f157911c60eb88d6866714e429b84af09620ccc19a837b052911b627584e1044e08a4206446783ae032629c85370a6a13bc29388d707be12742e781c701ea0322230c015191105fe4ad817f064d07be0f7896e88a312c41a7444f90262c5421a44378ede03ba1c2c76f1a26273c1f0863105d50c1e2b9830686db02244ff426584b60db20c7c37f04c9038608480e0803b00740c7414f8eb6053a1b0c303086d0bce0f882f281ff0aa407f420583e6199c16640d78b0a035a0f0c20503c10c5629586c082670c544b3407b852e04ca00ec08900f600744b6407b870a0d841b1807a88930dd422c444185fe0cd221bc08905ea25da179c5bf05e510b635a826688570c0c17c8a22860302241818301123910a6041802a8847075c210c27705c5097612e8da8880b0dec17143ed83ae0b8a1f3c49114610f8e2ad846c87b7) (q (ReplayFast.packedGroup 6 0x9e0eb8026834b08d4594805a8347075c1af81d709761d640fe8719075a1ac443a8a7904660dfc28b83590d5e0ac415981a5139a1a4c34282f11352068c51b42bb83ae28f2159c1d7056200541a08a3c8563075c4bd42a999920492010c0210eb90a96010833285270084230428380420e6a13dc021153d09e6010843684df008418a426d80421102125c021049509ae010892684d300841b9426380420e5212ec02106ed09660108292838b00840e2418980420622000c021000103be01080ee84ab008413c41e180420782121c021125508fe0108b9c846b008415242218042231a108c021130d083e01089f683f3008431e41e980420daa073c02101cd07960108e1a81cb008407241d180422a9a0e4c02113850706010871a837f00846de41b380422e1a0b1c02105a505660108ac88297008463a413d80421cc209bc0210e5d04a60108b6c824b00840e441238042309a08dc021158d045e0108b9e822b00841984111804231ba087c02118f904360108c4681db00845fd40dd80422f6a062c021187d02fe010833481430084196409f8042303204dc02118ed02160108c8880ef28ec2eb8a3080cf106436b405f804215a202dc0210575006e0678470802f00841ba81c9019e005c00d80d904b60a341a984710106065a00dc0210dfa0dd40e480cf03ae154c02d84b1035606fc00d82e280b700840e7805b00bd0176010805d17a20ab45ed405d80420adc062405b80421bf40d483a6802f00841ba81c901a20174033855f002e096c0b487e914fa073c0d483071256048c57340178042019c02e814706ea072406880cf03ae073c337805b0d361a3c34c8689059205d403b80ef19ee1d6400b83530136027c5118a3b0d5628e44bd85470612175c0428a30813f0224473898b130a338439386291301026e07e82f10ca901de0eb868f0efa0e42033c02100bf0dd40e480cf07d9006e00d8d9b0a110176010813f027a24aa02dcde502c5010e16f81368083008411e81d9118d00ce1cc8428805f075c3bb400583ae00840028c8106ba00bc0198c610e9209dc5658acd0ef61df41608733065e10140108383035208fc37e873711ae145c0ba8d031a8e05640458227046900ce0108389188500be22981d7004200bc0198b20805f0084017811716a900ce010803316e200bc0028c81008204a411381c8808300840178b55023631c2019c021005e04345aa402f804200bc5ff805b16420174638811516e208ac63c85bb049e2f7c2ca827700be1e94621803312c61f44401804118d612540108c7918e204545b8804304ee17641b28c83078e33c469082d9142d0106249804080bb00841278005190210cc608827700ba2dc40108bdf06de0c2c62187c713860ac40fc8ba318d60ffc389405d80be11bc6cd405b8042093c5ef8005190209dc08e811118e2160c5b8405987ba128a017c021000a32041118b21005e087c02c811116e1016601085cb024a0d540e4402f8042088c22f8b20800b00141208021182200840178b21000a09dc10f8bff04c60164088811716e22d5405089c080b3075c13b87a0805f089c002c005004216f42dc805a800b008402e8b55000a2f7c0178c79044a2ffc62180590faa1f246f181f913860ac46358d89174501660108c4300ba072403b8b2103a22f7a017c02103ae016402e81c916aa01dc590800517be09dc5658acd0b2a129c3e387d10822200c01785d90c8e0f741f48c8518d61294221843b00ce026c2a089c70295026e0108b2104ee070446b81170342243a033c021015609dc5658acd08fa152402b8bff1bce09b41928c60805f008403b8b2117be129c3e7879f03ae00842e9805d03922d5403b8b21000a0164313806717fe045c2eb802e80cf00841ae86c30efe1df437b80ab04ee2b2c2a4866d18ba0d946d08c830e420eda02ec02100ee2c84002805917be189c13b8acb03ae017412287c70fa2304440180bd17fe08942fd806718f216542dc809b190a027c2ec86c306ca320c3bf877d0e421c7462e83b71b41027e010827707d234a4635409b80421bc203bc021045631e40108bdf0b2a0164621803303ae07dc3e384110cc2088c5ff80bd01ba3044630824516aa026c03b8ba28137008402f8045042204d409f8c2b05ba0a0a03bc147036607bc18f80d880b7090c63c40058042016c63c800504562c8202dc0210c9231c2019c02100be2f7c11082b104b62e8c022813f042202fc0e44005804231c45ef803300ee08945ff8c430bb616842cf8c6b1906001416d829704420ac43db8ba2800b008402d8bdf006600143e740778042146202ec021094e07e463c843918d50166010805916e2017459082451822083c3f083ab1bde088c5ff405d804201645b88bdf00420914608809f04d2083c3f087e313361ebc2538c7903f231ac21c8c7108c603b202cc02116e22d5402e805900ee2c840eb8021021609dc1128bff04de1e8203bc22b00b3008403b8c6b18f22f7c5aa809b1642042c02c83e91541026e111802117be31e45aa803917fe37bc3ea87c90f2101de0108bdf18f216545aa8039013609dc621810f1642042c02c889f04aa2e8c0f2807707ba07a43898c8283cb00845ef8b55007207943cb87990e561f2409a8bbb052e1ed44e1425580720ac40c684b7177507a60108c43154607a43e7425387ba) (ReplayFast.packedGroup 6 0x152c006808f02ce213c44b8861112a20f44498829103e00cc09c83690c56018c0ba8515012a00c4513828718b2058c62581470cb6140c66c84b880630224014854b0346059c09c825b0abe0034105823300621b3c0d482bb18961bf40af8551171603240b180b904d1012e006808f084602240b3884f112a20f44498829006604e4025888d020a24f4337875f1896155c23482bb08e20e941cb404b811e02240b3803302720da406684bd014500ce006808f084602240598167109e224c41480eb0066012c0448029019a013c03d8c4b1026044c2a1407b8112034c08281dd0145013e0448029019a003410580f706820aec37e817b189637443e581c510c5012e0448029019a0d1c0258dd103fe312c0bd820a8097003404482bb00f607fc1034033884602cc047808902ce003442788970ffa03ac06682770192077c02584190066089c23881750a2e067402781ff001a082c07b8a7d01f100ce0478423001a02240598167109e0da444988970fce218407580cd04ee084c31586590c0a35942e9882900660494117827301be238423840338112096c006824501a2032c00b8327057606bc03d82070dd219bc34a8c4b0fa6353c08281470a2e00cc0ce40eb84ee03aa07cc9c706820aea075c0c91b5e0292059c0d5084502c652c82a8814709dc06440938aa60dd4145405580c6009402a8196810f157435d84fc80ab2ac41a3850d02d60152040c1b9171501560f68ab102b61e3c02985b51b7e0d1c2868025049e0154128813c80ab16244368d0302ba07b429d853f0df61be417782fd13ce0154120821f031602ca02ec05d01022e141558116810301745cb4025804a025402382de804b011c113809301d600942b583bf0b62059404080870192016c2674087847604b2040c47104b602040158127058900962a884ab01d6096c04982271b8e011c13b82e107fe100c1fc83b5010e075c37e81f905fe028c3c786870d1a150409280b1037a00ac16a82e30522050401284fd18a2313c2e380f885c7032407284ce85c3024c023892303f10b7e1e08cd30dfa0712075c227008e03ac2b5869901b6245407440eb81261bf407540939b06024c238415184ca068a01fc03f02a10b6e64f83e9192103ce079813885b307b40f8801685ab0324249802885a70334248802884df2d6c5768b5d081609ba013c00d004d0aee4c680890575061e0e58186856b003415a41c7838e05ba168c10907d90b3e28a80cc84fb0bb419d827c80ab003409c805500e90b16284816e8583102c0668af507d60f945794033811600ca15fc6df03610ace20680cc852b012c0448984851f1d040d7428b8dee04f213fc2d7005d09ee0ba81a78a12069a137c3e901990986128845884bf0f3c066424d8ba6175c16780cc842b347c0664163842a058a10dc23d0476086a096c12d0249075e0eb861c80ef075c03b41e383ae078a11fc1d704bd06ee0eb81ba8267075c09941ef83ae07ba119c1d7085508c60eb836c842b075c1ed421383ae0a3a00ec1d7003908460eb87268077075c01d420f83ae0c6a012c1d7004907f60eb875483cf075c2bb41d183ae08420e5c1d7162106e60eb8d8c80ab075c02a41b783ae1d1a0dac1d712f106c60eb877e835f075c3bd41a383ae1df20c4c1d712cd060e0eb89a881cf039c654417982ae153c0ad8353122d05c62898cd0815b12ac056828a80eb075c03a416783ae28fa0b1c1d71465054e20580cc826f14a429d813682930254066406d83ae01b40a9877d031104e60eb8356820f106469980cc811f075c047404b83ae012c4bc410583ae24fa06ac27701a903ce24a8aae81ab06a41bf8b3108e103360eb82608177075c3bf8000816f08140b140a583ae0412048cc3905462eca01ac17902e60a52014c1d702cd009e0eb8028802b0fb468a816e801b075c3ac8015075a00340778aa4802b09dc0eb824d03ae003413c80d4801b060c0eb80d50eb2226c0eb801512f606bc51988c1001a26a41ef82e30a2a02446988a2302e227fc1b387c501e628da006c1d70306009c1198759118200d4006823f0aa209ec109863305a100360eb8183014a28ec51885d714660f9c01382330dee1d640e8834b001a18142338277094a1c5c647400d83ae041c0c1834b14721d6401381d1006a28cc052897b0a9628ec51885d707ce23041198015019a137426d83cd079605240dc81b1017602dc2ff8417001a084c64d400d83ae28ec5188507097220d42eb88c3117e230400a87590c6218cc006866f196e0cac4f58c9314260a641be8205186500362338aff05a2325c32f87890cee003413f81388293075c5188a33036a113a083c1d7030628e43ac8027006a25ec51983e7146208cc37b86270c861d3c27b810710fe113c3378147029210d449f8dd30429041e0eb818312f606dc00a40cd896a06e4083403583ae060c51980a512f6152c51d8a310bae141c1f38a37082a0f240668a39069600d2066c1d7030628c451b83c90aaa127c0528a3b0bae141c51983e71182009c11987590956154413d838d15b2084c0fe820f0c4e288c4d4851b0d5605c40e540a583ae009c11980cd104e0292066c1d7004e08cc06680270466344c3ac851703460f8468984d9046207f43588a591992079c137827a8467075c06a41a384b60e14013c1d7097608cc01381a306f1)))) (q (q (ReplayFast.packedGroup 6 0x1254051406d8402058c127844880430524118401d8f96154c1ba818b08aa03441a9816302e60524138401784d2005c009837504b60714224818b057a05944b280510a6a14bc20d813d0a2e00ac17586d904a605cc109401780260dd412d817b08ce1bec2cb821d0d1a1a2c17580d11b62094c0b28171067605cc0374013833a032400e81ef0042005c0098375011a05ec0778351054e01b412980a880db0234064817b0df2008400b837500da044c054c2450e9502360ce80c9027200740f780210cde005c117801309060dd43ac871d048a028c07581a3017204b407880ff024e189c046835901520c0c0da862d031102a626b88730fca0a540548210811b1d5c27384fb011a067c0524127833a1d6409c865b0382217c6118cc9107a0a740dd84d681ff06740f785d30c8207045978c23045a0236046814904a903c600280f1178e0a645e940f1800a0aac1508c1e81d7067400e81ef00260392069ca73064503260ce802104f200740f780170026091407280a3017204b4071832f038102e62a9837500b2094c6ae40ad8292029203dc2cf0a22058a010c19d03de004c11a801d8482005e0e783750aa6005c00e80210b6608040b180a3049e117420c80588043008428880628043005c1ba8021012609742338b950df616d411481508043004c12d8063002e089c1c883750aa609cc38e819f02ee09b200ec01706ea032400e811300f6093c010407b840e068c0dc80a501a6044c5ca871d002e154c0ef84ab06ea096c0a48157015a063c03d841b0e8a117405c8352815b02cc06b82b2810f024c0d18466803b007406480170026154c1ba825b01fe090c29e81ab047205a40158d2d0149020609d81688027004c1c8406f816632ea036c375026e1a8c0df82450ac9005616780a48027004c00a801d859e02940644015802a005c122801d039e005400b823b0026154c1ba845d083601b40a080351b520b9c046822d01ae0762036c3750aa6007422e841b0a5e14d400a8017039e004c096825b00da13dc05982eb034614f42978535063e10c469a406d84b613f40e586d91b52068c0db82d70b4a0acc0a481e2806b096c0a0817d1b51007600a8017039e004c0968667022604142d8843b01d61a8c36c801d03ba1c2a00ec19d04f2005c11d855304b60d3466e831f1bda00740718ad6802b004c0e7855306ea096c127801500da08e422e8035022603ac08b85330286241c6d4806f05fd01b61278015039e16cc00986670aa60dd412d843b0836107416680b304b6090403681a3120e021c13984cb02fa2b9a036c6df044e0aca01ac015039e16cc38e80130cce154c1ba825b08ba1504075812709e6087c1208ded0f86064200ac55306ea14d4056845c8027073c2a9837504b6004c29e824b028636a40d683290642005c11c82ff042e061a009c6fd039e05ec00a843b006a073c12985b10cce058c351801300a6011c6d4801703f205bc18f81bd030203c201ac68d010100560bd81b3039e120c2a9825b002a1a34265812103722b9c5c5806d047d00560bd81b3039e199c2a98375002a059409f8ae703a604c401a81cb08ba005c29a852f08320c7c218875713da068a00ac1cf0aa60dd40ac868b03fa14d4385845d01a20774152801483fb1cdc02c80a282b306740f7817b0366073c0d1813914fe00dc48385d703b2005c0ac81fd09f606dc530819b03c505665458159056e2a420d9c1cf0cce120c2a984e103660e4438e82750d46144413b814309c61cdc11fc413033a07bc11f81390cde00342eb84d710e6208c14a83c908ca18b41084277833a073c0d9866704ea1a8c0f78511047e04e41c8866f001a120c6d481a30bae335c26b8627132909d60e783910e3a06cc27384e10ae215cc2d98017065207f639b81a30c720c7c0fe41b38dc20e42087c1b3021e2ec415b8bee84e7369c26f812484d71e3c0cb4269848a093c00b4251869e042209ec5290a7604f205cc177017107b6241849503da08ce2478294846302cc066421b888a0262018c21100620ac2037c6b50d3e01ba084c4190211084e05984fc840f044c6e841f98a2e28420fac5b102c502e605c84fc83db097c23f41e9812a097c06641df81a6044c265410984be11ea081c1090bd5016608480588203042408040f98212040a064c0f90191033e06780c8825704ac064412f825e032207ac0f50191031e06380c880ff01fc06441dd863e086a0a9caf502a50106020805e83af174c16040218aa600820bfc1f102fd053e281814e838b0dd40f4419d806208c20c5c3751b3905ee1ba826a82cf0f741de416387ba0f0a0afc3dd077d033620780cc82bb101c066415b88120332096c4970199049e1fe80cc822f0ffc0664113875e0332082c3b3019903e624e80cc81ef0fdc06640eb87ea0332046c08d0199035e2ef80cc81ab0fec06640d38a1a033205cc3d3019902ce1e880cc812b144c066408984b60b3203dc58101ad01de5e88299178901d616d8b3480db1bf40e2839f00d9012e0d881f48063012c1f683c50061012e02581390062009c1e28074809700c41e2804a809f1794066404b806205bc28b8a6880671d240d7403188460354047803302721aac006808902ce068c427862b112a225c41e8861009600c406682d300ee141c20f86cd0c0a09d4337846680630224211804b0052) (q (ReplayFast.packedGroup 6 0x6c12d8019004e032c07d401b81460b44018855f0032051c01380650576003406880cb0146029412d81750a2e00dc0d0816b014e052401581a7038612c40aa843d04161bcc260401981460b4400c81970035006605180a5004e0344065825b064e093c00f8223014608ac038806505760034226844b016a006424184270292375c0cd80830bd2016405781e70056069c09c86a10b1a04d406f846f049a0a5c08f829f19321ec41f8803e80cb09a4013401b8036009a02dc38b0061009e01380a3014a0b4402c804d859e05246814027814602941688175009a0aec02d808b10e2068405d80270415016e02680a305a2029412d805b11c211bc15d834f014a0b441cc8899041600c419e8211005e0bec047405b81460f14168404d80320a0c026801906ea0a043a5806b0e6e028c2a98d3905a21fac61d8065020101360d781a300261a3c131401180220402025c00104c100d60148023820e0a5200cc4230032028c08b80d51a06029200fc05b00fd0066011813900f600042eb801f0032026444185b100d1006600f8079004604e42eb804d03e2141c00c807b090600041d284430122028c02580c300e201cc043803501a607d2025c0310272003440d881d10be21ec1c7865b012e0aec047803b009601f4017401f804604e403d800d090600041d28047011211141dd80870cde007c0498013014621c405240938272175c00682bb01761c4443c8036810f021c0d882b500fd01a6087807e809b00640008093009a01a203fc0e90415008e00c8001004601fc049c079024a04bc2238df080ff01ec011807f0002013402381250b5a11140818a9902ce04ac28787cb0ee6375421f852d090213e44e481c680ff00042d88cf900d3049422280888047028c011804700f602e2011c1f1003201ec011802b00fe01a407a80fd00b101fe0f8801900f6008c015816f02ee145c0cc82d100fd008e0d58023012605042f4816e812705140b7402382fe0c7c44840198002004403c80c7002201e40008103088e049405580230022006406780a4812306c40d18055012501ee000805100f2024403d80c9088e02a2067c27b05a10326048807b00a201e40008103018f031c054c23b0249024602884430986057a03dc07b0113040c051407b80a201e400084470876028c09281f100b2156c168817f00d2114419240798b5a086a02ac5b103ea026434d8012803f175c6e5801e8003018c02a81ff0002089c0d082cb032d01560ff800100aa08a4029400183fe015415d820b027219d40d880010526009e19e8030800307fc02a86a1098e009c089800d03fe082c02a8139058e2b440d880790bae089c0488000802f005c22d841b0111014e3748209035d009e2da80530132052403d8d0303fe16d4029807b0132052469880550576082c0648139015219d40cb878f021a0cf401340c98292013c2c4826b04cd0156009805481870fbc26a83f281830cec13f40b9832e029205bc7a70f46266c2d4820d03f5019e3ff8066804f009c0c1403f833a00fa054c19d037502360ce839c80fb06742ac403b833a00ea037c19d0cf101b60ce814c80cf06741a1405d833a030a01bc19d131100d60ce891a805f06744c7401d96862c0408c8bec802f06742bd8571002600bc352854f15a2143c35985dd124a096c0f782bb014600dc26f80cb003a0d3401a80170226057200bc19d04b61acc287834d01c2125400b40358af215c42ad80670742019403e401784b61acc287834d0af215c400b80f9074200d45bc817d04a606140eb401d833a0f641ea85c9016604040ca8495003900de0ce801301460aec0f7857b0ae200bc352854f15a21774492825b0e7a116422d8d690776044c263852f083a125401a83d9039a04040ca801d803a0cf40994035833a07bc28786b30af215c412d83a1069a00d407c80e116d204a41518b60805f0674036845901a207bc0178571018200dc0ce81ef046a017402d402f833a16fc2e186a70af6096c2bc831101ae01b422c801303de0aec09c8675019e12540a5802f18a901b60ce857b0af2004c12d806d01ae0c4403781ef057604e433a80818146125412c8c5480df08a4036402f833a07bc15d813903760abc19e876719ae083c0178cae80db06742bc8571002601b40f782bb00de089c05182650462125409c85d70cea3272037c2bb0e9a04e400681b10cea039c655864f195901b60ce81ef00b606740f7803700a208d402ec25b027e05840b48179010608b201bc57b0432069200bc19d0abe03e40708a848027067402e80a3002e04e40f7801306ea096c134844903161cf420d813d0b6201b4120806f006e02da037c449022607142eb8495189e04441568baa80db06741ba801304d2062c09e844900ba028c00b813903de01b401b8113038a175c24a8be702220adc5d5406d833a004c134844906ea062c09e85b10836028c0f7820500da12541298b9080db06741ba801304d2062c09e841b04b6063c22485b1040a07bc07287b502ca04ec10a405d833a028c0f780130aa60dd412d8269045211240c5873d0b4e14d4297841b027a008406b8113020a03dc102834901ca198c040840080431254129805c803b2df45bc864116f5005e031819d002e073c34587cb03de004c13c855306ea096c1018517003a14ec20d813703a20bac010806d00ba) (ReplayFast.packedGroup 5 0x34000809b00b636d2002c0a305a2013405240038a5a0022000c0a30006125400c8001021208ca000c0050002028c005832f00be03e2005c0a3000a004c15d80010006125400d81a90015006e2df801b12021ccc2fc81e102420d6400982bb0ba600dc017814f009e04e200dc0a300be0b42004c0190a7a1d8412b8456800b002400140018146000c24a848f0032109c01a8245000a0064000824908b100160518003092a16fc664825f047a18dc0f8801900360104002801f020a011400a815a8037028c00982bb092a002e027803b027100160518003092a006400282508013028c24a848f0032008a002c221008204fc00f40038012006c00181f3001a093c010820b051a0d4c02b8005048a095c00c8027001631445f48ca10b3e07dc3e6838b00cd002e009800d00420aec00c86090e1e315460b8beb002600641128c0503ee010c3e38c8b017a06bc3a48ca48013000c002801b0026003412780210416091412b82bb0032328c5f68c1918ae039c30382c9175a00f43d687c70f9a16a43dc8237001608ac036818d0059000e00d8013001a093c010820b048a095c15d801901b6009c6518bed1832315c61a86070c12000c16e8225180d001600d800d049e008412282570032027c06280dd000a17b42cd80090246000c16e803e8013006c0f9800d049e0084105828d06a6095c002801902360374122809f01360124013802b0dca1b74030869f001204a43c9803f844a03b2015c013001a00640d8809a804f004c15f40218026006414b80210136031406e82590536169436f82c30245008614b80130032009c62b8bd105720a8462a80211839009e14b801300320aac12c8bed00ee00862d286df0585006e05182d10026003400c804b0036091c010805f035d008600c842716be2fb460c809b18ae01bc04e8039055602da00dc019014611640008125047a169c2cb873d03ca004c15d801b009e177413e820b004202040e482590e1e031200dc00d0032028c1158d430362004e00c80a300260b642a9837504d2012c22d84490b2e2c24092841b026e04f41d285b106561d64337868f0d12006c2e982f30b8204e406b849504a61f7c06c885f063e076c3ab80e28037004c1ba80190aa609a422d813d0d1e10745848449014604e400d849500aa175c007804716ba2cb4085810116f1006e1ba80190aa609a422d813d05b2004c20d832b01661124082868f026e107429a80a303461aec16880a5059e0d3200cc02700ca003406880cb0146006400d80a505a2096c193803f02aa00ac0b582cf00b20d3c532403f836204e415d820b0cea03ec3508031067a021200dc0a3014a))) (q (q (ReplayFast.packedGroup 4 0x17a459882530005001e00c800d0016026c0008c9f000a2d7c00484270096088c5f68c0718ae00e42ca8795055602343e387cf1832104433087a900ba001c0f58393186a0c7c646400b8012028c24a80ac8013003400280010032028c213800b00120074008801515de2cdc2ca864f1672091c0468b0c802b004408e80a280230034004800f8146001400c8d428013002c0048013014606c4052828505a1002e002801900950026002800100260064004800b036202540f482310161002e00480010032028c005825f002a0332005c019001a001405182331a85002600680010026006405180110146125400680050032350c004800f00260a3c0d780330e8a002c0028001003201440b185ad0e7a045413389148017028c00582d0801f028c24a800d000a0004009801904a6116403a81930066091c05040098146125400680050002004c00c84ab0a9e006c1dc850f0042096c00f868304a6005c22b800f00ea0e1c1a2841d083203e400480c10b920d32010c54f0146221c052401f8146000400980530149006e051800d0002004c00c8011836203ca007c0050002006405184590512115c0a9826f0a7a042c0168247017d002e002801908b2091c02f4009801e0042002c0a305a202940ba8013000a1fac0d740058146001424a801904ae) (ReplayFast.packedGroup 3 0xbc0d186a905a202940ba821100fa337c6e28363112e0b3c41f81d510c2174c14a84f50cb2052412f82bb0c0a0664159800508cd002616882e5014900060008102800f0004012400580021e3a001c0290003000c0098019001a00140318007020e1a9c00084f90011001e03180a3000a001c07c817500260034119800f001306840d84007802600340018019014607b416887ef035e038c653400580c600340018149000e00060518495000a000400c842702da2d7c64f804b048e17545f6808d1831001e05182d10026000c0d881af0d621e1a001c0010026028c0048007036206bc019874500c6052413382d102ea)) (q (ReplayFast.packedGroup 1 0x29c0cd8149028e0dec047837f005e06bc42780071ba2224c70a8036800300140528003092600340d081490002340404d40058006124c00681390012) (ReplayFast.packedGroup 0 0x62028c1688211000a000c12d800d014a145c0ba80010342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23430 : (runProg 6 (evenMask 217) (s23430,get4 s23430 0) p23430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h56 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),(R (R (R Z5554 u48 48) u87 87) u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1877,Z7536,Z1877,Z1877⟩,(R u113 Z2726 113)⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1258,Z6136,Z1258,Z1258⟩,⟨Z2048,Z7791,Z2048,Z2048⟩,Z2973⟩,⟨⟨(R Z349 u87 87),Z4868,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1425,Z6792,Z1425,Z1425⟩,(R u43 Z2244 43),(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,(R Z7192 u92 92),Z1617,Z1617⟩,(R u113 Z2515 113),Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z5650,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1931 109),(R Z7694 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z221 65),(R (R Z4032 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,Z6400,Z1312,Z1312⟩,⟨(R (R Z2099 u112 112) u120 120),Z7838,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z2995⟩,⟨⟨Z380,(R (R Z4952 u22 22) u87 87),Z380,Z380⟩,⟨(R u93 Z1504 93),Z6852,(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u45 Z2307 45),Z3196⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5221 u22 22),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7260,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1122 88),Z5789,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1979,(R Z7736 u92 92),Z1979,Z1979⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z270 u22 22),(R (R Z4570 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1333,Z6570,Z1333,Z1333⟩,Z2197,Z3047⟩,⟨⟨(R u65 Z446 65),Z5018,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1538,Z6913,Z1538,Z1538⟩,(R u109 Z2328 109),Z3239⟩,⟨⟨Z761,(R (R Z5423 u22 22) u87 87),Z761,Z761⟩,⟨Z1780,(R Z7434 u92 92),Z1780,Z1780⟩,(R u113 Z2603 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,Z6000,Z1160,Z1160⟩,⟨Z1996,Z7772,Z1996,Z1996⟩,(R u49 Z2902 49)⟩,⟨⟨Z308,(R (R Z4753 u22 22) u78 78),Z308,Z308⟩,⟨Z1383,Z6680,Z1383,Z1383⟩,(R u107 Z2226 107),Z3090⟩,⟨⟨(R Z506 u78 78),(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1580,Z7047,Z1580,Z1580⟩,(R u49 Z2490 49),(R u56 Z3269 56)⟩,⟨⟨(R u16 Z791 16),(R (R (R Z5449 u22 22) u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1841,Z7458,Z1841,Z1841⟩,(R u84 Z2669 84),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R (R (R Z5579 u48 48) u87 87) u112 112),Z936,Z936⟩,⟨Z1885,(R Z7588 u92 92),Z1885,Z1885⟩,(R u56 Z2745 56)⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨(R u93 Z1281 93),Z6168,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2053,Z7796,Z2053,Z2053⟩,Z2979⟩,⟨⟨Z353,(R (R Z4878 u48 48) u112 112),Z353,Z353⟩,⟨(R Z1434 u20 20),Z6811,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u43 Z2251 43),Z3158⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1631 16),Z7200,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2519 113),Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5693 u48 48) u112 112),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1955,Z7700,Z1955,Z1955⟩,(R u56 Z2795 56)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z6440,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7842,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z386,(R (R (R Z4961 u22 22) u48 48) u112 112),Z386,Z386⟩,⟨(R u93 Z1509 93),Z6863,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u109 Z2315 109),Z3205⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5272 u48 48) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,Z7269,Z1754,Z1754⟩,(R u113 Z2552 113),Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5830 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1983,(R Z7740 u92 92),Z1983,Z1983⟩,(R u56 Z2846 56)⟩,⟨⟨Z277,(R (R Z4632 u48 48) u112 112),Z277,Z277⟩,⟨Z1343,Z6582,Z1343,Z1343⟩,Z2202,Z3067⟩,⟨⟨Z472,(R (R Z5042 u48 48) u112 112),Z472,Z472⟩,⟨(R u93 Z1546 93),Z6987,(R u93 Z1546 93),(R u93 Z1546 93)⟩,(R u45 Z2337 45),Z3246⟩,⟨⟨(R Z773 u80 80),(R (R Z5429 u22 22) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1789 43),Z7441,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2613 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,Z6020,Z1164,Z1164⟩,⟨Z2021,Z7777,Z2021,Z2021⟩,(R u113 Z2934 113)⟩,⟨⟨Z321,Z4774,Z321,Z321⟩,⟨Z1401,Z6710,Z1401,Z1401⟩,(R u107 Z2230 107),(R Z3100 u92 92)⟩,⟨⟨(R Z510 u78 78),(R (R Z5108 u78 78) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1590,Z7122,Z1590,Z1590⟩,(R u49 Z2496 49),Z3277⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5483 u22 22) u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z7475,Z1853,Z1853⟩,Z2681,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),Z5595,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1889,Z7601,Z1889,Z1889⟩,Z2769⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R u93 Z1292 93),Z6330,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2061 56),Z7822,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2986⟩,⟨⟨(R u16 Z358 16),(R (R Z4896 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1439 u20 20),(R Z6839 u92 92),(R Z1439 u20 20),(R Z1439 u20 20)⟩,(R u107 Z2272 107),Z3178⟩,⟨⟨Z589,(R Z5190 u78 78),Z589,Z589⟩,⟨(R u16 Z1644 16),Z7242,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u49 Z2524 49),Z3328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R Z5756 u48 48) u112 112),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1964,Z7704,Z1964,Z1964⟩,Z2827⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R Z6540 u92 92),Z1321,Z1321⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3031 107)⟩,⟨⟨(R u88 Z398 88),Z4979,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1515 93),Z6871,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u109 Z2320 109),Z3209⟩,⟨⟨Z679,(R (R Z5293 u48 48) u112 112),Z679,Z679⟩,⟨Z1769,Z7285,Z1769,Z1769⟩,(R u113 Z2556 113),Z3394⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),(R (R Z5856 u48 48) u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1988,(R Z7755 u92 92),Z1988,Z1988⟩,(R u56 Z2854 56)⟩,⟨⟨Z292,(R (R Z4698 u48 48) u112 112),Z292,Z292⟩,⟨(R Z1354 u92 92),Z6592,(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2206,Z3075⟩,⟨⟨Z484,(R (R Z5059 u78 78) u87 87),Z484,Z484⟩,⟨(R u93 Z1552 93),Z7003,(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u109 Z2361 109),Z3260⟩,⟨⟨(R u16 Z778 16),(R Z5435 u22 22),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u107 Z1818 107),(R Z7447 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3496⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1168,Z6060,Z1168,Z1168⟩,⟨Z2034,Z7783,Z2034,Z2034⟩,Z2956⟩,⟨⟨Z328,(R (R (R Z4808 u22 22) u48 48) u112 112),Z328,Z328⟩,⟨(R Z1410 u92 92),Z6739,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u107 Z2235 107),(R Z3104 u92 92)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1599 93),Z7141,(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u113 Z2506 113),Z3294⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5500 u22 22) u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,Z7484,Z1862,Z1862⟩,(R u113 Z2708 113),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R (R Z5638 u48 48) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1918 109),Z7622,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2779⟩,⟨⟨Z194,Z3976,Z194,Z194⟩,⟨Z1308,(R Z6364 u92 92),Z1308,Z1308⟩,⟨Z2079,Z7826,Z2079,Z2079⟩,Z2990⟩,⟨⟨Z366,(R Z4911 u78 78),Z366,Z366⟩,⟨(R u93 Z1497 93),Z6848,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2297 45),Z3182⟩,⟨⟨(R Z613 u80 80),(R Z5212 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u88 Z1666 88),(R Z7253 u92 92),(R u88 Z1666 88),(R u88 Z1666 88)⟩,(R u49 Z2528 49),Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1068 u29 29),(R (R Z5774 u48 48) u112 112),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1969,Z7726,Z1969,Z1969⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z262,(R (R Z4452 u48 48) u112 112),Z262,Z262⟩,⟨Z1325,(R Z6556 u92 92),Z1325,Z1325⟩,Z2177,(R u107 Z3041 107)⟩,⟨⟨Z429,Z4992,Z429,Z429⟩,⟨Z1519,Z6880,Z1519,Z1519⟩,(R u109 Z2324 109),Z3234⟩,⟨⟨Z688,(R (R Z5306 u48 48) u112 112),Z688,Z688⟩,⟨Z1774,Z7291,Z1774,Z1774⟩,(R u49 Z2576 49),Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5956,Z1138,Z1138⟩,⟨Z1992,(R Z7764 u92 92),Z1992,Z1992⟩,(R u56 (R Z2864 u24 24) 56)⟩,⟨⟨(R Z297 u78 78),(R (R Z4705 u48 48) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,Z6653,Z1360,Z1360⟩,(R u43 Z2214 43),Z3079⟩,⟨⟨Z499,(R Z5072 u78 78),Z499,Z499⟩,⟨Z1572,Z7008,Z1572,Z1572⟩,(R u45 (R u43 Z2395 43) 45),Z3264⟩,⟨⟨(R u16 Z783 16),(R Z5441 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 Z1830 107),(R Z7452 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2652 u20 20),Z3505⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1241 88),Z6100,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2043,Z7787,Z2043,Z2043⟩,Z2962⟩,⟨⟨Z335,(R Z4823 u87 87),Z335,Z335⟩,⟨Z1417,Z6758,Z1417,Z1417⟩,(R u107 Z2239 107),(R u109 Z3137 109)⟩,⟨⟨(R u107 Z548 107),(R Z5150 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1608,Z7158,Z1608,Z1608⟩,(R u113 Z2511 113),(R Z3313 u112 112)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5511 u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1867,Z7531,Z1867,Z1867⟩,(R u113 Z2718 113),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z923 84),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1878,Z7538,Z1878,Z1878⟩,Z2731⟩,⟨⟨(R u84 Z175 84),Z3868,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1275 u29 29),Z6140,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2049,Z7792,Z2049,Z2049⟩,Z2975⟩,⟨⟨(R Z350 u87 87),Z4869,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1426,Z6797,Z1426,Z1426⟩,(R u43 Z2245 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1623 u87 87),Z7193,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2516 113),Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5667 u48 48) u112 112),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z1936 109),(R Z7695 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z225 65),(R Z4052 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1313,(R Z6412 u92 92),Z1313,Z1313⟩,⟨(R (R Z2100 u112 112) u120 120),Z7839,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z2996⟩,⟨⟨(R u88 Z382 88),(R Z4953 u22 22),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1505 93),Z6853,(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u45 Z2309 45),Z3197⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5230 u48 48) u87 87) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7261,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1123 88),(R (R Z5791 u48 48) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1980,(R Z7737 u92 92),Z1980,Z1980⟩,(R u56 Z2842 56)⟩,⟨⟨(R Z272 u22 22),(R (R Z4571 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1338,Z6572,Z1338,Z1338⟩,Z2199,Z3052⟩,⟨⟨(R u65 Z449 65),(R (R Z5024 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1540 u22 22) u29 29),Z6945,(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,(R u45 Z2334 45),Z3241⟩,⟨⟨Z764,(R (R Z5424 u22 22) u87 87),Z764,Z764⟩,⟨Z1781,Z7435,Z1781,Z1781⟩,(R u113 Z2604 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,Z6006,Z1161,Z1161⟩,⟨Z2006,Z7773,Z2006,Z2006⟩,(R u113 Z2921 113)⟩,⟨⟨Z309,(R (R Z4754 u78 78) u87 87),Z309,Z309⟩,⟨Z1385,Z6686,Z1385,Z1385⟩,(R u107 Z2227 107),Z3092⟩,⟨⟨(R Z507 u78 78),(R (R Z5099 u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1581,Z7073,Z1581,Z1581⟩,(R u49 Z2491 49),Z3271⟩,⟨⟨(R u16 Z794 16),(R Z5465 u22 22),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1847,Z7459,Z1847,Z1847⟩,(R u84 Z2670 84),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R (R Z5580 u48 48) u87 87) u112 112),Z954,Z954⟩,⟨Z1886,Z7597,Z1886,Z1886⟩,(R u56 Z2748 56)⟩,⟨⟨(R u84 Z181 84),Z3876,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1284,Z6214,Z1284,Z1284⟩,⟨(R u56 Z2055 56),Z7806,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2983⟩,⟨⟨Z354,(R (R Z4884 u48 48) u112 112),Z354,Z354⟩,⟨(R Z1435 u20 20),Z6812,(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u43 Z2252 43),Z3171⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5184 u48 48) u78 78) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u16 Z1637 16),Z7201,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2521 113),Z3324⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5699 u48 48) u112 112),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1956,Z7701,Z1956,Z1956⟩,(R u56 Z2796 56)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,Z6448,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7848,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u88 Z389 88),(R Z4967 u87 87),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1510 93),Z6866,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u109 Z2316 109),Z3206⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5276,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1755,Z7278,Z1755,Z1755⟩,(R u113 Z2553 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5844 u48 48) u112 112),Z1131,Z1131⟩,⟨Z1984,(R Z7745 u92 92),Z1984,Z1984⟩,(R u56 Z2848 56)⟩,⟨⟨Z283,(R (R Z4656 u48 48) u112 112),Z283,Z283⟩,⟨Z1350,Z6586,Z1350,Z1350⟩,Z2203,Z3070⟩,⟨⟨Z478,(R (R Z5048 u48 48) u112 112),Z478,Z478⟩,⟨(R u93 Z1547 93),(R Z6992 u92 92),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u45 Z2338 45),Z3252⟩,⟨⟨(R Z774 u80 80),(R (R Z5430 u22 22) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1792 43),Z7442,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2614 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1165,Z6028,Z1165,Z1165⟩,⟨Z2026,Z7778,Z2026,Z2026⟩,(R u113 Z2937 113)⟩,⟨⟨Z322,(R (R Z4779 u48 48) u112 112),Z322,Z322⟩,⟨(R Z1407 u92 92),Z6722,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2232 107),(R Z3101 u92 92)⟩,⟨⟨(R Z511 u78 78),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1591,(R Z7128 u92 92),Z1591,Z1591⟩,(R u49 Z2499 49),(R u56 Z3279 56)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5485 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,Z7477,Z1856,Z1856⟩,(R u49 Z2682 49),Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R (R Z5612 u48 48) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1890,Z7602,Z1890,Z1890⟩,Z2770⟩,⟨⟨(R u84 Z186 84),Z3882,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1293 93),Z6336,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2065 56),Z7823,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2987⟩,⟨⟨Z360,(R (R Z4897 u48 48) u112 112),Z360,Z360⟩,⟨(R u93 Z1493 93),(R Z6842 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u107 Z2276 107),Z3179⟩,⟨⟨Z593,(R (R Z5208 u22 22) u87 87),Z593,Z593⟩,⟨(R Z1647 u24 24),Z7247,(R Z1647 u24 24),(R Z1647 u24 24)⟩,(R u49 Z2525 49),Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1064 u22 22) u29 29),(R (R Z5763 u48 48) u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1965,Z7713,Z1965,Z1965⟩,Z2830⟩,⟨⟨Z244,(R (R (R Z4352 u22 22) u48 48) u112 112),Z244,Z244⟩,⟨Z1322,(R Z6548 u92 92),Z1322,Z1322⟩,Z2155,(R u107 Z3033 107)⟩,⟨⟨(R Z401 u80 80),Z4981,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1516 93),Z6872,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u109 Z2321 109),Z3210⟩,⟨⟨(R u16 Z682 16),(R (R Z5298 u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1770,Z7286,Z1770,Z1770⟩,(R u113 Z2557 113),Z3410⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1135 88),(R (R Z5866 u48 48) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1989,(R Z7756 u92 92),Z1989,Z1989⟩,(R u56 Z2857 56)⟩,⟨⟨(R Z294 u78 78),(R (R Z4700 u48 48) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1355 u92 92),Z6598,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u43 Z2211 43),Z3076⟩,⟨⟨Z485,(R Z5063 u78 78),Z485,Z485⟩,⟨(R u93 Z1554 93),Z7004,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u109 Z2363 109),Z3261⟩,⟨⟨(R u16 Z779 16),(R Z5437 u22 22),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u107 Z1819 107),(R Z7449 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3498⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R Z1172 u24 24),(R Z6064 u92 92),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2035,Z7784,Z2035,Z2035⟩,Z2958⟩,⟨⟨Z330,(R Z4810 u22 22),Z330,Z330⟩,⟨(R Z1411 u92 92),Z6741,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u107 Z2236 107),Z3105⟩,⟨⟨(R u107 Z542 107),(R Z5128 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1601 93),Z7142,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2507 113),Z3297⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,Z7488,Z1863,Z1863⟩,(R u113 Z2712 113),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R (R Z5644 u48 48) u112 112),Z982,Z982⟩,⟨(R u109 Z1924 109),(R Z7688 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2780⟩,⟨⟨(R u1 Z195 1),(R Z3980 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z6368,Z1309,Z1309⟩,⟨Z2082,Z7827,Z2082,Z2082⟩,Z2991⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4916 u48 48) u78 78) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1498 93),Z6849,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2298 45),Z3184⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5214 u22 22),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z7255 u92 92),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,(R u49 Z2529 49),Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R Z5780 u48 48) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1970,Z7732,Z1970,Z1970⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z265,Z4476,Z265,Z265⟩,⟨Z1326,(R Z6560 u92 92),Z1326,Z1326⟩,Z2178,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z4997 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1531,Z6892,Z1531,Z1531⟩,(R u109 Z2325 109),Z3235⟩,⟨⟨Z724,(R (R Z5418 u22 22) u87 87),Z724,Z724⟩,⟨Z1775,Z7292,Z1775,Z1775⟩,(R u49 Z2579 49),Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5960,Z1140,Z1140⟩,⟨Z1993,(R Z7767 u92 92),Z1993,Z1993⟩,(R u56 (R Z2865 u24 24) 56)⟩,⟨⟨(R Z298 u78 78),(R (R Z4706 u48 48) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1361,Z6656,Z1361,Z1361⟩,(R u43 Z2222 43),Z3080⟩,⟨⟨Z500,(R (R (R Z5088 u22 22) u78 78) u87 87),Z500,Z500⟩,⟨Z1577,Z7016,Z1577,Z1577⟩,(R u109 (R u107 Z2419 107) 109),Z3265⟩,⟨⟨(R u16 Z785 16),(R Z5442 u22 22),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1833,Z7455,Z1833,Z1833⟩,Z2662,Z3506⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3862,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z6116,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2044,Z7788,Z2044,Z2044⟩,Z2965⟩,⟨⟨Z341,(R (R Z4833 u48 48) u112 112),Z341,Z341⟩,⟨Z1419,Z6760,Z1419,Z1419⟩,(R u107 Z2240 107),(R u109 Z3139 109)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1610 93),Z7159,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2512 113),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5516 u48 48) u87 87) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1874,Z7533,Z1874,Z1874⟩,(R u113 Z2719 113),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z924 84),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1879,Z7555,Z1879,Z1879⟩,Z2734⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨(R Z1276 u29 29),Z6148,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2050,Z7793,Z2050,Z2050⟩,Z2976⟩,⟨⟨(R Z351 u87 87),(R (R Z4871 u48 48) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1429,Z6800,Z1429,Z1429⟩,(R u43 Z2246 43),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z559,(R (R (R Z5173 u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1625,Z7196,Z1625,Z1625⟩,(R u113 Z2517 113),Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5669,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1939,(R Z7696 u92 92),Z1939,Z1939⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4102 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1314,Z6420,Z1314,Z1314⟩,⟨(R (R Z2101 u112 112) u120 120),Z7840,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z2997⟩,⟨⟨Z383,(R Z4954 u22 22),Z383,Z383⟩,⟨(R u93 Z1506 93),Z6855,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u109 Z2313 109),Z3201⟩,⟨⟨(R u109 Z657 109),(R (R Z5242 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,Z7263,Z1731,Z1731⟩,(R u113 Z2550 113),Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1124 88),(R (R Z5802 u48 48) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1981,(R Z7738 u92 92),Z1981,Z1981⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z273 u22 22),(R (R Z4572 u48 48) u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1341,Z6574,Z1341,Z1341⟩,Z2200,Z3063⟩,⟨⟨Z455,(R (R Z5031 u48 48) u112 112),Z455,Z455⟩,⟨(R (R Z1541 u22 22) u29 29),Z6950,(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,(R u45 Z2335 45),Z3242⟩,⟨⟨Z767,(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),Z767,Z767⟩,⟨Z1782,Z7438,Z1782,Z1782⟩,(R u113 Z2605 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1162,Z6008,Z1162,Z1162⟩,⟨Z2017,Z7775,Z2017,Z2017⟩,(R u113 Z2924 113)⟩,⟨⟨Z310,(R Z4758 u78 78),Z310,Z310⟩,⟨Z1397,Z6698,Z1397,Z1397⟩,(R u107 Z2228 107),Z3095⟩,⟨⟨(R Z508 u78 78),(R (R Z5102 u78 78) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1582,Z7086,Z1582,Z1582⟩,(R u49 Z2492 49),(R u56 Z3273 56)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5468 u22 22) u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,Z7460,Z1849,Z1849⟩,(R u84 Z2674 84),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),Z5588,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1887,Z7599,Z1887,Z1887⟩,(R Z2759 u22 22)⟩,⟨⟨(R u84 Z183 84),Z3878,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1286 93),(R Z6312 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2056,Z7807,Z2056,Z2056⟩,Z2984⟩,⟨⟨(R u16 Z355 16),(R (R Z4889 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1437 u20 20),Z6817,(R Z1437 u20 20),(R Z1437 u20 20)⟩,(R u107 Z2270 107),Z3173⟩,⟨⟨Z579,(R (R (R Z5185 u48 48) u78 78) u112 112),Z579,Z579⟩,⟨Z1638,(R Z7238 u92 92),Z1638,Z1638⟩,Z2522,Z3325⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5700 u48 48) u112 112),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1959,Z7702,Z1959,Z1959⟩,(R u56 Z2797 56)⟩,⟨⟨(R u65 Z233 65),(R (R Z4234 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1319,Z6532,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7851,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u88 Z391 88),(R Z4969 u87 87),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1513 93),Z6869,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u109 Z2317 109),Z3207⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5280 u48 48) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1756,Z7282,Z1756,Z1756⟩,(R u113 Z2554 113),Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),(R (R Z5846 u48 48) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1985,(R Z7747 u92 92),Z1985,Z1985⟩,(R u56 Z2851 56)⟩,⟨⟨Z286,(R (R Z4674 u48 48) u112 112),Z286,Z286⟩,⟨Z1351,Z6588,Z1351,Z1351⟩,Z2204,Z3073⟩,⟨⟨Z480,(R (R Z5049 u48 48) u112 112),Z480,Z480⟩,⟨(R u93 Z1549 93),(R Z7000 u92 92),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u45 Z2339 45),Z3255⟩,⟨⟨(R Z775 u80 80),(R Z5431 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1793 43),Z7443,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2616 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1166,Z6032,Z1166,Z1166⟩,⟨Z2028,Z7781,Z2028,Z2028⟩,Z2942⟩,⟨⟨Z323,(R (R Z4799 u22 22) u87 87),Z323,Z323⟩,⟨(R Z1408 u92 92),Z6725,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2233 107),(R Z3102 u92 92)⟩,⟨⟨Z512,(R (R Z5114 u78 78) u87 87),Z512,Z512⟩,⟨Z1592,Z7139,Z1592,Z1592⟩,(R u49 Z2502 49),(R u56 Z3282 56)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5491 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,Z7478,Z1858,Z1858⟩,(R u49 Z2688 49),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z5614,Z962,Z962⟩,⟨(R u45 Z1892 45),Z7604,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2777⟩,⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1304,Z6348,Z1304,Z1304⟩,⟨(R u56 Z2068 56),Z7824,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2988⟩,⟨⟨(R u16 Z362 16),(R (R Z4906 u22 22) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1495 93),(R Z6844 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u107 Z2277 107),Z3180⟩,⟨⟨Z606,(R Z5209 u22 22),Z606,Z606⟩,⟨(R u88 Z1653 88),(R Z7248 u92 92),(R u88 Z1653 88),(R u88 Z1653 88)⟩,(R u49 Z2526 49),Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1065 u22 22),Z5765,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1966,Z7722,Z1966,Z1966⟩,(R Z2834 u120 120)⟩,⟨⟨Z247,(R (R (R Z4402 u48 48) u87 87) u112 112),Z247,Z247⟩,⟨Z1323,(R Z6550 u92 92),Z1323,Z1323⟩,Z2175,(R u107 Z3035 107)⟩,⟨⟨Z406,(R (R Z4986 u48 48) u112 112),Z406,Z406⟩,⟨(R u93 Z1517 93),Z6873,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u109 Z2322 109),Z3211⟩,⟨⟨(R u16 Z683 16),(R (R Z5304 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1771,Z7287,Z1771,Z1771⟩,(R u113 Z2558 113),Z3412⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨(R u88 Z1136 88),(R (R Z5867 u48 48) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1990,(R Z7757 u92 92),Z1990,Z1990⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z295 u78 78),(R (R Z4702 u48 48) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1356 u92 92),Z6600,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u43 Z2212 43),Z3077⟩,⟨⟨Z488,(R Z5066 u78 78),Z488,Z488⟩,⟨Z1560,Z7005,Z1560,Z1560⟩,(R u45 (R u43 Z2393 43) 45),Z3262⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5438 u22 22) u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u107 Z1827 107),(R Z7450 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2640 56),Z3500⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6072,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2038,Z7785,Z2038,Z2038⟩,Z2959⟩,⟨⟨Z331,(R Z4816 u87 87),Z331,Z331⟩,⟨Z1414,Z6742,Z1414,Z1414⟩,(R u107 Z2237 107),(R u45 Z3108 45)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1602 93),Z7144,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2508 113),Z3303⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z5502 u22 22) u48 48) u112 112),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1864,Z7492,Z1864,Z1864⟩,(R u113 Z2713 113),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R (R Z5645 u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1925 109),(R Z7691 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z200 1),(R (R Z4030 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,Z6388,Z1310,Z1310⟩,⟨Z2088,Z7835,Z2088,Z2088⟩,Z2993⟩,⟨⟨(R u16 Z371 16),(R Z4918 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1499 93),Z6850,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2299 45),Z3185⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5217 u22 22) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7256 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z5781 u48 48) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R Z7733 u92 92),Z1973,Z1973⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R Z268 u22 22),(R (R Z4496 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1327,(R Z6566 u92 92),Z1327,Z1327⟩,Z2179,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z437 65),Z4999,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1532,Z6911,Z1532,Z1532⟩,(R u109 Z2326 109),Z3236⟩,⟨⟨(R u16 Z732 16),(R (R Z5419 u22 22) u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1778,Z7402,Z1778,Z1778⟩,(R u49 Z2588 49),Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5994,Z1146,Z1146⟩,⟨Z1994,(R Z7768 u92 92),Z1994,Z1994⟩,(R u56 (R Z2866 u24 24) 56)⟩,⟨⟨(R Z299 u78 78),(R (R Z4708 u48 48) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1362,Z6658,Z1362,Z1362⟩,(R u43 Z2223 43),Z3083⟩,⟨⟨Z501,(R (R Z5089 u22 22) u78 78),Z501,Z501⟩,⟨Z1578,Z7022,Z1578,Z1578⟩,(R u109 (R u107 Z2420 107) 109),(R u56 Z3266 56)⟩,⟨⟨(R u16 Z788 16),(R Z5444 u22 22),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1837,Z7456,Z1837,Z1837⟩,(R u84 Z2663 84),Z3517⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3863,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),Z6120,(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨Z2046,Z7789,Z2046,Z2046⟩,Z2968⟩,⟨⟨Z344,(R (R Z4844 u48 48) u112 112),Z344,Z344⟩,⟨Z1420,Z6784,Z1420,Z1420⟩,(R u107 Z2241 107),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u107 Z554 107),(R Z5154 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1611 93),Z7160,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2513 113),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5527 u48 48) u87 87) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1875,Z7534,Z1875,Z1875⟩,(R u113 Z2720 113),Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R (R Z5578 u48 48) u87 87) u112 112),Z934,Z934⟩,⟨Z1884,Z7556,Z1884,Z1884⟩,(R u56 Z2736 56)⟩,⟨⟨(R u84 Z177 84),Z3874,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1278,Z6160,Z1278,Z1278⟩,⟨(R u56 Z2052 56),Z7795,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2978⟩,⟨⟨(R Z352 u87 87),Z4876,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1432,Z6809,Z1432,Z1432⟩,(R u43 Z2250 43),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z565,(R Z5177 u78 78),Z565,Z565⟩,⟨Z1626,Z7197,Z1626,Z1626⟩,(R u113 Z2518 113),Z3320⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5690,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1943,Z7699,Z1943,Z1943⟩,Z2787⟩,⟨⟨(R u65 Z227 65),(R (R Z4104 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z6432,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7841,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2998⟩,⟨⟨(R u88 Z385 88),(R Z4956 u22 22),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1507 93),Z6857,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u109 Z2314 109),Z3202⟩,⟨⟨(R u109 Z659 109),(R (R Z5253 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,Z7264,Z1742,Z1742⟩,(R u113 Z2551 113),Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),(R (R Z5818 u48 48) u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1982,(R Z7739 u92 92),Z1982,Z1982⟩,(R u56 Z2845 56)⟩,⟨⟨Z276,(R (R Z4604 u48 48) u112 112),Z276,Z276⟩,⟨Z1342,Z6578,Z1342,Z1342⟩,Z2201,Z3065⟩,⟨⟨Z459,(R (R Z5037 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1542 u29 29),Z6962,(R Z1542 u29 29),(R Z1542 u29 29)⟩,(R u45 Z2336 45),Z3244⟩,⟨⟨(R Z772 u80 80),(R (R Z5428 u22 22) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1784,Z7440,Z1784,Z1784⟩,(R u113 Z2612 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,Z6016,Z1163,Z1163⟩,⟨Z2020,Z7776,Z2020,Z2020⟩,(R u113 Z2928 113)⟩,⟨⟨Z320,(R (R (R Z4763 u48 48) u78 78) u112 112),Z320,Z320⟩,⟨Z1400,Z6708,Z1400,Z1400⟩,(R u107 Z2229 107),Z3099⟩,⟨⟨Z509,(R (R Z5105 u78 78) u87 87),Z509,Z509⟩,⟨Z1589,Z7098,Z1589,Z1589⟩,(R u49 Z2495 49),(R u56 Z3275 56)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5472 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z7474,Z1850,Z1850⟩,(R Z2675 u120 120),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R (R Z5593 u48 48) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1888,Z7600,Z1888,Z1888⟩,Z2768⟩,⟨⟨(R u84 Z184 84),Z3880,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1287 93),Z6316,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2059 56),Z7818,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2985⟩,⟨⟨Z357,(R (R Z4895 u48 48) u112 112),Z357,Z357⟩,⟨(R Z1438 u20 20),Z6833,(R Z1438 u20 20),(R Z1438 u20 20)⟩,(R u107 Z2271 107),Z3176⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u16 Z1641 16),Z7239,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2523 49),Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z5701 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1962,Z7703,Z1962,Z1962⟩,Z2807⟩,⟨⟨(R u65 Z237 65),(R (R Z4236 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,(R Z6536 u92 92),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7852,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u88 Z395 88),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1514 93),Z6870,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u109 Z2319 109),Z3208⟩,⟨⟨(R u16 Z674 16),(R (R Z5287 u48 48) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1768,Z7284,Z1768,Z1768⟩,(R u113 Z2555 113),Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),(R (R Z5854 u48 48) u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1986,(R Z7754 u92 92),Z1986,Z1986⟩,(R u56 Z2852 56)⟩,⟨⟨Z289,(R (R Z4676 u48 48) u112 112),Z289,Z289⟩,⟨Z1353,Z6590,Z1353,Z1353⟩,Z2205,Z3074⟩,⟨⟨Z483,(R (R Z5050 u48 48) u112 112),Z483,Z483⟩,⟨(R u93 Z1550 93),Z7001,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u109 Z2360 109),Z3258⟩,⟨⟨Z776,(R Z5433 u22 22),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z7444 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3495⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨Z1167,Z6048,Z1167,Z1167⟩,⟨Z2032,Z7782,Z2032,Z2032⟩,Z2946⟩,⟨⟨Z326,(R Z4800 u22 22),Z326,Z326⟩,⟨(R Z1409 u92 92),Z6730,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u107 Z2234 107),(R Z3103 u92 92)⟩,⟨⟨(R u43 Z522 43),(R Z5117 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1595 u29 29),Z7140,(R Z1595 u29 29),(R Z1595 u29 29)⟩,(R u49 Z2505 49),Z3291⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5494 u22 22) u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1860,Z7481,Z1860,Z1860⟩,(R u49 Z2694 49),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),(R (R Z5620 u48 48) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1898 45),Z7621,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2778⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z1307,Z6352,Z1307,Z1307⟩,⟨Z2076,Z7825,Z2076,Z2076⟩,Z2989⟩,⟨⟨(R u16 Z364 16),(R Z4908 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1496 93),(R Z6847 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u107 Z2278 107),Z3181⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5210 u22 22),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u88 Z1660 88),(R Z7251 u92 92),(R u88 Z1660 88),(R u88 Z1660 88)⟩,(R u49 Z2527 49),Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5769 u48 48) u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1967,Z7725,Z1967,Z1967⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z256,(R (R (R Z4404 u48 48) u87 87) u112 112),Z256,Z256⟩,⟨Z1324,(R Z6554 u92 92),Z1324,Z1324⟩,Z2176,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z414 1),Z4988,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1518 93),Z6877,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u109 Z2323 109),Z3232⟩,⟨⟨(R u16 Z685 16),(R (R Z5305 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1772,Z7289,Z1772,Z1772⟩,Z2575,Z3413⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R u88 Z1137 88),(R (R Z5868 u48 48) u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1991,(R Z7758 u92 92),Z1991,Z1991⟩,(R u56 (R Z2862 u24 24) 56)⟩,⟨⟨Z296,(R (R Z4704 u48 48) u112 112),Z296,Z296⟩,⟨(R Z1359 u92 92),Z6620,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u43 Z2213 43),Z3078⟩,⟨⟨Z489,(R (R (R Z5068 u48 48) u78 78) u112 112),Z489,Z489⟩,⟨(R Z1571 u78 78),Z7006,(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u45 (R u43 Z2394 43) 45),Z3263⟩,⟨⟨(R u16 Z782 16),(R Z5440 u22 22),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u107 Z1828 107),(R Z7451 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2645 56),Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6092,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2041,Z7786,Z2041,Z2041⟩,Z2960⟩,⟨⟨Z333,(R (R (R Z4821 u48 48) u87 87) u112 112),Z333,Z333⟩,⟨Z1416,Z6755,Z1416,Z1416⟩,(R u107 Z2238 107),(R u109 Z3134 109)⟩,⟨⟨(R u107 Z547 107),(R Z5135 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1605,Z7152,Z1605,Z1605⟩,(R u113 Z2509 113),(R Z3312 u120 120)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5507 u22 22),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1866,(R Z7522 u92 92),Z1866,Z1866⟩,(R u113 Z2714 113),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5646 u48 48) u112 112),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u109 Z1930 109),(R Z7693 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u1 Z206 1),(R (R Z4031 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1311,Z6392,Z1311,Z1311⟩,⟨(R (R Z2096 u112 112) u120 120),Z7836,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2994⟩,⟨⟨(R Z376 u24 24),(R (R Z4932 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1503 93),Z6851,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u45 Z2300 45),Z3189⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5219 u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7259,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R (R Z5782 u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,(R Z7735 u92 92),Z1975,Z1975⟩,(R Z2839 u87 87)⟩,⟨⟨Z269,(R (R Z4569 u48 48) u112 112),Z269,Z269⟩,⟨Z1330,(R Z6568 u92 92),Z1330,Z1330⟩,Z2180,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5016 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1535,Z6912,Z1535,Z1535⟩,(R u109 Z2327 109),Z3237⟩,⟨⟨Z750,(R (R Z5421 u22 22) u87 87),Z750,Z750⟩,⟨Z1779,Z7414,Z1779,Z1779⟩,(R u113 Z2602 113),Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,Z5996,Z1159,Z1159⟩,⟨Z1995,Z7770,Z1995,Z1995⟩,Z2893⟩,⟨⟨Z300,(R (R Z4746 u48 48) u112 112),Z300,Z300⟩,⟨Z1365,Z6672,Z1365,Z1365⟩,(R u43 Z2225 43),Z3089⟩,⟨⟨Z505,(R (R Z5094 u22 22) u78 78),Z505,Z505⟩,⟨Z1579,Z7026,Z1579,Z1579⟩,(R u109 (R u107 Z2421 107) 109),Z3268⟩,⟨⟨(R u16 Z789 16),(R Z5446 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1840,Z7457,Z1840,Z1840⟩,(R u84 Z2664 84),Z3519⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,⟨Z1254,(R Z6132 u92 92),Z1254,Z1254⟩,⟨Z2047,Z7790,Z2047,Z2047⟩,Z2972⟩,⟨⟨(R Z347 u87 87),(R (R Z4863 u48 48) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1423,Z6787,Z1423,Z1423⟩,Z2242,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),(R Z5156 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1614 93),Z7191,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2514 113),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5546 u48 48) u87 87) u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1876,Z7535,Z1876,Z1876⟩,(R u113 Z2725 113),Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23430 ok23430)
